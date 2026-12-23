-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Density
public import NoFeller.Defs.Profile
public import NoFeller.Defs.Stochastic

@[expose] public section

/-!
# One linear observation that separates the two families
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Pointwise

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

theorem tendsto_of_sq {α G : Type*} [NormedAddCommGroup G] {l : Filter α} {f : α → G} {a : G}
    (h : Tendsto (fun x => ‖f x - a‖ₑ ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (Real.continuous_sqrt.tendsto _).comp ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h1
  refine h1.congr fun x => ?_
  simp [Real.sqrt_sq]

theorem Dom.vol_le (D : Dom) : D.vol ≤ volume := by
  cases D
  · exact le_rfl
  · exact Measure.restrict_le_self
  · exact Measure.restrict_le_self

/-- The fields `V_b(t)` are smooth in space. -/
theorem CutFamily.smooth_at (F : CutFamily Q D ρ) {b t : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) : ContDiff ℝ (⊤ : ℕ∞) (F.V b t) := by
  rw [← contDiffOn_univ]
  exact (F.smooth b hb).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩

theorem CutFamily.zero_of_far (F : CutFamily Q D ρ) {b t : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) {x : E3} (hx : x ∉ Metric.ball (0 : E3) ρ) : F.V b t x = 0 := by
  by_contra h
  exact hx (F.support b hb t ht (subset_tsupport _ h))

/-- `t ↦ V_b(t)` is continuous with values in `H`. -/
theorem CutFamily.tendsto_VH (F : CutFamily Q D ρ) {b t : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (ht1 : t < 1) : Tendsto (F.VH b) (𝓝 t) (𝓝 (F.VH b t)) := by
  have near : ∀ᶠ r in 𝓝 t, t / 2 < r ∧ r < 1 :=
    (lt_mem_nhds (by linarith)).and (gt_mem_nhds ht1)
  set M := |F.C| / √(t / 2) with hM
  have bd : ∀ r, t / 2 < r → r < 1 → ∀ x, ‖F.V b r x‖ ≤ M := fun r h1 h2 x => by
    refine (F.size b hb r ⟨by linarith, h2.le⟩ x).trans ?_
    have p : 0 < √(t / 2) := Real.sqrt_pos.2 (by linarith)
    have q : √(t / 2) ≤ √r := Real.sqrt_le_sqrt h1.le
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) p (by linarith [norm_nonneg x])
  refine tendsto_of_sq ?_
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := D.vol) (l := 𝓝 t)
    (F := fun r x => ‖F.V b r x - F.V b t x‖ₑ ^ 2) (f := fun _ => 0)
    ((Metric.ball (0 : E3) ρ).indicator fun _ => ENNReal.ofReal (2 * M) ^ 2)
    (by
      filter_upwards [near] with r hr
      exact (((F.smooth_at hb ⟨by linarith, hr.2.le⟩).continuous.sub
        (F.smooth_at hb ⟨ht, ht1.le⟩).continuous).enorm.measurable.pow_const 2))
    (by
      filter_upwards [near] with r hr
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : E3) ρ
      · rw [indicator_of_mem hx]
        gcongr
        rw [← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        linarith [bd r hr.1 hr.2 x, bd t (by linarith) ht1 x]
      · rw [F.zero_of_far hb ⟨by linarith, hr.2.le⟩ hx, F.zero_of_far hb ⟨ht, ht1.le⟩ hx]
        simp)
    (by
      rw [lintegral_indicator_const measurableSet_ball]
      refine (ENNReal.mul_lt_top (by finiteness) ?_).ne
      exact (D.vol_le _).trans_lt Metric.isBounded_ball.measure_lt_top)
    (by
      refine Eventually.of_forall fun x => ?_
      have c : ContinuousAt (Function.uncurry (F.V b)) (t, x) :=
        (F.smooth b hb).continuousOn.continuousAt
          (prod_mem_nhds (Ioc_mem_nhds ht ht1) univ_mem)
      have c2 : Tendsto (fun r => F.V b r x) (𝓝 t) (𝓝 (F.V b t x)) :=
        c.tendsto.comp ((continuous_id.prodMk continuous_const).tendsto t)
      have c3 := ENNReal.Tendsto.pow (n := 2) ((c2.sub_const (F.V b t x)).enorm)
      simpa using c3)
  simp only [lintegral_zero] at h
  refine h.congr' ?_
  filter_upwards [near] with r hr
  have e : ‖F.VH b r - F.VH b t‖ₑ = ‖(F.VH b r).1 - (F.VH b t).1‖ₑ := rfl
  rw [e, D.enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (F.VH b r).1 (F.VH b t).1, F.VH_eq b hb r ⟨by linarith, hr.2.le⟩,
    F.VH_eq b hb t ⟨ht, ht1.le⟩] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

instance (D : Dom) : CompleteSpace D.sol :=
  inferInstanceAs (CompleteSpace (Submodule.span ℝ D.gradients)ᗮ)

instance (D : Dom) : D.sol.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace D.sol

/-- The `L²` norm on the ball of radius `r` around the origin. -/
noncomputable def Dom.ballNorm (D : Dom) (r : ℝ) (v : D.H) : ℝ :=
  √(∫ x in Metric.ball (0 : E3) r, ‖v.1 x‖ ^ 2 ∂D.vol)

theorem Dom.integrable_sq (D : Dom) (v : D.L2) : Integrable (fun x => ‖v x‖ ^ 2) D.vol :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)

theorem Dom.norm_sq_eq (D : Dom) (v : D.L2) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂D.vol := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem Dom.ballNorm_mono (D : Dom) {r r' : ℝ} (h : r ≤ r') (v : D.H) :
    D.ballNorm r v ≤ D.ballNorm r' v :=
  Real.sqrt_le_sqrt (setIntegral_mono_set (D.integrable_sq v.1).integrableOn
    (Eventually.of_forall fun x => by positivity) (Metric.ball_subset_ball h).eventuallyLE)

theorem Dom.ballNorm_le (D : Dom) (r : ℝ) (v : D.H) : D.ballNorm r v ≤ ‖v‖ := by
  have h : ‖v‖ = √(∫ x, ‖v.1 x‖ ^ 2 ∂D.vol) := by
    rw [← D.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]; rfl
  rw [h]
  exact Real.sqrt_le_sqrt (setIntegral_le_integral (D.integrable_sq v.1)
    (Eventually.of_forall fun x => by positivity))

/-- A normalized linear observation of `w`, localized to `S`. -/
theorem exists_observation (w : D.H) {S : Set E3} (hS : MeasurableSet S) {m : ℝ} (hm : 0 < m)
    (hw : m ≤ ∫ x in S, ‖w.1 x‖ ^ 2 ∂D.vol) :
    ∃ ℓ : D.H, inner ℝ ℓ w = 1 ∧
      ∀ v : D.H, |inner ℝ ℓ v| ≤ (√m)⁻¹ * √(∫ x in S, ‖v.1 x‖ ^ 2 ∂D.vol) := by
  set e : D.L2 := ((Lp.memLp w.1).indicator hS.nullMeasurableSet).toLp _ with he
  have ae1 : e =ᵐ[D.vol] S.indicator w.1 := ((Lp.memLp w.1).indicator hS.nullMeasurableSet).coeFn_toLp
  have h1 : inner ℝ e w.1 = ∫ x in S, ‖w.1 x‖ ^ 2 ∂D.vol := by
    rw [L2.inner_def, ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [ae1] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS, real_inner_self_eq_norm_sq]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, inner_zero_left]
  have h2 : inner ℝ e e = ∫ x in S, ‖w.1 x‖ ^ 2 ∂D.vol := by
    rw [L2.inner_def, ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [ae1] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS, real_inner_self_eq_norm_sq]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, inner_zero_left]
  have h3 : m ≤ ‖e‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, h2]; exact hw
  have h4 : 0 < ‖e‖ ^ 2 := hm.trans_le h3
  have h5 : 0 < ‖e‖ := by
    rcases (norm_nonneg e).eq_or_lt with h | h
    · rw [← h] at h4; norm_num at h4
    · exact h
  refine ⟨(‖e‖ ^ 2)⁻¹ • D.sol.orthogonalProjectionOnto e, ?_, fun v => ?_⟩
  · refine (real_inner_smul_left (D.sol.orthogonalProjectionOnto e : D.H) w (‖e‖ ^ 2)⁻¹).trans ?_
    have h6 : inner ℝ (D.sol.orthogonalProjectionOnto e : D.H) w = inner ℝ e w.1 :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w e
    rw [h6, h1, ← h2, real_inner_self_eq_norm_sq, inv_mul_cancel₀ h4.ne']
  · have h6 : inner ℝ (D.sol.orthogonalProjectionOnto e : D.H) v = inner ℝ e v.1 :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v e
    have e1 : inner ℝ ((‖e‖ ^ 2)⁻¹ • D.sol.orthogonalProjectionOnto e : D.H) v
        = (‖e‖ ^ 2)⁻¹ * inner ℝ e v.1 := by
      rw [← h6]; exact real_inner_smul_left (D.sol.orthogonalProjectionOnto e : D.H) v (‖e‖ ^ 2)⁻¹
    set f : D.L2 := ((Lp.memLp v.1).indicator hS.nullMeasurableSet).toLp _ with hf
    have ae2 : f =ᵐ[D.vol] S.indicator v.1 :=
      ((Lp.memLp v.1).indicator hS.nullMeasurableSet).coeFn_toLp
    have h7 : inner ℝ e v.1 = inner ℝ e f := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ae1, ae2] with x h1 h2
      rw [h1, h2]
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem hxS]
      · rw [indicator_of_notMem hxS, inner_zero_left, inner_zero_left]
    have h9 : ‖f‖ = √(∫ x in S, ‖v.1 x‖ ^ 2 ∂D.vol) := by
      rw [← Real.sqrt_sq (norm_nonneg f), D.norm_sq_eq, ← integral_indicator hS]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae2] with x h2
      rw [h2]
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem hxS]
      · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]; simp
    have h8 : √m ≤ ‖e‖ := by
      rw [← Real.sqrt_sq (norm_nonneg e)]; exact Real.sqrt_le_sqrt h3
    rw [e1, h7, ← h9, abs_mul, abs_of_pos (inv_pos.2 h4)]
    calc _ ≤ (‖e‖ ^ 2)⁻¹ * (‖e‖ * ‖f‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖e‖⁻¹ * ‖f‖ := by field_simp
      _ ≤ _ := by gcongr

/-- The mode in the rescaled ball. -/
theorem Profile.lower (Q : Profile lam) {R c : ℝ} (hc : ∀ τ, c ≤ ∫ y in Metric.ball (0 : E3) R, ‖Q.B τ y‖ ^ 2)
    {t : ℝ} (ht : 0 < t) :
    c * t ^ (2 * lam + 1 / 2) ≤ ∫ x in Metric.ball (0 : E3) (R * √t), ‖Q.X t x‖ ^ 2 := by
  have p : 0 < √t := Real.sqrt_pos.2 ht
  have h1 : ∀ x, ‖Q.X t x‖ ^ 2 = t ^ (2 * lam - 1) * ‖Q.B (Real.log t) ((√t)⁻¹ • x)‖ ^ 2 := fun x => by
    rw [Profile.X, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 2; push_cast; ring
  simp only [h1]
  rw [integral_const_mul]
  have h2 := Measure.setIntegral_comp_smul_of_pos (volume : Measure E3)
    (fun y => ‖Q.B (Real.log t) y‖ ^ 2) (Metric.ball (0 : E3) (R * √t)) (inv_pos.2 p)
  have h3 : (√t)⁻¹ • Metric.ball (0 : E3) (R * √t) = Metric.ball 0 R := by
    rw [smul_ball (inv_pos.2 p).ne', smul_zero, Real.norm_of_nonneg (by positivity)]
    congr 1; field_simp
  rw [h2, h3]
  have h4 : t ^ (2 * lam + 1 / 2) = t ^ (2 * lam - 1) * (√t) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; push_cast; ring
  have h5 : Module.finrank ℝ E3 = 3 := by simp
  rw [h5, h4, smul_eq_mul, inv_pow, inv_inv]
  calc _ = t ^ (2 * lam - 1) * ((√t) ^ 3 * c) := by ring
    _ ≤ _ := by gcongr; exact hc _

theorem CutFamily.mode_eq (F : CutFamily Q D ρ) (hρ : ρ < 1 / 8) {R : ℝ} {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hR : R * √t ≤ ρ / 4) :
    ∫ x in Metric.ball (0 : E3) (R * √t), ‖Q.X t x‖ ^ 2
      = ∫ x in Metric.ball (0 : E3) (R * √t), ‖(F.VH 1 t - F.VH 0 t).1 x‖ ^ 2 ∂D.vol := by
  have h1 : D.vol.restrict (Metric.ball (0 : E3) (R * √t))
      = volume.restrict (Metric.ball (0 : E3) (R * √t)) := by
    have sub : Metric.ball (0 : E3) (R * √t) ⊆ cube :=
      (Metric.ball_subset_ball (by linarith)).trans ball_subset_cube
    cases D
    · rfl
    · exact Measure.restrict_restrict_of_subset sub
    · exact Measure.restrict_restrict_of_subset sub
  have h2 : (F.VH 1 t - F.VH 0 t).1 =ᵐ[D.vol] fun x => F.V 1 t x - F.V 0 t x := by
    filter_upwards [Lp.coeFn_sub (F.VH 1 t).1 (F.VH 0 t).1, F.VH_eq 1 (by simp) t ⟨ht, ht1⟩,
      F.VH_eq 0 (by simp) t ⟨ht, ht1⟩] with x a b c
    rw [Submodule.coe_sub, a, Pi.sub_apply, b, c]
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_ball] with x a b
  have b' : x ∈ Metric.ball (0 : E3) (ρ / 4) := Metric.ball_subset_ball hR b
  rw [a, F.core 1 (by simp) t ⟨ht, ht1⟩ x b', F.core 0 (by simp) t ⟨ht, ht1⟩ x b']
  simp

/-- The two families differ by the mode near the origin. The observation `ℓ` reads the parameter `b`
off the field `V_b(t)`. -/
theorem CutFamily.exists_separator (F : CutFamily Q D ρ) (hρ : ρ < 1 / 8) {R c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ, c ≤ ∫ y in Metric.ball (0 : E3) R, ‖Q.B τ y‖ ^ 2) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hR : R * √t ≤ ρ / 4) :
    ∃ ℓ : D.H, (∀ b ∈ Icc (0 : ℝ) 1, inner ℝ ℓ (F.VH b t - F.VH 0 t) = b) ∧
      ∀ v : D.H, |inner ℝ ℓ v| ≤ (√(c * t ^ (2 * lam + 1 / 2)))⁻¹ * D.ballNorm (R * √t) v := by
  have key : ∃ ℓ : D.H, inner ℝ ℓ (F.VH 1 t - F.VH 0 t) = 1 ∧
      ∀ v : D.H, |inner ℝ ℓ v| ≤ (√(c * t ^ (2 * lam + 1 / 2)))⁻¹ * D.ballNorm (R * √t) v := by
    refine exists_observation (F.VH 1 t - F.VH 0 t) (S := Metric.ball 0 (R * √t)) measurableSet_ball
      (by positivity) ((Q.lower hc ht).trans (le_of_eq ?_))
    exact F.mode_eq hρ ht ht1 hR
  obtain ⟨ℓ, h1, h2⟩ := key
  refine ⟨ℓ, fun b hb => ?_, h2⟩
  have zero : D.ballNorm (R * √t) (F.VH b t - F.VH 0 t - b • (F.VH 1 t - F.VH 0 t)) = 0 := by
    rw [Dom.ballNorm, Real.sqrt_eq_zero', le_iff_eq_or_lt]
    refine Or.inl (integral_eq_zero_of_ae ?_)
    have ae1 : (F.VH b t - F.VH 0 t - b • (F.VH 1 t - F.VH 0 t)).1 =ᵐ[D.vol]
        fun x => F.V b t x - F.V 0 t x - b • (F.V 1 t x - F.V 0 t x) := by
      filter_upwards [Lp.coeFn_sub ((F.VH b t).1 - (F.VH 0 t).1) (b • ((F.VH 1 t).1 - (F.VH 0 t).1)),
        Lp.coeFn_sub (F.VH b t).1 (F.VH 0 t).1, Lp.coeFn_sub (F.VH 1 t).1 (F.VH 0 t).1,
        Lp.coeFn_smul b ((F.VH 1 t).1 - (F.VH 0 t).1), F.VH_eq b hb t ⟨ht, ht1⟩,
        F.VH_eq 1 (by simp) t ⟨ht, ht1⟩, F.VH_eq 0 (by simp) t ⟨ht, ht1⟩] with x k1 k2 k3 k4 k5 k6 k7
      refine (k1 : _ = _).trans ?_
      rw [Pi.sub_apply, k2, k4, Pi.smul_apply, k3, Pi.sub_apply, Pi.sub_apply, k5, k6, k7]
    filter_upwards [ae_restrict_of_ae ae1, ae_restrict_mem measurableSet_ball] with x a b'
    have b2 : x ∈ Metric.ball (0 : E3) (ρ / 4) := Metric.ball_subset_ball hR b'
    rw [a, F.core b hb t ⟨ht, ht1⟩ x b2, F.core 1 (by simp) t ⟨ht, ht1⟩ x b2,
      F.core 0 (by simp) t ⟨ht, ht1⟩ x b2]
    simp
  have h3 := h2 (F.VH b t - F.VH 0 t - b • (F.VH 1 t - F.VH 0 t))
  rw [zero, mul_zero] at h3
  have h4 := abs_nonpos_iff.1 h3
  have h5 : inner ℝ ℓ (b • (F.VH 1 t - F.VH 0 t)) = b * inner ℝ ℓ (F.VH 1 t - F.VH 0 t) :=
    real_inner_smul_right ℓ (F.VH 1 t - F.VH 0 t) b
  rw [inner_sub_right, h5, h1, mul_one, sub_eq_zero] at h4
  exact h4
/-! ### The means -/

/-- A ramp from `0` at `m + 1/4` to `1` at `m + 3/4`. -/
noncomputable def ramp (m r : ℝ) : ℝ := max 0 (min 1 (2 * (r - m) - 1 / 2))

theorem continuous_ramp (m : ℝ) : Continuous (ramp m) := by unfold ramp; fun_prop

theorem ramp_mem (m r : ℝ) : ramp m r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_low {m r : ℝ} (h : |r - m| ≤ 1 / 4) : ramp m r = 0 := by
  have := (abs_le.1 h).2
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem ramp_high {m r : ℝ} (h : |r - (m + 1)| ≤ 1 / 4) : ramp m r = 1 := by
  have := (abs_le.1 h).1
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

variable {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type}

theorem WeakSol.measurable_u (X : WeakSol Φ h Ω) (t : ℝ≥0) : Measurable[X.mΩ] (X.u t) :=
  letI := X.mΩ
  (X.progressive.adapted t).mono (X.ℱ.le t) le_rfl

/-- The observation of a solution that is close to `v` with probability at least `3/4`. -/
theorem WeakSol.close (X : WeakSol Φ h Ω) (t : ℝ≥0) {v ℓ : D.H} {q : D.H → ℝ} {r p K : ℝ}
    (hbad : X.P {ω | r < q (X.u t ω - v)} ≤ ENNReal.ofReal (1 / 4)) (hK : 0 ≤ K)
    (hℓ : ∀ w, |inner ℝ ℓ w| ≤ K * q w) (hr : K * r ≤ 1 / 8) (hp : |inner ℝ ℓ v - p| ≤ 1 / 8) :
    ∃ S : Set Ω, MeasurableSet[X.mΩ] S ∧ X.P S ≤ ENNReal.ofReal (1 / 4) ∧
      ∀ ω ∉ S, |inner ℝ ℓ (X.u t ω) - p| ≤ 1 / 4 := by
  letI := X.mΩ
  refine ⟨toMeasurable X.P {ω | r < q (X.u t ω - v)}, measurableSet_toMeasurable _ _,
    (measure_toMeasurable _).trans_le hbad, fun ω hω => ?_⟩
  · have h1 : q (X.u t ω - v) ≤ r := not_lt.1 fun hlt => hω (subset_toMeasurable _ _ hlt)
    have h2 : |inner ℝ ℓ (X.u t ω - v)| ≤ 1 / 8 :=
      (hℓ _).trans ((by gcongr : K * q (X.u t ω - v) ≤ K * r).trans hr)
    rw [inner_sub_right] at h2
    have := abs_add_le (inner ℝ ℓ (X.u t ω) - inner ℝ ℓ v) (inner ℝ ℓ v - p)
    rw [sub_add_sub_cancel] at this
    linarith

theorem WeakSol.integrable_ramp (X : WeakSol Φ h Ω) (t : ℝ≥0) (ℓ : D.H) (m : ℝ) :
    letI := X.mΩ
    Integrable (fun ω => ramp m (inner ℝ ℓ (X.u t ω))) X.P := by
  letI := X.mΩ
  have := X.prob
  have hm : Measurable fun ω => ramp m (inner ℝ ℓ (X.u t ω)) :=
    ((continuous_ramp m).comp (continuous_const.inner continuous_id)).measurable.comp (X.measurable_u t)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (ramp_mem _ _).1]
  exact (ramp_mem _ _).2

theorem WeakSol.mean_low (X : WeakSol Φ h Ω) (t : ℝ≥0) {v ℓ : D.H} {q : D.H → ℝ} {r m K : ℝ}
    (hbad : X.P {ω | r < q (X.u t ω - v)} ≤ ENNReal.ofReal (1 / 4)) (hK : 0 ≤ K)
    (hℓ : ∀ w, |inner ℝ ℓ w| ≤ K * q w) (hr : K * r ≤ 1 / 8)
    (hp : |inner ℝ ℓ v - m| ≤ 1 / 8) : X.mean (ramp m) ℓ t ≤ 1 / 4 := by
  letI := X.mΩ
  have := X.prob
  obtain ⟨S, hS, hPS, hgood⟩ := X.close t hbad hK hℓ hr hp
  have h1 : X.mean (ramp m) ℓ t ≤ ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂X.P := by
    refine integral_mono (X.integrable_ramp t ℓ m) ((integrable_const _).indicator hS) fun ω => ?_
    by_cases hω : ω ∈ S
    · simp only [indicator_of_mem hω]; exact (ramp_mem _ _).2
    · simp only [indicator_of_notMem hω]; exact (ramp_low (hgood ω hω)).le
  refine h1.trans ?_
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hPS

theorem WeakSol.mean_high (X : WeakSol Φ h Ω) (t : ℝ≥0) {v ℓ : D.H} {q : D.H → ℝ} {r m K : ℝ}
    (hbad : X.P {ω | r < q (X.u t ω - v)} ≤ ENNReal.ofReal (1 / 4)) (hK : 0 ≤ K)
    (hℓ : ∀ w, |inner ℝ ℓ w| ≤ K * q w) (hr : K * r ≤ 1 / 8)
    (hp : |inner ℝ ℓ v - (m + 1)| ≤ 1 / 8) : 3 / 4 ≤ X.mean (ramp m) ℓ t := by
  letI := X.mΩ
  have := X.prob
  obtain ⟨S, hS, hPS, hgood⟩ := X.close t hbad hK hℓ hr hp
  have h1 : ∫ ω, (1 - S.indicator (fun _ => (1 : ℝ)) ω) ∂X.P ≤ X.mean (ramp m) ℓ t := by
    refine integral_mono ((integrable_const _).sub ((integrable_const _).indicator hS))
      (X.integrable_ramp t ℓ m) fun ω => ?_
    by_cases hω : ω ∈ S
    · simp only [indicator_of_mem hω, sub_self]; exact (ramp_mem _ _).1
    · simp only [indicator_of_notMem hω, sub_zero]; exact (ramp_high (hgood ω hω)).ge
  refine le_trans ?_ h1
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hS),
    integral_indicator_const _ hS, smul_eq_mul, mul_one]
  have h2 : X.P.real S ≤ 1 / 4 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hPS
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

end NoFeller
