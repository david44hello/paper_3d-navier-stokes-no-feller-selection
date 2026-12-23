-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.Setup

@[expose] public section

/-!
# Section 6: the background fields are smooth tests and depend smoothly on time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ}

theorem V_contDiff (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (F.V b q) := by
  have h := (F.smooth b hb).comp (s := univ) (contDiff_prodMk_right q).contDiffOn
    (fun x _ => ⟨hq, mem_univ x⟩)
  exact contDiffOn_univ.1 h

theorem V_contDiffAt (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    ContDiffAt ℝ ∞ (Function.uncurry (F.V b)) (q, x) :=
  (F.smooth b hb).contDiffAt (prod_mem_nhds (Ioc_mem_nhds hq.1 hq.2) univ_mem)

theorem V_tsupport (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    tsupport (F.V b q) ⊆ Metric.ball 0 (1 / 2) :=
  (F.support b hb q hq).trans (Metric.ball_subset_ball (by linarith))

theorem V_zero (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {x : E3} (hx : ρ ≤ ‖x‖) :
    F.V b q x = 0 := by
  by_contra h
  have := mem_ball_zero_iff.1 (F.support b hb q hq (subset_tsupport _ h))
  linarith

theorem vb_solTest (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    D.IsSolTest (vb F b q) :=
  isSolTest_ext D (V_contDiff F hb hq) (V_tsupport F hρ' hb hq) (F.div_free b hb q hq)

/-- The time derivative at a point. -/
theorem dV_eq (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    HasDerivAt (fun r => F.V b r x) (fderiv ℝ (Function.uncurry (F.V b)) (q, x) (1, 0)) q := by
  have h := ((V_contDiffAt F hb hq x).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E3)) q :=
    (hasDerivAt_id q).prodMk (hasDerivAt_const q x)
  exact h.comp_hasDerivAt q h2

theorem dV_contDiff (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun x => deriv (fun r => F.V b r x) q := by
  have h1 : (fun x => deriv (fun r => F.V b r x) q)
      = fun x => fderiv ℝ (Function.uncurry (F.V b)) (q, x) (1, 0) :=
    funext fun x => (dV_eq F hb hq x).deriv
  rw [h1]
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry (F.V b))) (q, x) :=
    (V_contDiffAt F hb hq x).fderiv_right (by simp)
  exact (h2.comp x (contDiff_prodMk_right q).contDiffAt).clm_apply contDiffAt_const

theorem dV_zero (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {x : E3} (hx : ρ ≤ ‖x‖) :
    deriv (fun r => F.V b r x) q = 0 := by
  have h : (fun r => F.V b r x) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [Ioc_mem_nhds hq.1 hq.2] with r hr
    exact V_zero F hb hr hx
  rw [h.deriv_eq, deriv_const]

theorem dV_tsupport (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    tsupport (fun x => deriv (fun r => F.V b r x) q) ⊆ Metric.ball 0 (1 / 2) := by
  have h : tsupport (fun x => deriv (fun r => F.V b r x) q) ⊆ Metric.closedBall 0 ρ := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h0
    rw [mem_closedBall_zero_iff, not_le] at h0
    exact hx (dV_zero F hb hq h0.le)
  exact h.trans (Metric.closedBall_subset_ball (by linarith))

/-- The divergence commutes with the time derivative. -/
theorem div_time {u : ℝ × E3 → E3} {q : ℝ} {x : E3} (hc : ContDiffAt ℝ ∞ u (q, x))
    (hr : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ u (r, x) ∧ div3 (fun y => u (r, y)) x = 0) :
    div3 (fun y => fderiv ℝ u (q, y) (1, 0)) x = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (q, x) :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hx : ∀ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u (q, y) (1, 0)) x (ej i)
      = fderiv ℝ (fderiv ℝ u) (q, x) (0, ej i) (1, 0) := by
    intro i
    have h2 : HasFDerivAt (fun y : E3 => (q, y)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
      hasFDerivAt_prodMk_right q x
    have h3 : HasFDerivAt (fun y => fderiv ℝ u (q, y))
        ((fderiv ℝ (fderiv ℝ u) (q, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3)) x :=
      hd.hasFDerivAt.comp x h2
    have h4 := h3.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E3)) x)
    rw [h4.fderiv]
    simp
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ u) (q, x) v w = fderiv ℝ (fderiv ℝ u) (q, x) w v :=
    fun v w => (hc.isSymmSndFDerivAt (by simp)) v w
  have ht : ∀ i : Fin 3, HasDerivAt (fun r => fderiv ℝ (fun y => u (r, y)) x (ej i) i)
      (fderiv ℝ (fderiv ℝ u) (q, x) (1, 0) (0, ej i) i) q := by
    intro i
    have h2 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E3)) q :=
      (hasDerivAt_id q).prodMk (hasDerivAt_const q x)
    have h3 : HasDerivAt (fun r => fderiv ℝ u (r, x)) (fderiv ℝ (fderiv ℝ u) (q, x) (1, 0)) q :=
      hd.hasFDerivAt.comp_hasDerivAt q h2
    have h4 : HasDerivAt (fun r => fderiv ℝ u (r, x) (0, ej i))
        (fderiv ℝ (fderiv ℝ u) (q, x) (1, 0) (0, ej i)) q := by
      simpa using h3.clm_apply (hasDerivAt_const q ((0 : ℝ), ej i))
    have h5 : (fun r => fderiv ℝ (fun y => u (r, y)) x (ej i) i)
        =ᶠ[𝓝 q] fun r => fderiv ℝ u (r, x) (0, ej i) i := by
      filter_upwards [hr] with r hr
      have h6 : HasFDerivAt (fun y => u (r, y))
          ((fderiv ℝ u (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3)) x :=
        hr.1.hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)
      rw [h6.fderiv]; simp
    exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt q h4).congr_of_eventuallyEq h5
  have hsum : HasDerivAt (fun r => div3 (fun y => u (r, y)) x)
      (∑ i, fderiv ℝ (fderiv ℝ u) (q, x) (1, 0) (0, ej i) i) q := HasDerivAt.fun_sum fun i _ => ht i
  have hzero : (fun r => div3 (fun y => u (r, y)) x) =ᶠ[𝓝 q] fun _ => 0 := hr.mono fun r h => h.2
  have h0 := (hsum.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const q (0 : ℝ))
  change ∑ i, fderiv ℝ (fun x => fderiv ℝ u (q, x) (1, 0)) x (ej i) i = 0
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i, hsymm]

theorem dV_div (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    div3 (fun x => deriv (fun r => F.V b r x) q) x = 0 := by
  have h1 : (fun x => deriv (fun r => F.V b r x) q)
      = fun x => fderiv ℝ (Function.uncurry (F.V b)) (q, x) (1, 0) :=
    funext fun x => (dV_eq F hb hq x).deriv
  rw [h1]
  refine div_time (V_contDiffAt F hb hq x) ?_
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
  exact ⟨(V_contDiffAt F hb hr x).differentiableAt (by simp), F.div_free b hb r ⟨hr.1, hr.2.le⟩ x⟩

theorem dvb_solTest (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    D.IsSolTest (dvb F b q) :=
  isSolTest_ext D (dV_contDiff F hb hq) (dV_tsupport F hρ' hb hq) (dV_div F hb hq)

theorem VH_ae (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    (F.VH b q).1 =ᵐ[D.vol] vb F b q := by
  filter_upwards [F.VH_eq b hb q hq, ae_mem_cell D] with x h1 h2
  rw [h1, vb, ext_apply_cell D _ h2]

/-- The size of the background: `|V_b(q, x)| ≤ C / (√q + |x|)` on the points of the domain. -/
theorem vb_size (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {x : E3} (hx : x ∈ cell D) :
    ‖vb F b q x‖ ≤ F.C / (√q + ‖x‖) := by
  rw [vb, ext_apply_cell D _ hx]
  exact F.size b hb q hq x

theorem C_nonneg : 0 ≤ F.C := by
  have h := (norm_nonneg _).trans (F.size 0 (by simp) 1 (by simp) 0)
  simpa using h

theorem vb_le (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (x : E3) :
    ‖vb F b q x‖ ≤ F.C / √q := by
  have h : ∀ y, ‖F.V b q y‖ ≤ F.C / √q := fun y =>
    (F.size b hb q hq y).trans (div_le_div_of_nonneg_left (C_nonneg F) (Real.sqrt_pos.2 hq.1)
      (by linarith [norm_nonneg y]))
  unfold vb Dom.ext
  split <;> exact h _

theorem enorm_sq_L2 {D : Dom} (u : D.L2) : ‖u‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂D.vol := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
    (Lp.aestronglyMeasurable u), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- The curve `q ↦ V_b(q)` is continuous in `H`. -/
theorem continuousOn_VH (hb : b ∈ Icc (0 : ℝ) 1) : ContinuousOn (F.VH b) (Ioc 0 1) := by
  intro q₀ hq₀
  have key : Tendsto (fun q => ∫⁻ x, ‖F.V b q x - F.V b q₀ x‖ₑ ^ 2 ∂D.vol) (𝓝[Ioc 0 1] q₀) (𝓝 0) := by
    have hz : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂D.vol := by simp
    rw [hz]
    have hq2 : ∀ᶠ q in 𝓝[Ioc (0 : ℝ) 1] q₀, q ∈ Ioc 0 1 ∧ q₀ / 2 < q := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hq₀.1))]
        with q h1 h2
      exact ⟨h1, h2⟩
    refine tendsto_lintegral_filter_of_dominated_convergence
      ((Metric.ball (0 : E3) ρ).indicator fun _ => ENNReal.ofReal (2 * (F.C / √(q₀ / 2))) ^ 2) ?_ ?_ ?_ ?_
    · filter_upwards [hq2] with q hq
      exact ((V_contDiff F hb hq.1).continuous.sub (V_contDiff F hb hq₀).continuous).enorm.measurable.pow_const 2
    · filter_upwards [hq2] with q hq
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : E3) ρ
      · rw [indicator_of_mem hx]
        have hb1 : ∀ r : ℝ, r ∈ Ioc (0 : ℝ) 1 → q₀ / 2 < r → ‖F.V b r x‖ ≤ F.C / √(q₀ / 2) := by
          intro r hr hr2
          refine (F.size b hb r hr x).trans (div_le_div_of_nonneg_left (C_nonneg F)
            (Real.sqrt_pos.2 (half_pos hq₀.1)) ?_)
          linarith [norm_nonneg x, Real.sqrt_le_sqrt hr2.le]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        linarith [hb1 q hq.1 hq.2, hb1 q₀ hq₀ (half_lt_self hq₀.1)]
      · rw [indicator_of_notMem hx]
        rw [mem_ball_zero_iff, not_lt] at hx
        rw [V_zero F hb hq.1 hx, V_zero F hb hq₀ hx]
        simp
    · rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (((vol_le D _).trans_lt measure_ball_lt_top).ne)
    · refine Eventually.of_forall fun x => ?_
      have hc : ContinuousWithinAt (fun q => F.V b q x) (Ioc 0 1) q₀ :=
        ((F.smooth b hb).continuousOn.comp (f := fun q : ℝ => (q, x))
          (by fun_prop) (fun q hq => ⟨hq, mem_univ x⟩)) q₀ hq₀
      have h1 : Tendsto (fun q => ‖F.V b q x - F.V b q₀ x‖ₑ ^ 2) (𝓝[Ioc 0 1] q₀)
          (𝓝 (‖F.V b q₀ x - F.V b q₀ x‖ₑ ^ 2)) :=
        ((ENNReal.continuous_pow 2).tendsto _).comp ((hc.sub_const _).enorm)
      simpa using h1
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  have h2 : ∀ᶠ q in 𝓝[Ioc (0 : ℝ) 1] q₀, edist (F.VH b q) (F.VH b q₀) =
      (∫⁻ x, ‖F.V b q x - F.V b q₀ x‖ₑ ^ 2 ∂D.vol) ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h3 : ‖(F.VH b q).1 - (F.VH b q₀).1‖ₑ ^ 2 = ∫⁻ x, ‖F.V b q x - F.V b q₀ x‖ₑ ^ 2 ∂D.vol := by
      rw [enorm_sq_L2]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F.VH b q).1 (F.VH b q₀).1, F.VH_eq b hb q hq, F.VH_eq b hb q₀ hq₀]
        with x h4 h5 h6
      rw [h4, Pi.sub_apply, h5, h6]
    rw [← h3, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀,
      ENNReal.rpow_one]
    rw [edist_eq_enorm_sub]; rfl
  refine Tendsto.congr' (h2.mono fun q hq => hq.symm) ?_
  have h4 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp key
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4

end NoFeller.Stp
