-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Circle

@[expose] public section

/-!
# Translations in the phase, and averages over them
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

/-! ### Translations -/

/-- The translation by `r` in the phase. -/
noncomputable def shE (r : ℝ) : Cir ≃ᵐ Cir :=
  (MeasurableEquiv.addRight (r : UnitAddCircle)).prodCongr (MeasurableEquiv.refl E3)

theorem shE_apply (r : ℝ) (w : Cir) : shE r w = (w.1 + (r : UnitAddCircle), w.2) := rfl

theorem mp_shE (r : ℝ) : MeasurePreserving (shE r) volume volume :=
  (measurePreserving_add_right (volume : Measure UnitAddCircle) (r : UnitAddCircle)).prod (MeasurePreserving.id volume)

/-- The translation as a linear isometry of the physical space. -/
noncomputable def TT (r : ℝ) : XX →ₗᵢ[ℝ] XX := Lp.compMeasurePreservingₗᵢ ℝ (shE r) (mp_shE r)

theorem TT_coe (r : ℝ) (u : XX) : TT r u =ᵐ[volume] fun w => u (shE r w) :=
  Lp.coeFn_compMeasurePreserving u (mp_shE r)

theorem lf_shift {φ : ℝ → E3 → E3} (h : ∀ τ, φ (τ + 1) = φ τ) (r : ℝ) (w : Cir) :
    lf φ w = lf (fun τ => φ (τ - r)) (shE r w) := by
  obtain ⟨n, hn⟩ := rep_shift (rep w.1 + r)
  show φ (rep w.1) w.2 = φ (rep (w.1 + (r : UnitAddCircle)) - r) w.2
  have e : w.1 + (r : UnitAddCircle) = ((rep w.1 + r : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_rep]
  rw [e, hn, show rep w.1 + r + (n : ℝ) * 1 - r = rep w.1 + n * 1 by ring,
    Function.Periodic.int_mul (f := φ) h n]

theorem pair_TT {φ : ℝ → E3 → E3} (h : ∀ τ, φ (τ + 1) = φ τ) (r : ℝ) (u : XX) :
    pair (TT r u) φ = pair u fun τ => φ (τ - r) := by
  have e : pair (TT r u) φ = ∫ w, (fun w => inner ℝ (u w) (lf (fun τ => φ (τ - r)) w)) (shE r w) := by
    refine integral_congr_ae ?_
    filter_upwards [TT_coe r u] with w hw
    rw [hw, lf_shift h r w]
  have h2 := (mp_shE r).integral_comp' (fun w => inner ℝ (u w) (lf (fun τ => φ (τ - r)) w))
  exact e.trans h2

theorem TT_tendsto (u : XX) (r₀ : ℝ) : Tendsto (fun r => TT r u) (𝓝 r₀) (𝓝 (TT r₀ u)) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have t := comp_tendsto (l := 𝓝 r₀) (Ψ := fun r => shE (r - r₀)) (C := 1) (U := TT r₀ u)
    (Eventually.of_forall fun r => (shE (r - r₀)).measurable) ENNReal.one_ne_top
    (Eventually.of_forall fun r => by rw [(mp_shE (r - r₀)).map_eq, one_smul])
    (Eventually.of_forall fun w => by
      have c : Continuous fun r : ℝ => (w.1 + ((r - r₀ : ℝ) : UnitAddCircle), w.2) :=
        (continuous_const.add ((AddCircle.continuous_mk' 1).comp (continuous_id.sub continuous_const))).prodMk
          continuous_const
      have := c.tendsto r₀
      simpa [shE_apply] using this)
    (fun R => ⟨R, Eventually.of_forall fun r w h => h⟩) (Lp.memLp _)
  refine t.congr fun r => eLpNorm_congr_ae ?_
  filter_upwards [TT_coe r u, (mp_shE (r - r₀)).quasiMeasurePreserving.ae (TT_coe r₀ u)] with w h1 h2
  rw [Pi.sub_apply, h1, h2]
  congr 2
  rw [shE_apply, shE_apply, shE_apply, add_assoc, ← AddCircle.coe_add, sub_add_cancel]

theorem TT_continuous (u : XX) : Continuous fun r => TT r u :=
  continuous_iff_continuousAt.2 fun r₀ => TT_tendsto u r₀

theorem TT_zero (u : XX) : TT 0 u = u := by
  refine Lp.ext ?_
  filter_upwards [TT_coe 0 u] with w hw
  rw [hw, shE_apply, AddCircle.coe_zero, add_zero]

/-! ### Averages -/

/-- The average of the translates by `h r`, `0 ≤ r ≤ 1`. -/
noncomputable def avg (h : ℝ) (u : XX) : XX := ∫ r in (0 : ℝ)..1, TT (h * r) u

theorem avg_cont (h : ℝ) (u : XX) : Continuous fun r : ℝ => TT (h * r) u :=
  (TT_continuous u).comp (continuous_const.mul continuous_id)

theorem clm_avg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : XX →L[ℝ] F) (h : ℝ)
    (u : XX) : L (avg h u) = ∫ r in (0 : ℝ)..1, L (TT (h * r) u) :=
  (L.intervalIntegral_comp_comm ((avg_cont h u).intervalIntegrable 0 1)).symm

theorem avg_tendsto (u : XX) : Tendsto (fun h => avg h u) (𝓝 0) (𝓝 u) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have t : Tendsto (fun r => TT r u) (𝓝 0) (𝓝 u) := by
    have := TT_tendsto u 0; rwa [TT_zero] at this
  obtain ⟨η, hη, H⟩ := Metric.tendsto_nhds_nhds.1 t (δ / 2) (half_pos hδ)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
  have e : avg h u - u = ∫ r in (0 : ℝ)..1, (TT (h * r) u - u) := by
    rw [intervalIntegral.integral_sub ((avg_cont h u).intervalIntegrable 0 1) (by simp), avg]
    simp
  rw [dist_eq_norm, e]
  have : ‖∫ r in (0 : ℝ)..1, (TT (h * r) u - u)‖ ≤ δ / 2 * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [uIoc_of_le zero_le_one] at hr
    rw [← dist_eq_norm]
    refine (H ?_).le
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact (mul_le_of_le_one_right (abs_nonneg h) hr.2).trans_lt hh
  refine this.trans_lt ?_
  norm_num; linarith

/-! ### The phase derivative of an average -/

/-- The derivative of a test in the phase. -/
noncomputable def dph (φ : ℝ → E3 → E3) (τ : ℝ) (y : E3) : E3 := deriv (fun r => φ r y) τ

theorem dph_eq {φ : ℝ → E3 → E3} (h : IsPhysTest 1 φ) (τ : ℝ) (y : E3) :
    HasDerivAt (fun r => φ r y) (fderiv ℝ (Function.uncurry φ) (τ, y) (1, 0)) τ := by
  have h1 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (τ, y)) (τ, y) :=
    (h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h1.comp_hasDerivAt_of_eq τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)) rfl

theorem tame_of_test {φ : ℝ → E3 → E3} (h : IsPhysTest 1 φ) : Tame φ :=
  ⟨h.smooth.continuous, h.periodic, h.support⟩

theorem tame_dph {φ : ℝ → E3 → E3} (h : IsPhysTest 1 φ) : Tame (dph φ) := by
  obtain ⟨R, hR⟩ := h.support
  refine ⟨?_, fun τ => ?_, R, fun τ y hne => ?_⟩
  · have : Function.uncurry (dph φ) = fun z => fderiv ℝ (Function.uncurry φ) z (1, 0) :=
      funext fun z => (dph_eq h z.1 z.2).deriv
    rw [this]
    exact (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  · funext y
    have : (fun r => φ r y) = fun r => φ (r + 1) y := funext fun r => by rw [h.periodic]
    simp only [dph]
    conv_rhs => rw [this]
    rw [deriv_comp_add_const (f := fun r => φ r y)]
  · by_contra hc
    refine hne ?_
    have : (fun r => φ r y) = fun _ => 0 := funext fun r => by
      by_contra h0; exact hc (hR r y h0)
    simp only [dph, this, deriv_const]

theorem Tame.shift {φ : ℝ → E3 → E3} (h : Tame φ) (r : ℝ) : Tame fun τ => φ (τ - r) := by
  obtain ⟨R, hR⟩ := h.support
  refine ⟨h.cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd), fun τ => ?_,
    R, fun τ y => hR _ y⟩
  rw [show τ + 1 - r = τ - r + 1 by ring, h.periodic]

theorem test_shift {φ : ℝ → E3 → E3} (h : IsPhysTest 1 φ) (r : ℝ) : IsPhysTest 1 fun τ => φ (τ - r) := by
  obtain ⟨R, hR⟩ := h.support
  refine ⟨h.smooth.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd), fun τ => ?_,
    R, fun τ y => hR _ y⟩
  rw [show τ + 1 - r = τ - r + 1 by ring, h.periodic]

theorem Tame.bound {φ : ℝ → E3 → E3} (h : Tame φ) : ∃ C, 0 ≤ C ∧ ∀ τ y, ‖φ τ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.continuous_lf.bounded_above_of_compact_support h.compact_lf
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun τ y => ?_⟩
  have := hC (pro (τ, y))
  rwa [lf_pro_per h.periodic] at this

/-- The derivative of the pairing with a translated test. -/
theorem pair_deriv {φ : ℝ → E3 → E3} (h : IsPhysTest 1 φ) (u : XX) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => pair u fun τ => φ (τ - s)) (-pair u fun τ => dph φ (τ - s₀)) s₀ := by
  obtain ⟨C, hC, hb⟩ := (tame_dph h).bound
  obtain ⟨R, hR⟩ := (tame_dph h).support
  set B : Set Cir := univ ×ˢ Metric.closedBall (0 : E3) R with hB
  have cB : IsCompact B := isCompact_univ.prod (isCompact_closedBall _ _)
  have iu : Integrable (B.indicator fun w => ‖u w‖ * C) volume := by
    refine (integrable_indicator_iff cB.measurableSet).2 ?_
    exact ((((Lp.memLp u).locallyIntegrable Fact.out).integrableOn_isCompact cB).norm).mul_const C
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Cir)) (x₀ := s₀) (s := univ)
    (F := fun s w => inner ℝ (u w) (lf (fun τ => φ (τ - s)) w))
    (F' := fun s w => -inner ℝ (u w) (lf (fun τ => dph φ (τ - s)) w))
    (bound := B.indicator fun w => ‖u w‖ * C) univ_mem
    (Eventually.of_forall fun s => (pair_int' ((tame_of_test h).shift s) u).aestronglyMeasurable)
    (pair_int' ((tame_of_test h).shift s₀) u)
    (pair_int' ((tame_dph h).shift s₀) u).aestronglyMeasurable.neg
    (Eventually.of_forall fun w s _ => ?_) iu (Eventually.of_forall fun w s _ => ?_)
  · have := d.2
    rw [integral_neg] at this
    exact this
  · rw [norm_neg]
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      exact (norm_inner_le_norm _ _).trans (by gcongr; exact hb _ _)
    · rw [indicator_of_notMem hw]
      have : lf (fun τ => dph φ (τ - s)) w = 0 := by
        by_contra h0
        exact hw ⟨mem_univ _, by simpa using hR _ _ h0⟩
      rw [this, inner_zero_right, norm_zero]
  · have h1 : HasDerivAt (fun s : ℝ => φ (rep w.1 - s) w.2) (-dph φ (rep w.1 - s) w.2) s := by
      have a := dph_eq h (rep w.1 - s) w.2
      have a' : HasDerivAt (fun r => φ r w.2) (dph φ (rep w.1 - s) w.2) (rep w.1 - s) := by
        rw [dph, a.deriv]; exact a
      exact (a'.scomp s ((hasDerivAt_id s).const_sub (rep w.1))).congr_deriv (by rw [neg_smul, one_smul])
    have h2 := (innerSL ℝ (u w)).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    rw [map_neg]; rfl

/-- The weak phase derivative of an average is a difference quotient. -/
theorem pair_avg_dph {φ : ℝ → E3 → E3} (h : IsPhysTest 1 φ) (u : XX) {s : ℝ} (hs : s ≠ 0) :
    pair (avg s u) (dph φ) = -pair (s⁻¹ • (TT s u - u)) φ := by
  have t := tame_dph h
  rw [← pairL_apply t, clm_avg]
  have e : ∀ r : ℝ, pairL t (TT (s * r) u) = pair u fun τ => dph φ (τ - s * r) := fun r => by
    rw [pairL_apply t, pair_TT t.periodic]
  simp only [e]
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => -s⁻¹ * pair u fun τ => φ (τ - s * r))
      (pair u fun τ => dph φ (τ - s * r)) r := fun r _ => by
    have h1 := (pair_deriv h u (s * r)).comp r ((hasDerivAt_id r).const_mul s)
    refine (h1.const_mul (-s⁻¹)).congr_deriv ?_
    rw [mul_one]
    field_simp
  have c : Continuous fun r : ℝ => pair u fun τ => dph φ (τ - s * r) := by
    simp only [← e]
    exact (pairL t).continuous.comp (avg_cont s u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (c.intervalIntegrable 0 1)]
  have t0 := tame_of_test h
  rw [← pairL_apply t0, map_smul, map_sub, pairL_apply t0, pairL_apply t0, pair_TT h.periodic]
  simp only [mul_one, mul_zero, sub_zero, smul_eq_mul]
  ring

end NoFeller.RayC
