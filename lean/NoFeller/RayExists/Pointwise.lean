-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Upgrade
public import NoFeller.Defs.Fluid

@[expose] public section

/-!
# Pointwise consequences for smooth weak solutions
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Integration by parts in space-time against a test. -/
theorem ibp_st {FF th : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ FF) (h : Cc th) (vv : ℝ × E3) :
    ∫ t, ∫ y, FF (t, y) * fderiv ℝ th (t, y) vv = -∫ t, ∫ y, fderiv ℝ FF (t, y) vv * th (t, y) := by
  have c1 := hF.continuous
  have c2 : Continuous fun p => fderiv ℝ FF p vv :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun p => fderiv ℝ FF p vv * th p) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
    (c2.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have i2 : Integrable (fun p => FF p * fderiv ℝ th p vv) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
    (c1.mul (h.deriv vv).smooth.continuous).integrable_of_hasCompactSupport (h.deriv vv).compact.mul_left
  have i3 : Integrable (fun p => FF p * th p) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
    (c1.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure ℝ).prod (volume : Measure E3)) i1 i2 i3
    (fun p _ => hF.differentiable (by simp) p) (fun p _ => h.smooth.differentiable (by simp) p)
  rw [integral_prod _ i2, integral_prod _ i1] at key
  exact key

/-- A continuous function on space-time that vanishes against all tests is zero. -/
theorem zero_of_tests {FF : ℝ × E3 → ℝ} (hF : Continuous FF)
    (h : ∀ th : ℝ × E3 → ℝ, Cc th → ∫ t, ∫ y, FF (t, y) * th (t, y) = 0) (p : ℝ × E3) : FF p = 0 := by
  have ae : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure E3)), FF q = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.locallyIntegrable fun g hg hc => ?_
    have i1 : Integrable (fun q => FF q * g q) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
      (hF.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
    have := h g ⟨hg, hc⟩
    rw [← integral_prod (f := fun q => FF q * g q) i1] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp [mul_comm])
  have := Measure.eq_of_ae_eq (μ := (volume : Measure ℝ).prod (volume : Measure E3)) ae hF continuous_const
  exact congrFun this p

/-- A continuous function of time that vanishes against all tests is zero. -/
theorem zero_of_tests1 {FF : ℝ → ℝ} (hF : Continuous FF)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ t, g t * FF t = 0) (t : ℝ) : FF t = 0 := by
  have ae : ∀ᵐ q : ℝ, FF q = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hF.locallyIntegrable fun g hg hc => ?_
    exact h g hg hc
  have := Measure.eq_of_ae_eq (μ := (volume : Measure ℝ)) (f := FF) (g := fun _ => 0) ae hF continuous_const
  exact congrFun this t

section
variable {nu per MM : ℝ} {UU UU' : Fin 3 → ℝ → E3 → ℝ}

/-- The class does not see null sets. -/
theorem SimWeak.congr_ae (h : SimWeak nu per MM UU) (hm : ∀ i, Measurable (Function.uncurry (UU' i)))
    (hp : ∀ i t y, UU' i (t + per) y = UU' i t y) {M' : ℝ} (hb : ∀ i t y, |UU' i t y| ≤ M')
    (hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), ∀ i, UU' i p.1 p.2 = UU i p.1 p.2) :
    SimWeak nu per M' UU' := by
  have ae2 : ∀ᵐ t : ℝ, ∀ᵐ y : E3, ∀ i, UU' i t y = UU i t y := Measure.ae_ae_of_ae_prod hae
  have ae3 := ae_restrict_of_ae (s := Ioc 0 per) ae2
  refine ⟨hm, hp, hb, fun i => ?_, fun th hth => ?_, fun et he hd => ?_⟩
  · refine lt_of_le_of_lt (le_of_eq ?_) (h.four i)
    refine lintegral_congr_ae ?_
    filter_upwards [ae3] with t ht
    refine lintegral_congr_ae ?_
    filter_upwards [ht] with y hy
    rw [hy i]
  · refine Eq.trans ?_ (h.div_free th hth)
    refine integral_congr_ae ?_
    filter_upwards [ae3] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ht] with y hy
    simp only [hy]
  · have := h.equation et he hd
    refine Eq.trans ?_ (this.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [ae3] with t ht
      refine integral_congr_ae ?_
      filter_upwards [ht] with y hy
      simp only [hy]
    · refine integral_congr_ae ?_
      filter_upwards [ae3] with t ht
      refine integral_congr_ae ?_
      filter_upwards [ht] with y hy
      simp only [hy]

/-- A smooth function times a test, as a test. -/
theorem Cc.smooth_mul {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {FF th : EE → ℝ}
    (h : Cc th) (hF : ContDiff ℝ ∞ FF) : Cc (fun p : EE => FF p * th p) :=
  ⟨hF.mul h.smooth, h.compact.mul_left⟩

/-- A smooth solution is divergence free. -/
theorem SimWeak.div_zero (h : SimWeak nu per MM UU) (hP : 0 < per)
    (hs : ∀ i, ContDiff ℝ ∞ (Function.uncurry (UU i))) (p : ℝ × E3) :
    ∑ i, dX i (Function.uncurry (UU i)) p = 0 := by
  have cd : ∀ i, Continuous (dX i (Function.uncurry (UU i))) := fun i =>
    ((hs i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine zero_of_tests (FF := fun p => ∑ i, dX i (Function.uncurry (UU i)) p)
    (continuous_finset_sum _ fun i _ => cd i) (fun th hth => ?_) p
  have ii : ∀ i, Integrable (fun p => dX i (Function.uncurry (UU i)) p * th p)
      ((volume : Measure ℝ).prod (volume : Measure E3)) := fun i =>
    ((cd i).mul hth.smooth.continuous).integrable_of_hasCompactSupport hth.compact.mul_left
  have i2 : ∀ i, Integrable (fun p => Function.uncurry (UU i) p * dX i th p)
      ((volume : Measure ℝ).prod (volume : Measure E3)) := fun i =>
    ((hs i).continuous.mul (hth.dX i).smooth.continuous).integrable_of_hasCompactSupport (hth.dX i).compact.mul_left
  have key := h.div_free' hP hth
  have e1 := st_sum Finset.univ (ff := fun i p => Function.uncurry (UU i) p * dX i th p) fun i _ => i2 i
  have e2 := st_sum Finset.univ (ff := fun i p => dX i (Function.uncurry (UU i)) p * th p) fun i _ => ii i
  simp only [Finset.sum_mul]
  rw [e2]
  have e3 : ∀ i, ∫ t, ∫ x, dX i (Function.uncurry (UU i)) (t, x) * th (t, x)
      = -∫ t, ∫ x, Function.uncurry (UU i) (t, x) * dX i th (t, x) := fun i => by
    have := ibp_st (hs i) hth ((0, ue i) : ℝ × E3)
    simp only [dX]; rw [this, neg_neg]
  simp only [e3, Finset.sum_neg_distrib]
  rw [← e1, neg_eq_zero]
  exact key

end

end NoFeller.Ray
