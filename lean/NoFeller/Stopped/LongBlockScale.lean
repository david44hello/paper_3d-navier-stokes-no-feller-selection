-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundRes
public import NoFeller.Stopped.BlowTests
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: tests and fields at a smaller scale
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The test `testSeq n` at scale `√T`, with the same norm in `L²`. -/
noncomputable def rtest (T : ℝ) (n : ℕ) (x : E3) : E3 := T ^ (-(3 / 4) : ℝ) • testSeq n ((√T)⁻¹ • x)

/-- The weight of the test `n`. -/
noncomputable def wgt (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + ∫ y, ‖testSeq n y‖ ^ 2)

/-! ### Calculus of `x ↦ c • φ (k • x)` -/

section Calc

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The function `φ` at another scale. -/
def csc (c k : ℝ) (φ : E3 → G) (x : E3) : G := c • φ (k • x)

theorem csc_contDiff {φ : E3 → G} (h : ContDiff ℝ ∞ φ) (c k : ℝ) : ContDiff ℝ ∞ (csc c k φ) :=
  (h.comp (contDiff_id.const_smul k)).const_smul c

theorem csc_fderiv {φ : E3 → G} (h : ContDiff ℝ ∞ φ) (c k : ℝ) (x : E3) :
    fderiv ℝ (csc c k φ) x = (c * k) • fderiv ℝ φ (k • x) := by
  have h1 : DifferentiableAt ℝ (fun y : E3 => φ (k • y)) x :=
    ((h.comp (contDiff_id.const_smul k)).differentiable (by simp)) x
  change fderiv ℝ (fun y => c • φ (k • y)) x = _
  rw [fderiv_fun_const_smul h1, fderiv_comp_smul, smul_smul]

theorem csc_fderiv_apply {φ : E3 → G} (h : ContDiff ℝ ∞ φ) (c k : ℝ) (v : E3) :
    (fun x => fderiv ℝ (csc c k φ) x v) = csc (c * k) k fun y => fderiv ℝ φ y v := by
  funext x
  rw [csc_fderiv h, csc, smul_apply]

theorem csc_lap3 {φ : E3 → E3} (h : ContDiff ℝ ∞ φ) (c k : ℝ) (x : E3) :
    lap3 (csc c k φ) x = (c * k * k) • lap3 φ (k • x) := by
  have h2 : ∀ i : Fin 3, ContDiff ℝ ∞ fun y => fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ)) := fun i =>
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [lap3, csc_fderiv_apply h, csc_fderiv (h2 _), Finset.smul_sum]
  rfl

theorem csc_div3 {φ : E3 → E3} (h : ContDiff ℝ ∞ φ) (c k : ℝ) (x : E3) :
    div3 (csc c k φ) x = c * k * div3 φ (k • x) := by
  simp only [div3, csc_fderiv h, Finset.mul_sum]
  rfl

theorem csc_tsupport {φ : E3 → G} {c k R : ℝ} (hk : 0 < k) (h : tsupport φ ⊆ Metric.ball 0 R) :
    tsupport (csc c k φ) ⊆ Metric.ball 0 (k⁻¹ * R) := by
  have h1 : tsupport (csc c k φ) ⊆ (fun x : E3 => k • x) ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx => subset_tsupport φ fun h0 => hx ?_)
      ((isClosed_tsupport φ).preimage (continuous_const_smul k))
    change c • φ (k • x) = 0
    rw [h0, smul_zero]
  intro x hx
  have h2 := mem_ball_zero_iff.1 (h (h1 hx))
  rw [mem_ball_zero_iff]
  rw [norm_smul, Real.norm_of_nonneg hk.le] at h2
  rw [inv_mul_eq_div, lt_div_iff₀ hk]
  linarith

end Calc

theorem rtest_eq (T : ℝ) (n : ℕ) : rtest T n = csc (T ^ (-(3 / 4) : ℝ)) (√T)⁻¹ (testSeq n) := rfl

variable {D : Dom}

theorem lb_testSeq_div3 (n : ℕ) (x : E3) : div3 (testSeq n) x = 0 :=
  (isSolTest_space.2 (testSeq_sol n)).2 x

theorem rtest_solTest {T : ℝ} (hT : 0 < T) {n : ℕ} (hs : tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2)) :
    D.IsSolTest (D.ext (rtest T n)) := by
  refine isSolTest_ext D ?_ hs fun x => ?_
  · rw [rtest_eq]; exact csc_contDiff (testSeq_sol n).1.1 _ _
  · rw [rtest_eq, csc_div3 (testSeq_sol n).1.1, lb_testSeq_div3, mul_zero]

/-! ### Change of variables on the domain -/

/-- `ofReal (r³) ∫⁻ g(r y) dy = ∫⁻ g`. -/
theorem lb_lintegral_scale {r : ℝ} (hr : 0 < r) (g : E3 → ℝ≥0∞) :
    ENNReal.ofReal (r ^ 3) * ∫⁻ y, g (r • y) = ∫⁻ x, g x := by
  have h := Measure.map_addHaar_smul (volume : Measure E3) hr.ne'
  have h1 : ∫⁻ y, g (r • y) = ∫⁻ x, g x ∂(Measure.map (fun y : E3 => r • y) volume) :=
    ((Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.lintegral_map g).symm
  rw [h1, h, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : r ^ 3 * |(r ^ Module.finrank ℝ E3)⁻¹| = 1 := by
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
    field_simp
  rw [h2, ENNReal.ofReal_one, one_mul]

theorem lb_lintegral_cell {r : ℝ} (hr : 0 < r) (g : E3 → ℝ≥0∞) :
    ∫⁻ x, g x ∂D.vol = ENNReal.ofReal (r ^ 3) * ∫⁻ y, (cell D).indicator g (r • y) := by
  rw [lb_lintegral_scale hr, lintegral_indicator (measurableSet_cell D), vol_eq]

theorem lb_integral_cell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℝ} (hr : 0 < r)
    (g : E3 → G) : ∫ x, g x ∂D.vol = r ^ 3 • ∫ y, (cell D).indicator g (r • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E3) ((cell D).indicator g) r (hR := hr.le)
  rw [h, smul_smul, finrank_euclideanSpace_fin, mul_inv_cancel₀ (by positivity), one_smul,
    integral_indicator (measurableSet_cell D), vol_eq]

theorem wgt_pos (n : ℕ) : 0 < wgt n := by
  have : 0 ≤ ∫ y, ‖testSeq n y‖ ^ 2 := integral_nonneg fun y => by positivity
  unfold wgt; positivity

theorem rtest_norm {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ENNReal.ofReal (wgt n) * ∫⁻ x, ‖D.ext (rtest T n) x‖ₑ ^ 2 ∂D.vol ≤ ENNReal.ofReal ((1 / 2) ^ n) := by
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  have hI0 : 0 ≤ ∫ y, ‖testSeq n y‖ ^ 2 := integral_nonneg fun y => by positivity
  have hint : Integrable (fun y => ‖testSeq n y‖ ^ 2) (volume : Measure E3) :=
    (memLp_two_iff_integrable_sq_norm (test_memLp (testSeq_sol n).1).aestronglyMeasurable).1
      (test_memLp (testSeq_sol n).1)
  have h1 : ∫⁻ y, ‖testSeq n y‖ₑ ^ 2 = ENNReal.ofReal (∫ y, ‖testSeq n y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : ∫⁻ x, ‖D.ext (rtest T n) x‖ₑ ^ 2 ∂D.vol ≤ ∫⁻ y, ‖testSeq n y‖ₑ ^ 2 := by
    calc ∫⁻ x, ‖D.ext (rtest T n) x‖ₑ ^ 2 ∂D.vol = ∫⁻ x, ‖rtest T n x‖ₑ ^ 2 ∂D.vol := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_mem_cell D] with x hx
          rw [ext_apply_cell D _ hx]
      _ ≤ ∫⁻ x, ‖rtest T n x‖ₑ ^ 2 := lintegral_mono' (vol_le D) le_rfl
      _ = ENNReal.ofReal (√T ^ 3) * ∫⁻ y, ‖rtest T n (√T • y)‖ₑ ^ 2 := (lb_lintegral_scale hr _).symm
      _ = ∫⁻ y, ‖testSeq n y‖ₑ ^ 2 := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          rw [rtest, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, enorm_smul, mul_pow, ← mul_assoc,
            Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          have : √T ^ 3 * (T ^ (-(3 / 4) : ℝ)) ^ 2 = 1 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_natCast,
              ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
            norm_num
          rw [this, ENNReal.ofReal_one, one_mul]
  refine (mul_le_mul_right h2 _).trans ?_
  rw [h1, ← ENNReal.ofReal_mul (wgt_pos n).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [wgt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

end NoFeller.Stp
