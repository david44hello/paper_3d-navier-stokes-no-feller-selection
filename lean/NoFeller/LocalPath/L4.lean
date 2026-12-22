-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Cut
public import NoFeller.Center.Shift
import Mathlib

@[expose] public section

/-!
# The interpolation inequality `‖u‖₄⁴ ≤ C ‖u‖₂ ‖u‖³_{H¹}`, on balls and on the domain
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem lint_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

theorem lint_six {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 6 μ ^ 6 = ∫⁻ x, ‖f x‖ₑ ^ 6 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ENNReal.toReal_ofNat]
  norm_num

/-- Multiplication with a bounded continuous function. -/
theorem smul_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E3} {f : E3 → F}
    (hf : MemLp f 2 μ) {χ : E3 → ℝ} (hχ : Continuous χ) {c : ℝ} (hc : ∀ x, ‖χ x‖ ≤ c) :
    MemLp (fun x => χ x • f x) 2 μ :=
  hf.of_le_mul (c := c) (hχ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)))

/-- The interpolation inequality on `ℝ³`. -/
theorem l4_space : ∃ C : ℝ≥0, ∀ (u : E3 → E3) (g : Fin 3 → E3 → E3), MemLp u 2 (volume : Measure E3) →
    (∀ i, MemLp (g i) 2 (volume : Measure E3)) →
    (∀ i, ∀ η : E3 → E3, IsSmoothCompactVec η →
      ∫ x, inner ℝ (g i x) (η x) = -∫ x, inner ℝ (u x) (fderiv ℝ η x (ej i))) →
    ∫⁻ x, ‖u x‖ₑ ^ 4 ≤ C * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∑ i, ∫⁻ x, ‖g i x‖ₑ ^ 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨S, hS⟩ := Interp.exists_sobolev_sum
  refine ⟨S ^ 3 * (3 : ℝ≥0) ^ (3 / 2 : ℝ), fun u g hu hg h => ?_⟩
  have h1 := hS u (fun x i => g i x) hu hg h
  have hum := hu.aestronglyMeasurable
  -- Hölder
  have h2 : ∫⁻ x, ‖u x‖ₑ ^ 4 ≤ (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖u x‖ₑ ^ 6) ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (ENNReal.lintegral_mul_norm_pow_le
      (hum.enorm.pow_const 2) (hum.enorm.pow_const 6) (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h3 : (∫⁻ x, ‖u x‖ₑ ^ 6) ^ (1 / 2 : ℝ) = eLpNorm u 6 volume ^ 3 := by
    rw [← lint_six hum, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h4 : (∑ i, eLpNorm (g i) 2 volume) ^ 2 ≤ 3 * ∑ i, ∫⁻ x, ‖g i x‖ₑ ^ 2 := by
    refine (sum_sq_le3 _).trans (le_of_eq ?_)
    simp only [fun i => lint_sq (hg i).aestronglyMeasurable]
  have h5 : (∑ i, eLpNorm (g i) 2 volume) ^ 3 ≤ (3 * ∑ i, ∫⁻ x, ‖g i x‖ₑ ^ 2) ^ (3 / 2 : ℝ) := by
    have h6 := ENNReal.rpow_le_rpow h4 (z := 3 / 2) (by norm_num)
    refine le_trans (le_of_eq ?_) h6
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h3] at h2
  have h7 : eLpNorm u 6 volume ^ 3 ≤ (S : ℝ≥0∞) ^ 3 * (3 * ∑ i, ∫⁻ x, ‖g i x‖ₑ ^ 2) ^ (3 / 2 : ℝ) := by
    refine (pow_le_pow_left₀ zero_le h1 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right h5 _
  refine h2.trans ((mul_le_mul_right h7 _).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  push_cast
  rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  push_cast
  ring

theorem enorm_add_sq_le' {F : Type*} [SeminormedAddCommGroup F] (a b : F) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h1 : ‖a + b‖ₑ ^ 2 ≤ (‖a‖ₑ + ‖b‖ₑ) ^ 2 := pow_le_pow_left₀ zero_le (enorm_add_le _ _) 2
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖a‖ₑ ‖b‖ₑ (p := 2) (by norm_num)
  norm_num at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  ring

/-- The localized field and its gradient. -/
theorem mss_cut {R K : ℝ} (hR : 0 < R) (hK : ∀ x v, |fderiv ℝ (cutR R) x v| ≤ K / R * ‖v‖) {u : E3 → E3} {g : E3 → E3}
    (hu : AEStronglyMeasurable u (volume : Measure E3)) (i : Fin 3) :
    ∫⁻ x, ‖cutR R x • g x + fderiv ℝ (cutR R) x (ej i) • u x‖ₑ ^ 2
      ≤ 2 * mss R g + 2 * (ENNReal.ofReal (K / R) ^ 2 * mss R u) := by
  have h0 : ∀ x, x ∉ Metric.ball (0 : E3) R →
      ‖cutR R x • g x + fderiv ℝ (cutR R) x (ej i) • u x‖ₑ ^ 2 = 0 := fun x hx => by
    rw [mem_ball_zero_iff, not_lt] at hx
    have h1 : fderiv ℝ (cutR R) x (ej i) = 0 := by
      rcases hx.lt_or_eq with h | h
      · rw [fderiv_cutR_zero hR h]
        rfl
      · -- on the sphere the derivative vanishes, since the function has a minimum there
        have h2 : IsLocalMin (cutR R) x := Eventually.of_forall fun y => by
          rw [cutR_zero hR h.le]
          exact cutR_nonneg _ _
        rw [h2.fderiv_eq_zero]
        rfl
    rw [cutR_zero hR hx, h1]
    simp
  have h1 : ∫⁻ x, ‖cutR R x • g x + fderiv ℝ (cutR R) x (ej i) • u x‖ₑ ^ 2
      = ∫⁻ x in Metric.ball (0 : E3) R, ‖cutR R x • g x + fderiv ℝ (cutR R) x (ej i) • u x‖ₑ ^ 2 := by
    refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
    by_contra h2
    exact hx (h0 x h2)
  rw [h1, mss, mss]
  have hm : AEMeasurable (fun x => 2 * (ENNReal.ofReal (K / R) ^ 2 * ‖u x‖ₑ ^ 2))
      ((volume : Measure E3).restrict (Metric.ball 0 R)) := ((hu.restrict.enorm.pow_const 2).const_mul _).const_mul _
  rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_const_mul' _ _ (by finiteness), ← lintegral_add_right' _ hm]
  refine lintegral_mono fun x => ?_
  refine (enorm_add_sq_le' _ _).trans ?_
  have h2 : ‖cutR R x • g x‖ₑ ≤ ‖g x‖ₑ := by
    rw [enorm_smul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (cutR_nonneg _ _)]
    exact ENNReal.ofReal_le_one.2 (cutR_le_one _ _)
  have h3 : ‖fderiv ℝ (cutR R) x (ej i) • u x‖ₑ ≤ ENNReal.ofReal (K / R) * ‖u x‖ₑ := by
    rw [enorm_smul]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((hK x (ej i)).trans (le_of_eq ?_))
    simp
  rw [← mul_pow]
  gcongr

/-- **The interpolation inequality on a ball.** -/
theorem l4_ball : ∃ C : ℝ≥0, ∀ (R R₀ : ℝ) (u : E3 → E3) (g : Fin 3 → E3 → E3), 0 < R → R < R₀ → WG R₀ u g →
    MemLp u 2 (volume : Measure E3) → (∀ i, MemLp (g i) 2 (volume : Measure E3)) →
    ∫⁻ x in Metric.ball (0 : E3) (R / 2), ‖u x‖ₑ ^ 4 ≤ C * mss R u ^ (1 / 2 : ℝ)
      * ((∑ i, mss R (g i)) + ENNReal.ofReal R⁻¹ ^ 2 * mss R u) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := l4_space
  obtain ⟨K, hK1, hK⟩ := exists_cutR_bound
  have hK0 : 0 ≤ K := by linarith
  refine ⟨C * (6 * (Real.toNNReal K) ^ 2) ^ (3 / 2 : ℝ), fun R R₀ u g hR hRR h hu hg => ?_⟩
  have hs : tsupport (cutR R) ⊆ Metric.ball 0 R₀ := (tsupport_cutR hR).trans (Metric.closedBall_subset_ball hRR)
  have hχ := contDiff_cutR R
  have hb : ∀ x, ‖cutR R x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (cutR_nonneg _ _)]
    exact cutR_le_one _ _
  have hb' : ∀ i x, ‖fderiv ℝ (cutR R) x (ej i)‖ ≤ K / R := fun i x => by
    refine (((hK R hR x).1 (ej i))).trans (le_of_eq ?_)
    simp
  have m1 : MemLp (fun x => cutR R x • u x) 2 (volume : Measure E3) := smul_memLp hu hχ.continuous hb
  have m2 : ∀ i, MemLp (fun x => cutR R x • g i x + fderiv ℝ (cutR R) x (ej i) • u x) 2 (volume : Measure E3) := fun i =>
    (smul_memLp (hg i) hχ.continuous hb).add (smul_memLp hu (contDiff_pd hχ _).continuous (hb' i))
  have h1 := hC _ _ m1 m2 fun i η hη => h.cut hu hg hχ hs i η hη
  -- the left side
  have h2 : ∫⁻ x in Metric.ball (0 : E3) (R / 2), ‖u x‖ₑ ^ 4 ≤ ∫⁻ x, ‖cutR R x • u x‖ₑ ^ 4 := by
    refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx => ?_) (setLIntegral_le_lintegral _ _)
    rw [cutR_one hR (mem_ball_zero_iff.1 hx).le, one_smul]
  -- the mass
  have h3 : ∫⁻ x, ‖cutR R x • u x‖ₑ ^ 2 ≤ mss R u := by
    have h4 : ∫⁻ x, ‖cutR R x • u x‖ₑ ^ 2 = ∫⁻ x in Metric.ball (0 : E3) R, ‖cutR R x • u x‖ₑ ^ 2 := by
      refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
      rw [mem_ball_zero_iff]
      by_contra h5
      exact hx (by simp only [cutR_zero hR (not_lt.1 h5), zero_smul, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
    rw [h4]
    refine lintegral_mono fun x => ?_
    refine pow_le_pow_left₀ zero_le ?_ 2
    rw [enorm_smul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hb x)
  -- the gradient
  set A : ℝ≥0∞ := ∑ i, mss R (g i) with hA
  set B : ℝ≥0∞ := ENNReal.ofReal R⁻¹ ^ 2 * mss R u with hB
  have h4 : ∑ i, ∫⁻ x, ‖cutR R x • g i x + fderiv ℝ (cutR R) x (ej i) • u x‖ₑ ^ 2
      ≤ (6 * ENNReal.ofReal K ^ 2) * (A + B) := by
    have h5 : ENNReal.ofReal (K / R) ^ 2 * mss R u = ENNReal.ofReal K ^ 2 * B := by
      rw [hB, div_eq_mul_inv, ENNReal.ofReal_mul hK0]
      ring
    have hK2 : 1 ≤ ENNReal.ofReal K ^ 2 := one_le_pow₀ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK1)
    calc _ ≤ ∑ i, (2 * mss R (g i) + 2 * (ENNReal.ofReal K ^ 2 * B)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← h5]
          exact mss_cut hR (fun x => (hK R hR x).1) hu.aestronglyMeasurable i
      _ = 2 * A + 6 * (ENNReal.ofReal K ^ 2 * B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 6 * (ENNReal.ofReal K ^ 2 * A) + 6 * (ENNReal.ofReal K ^ 2 * B) := by
          gcongr
          · norm_num
          · exact le_mul_of_one_le_left' hK2
      _ = _ := by ring
  refine h2.trans (h1.trans ?_)
  have h6 := ENNReal.rpow_le_rpow h4 (z := 3 / 2) (by norm_num)
  have h7 := ENNReal.rpow_le_rpow h3 (z := 1 / 2) (by norm_num)
  calc _ ≤ (C : ℝ≥0∞) * mss R u ^ (1 / 2 : ℝ) * ((6 * ENNReal.ofReal K ^ 2) * (A + B)) ^ (3 / 2 : ℝ) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      push_cast
      rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      push_cast
      rw [← ENNReal.ofReal]
      ring

end NoFeller.Pth
