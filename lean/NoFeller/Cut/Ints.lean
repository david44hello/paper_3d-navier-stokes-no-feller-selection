-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Flow

@[expose] public section

/-!
# Integrals of the weights
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

/-- The integral of `(1 + |z|²)^{-p}`. -/
noncomputable def Iw (p : ℝ) : ℝ := ∫ z : E3, (1 + ‖z‖ ^ 2) ^ (-p)

theorem Iw_nonneg (p : ℝ) : 0 ≤ Iw p := integral_nonneg fun z => by positivity

theorem weight_scale {h : ℝ} (hh : 0 < h) (p : ℝ) (z : E3) :
    (h + ‖z‖ ^ 2) ^ (-p) = h ^ (-p) * (1 + ‖(√h)⁻¹ • z‖ ^ 2) ^ (-p) := by
  rw [← Real.mul_rpow hh.le (by positivity), norm_smul, mul_pow, norm_inv, inv_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg h), Real.sq_sqrt hh.le]
  congr 1
  field_simp

theorem integrable_one_weight {p : ℝ} (hp : 3 / 2 < p) :
    Integrable fun z : E3 => (1 + ‖z‖ ^ 2) ^ (-p) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 2 * p)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only
  congr 1; ring

theorem integrable_weight {h : ℝ} (hh : 0 < h) {p : ℝ} (hp : 3 / 2 < p) :
    Integrable fun z : E3 => (h + ‖z‖ ^ 2) ^ (-p) := by
  simp only [weight_scale hh p]
  exact ((integrable_one_weight hp).comp_smul
    (inv_ne_zero (Real.sqrt_pos.2 hh).ne')).const_mul _

theorem integral_weight {h : ℝ} (hh : 0 < h) (p : ℝ) :
    ∫ z : E3, (h + ‖z‖ ^ 2) ^ (-p) = Iw p * h ^ (3 / 2 - p) := by
  simp only [weight_scale hh p]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun z : E3 => (1 + ‖z‖ ^ 2) ^ (-p)) (√h)⁻¹,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have h1 : 0 < √h := Real.sqrt_pos.2 hh
  have h2 : |((√h)⁻¹ ^ 3)⁻¹| = h ^ (3 / 2 : ℝ) := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hh.le]
    norm_num
  rw [h2, Iw, show (3 / 2 - p : ℝ) = -p + 3 / 2 by ring, Real.rpow_add hh]
  ring

/-- The volume of a ball. -/
theorem volume_closedBall (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure E3).real (closedBall 0 R) = R ^ 3 * (volume : Measure E3).real (ball 0 1) := by
  rw [Measure.real, Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-! ### The time integral -/

/-- `s^{-5/8} (1-s)^{-7/8}`. -/
noncomputable def bet (s : ℝ) : ℝ := s ^ (-(5 / 8) : ℝ) * (1 - s) ^ (-(7 / 8) : ℝ)

theorem bet_bound {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {a b : ℝ} (ha : a ≤ 5 / 8) (hb : b ≤ 7 / 8) :
    s ^ (-a) * (1 - s) ^ (-b) ≤ bet s := by
  have h2 : 0 < 1 - s := sub_pos.2 h1
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge h2 (by linarith) (by linarith)) (by positivity)
    (by positivity)

theorem intervalIntegrable_bet : IntervalIntegrable bet volume 0 1 := by
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(5 / 8) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(7 / 8) : ℝ)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(7 / 8))
      (by norm_num)).comp_sub_left 1
    simpa using this.symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1 h2 ⊢
  refine ((h1.add h2).const_mul 2).mono' ?_ ?_
  · unfold bet; exact (by fun_prop : Measurable fun s : ℝ =>
      s ^ (-(5 / 8) : ℝ) * (1 - s) ^ (-(7 / 8) : ℝ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h3 : 0 < 1 - s := sub_pos.2 hs.2
    have h4 := hs.1
    rw [bet, Real.norm_of_nonneg (by positivity), Pi.add_apply]
    have half : ∀ {x a : ℝ}, 1 / 2 ≤ x → 0 ≤ a → a ≤ 1 → x ^ (-a) ≤ 2 := fun {x a} hx ha0 ha1 => by
      calc x ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    have p1 : 0 < s ^ (-(5 / 8) : ℝ) := by positivity
    have p2 : 0 < (1 - s) ^ (-(7 / 8) : ℝ) := by positivity
    rcases le_total s (1 / 2) with h | h
    · have := half (x := 1 - s) (a := 7 / 8) (by linarith) (by norm_num) (by norm_num)
      nlinarith
    · have := half (x := s) (a := 5 / 8) h (by norm_num) (by norm_num)
      nlinarith

end NoFeller.Cut
