-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.WeakPot
public import NavierStokesPrevalence.Analysis.Recovery

@[expose] public section

/-!
# Weak solutions of the forced heat equation satisfy the mild formula

The difference of a weak solution and the mild formula solves the homogeneous equation with zero initial
value. The Liouville type theorem of the library shows that it vanishes.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The integral of `|f|²` on the ball of radius `R` is at most `C (1 + R^{3/4})²`. -/
def GR (ff : E3 → ℝ) (CC : ℝ) : Prop := ∀ R, 0 < R →
  ∫⁻ x in Metric.ball (0 : E3) R, ‖ff x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (CC * (1 + R ^ (3 / 4 : ℝ)) ^ 2)

theorem GR.mono {ff : E3 → ℝ} {CC C' : ℝ} (h : GR ff CC) (hC : CC ≤ C') : GR ff C' := fun R h0 =>
  (h R h0).trans (ENNReal.ofReal_le_ofReal (by gcongr))

theorem GR.add {ff gg : E3 → ℝ} {C1 C2 : ℝ} (hf : GR ff C1) (hg : GR gg C2) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2)
    (mf : Measurable ff) : GR (fun x => ff x + gg x) (2 * C1 + 2 * C2) := by
  intro R h0
  have pt : ∀ x, ‖ff x + gg x‖ₑ ^ (2 : ℝ) ≤ 2 * ‖ff x‖ₑ ^ (2 : ℝ) + 2 * ‖gg x‖ₑ ^ (2 : ℝ) := fun x => by
    refine (ENNReal.rpow_le_rpow (enorm_add_le _ _) (by norm_num)).trans ?_
    have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖ff x‖ₑ ‖gg x‖ₑ (p := 2) (by norm_num)
    refine this.trans (le_of_eq ?_)
    norm_num [mul_add]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left ((mf.enorm.pow_const _).const_mul _), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  refine (add_le_add (mul_le_mul_right (hf R h0) _) (mul_le_mul_right (hg R h0) _)).trans (le_of_eq ?_)
  have t : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [t, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem GR.neg {ff : E3 → ℝ} {CC : ℝ} (h : GR ff CC) : GR (fun x => -ff x) CC := by
  intro R h0; simpa only [enorm_neg] using h R h0

theorem gr_of_two {ff : E3 → ℝ} {CC : ℝ} (hC : 0 ≤ CC)
    (h : ∫⁻ x, ‖ff x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal CC) : GR ff CC := fun R h0 =>
  (setLIntegral_le_lintegral _ _).trans (h.trans (ENNReal.ofReal_le_ofReal (by
    have : (1 : ℝ) ≤ (1 + R ^ (3 / 4 : ℝ)) ^ 2 := one_le_pow₀ (by
      have : 0 ≤ R ^ (3 / 4 : ℝ) := by positivity
      linarith)
    nlinarith)))

/-- The volume of the unit ball. -/
noncomputable def vb : ℝ := (volume (Metric.ball (0 : E3) 1)).toReal

theorem GR.lg {ff : E3 → ℝ} {CC : ℝ} (hC : 0 ≤ CC) (mf : Measurable ff) (h : GR ff CC) :
    LG ff (2 * CC ^ (1 / 2 : ℝ) * vb ^ (1 / 2 : ℝ)) := by
  have hV : 0 ≤ vb := ENNReal.toReal_nonneg
  refine ⟨mf, fun rho h0 => ?_⟩
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball (0 : E3) rho)) hc
    mf.enorm.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at key
  refine key.trans ?_
  have v : volume (Metric.ball (0 : E3) rho) = ENNReal.ofReal (rho ^ 3 * vb) := by
    have := Measure.addHaar_ball volume (0 : E3) h0.le
    rw [this, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_mul (by positivity), vb,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul, v]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (h rho h0) (by norm_num)) le_rfl).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r1 : 1 ≤ 1 + rho := by linarith
  have q1 : ((1 + rho ^ (3 / 4 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) = 1 + rho ^ (3 / 4 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have q2 : rho ^ (3 / 4 : ℝ) ≤ 1 + rho := by
    calc rho ^ (3 / 4 : ℝ) ≤ (1 + rho) ^ (3 / 4 : ℝ) := by gcongr; linarith
      _ ≤ (1 + rho) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
      _ = _ := Real.rpow_one _
  have q3 : (rho ^ 3) ^ (1 / 2 : ℝ) ≤ (1 + rho) ^ 2 := by
    calc (rho ^ 3) ^ (1 / 2 : ℝ) = rho ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
      _ ≤ (1 + rho) ^ (3 / 2 : ℝ) := by gcongr; linarith
      _ ≤ (1 + rho) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
      _ = _ := by norm_cast
  rw [Real.mul_rpow hC (by positivity), q1, Real.mul_rpow (by positivity) hV]
  calc CC ^ (1 / 2 : ℝ) * (1 + rho ^ (3 / 4 : ℝ)) * ((rho ^ 3) ^ (1 / 2 : ℝ) * vb ^ (1 / 2 : ℝ))
      ≤ CC ^ (1 / 2 : ℝ) * (1 + rho + (1 + rho)) * ((1 + rho) ^ 2 * vb ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

theorem measurable_ht {ff : E3 → ℝ} (mf : Measurable ff) (tt : ℝ) : Measurable (ht tt ff) := by
  have cg := continuous_gs.measurable
  refine (StronglyMeasurable.integral_prod_right (f := fun (x : E3) (z : E3) => gs z • ff (x - √tt • z))
    ?_).measurable
  exact (by fun_prop : Measurable fun pp : E3 × E3 => gs pp.2 • ff (pp.1 - √tt • pp.2)).stronglyMeasurable

/-- The heat flow keeps the growth. -/
theorem GR.heat {ff : E3 → ℝ} {CC : ℝ} (hC : 0 ≤ CC) (mf : Measurable ff) (h : GR ff CC) {tt TT : ℝ}
    (hT : √tt ≤ TT) : GR (ht tt ff) (4 * (1 + TT) ^ 2 * momThree.toReal * CC) := by
  have T0 : 0 ≤ TT := (Real.sqrt_nonneg _).trans hT
  have cg := continuous_gs.measurable
  intro R h0
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  -- Jensen's inequality
  have pt : ∀ x, ‖ht tt ff x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ z, ENNReal.ofReal (gs z) * ‖ff (x - √tt • z)‖ₑ ^ (2 : ℝ) := fun x => by
    have e : ∀ z, ‖gs z • ff (x - √tt • z)‖ₑ = ENNReal.ofReal (gs z) ^ (1 / 2 : ℝ)
        * (ENNReal.ofReal (gs z) ^ (1 / 2 : ℝ) * ‖ff (x - √tt • z)‖ₑ) := fun z => by
      rw [enorm_smul, Real.enorm_of_nonneg (gs_pos z).le, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h1 : ‖ht tt ff x‖ₑ ≤ (∫⁻ z, ENNReal.ofReal (gs z) * ‖ff (x - √tt • z)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simp only [e]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc (by fun_prop) (by fun_prop)).trans ?_
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul]
      norm_num
      rw [lintegral_gs]; simp
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul]; norm_num
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_lintegral_swap (by fun_prop)]
  -- the ball for a fixed z
  have inner : ∀ z : E3, ∫⁻ x in Metric.ball (0 : E3) R, ENNReal.ofReal (gs z) * ‖ff (x - √tt • z)‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal (4 * (1 + TT) ^ 2 * (CC * (1 + R ^ (3 / 4 : ℝ)) ^ 2))
        * ENNReal.ofReal ((1 + ‖z‖) ^ 3 * gs z) := by
    intro z
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have sh : ∫⁻ x in Metric.ball (0 : E3) R, ‖ff (x - √tt • z)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in Metric.ball (0 : E3) (R + TT * ‖z‖), ‖ff x‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_sub_right_eq_self (fun x => (Metric.ball (0 : E3) (R + TT * ‖z‖)).indicator
          (fun x => ‖ff x‖ₑ ^ (2 : ℝ)) x) (√tt • z)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : E3) R
      · have : x - √tt • z ∈ Metric.ball (0 : E3) (R + TT * ‖z‖) := by
          rw [mem_ball_zero_iff] at hx ⊢
          refine (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le hx ?_)
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
        rw [indicator_of_mem hx, indicator_of_mem this]
      · rw [indicator_of_notMem hx]; exact zero_le
    refine (mul_le_mul_right (sh.trans (h _ (by positivity))) _).trans ?_
    have g0 := gs_pos z
    rw [← ENNReal.ofReal_mul g0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz := norm_nonneg z
    have s1 : (R + TT * ‖z‖) ^ (3 / 4 : ℝ) ≤ R ^ (3 / 4 : ℝ) + (1 + TT * ‖z‖) := by
      refine (Real.rpow_add_le_add_rpow h0.le (by positivity) (by norm_num) (by norm_num)).trans ?_
      gcongr
      calc (TT * ‖z‖) ^ (3 / 4 : ℝ) ≤ (1 + TT * ‖z‖) ^ (3 / 4 : ℝ) := by gcongr; linarith
        _ ≤ (1 + TT * ‖z‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
            (by have : 0 ≤ TT * ‖z‖ := by positivity
                linarith) (by norm_num)
        _ = _ := Real.rpow_one _
    have s2 : 1 + (R + TT * ‖z‖) ^ (3 / 4 : ℝ) ≤ (1 + R ^ (3 / 4 : ℝ)) * (2 * (1 + TT) * (1 + ‖z‖)) := by
      have r0 : 0 ≤ R ^ (3 / 4 : ℝ) := by positivity
      have t1 : 2 + TT * ‖z‖ ≤ 2 * (1 + TT) * (1 + ‖z‖) := by nlinarith [mul_nonneg T0 hz]
      have t2 : 1 ≤ 2 * (1 + TT) * (1 + ‖z‖) := by nlinarith [mul_nonneg T0 hz]
      nlinarith [mul_nonneg r0 (sub_nonneg.2 t2)]
    have s3 : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc gs z * (CC * (1 + (R + TT * ‖z‖) ^ (3 / 4 : ℝ)) ^ 2)
        ≤ gs z * (CC * ((1 + R ^ (3 / 4 : ℝ)) * (2 * (1 + TT) * (1 + ‖z‖))) ^ 2) := by gcongr
      _ = 4 * (1 + TT) ^ 2 * (CC * (1 + R ^ (3 / 4 : ℝ)) ^ 2) * ((1 + ‖z‖) ^ 2 * gs z) := by ring
      _ ≤ _ := by gcongr
  refine (lintegral_mono inner).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← momThree,
    ← ENNReal.ofReal_toReal momThree_lt.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1; ring

end NoFeller.Ray
