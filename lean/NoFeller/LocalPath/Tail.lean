-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.L4
import Mathlib

@[expose] public section

/-!
# Weighted integrals of a field with a growth bound
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

theorem mss_mono {F : Type*} [NormedAddCommGroup F] {R R' : ℝ} (h : R ≤ R') (f : E3 → F) : mss R f ≤ mss R' f :=
  lintegral_mono_set (Metric.ball_subset_ball h)

/-- The weight `|x|^{-p}` outside a ball, for a field whose mass in balls of radius `R ∈ [R₀, L]` is at most
`M R^m` with `m < p`. -/
theorem tail_bound {m p : ℝ} (hm : 0 ≤ m) (hmp : m < p) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [NormedAddCommGroup F] (f : E3 → F) (R₀ L M : ℝ), 0 < R₀ → 0 ≤ M →
      (∀ R, R₀ ≤ R → R ≤ L → mss R f ≤ ENNReal.ofReal (M * R ^ m)) →
      ∫⁻ x in Metric.ball (0 : E3) L \ Metric.ball 0 R₀, ENNReal.ofReal (‖x‖ ^ (-p)) * ‖f x‖ₑ ^ 2
        ≤ ENNReal.ofReal (C * M * R₀ ^ (m - p)) := by
  set θ : ℝ := (2 : ℝ) ^ (m - p) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨2 ^ m * (1 - θ)⁻¹, by positivity, fun f R₀ L M hR₀ hM hf => ?_⟩
  set S : ℕ → Set E3 := fun i => {x | 2 ^ i * R₀ ≤ ‖x‖ ∧ ‖x‖ < 2 ^ (i + 1) * R₀ ∧ ‖x‖ < L} with hS
  have hcov : Metric.ball (0 : E3) L \ Metric.ball 0 R₀ ⊆ ⋃ i, S i := fun x hx => by
    have h1 : ‖x‖ < L := mem_ball_zero_iff.1 hx.1
    have h2 : R₀ ≤ ‖x‖ := by simpa using hx.2
    have h3 : 1 ≤ ‖x‖ / R₀ := (one_le_div hR₀).2 h2
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h3 one_lt_two
    refine mem_iUnion.2 ⟨n, ?_, ?_, h1⟩
    · rwa [le_div_iff₀ hR₀] at hn1
    · rwa [div_lt_iff₀ hR₀] at hn2
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (measurableSet_le measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter (measurableSet_lt measurable_norm measurable_const))
  -- one shell
  have key : ∀ i, ∫⁻ x in S i, ENNReal.ofReal (‖x‖ ^ (-p)) * ‖f x‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 ^ m * M * R₀ ^ (m - p) * θ ^ i) := by
    intro i
    have hpi : (0 : ℝ) < 2 ^ i * R₀ := by positivity
    by_cases hL : 2 ^ i * R₀ < L
    · set ρ : ℝ := min (2 ^ (i + 1) * R₀) L with hρ
      have h1 : R₀ ≤ ρ := by
        refine le_min ?_ (le_trans ?_ hL.le)
        · exact le_mul_of_one_le_left hR₀.le (one_le_pow₀ one_le_two)
        · exact le_mul_of_one_le_left hR₀.le (one_le_pow₀ one_le_two)
      have hρ0 : 0 < ρ := hR₀.trans_le h1
      calc ∫⁻ x in S i, ENNReal.ofReal (‖x‖ ^ (-p)) * ‖f x‖ₑ ^ 2
          ≤ ∫⁻ x in S i, ENNReal.ofReal ((2 ^ i * R₀) ^ (-p)) * ‖f x‖ₑ ^ 2 := by
            refine setLIntegral_mono' (hSm i) fun x hx => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            exact Real.rpow_le_rpow_of_nonpos hpi hx.1 (by linarith)
        _ = ENNReal.ofReal ((2 ^ i * R₀) ^ (-p)) * ∫⁻ x in S i, ‖f x‖ₑ ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((2 ^ i * R₀) ^ (-p)) * ENNReal.ofReal (M * ρ ^ m) := by
            refine mul_le_mul_right (le_trans (lintegral_mono_set fun x hx => ?_) (hf ρ h1 (min_le_right _ _))) _
            exact mem_ball_zero_iff.2 (lt_min hx.2.1 hx.2.2)
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpi.le _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 : ρ ^ m ≤ (2 * (2 ^ i * R₀)) ^ m := by
              refine Real.rpow_le_rpow hρ0.le ((min_le_left _ _).trans (le_of_eq ?_)) hm
              ring
            calc (2 ^ i * R₀) ^ (-p) * (M * ρ ^ m) ≤ (2 ^ i * R₀) ^ (-p) * (M * (2 * (2 ^ i * R₀)) ^ m) := by gcongr
              _ = 2 ^ m * M * ((2 ^ i * R₀) ^ (-p) * (2 ^ i * R₀) ^ m) := by
                  rw [Real.mul_rpow two_pos.le hpi.le]
                  ring
              _ = 2 ^ m * M * (2 ^ i * R₀) ^ (m - p) := by
                  rw [← Real.rpow_add hpi]
                  congr 2
                  ring
              _ = _ := by
                  rw [Real.mul_rpow (by positivity) hR₀.le, hθ, ← Real.rpow_natCast 2 i, ← Real.rpow_mul two_pos.le,
                    ← Real.rpow_natCast (2 ^ (m - p)) i, ← Real.rpow_mul two_pos.le, mul_comm (i : ℝ)]
                  ring
    · have : S i = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hL (hx.1.trans_lt hx.2.2)
      rw [this, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
  calc _ ≤ ∫⁻ x in ⋃ i, S i, ENNReal.ofReal (‖x‖ ^ (-p)) * ‖f x‖ₑ ^ 2 := lintegral_mono_set hcov
    _ ≤ ∑' i, ∫⁻ x in S i, ENNReal.ofReal (‖x‖ ^ (-p)) * ‖f x‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ ≤ ∑' i, ENNReal.ofReal (2 ^ m * M * R₀ ^ (m - p) * θ ^ i) := ENNReal.tsum_le_tsum key
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
        ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]
      congr 1
      ring

/-- The weighted mass against `(s + |x|²)⁻¹`. -/
theorem hardy_bound {m : ℝ} (hm : 0 ≤ m) (hm2 : m < 2) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [NormedAddCommGroup F] (f : E3 → F) (s L M : ℝ) (h : E3 → ℝ), 0 < s → √s ≤ L → 0 ≤ M →
      (∀ R, √s ≤ R → R ≤ L → mss R f ≤ ENNReal.ofReal (M * R ^ m)) →
      (∀ x ∈ Metric.ball (0 : E3) L, |h x| ≤ 1 / (√s + ‖x‖)) →
      ∫⁻ x in Metric.ball (0 : E3) L, ENNReal.ofReal (h x ^ 2) * ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * M * s ^ (m / 2 - 1)) := by
  obtain ⟨C, hC, h1⟩ := tail_bound hm hm2
  refine ⟨C + 1, by positivity, fun f s L M h hs hsL hM hf hh => ?_⟩
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have e1 : (√s) ^ (m - 2) = s ^ (m / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 1
    ring
  have hsub : Metric.ball (0 : E3) (√s) ⊆ Metric.ball 0 L := Metric.ball_subset_ball hsL
  have h2 : ∫⁻ x in Metric.ball (0 : E3) L, ENNReal.ofReal (h x ^ 2) * ‖f x‖ₑ ^ 2
      ≤ (∫⁻ x in Metric.ball (0 : E3) (√s), ENNReal.ofReal (h x ^ 2) * ‖f x‖ₑ ^ 2)
        + ∫⁻ x in Metric.ball (0 : E3) L \ Metric.ball 0 (√s), ENNReal.ofReal (h x ^ 2) * ‖f x‖ₑ ^ 2 := by
    conv_lhs => rw [← union_diff_cancel hsub]
    exact lintegral_union_le _ _ _
  have h3 : ∫⁻ x in Metric.ball (0 : E3) (√s), ENNReal.ofReal (h x ^ 2) * ‖f x‖ₑ ^ 2
      ≤ ENNReal.ofReal (1 * M * s ^ (m / 2 - 1)) := by
    calc _ ≤ ∫⁻ x in Metric.ball (0 : E3) (√s), ENNReal.ofReal (s⁻¹) * ‖f x‖ₑ ^ 2 := by
          refine setLIntegral_mono' measurableSet_ball fun x hx => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h4 := hh x (hsub hx)
          have h5 : |h x| ≤ 1 / √s := h4.trans (one_div_le_one_div_of_le hs' (by linarith [norm_nonneg x]))
          rw [← sq_abs]
          calc |h x| ^ 2 ≤ (1 / √s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
            _ = s⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hs.le, one_div]
      _ = ENNReal.ofReal s⁻¹ * mss (√s) f := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (M * (√s) ^ m) := mul_le_mul_right (hf _ le_rfl hsL) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), one_mul]
          congr 1
          have : (√s) ^ m = s * s ^ (m / 2 - 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, Real.rpow_sub_one hs.ne', mul_div_cancel₀ _ hs.ne']
            congr 1
            ring
          rw [this]
          field_simp
  have h4 : ∫⁻ x in Metric.ball (0 : E3) L \ Metric.ball 0 (√s), ENNReal.ofReal (h x ^ 2) * ‖f x‖ₑ ^ 2
      ≤ ENNReal.ofReal (C * M * s ^ (m / 2 - 1)) := by
    rw [← e1]
    refine le_trans (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_) (h1 f (√s) L M hs' hM hf)
    have hx1 : √s ≤ ‖x‖ := by simpa using hx.2
    have hx0 : 0 < ‖x‖ := hs'.trans_le hx1
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 : |h x| ≤ 1 / ‖x‖ := (hh x hx.1).trans (one_div_le_one_div_of_le hx0 (by linarith))
    rw [← sq_abs, Real.rpow_neg hx0.le]
    calc |h x| ^ 2 ≤ (1 / ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      _ = (‖x‖ ^ (2 : ℝ))⁻¹ := by rw [div_pow, one_pow, one_div, Real.rpow_two]
  refine h2.trans ((add_le_add h3 h4).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NoFeller.Pth
