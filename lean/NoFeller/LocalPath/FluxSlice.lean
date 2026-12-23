-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Tail
public import NoFeller.LocalPath.PressLoc
import Mathlib

@[expose] public section

/-!
# The flux terms of the local energy inequality at one time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The flux terms of the local energy inequality of `w` over the background `V`:
`∫ ½|w|² Δχ + (½|w|² + q) w·∇χ + (V ⊗ w + w ⊗ V + D) : ∇(χ w)`. -/
noncomputable def fluxA (χ : E3 → ℝ) (V w : E3 → E3) (g Df : Fin 3 → E3 → E3) (q : E3 → ℝ) : ℝ :=
  ∫ x, (‖w x‖ ^ 2 / 2 * lapS χ x + (‖w x‖ ^ 2 / 2 + q x) * fderiv ℝ χ x (w x)
    + ∑ j, inner ℝ (w x j • V x + V x j • w x + Df j x) (χ x • g j x + fderiv ℝ χ x (ej j) • w x))

/-- The inequality of Cauchy and Schwarz for lower integrals. -/
theorem hold2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) : ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by constructor <;> norm_num) hf hg
  simpa using h

theorem sqrt_add_le (a b : ℝ≥0∞) : (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) :=
  ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)

theorem sqrt_mul (a b : ℝ≥0∞) : (a * b) ^ (1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem sqrt_sq' (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem ofReal_n2 {f : E3 → ℝ} (hf : MemLp f 2 (volume : Measure E3)) :
    ENNReal.ofReal (n2 f) = (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← norm_toLp_n2 hf, ofReal_norm, Lp.enorm_toLp, ← sqrt_sq' (eLpNorm f 2 volume), lint_sq hf.aestronglyMeasurable]

theorem ofReal_farI (f : E3 → ℝ) : ENNReal.ofReal (farI f) ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ ^ (-(3 : ℝ))) * ‖f y‖ₑ := by
  have h1 : ENNReal.ofReal (farI f) = ‖farI f‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (farI_nonneg f)]
  rw [h1, farI]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm (|f y|),
    ← ofReal_norm (f y), Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]

theorem coord_enorm_le (v : E3) (i : Fin 3) : ‖v i‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v i)

/-- The data at one time. -/
structure Slice (V w : E3 → E3) (Df : Fin 3 → E3 → E3) (q : E3 → ℝ) : Prop where
  w_mem : MemLp w 2 (volume : Measure E3)
  w_four : ∫⁻ x, ‖w x‖ₑ ^ 4 < ⊤
  w_zero : ∀ x, 1 / 4 ≤ ‖x‖ → w x = 0
  D_mem : ∀ j, MemLp (Df j) 2 (volume : Measure E3)
  q_mem : MemLp q 2 (volume : Measure E3)
  V_meas : AEStronglyMeasurable V ((volume : Measure E3).restrict (Metric.ball 0 (1 / 4)))
  V_fin : ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2 < ⊤
  q_eq : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) →
    ∫ x, q x * lapS φ x
      = -∑ i, ∑ k, ∫ x, ((V x i * w x k + w x i * V x k + Df k x i) + w x i * w x k) * pd2 φ i k x

/-- `‖V w‖₂ + ‖D‖₂`. -/
noncomputable def yS (V w : E3 → E3) (Df : Fin 3 → E3 → E3) : ℝ≥0∞ :=
  (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    + (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- `‖q‖₂ + ‖w‖₄²`. -/
noncomputable def topS (w : E3 → E3) (q : E3 → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ‖q x‖ₑ ^ 2) ^ (1 / 2 : ℝ) + (∫⁻ x, ‖w x‖ₑ ^ 4) ^ (1 / 2 : ℝ)

/-- `∫ |x|⁻³ |w|²` between the radii `2r` and `1/4`. -/
noncomputable def farS (r : ℝ) (w : E3 → E3) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : E3) (1 / 4) \ Metric.ball 0 (2 * r), ENNReal.ofReal (‖x‖ ^ (-(3 : ℝ))) * ‖w x‖ₑ ^ 2

/-- `‖w‖₄²` on the ball of radius `2r`. -/
noncomputable def fourS (r : ℝ) (w : E3 → E3) : ℝ≥0∞ :=
  (∫⁻ x in Metric.ball (0 : E3) (2 * r), ‖w x‖ₑ ^ 4) ^ (1 / 2 : ℝ)

section Press

variable {V w : E3 → E3} {Df : Fin 3 → E3 → E3} {q : E3 → ℝ}

/-- The linear part of the tensor, as a function on `ℝ³`. -/
noncomputable def tenA (V w : E3 → E3) (Df : Fin 3 → E3 → E3) (i k : Fin 3) (x : E3) : ℝ :=
  V x i * w x k + w x i * V x k + Df k x i

theorem Slice.vw_mem (S : Slice V w Df q) (i k : Fin 3) : MemLp (fun x => V x i * w x k) 2 (volume : Measure E3)
    ∧ ∫⁻ x, ‖V x i * w x k‖ₑ ^ 2 ≤ ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2 := by
  set B : Set E3 := Metric.ball 0 (1 / 4) with hB
  have h0 : (fun x => V x i * w x k) = B.indicator fun x => V x i * w x k := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, S.w_zero x (by simpa [hB] using hx)]
      simp
  have hm : AEStronglyMeasurable (fun x => V x i * w x k) (volume : Measure E3) := by
    rw [h0, aestronglyMeasurable_indicator_iff measurableSet_ball]
    have e1 : AEStronglyMeasurable (fun x => V x i) ((volume : Measure E3).restrict B) :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable S.V_meas
    have e2 : AEStronglyMeasurable (fun x => w x k) ((volume : Measure E3).restrict B) :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable S.w_mem.aestronglyMeasurable.restrict
    exact e1.mul e2
  have h1 : ∫⁻ x, ‖V x i * w x k‖ₑ ^ 2 ≤ ∫⁻ x in B, ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, enorm_mul, mul_pow]
      gcongr <;> exact coord_enorm_le _ _
    · rw [S.w_zero x (by simpa [hB] using hx)]
      simp
  refine ⟨?_, h1⟩
  rw [memLp_two_iff_lintegral hm]
  exact h1.trans_lt S.V_fin

theorem Slice.ww_mem (S : Slice V w Df q) (i k : Fin 3) : MemLp (fun x => w x i * w x k) 2 (volume : Measure E3) := by
  have hm : AEStronglyMeasurable (fun x => w x i * w x k) (volume : Measure E3) :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable S.w_mem.aestronglyMeasurable).mul
      ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable S.w_mem.aestronglyMeasurable)
  rw [memLp_two_iff_lintegral hm]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) S.w_four
  rw [enorm_mul, mul_pow, show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
  gcongr <;> exact coord_enorm_le _ _

theorem Slice.D_coord (S : Slice V w Df q) (i k : Fin 3) : MemLp (fun x => Df k x i) 2 (volume : Measure E3)
    ∧ ∫⁻ x, ‖Df k x i‖ₑ ^ 2 ≤ ∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2 := by
  have h1 : ∫⁻ x, ‖Df k x i‖ₑ ^ 2 ≤ ∫⁻ x, ‖Df k x‖ₑ ^ 2 := lintegral_mono fun x =>
    pow_le_pow_left₀ zero_le (coord_enorm_le _ _) 2
  refine ⟨(S.D_mem k).of_le ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
    (S.D_mem k).aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le _ i), h1.trans ?_⟩
  exact Finset.single_le_sum (f := fun j => ∫⁻ x, ‖Df j x‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ k)

theorem Slice.A_mem (S : Slice V w Df q) (i k : Fin 3) : MemLp (tenA V w Df i k) 2 (volume : Measure E3) := by
  have h1 := (S.vw_mem k i).1
  have h2 : MemLp (fun x => w x i * V x k) 2 (volume : Measure E3) :=
    h1.congr_norm (by
      have := h1.aestronglyMeasurable
      simpa only [mul_comm] using this) (Eventually.of_forall fun x => by rw [mul_comm])
  exact ((S.vw_mem i k).1.add h2).add (S.D_coord i k).1

theorem two_norm_eq {f : E3 → ℝ} (hf : AEStronglyMeasurable f (volume : Measure E3)) :
    eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← lint_sq hf, sqrt_sq']

theorem Slice.A_norm (S : Slice V w Df q) (i k : Fin 3) : ENNReal.ofReal (n2 (tenA V w Df i k)) ≤ 2 * yS V w Df := by
  have h1 := S.vw_mem k i
  have h2 : MemLp (fun x => w x i * V x k) 2 (volume : Measure E3) :=
    h1.1.congr_norm (by
      have := h1.1.aestronglyMeasurable
      simpa only [mul_comm] using this) (Eventually.of_forall fun x => by rw [mul_comm])
  have e0 : ENNReal.ofReal (n2 (tenA V w Df i k)) = eLpNorm (tenA V w Df i k) 2 volume := by
    rw [ofReal_n2 (S.A_mem i k), two_norm_eq (S.A_mem i k).aestronglyMeasurable]
  have e1 : eLpNorm (fun x => V x i * w x k) 2 volume
      ≤ (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [two_norm_eq (S.vw_mem i k).1.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (S.vw_mem i k).2 (by norm_num)
  have e2 : eLpNorm (fun x => w x i * V x k) 2 volume
      ≤ (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [two_norm_eq h2.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow (le_trans (le_of_eq (lintegral_congr fun x => ?_)) h1.2) (by norm_num)
    rw [mul_comm]
  have e3 : eLpNorm (fun x => Df k x i) 2 volume ≤ (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [two_norm_eq (S.D_coord i k).1.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (S.D_coord i k).2 (by norm_num)
  rw [e0]
  have h3 : tenA V w Df i k = ((fun x => V x i * w x k) + fun x => w x i * V x k) + fun x => Df k x i := rfl
  rw [h3]
  refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans ?_)
  refine (add_le_add (add_le_add e1 e2) e3).trans ?_
  rw [yS, mul_add, two_mul]
  gcongr
  exact le_mul_of_one_le_left' (by norm_num)

/-- **The pressure at one time**, in lower integrals. -/
theorem Slice.press : ∃ C : ℝ≥0, ∀ (V w : E3 → E3) (Df : Fin 3 → E3 → E3) (q : E3 → ℝ) (r : ℝ), 0 < r → r ≤ 1 / 8 →
    Slice V w Df q → ∃ (q₁ : E3 → ℝ) (Q : ℝ≥0∞), AEStronglyMeasurable q₁ (volume : Measure E3) ∧
      (∫⁻ x, ‖q₁ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ C * (yS V w Df + fourS r w) ∧ Q ≤ C * (farS r w + yS V w Df + topS w q) ∧
      ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 r)), ‖q x‖ₑ ≤ ‖q₁ x‖ₑ + Q := by
  obtain ⟨C, hC, hP⟩ := press_local
  refine ⟨18 + Real.toNNReal C * 18, fun V w Df q r hr hr' S => ?_⟩
  set W : Fin 3 → Fin 3 → E3 → ℝ := fun i k x => w x i * w x k with hW
  have hW0 : ∀ i k, ∀ x, 1 / 4 ≤ ‖x‖ → W i k x = 0 := fun i k x hx => by simp [hW, S.w_zero x hx]
  obtain ⟨q₁, q₂, m1, m2, hq, hn, hb⟩ := hP r q (tenA V w Df) W hr hr' S.q_mem S.A_mem S.ww_mem hW0
    (fun φ h1 h2 h3 => S.q_eq φ h1 h2 h3)
  have hWle : ∀ i k x, ‖W i k x‖ₑ ≤ ‖w x‖ₑ ^ 2 := fun i k x => by
    rw [hW, enorm_mul, sq]
    exact mul_le_mul' (coord_enorm_le _ _) (coord_enorm_le _ _)
  have hW4 : ∀ i k x, ‖W i k x‖ₑ ^ 2 ≤ ‖w x‖ₑ ^ 4 := fun i k x => by
    refine (pow_le_pow_left₀ zero_le (hWle i k x) 2).trans (le_of_eq ?_)
    rw [← pow_mul]
  have hWn : ∀ i k, ENNReal.ofReal (n2 (W i k)) ≤ topS w q := fun i k => by
    rw [ofReal_n2 (S.ww_mem i k), topS]
    exact (ENNReal.rpow_le_rpow (lintegral_mono (hW4 i k)) (by norm_num)).trans le_add_self
  set B : Set E3 := Metric.ball 0 (2 * r) with hB
  have hWin : ∀ i k, ENNReal.ofReal (n2 (B.indicator (W i k))) ≤ fourS r w := fun i k => by
    rw [ofReal_n2 ((S.ww_mem i k).indicator measurableSet_ball.nullMeasurableSet), fourS]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact hW4 i k x
    · rw [indicator_of_notMem hx]
      simp
  have hfar : ∀ i k, ENNReal.ofReal (farI (Bᶜ.indicator (W i k))) ≤ farS r w := fun i k => by
    refine (ofReal_farI _).trans ?_
    rw [farS, ← lintegral_indicator (measurableSet_ball.diff measurableSet_ball)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : E3) (1 / 4) \ B
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Bᶜ from hx.2)]
      exact mul_le_mul_right (hWle i k x) _
    · by_cases hx2 : x ∈ Bᶜ
      · have h1 : 1 / 4 ≤ ‖x‖ := by
          by_contra h2
          exact hx ⟨mem_ball_zero_iff.2 (not_le.1 h2), hx2⟩
        rw [indicator_of_mem hx2, hW0 i k x h1]
        simp
      · rw [indicator_of_notMem hx2]
        simp
  have hqn : ENNReal.ofReal (n2 q) ≤ topS w q := by
    rw [ofReal_n2 S.q_mem, topS]
    exact le_self_add
  have hsum : ∀ (f : Fin 3 → Fin 3 → ℝ) (z : ℝ≥0∞), (∀ i k, 0 ≤ f i k) → (∀ i k, ENNReal.ofReal (f i k) ≤ z) →
      ENNReal.ofReal (∑ i, ∑ k, f i k) ≤ 9 * z := fun f z h0 h => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => h0 i k]
    calc _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, z := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => h0 i k]
          exact Finset.sum_le_sum fun k _ => h i k
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set Q : ℝ := C * ((∑ i, ∑ k, farI (Bᶜ.indicator (W i k))) + (n2 q + ∑ i, ∑ k, (n2 (tenA V w Df i k) + n2 (W i k)))) with hQ
  refine ⟨q₁, ENNReal.ofReal Q, m1.aestronglyMeasurable, ?_, ?_, ?_⟩
  · rw [← ofReal_n2 m1]
    refine (ENNReal.ofReal_le_ofReal hn).trans ((hsum _ (2 * yS V w Df + fourS r w)
      (fun i k => add_nonneg (n2_nonneg _) (n2_nonneg _)) fun i k => ?_).trans ?_)
    · rw [ENNReal.ofReal_add (n2_nonneg _) (n2_nonneg _)]
      exact add_le_add (S.A_norm i k) (hWin i k)
    · push_cast
      calc 9 * (2 * yS V w Df + fourS r w) ≤ 9 * (2 * yS V w Df + 2 * fourS r w) := by
            gcongr
            exact le_mul_of_one_le_left' (by norm_num)
        _ = 18 * (yS V w Df + fourS r w) := by ring
        _ ≤ _ := by gcongr; exact le_self_add
  · rw [hQ, ENNReal.ofReal_mul hC.le]
    have h1 : 0 ≤ ∑ i, ∑ k, farI (Bᶜ.indicator (W i k)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => farI_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ k, (n2 (tenA V w Df i k) + n2 (W i k)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => add_nonneg (n2_nonneg _) (n2_nonneg _)
    rw [ENNReal.ofReal_add h1 (add_nonneg (n2_nonneg _) h2), ENNReal.ofReal_add (n2_nonneg _) h2]
    have h3 := hsum _ (farS r w) (fun i k => farI_nonneg _) hfar
    have h4 := hsum (fun i k => n2 (tenA V w Df i k) + n2 (W i k)) (2 * yS V w Df + topS w q)
      (fun i k => add_nonneg (n2_nonneg _) (n2_nonneg _)) fun i k => by
        rw [ENNReal.ofReal_add (n2_nonneg _) (n2_nonneg _)]
        exact add_le_add (S.A_norm i k) (hWn i k)
    push_cast
    calc ENNReal.ofReal C * _ ≤ ENNReal.ofReal C * (9 * farS r w + (topS w q + 9 * (2 * yS V w Df + topS w q))) := by gcongr
      _ = ENNReal.ofReal C * (9 * farS r w + 18 * yS V w Df + 10 * topS w q) := by ring
      _ ≤ ENNReal.ofReal C * (18 * farS r w + 18 * yS V w Df + 18 * topS w q) := by gcongr <;> norm_num
      _ = ENNReal.ofReal C * 18 * (farS r w + yS V w Df + topS w q) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_self
  · filter_upwards [hb, ae_restrict_of_ae hq] with x h1 h2
    rw [h2]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h1

end Press

end NoFeller.Pth
