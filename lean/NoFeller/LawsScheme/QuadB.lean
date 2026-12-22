-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.MeanB
import Mathlib

@[expose] public section

/-!
# The quadratic noise is small
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ} {χ : E3 → ℝ} (hχ : D.IsBddWeight χ)

theorem add_sq_four (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ 2 ≤ (y + y) ^ 2 := by gcongr
      _ = 4 * y ^ 2 := by rw [← two_mul, mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (x + y) ^ 2 ≤ (x + x) ^ 2 := by gcongr
      _ = 4 * x ^ 2 := by rw [← two_mul, mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact le_self_add

theorem Qn_le (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (l : ℕ) (ω : Ω) :
    |Qn hχ Φ q h W l ω| ≤ cX hχ * (‖jmp Φ q (zz Φ q h W l ω) (dW W q.τ l ω)‖ ^ 2 + q.τ * (cA Φ * en1 q (zz Φ q h W l ω))) := by
  have h1 := Qn_eq hχ Φ q h (W := W) l ω
  set z := zz Φ q h W l ω with hz
  set J := jmp Φ q z (dW W q.τ l ω) with hJ
  have c0 := cX_nonneg hχ
  have hA := cA_nonneg Φ
  have hτ := q.pos.le
  have h2 := wq_abs_le hχ J J
  have h3 : |∑ j ∈ q.F, wq hχ (mollH D q.n (Φ.G (uu Φ q h W l ω) j)) (mollH D q.n (Φ.G (uu Φ q h W l ω) j)) / 2|
      ≤ cX hχ * (cA Φ * en1 q z) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_G_le Φ q.F (vel q z)).trans
      (mul_le_mul_of_nonneg_left (one_le_en1 q z) hA)) c0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a1 := wq_abs_le hχ (mollH D q.n (Φ.G (vel q z) j)) (mollH D q.n (Φ.G (vel q z) j))
    have a2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le (D := D) q.n (Φ.G (vel q z) j)) 2
    have a3 := mul_le_mul_of_nonneg_left a2 c0
    have a4 := mul_nonneg c0 (sq_nonneg ‖Φ.G (vel q z) j‖)
    change |wq hχ (mollH D q.n (Φ.G (vel q z) j)) (mollH D q.n (Φ.G (vel q z) j)) / 2| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h4 : Qn hχ Φ q h W l ω = wq hχ J J / 2
      - q.τ * ∑ j ∈ q.F, wq hχ (mollH D q.n (Φ.G (uu Φ q h W l ω) j)) (mollH D q.n (Φ.G (uu Φ q h W l ω) j)) / 2 := by linarith
  rw [h4]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hτ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h5 := mul_le_mul_of_nonneg_left h3 hτ
  have h6 := mul_nonneg c0 (sq_nonneg ‖J‖)
  nlinarith

/-- The constant of the quadratic noise. It does not depend on the parameters. -/
noncomputable def CQ (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (cX hχ) ^ 2 * (4 * (CJ Φ h T + ENNReal.ofReal (cA Φ) ^ 2 * (1 + C1 Φ h T)))

theorem CQ_lt (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : CQ hχ Φ h T < ⊤ := by
  have h1 := CJ_lt Φ h T
  have h2 := lt_top_C1 Φ h T
  unfold CQ
  finiteness

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H)
include hW hq

theorem Qn_sq (T : ℝ≥0) {k : ℕ} (hk : k ≤ nst q T) :
    ∫⁻ ω, ‖Qn hχ Φ q h W k ω‖ₑ ^ 2 ∂P ≤ (q.τ : ℝ≥0∞) ^ 2 * CQ hχ Φ h T := by
  have c0 := cX_nonneg hχ
  have hA := cA_nonneg Φ
  set X := fun ω => ENNReal.ofReal (‖jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)‖ ^ 2) with hX
  set Y := fun ω => ENNReal.ofReal (en1 q (zz Φ q h W k ω)) with hY
  have mX : Measurable X := ((jmp_meas hW Φ h k).norm.pow_const 2).ennreal_ofReal
  have h1 : ∀ ω, ‖Qn hχ Φ q h W k ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (cX hχ) ^ 2 * (4 * (X ω ^ 2 + ((q.τ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (cA Φ) ^ 2) * Y ω ^ 2)) := fun ω => by
    rw [Real.enorm_eq_ofReal_abs]
    have a1 := ENNReal.ofReal_le_ofReal (Qn_le hχ Φ q h (W := W) k ω)
    rw [ENNReal.ofReal_mul c0, ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg q.pos.le (mul_nonneg hA (en1_nonneg q _))),
      ENNReal.ofReal_mul q.pos.le, ENNReal.ofReal_mul hA, ENNReal.ofReal_coe_nnreal] at a1
    refine (pow_le_pow_left₀ zero_le a1 2).trans ?_
    rw [mul_pow]
    gcongr
    refine (add_sq_four _ _).trans (le_of_eq ?_)
    simp only [hX, hY]; ring
  have m1 : ∫⁻ ω, X ω ^ 2 ∂P ≤ (q.τ : ℝ≥0∞) ^ 2 * CJ Φ h T :=
    mean_scale q.hτ (by norm_num) ((jmp_moment hW Φ hq h T hk).trans (le_of_eq (by ring)))
  have m2 : ∫⁻ ω, Y ω ^ 2 ∂P ≤ 1 + C1 Φ h T := mean_one (by norm_num) (en1_moment hW Φ hq h T hk)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness), lintegral_add_left (mX.pow_const 2),
    lintegral_const_mul' _ _ (by finiteness)]
  calc _ ≤ ENNReal.ofReal (cX hχ) ^ 2 * (4 * ((q.τ : ℝ≥0∞) ^ 2 * CJ Φ h T
        + ((q.τ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (cA Φ) ^ 2) * (1 + C1 Φ h T))) := by gcongr
    _ = _ := by unfold CQ; ring

/-- **The supremum of the quadratic noise.** -/
theorem MQ_prob (T : ℝ≥0) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ⊤) :
    P {ω | δ < MQ hχ Φ q h W T ω} ≤ (T + 1 : ℝ≥0) * (q.τ * CQ hχ Φ h T) / ENNReal.ofReal (δ.toReal ^ 2) := by
  have c0 := cX_nonneg hχ
  have hA := cA_nonneg Φ
  have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ'
  have hβ : ∀ i j, Continuous fun u : D.H => wq hχ (mollH D q.n (Φ.G u i)) (mollH D q.n (Φ.G u j)) / 2 := fun i j => by
    have e : (fun u : D.H => wq hχ (mollH D q.n (Φ.G u i)) (mollH D q.n (Φ.G u j)) / 2)
        = fun u : D.H => (inner ℝ (wX hχ (mollH D q.n (Φ.G u i))) (mollH D q.n (Φ.G u j)) : ℝ) / 2 := by
      funext u; rw [wX_inner]
    rw [e]
    exact (((wX hχ).continuous.comp ((mollH D q.n).continuous.comp (cont_G Φ i))).inner
      ((mollH D q.n).continuous.comp (cont_G Φ j))).div_const 2
  have hcm : ∀ i j k, StronglyMeasurable[ℱ (gt q.τ k)] (cq hχ Φ q h W i j k) := fun i j k =>
    known hW Φ (q := q) h (hβ i j) k
  have hc : ∀ i j k, MemLp (cq hχ Φ q h W i j k) 4 P := fun i j k => by
    refine quad_memLp hW Φ hq h (hβ i j) (C := cX hχ * cA Φ) (fun u => ?_) k
    have a1 := wq_abs_le hχ (mollH D q.n (Φ.G u i)) (mollH D q.n (Φ.G u j))
    have a2 : ‖mollH D q.n (Φ.G u i)‖ ^ 2 ≤ cA Φ * (1 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le q.n _) 2).trans (G_coord_le Φ u i)
    have a3 : ‖mollH D q.n (Φ.G u j)‖ ^ 2 ≤ cA Φ * (1 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le q.n _) 2).trans (G_coord_le Φ u j)
    have a4 : ‖mollH D q.n (Φ.G u i)‖ * ‖mollH D q.n (Φ.G u j)‖ ≤ cA Φ * (1 + ‖u‖ ^ 2) := by
      nlinarith [sq_nonneg (‖mollH D q.n (Φ.G u i)‖ - ‖mollH D q.n (Φ.G u j)‖)]
    have a5 := mul_le_mul_of_nonneg_left a4 c0
    have a6 : 0 ≤ cX hχ * (‖mollH D q.n (Φ.G u i)‖ * ‖mollH D q.n (Φ.G u j)‖) := by positivity
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h1 := QS_sup (F := q.F) hW hcm hc (K := nst q T) (B := (q.τ : ℝ≥0∞) ^ 2 * CQ hχ Φ h T)
    (fun k hk => Qn_sq hχ hW Φ hq h T hk.le) (l := δ.toReal ^ 2) (by positivity)
  refine (measure_mono fun ω hω => ?_).trans (h1.trans ?_)
  · obtain ⟨k, hk, hlt⟩ := (Finset.lt_sup_iff).1 (show δ < MQ hχ Φ q h W T ω from hω)
    refine ⟨k, (Finset.mem_range.1 hk).le, ?_⟩
    have h2 : δ.toReal < |∑ l ∈ Finset.range k, Qn hχ Φ q h W l ω| := (ENNReal.lt_ofReal_iff_toReal_lt hδ').1 hlt
    have h3 := pow_lt_pow_left₀ h2 hd.le two_ne_zero
    rw [sq_abs] at h3
    exact h3
  · refine ENNReal.div_le_div_right ?_ _
    calc _ = ((nst q T : ℝ≥0∞) * q.τ) * (q.τ * CQ hχ Φ h T) := by ring
      _ ≤ _ := by gcongr; exact nst_tau hq.le_one T

end

end NoFeller.Sch
