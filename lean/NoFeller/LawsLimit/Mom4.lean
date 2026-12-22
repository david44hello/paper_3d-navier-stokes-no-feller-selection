-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.OneSide

@[expose] public section

/-!
# Fourth moments of continuous local martingales

`E sup |N|⁴ ≤ 4096 E A²`, by integration of the good inequality.
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {N f Y : ℝ≥0 → Ω → ℝ}

/-- The Cauchy--Schwarz inequality for lower integrals. -/
theorem cs_sq {α : Type*} {mα : MeasurableSpace α} (μ : Measure α) {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) : (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  simp only [ENNReal.rpow_two] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ ((∫⁻ x, a x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr; exact h
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- **The fourth moment of the running maximum.** -/
theorem four_moment [IsProbabilityMeasure P] (hN : IsContLocalMart ℱ P N) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hYm : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {T : ℝ≥0}
    (hfi : ∫⁻ ω, (timeLInt T fun r => ENNReal.ofReal (f r ω)) ^ 2 ∂P < ⊤) :
    ∫⁻ ω, runMax Y T ω ^ 4 ∂P ≤ 4096 * ∫⁻ ω, (timeLInt T fun r => ENNReal.ofReal (f r ω)) ^ 2 ∂P := by
  set A : Ω → ℝ≥0∞ := fun ω => timeLInt T fun r => ENNReal.ofReal (f r ω) with hA
  have hAm : Measurable A := measurable_timeLInt hfm T
  have hYm' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le t) le_rfl
  have hSm : Measurable (runMax Y T) := measurable_runMax hYm' T
  have hfi1 : ∫⁻ ω, A ω ∂P < ⊤ := by
    have h1 : ∫⁻ ω, A ω ∂P ≤ ∫⁻ ω, (1 + A ω ^ 2) ∂P := lintegral_mono fun ω => by
      rcases le_total (A ω) 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
    refine h1.trans_lt ?_
    rw [lintegral_add_left measurable_const]
    exact ENNReal.add_lt_top.2 ⟨by simp, hfi⟩
  have key : ∀ L : ℕ, ∫⁻ ω, min (runMax Y T ω) L ^ 4 ∂P ≤ 4096 * ∫⁻ ω, A ω ^ 2 ∂P := fun L => by
    set s : Ω → ℝ := fun ω => (min (runMax Y T ω) L).toReal with hs
    have hLt : ∀ ω, min (runMax Y T ω) (L : ℝ≥0∞) ≠ ⊤ := fun ω =>
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top L) (min_le_right _ _)
    have hsm : Measurable s := (hSm.min measurable_const).ennreal_toReal
    have hs0 : ∀ ω, 0 ≤ s ω := fun ω => ENNReal.toReal_nonneg
    have hsL : ∀ ω, s ω ≤ L := fun ω => by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top L) (min_le_right (runMax Y T ω) (L : ℝ≥0∞))
      simpa [hs] using this
    have hsv : ∀ ω, min (runMax Y T ω) (L : ℝ≥0∞) = ENNReal.ofReal (s ω) := fun ω =>
      (ENNReal.ofReal_toReal (hLt ω)).symm
    set μ' : Measure Ω := P.withDensity A with hμ'
    have htail : ∀ l : ℝ, 0 < l → ENNReal.ofReal (l ^ 2) * P {ω | 2 * l < s ω} ≤ 2 * μ' {ω | l ≤ s ω} := by
      intro l hl
      rcases le_or_gt (L : ℝ) (2 * l) with h1 | h1
      · have : {ω | 2 * l < s ω} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hsL ω).trans h1
        rw [this]; simp
      have h2 : {ω | 2 * l < s ω} ⊆ {ω | ENNReal.ofReal (2 * l) < runMax Y T ω} := fun ω hω => by
        have h3 : ENNReal.ofReal (2 * l) < ENNReal.ofReal (s ω) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hω
        rw [← hsv ω] at h3
        exact h3.trans_le (min_le_left _ _)
      have h3 : {ω | ENNReal.ofReal l ≤ runMax Y T ω} ⊆ {ω | l ≤ s ω} := fun ω hω => by
        have h4 : ENNReal.ofReal l ≤ ENNReal.ofReal (s ω) := by
          rw [← hsv ω]
          refine le_min hω ?_
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact (ENNReal.ofReal_le_ofReal_iff (hs0 ω)).1 h4
      calc ENNReal.ofReal (l ^ 2) * P {ω | 2 * l < s ω}
          ≤ ENNReal.ofReal (l ^ 2) * P {ω | ENNReal.ofReal (2 * l) < runMax Y T ω} := by gcongr
        _ ≤ 2 * ∫⁻ ω in {ω | ENNReal.ofReal l ≤ runMax Y T ω}, A ω ∂P :=
            good_tail hN h0 hB hf0 hfm hYm hYe hfi1 hl
        _ ≤ 2 * ∫⁻ ω in {ω | l ≤ s ω}, A ω ∂P := by gcongr
        _ = 2 * μ' {ω | l ≤ s ω} := by rw [hμ', withDensity_apply _ (measurableSet_le measurable_const hsm)]
    have h4 : ∫⁻ ω, ENNReal.ofReal ((s ω / 2) ^ (4 : ℝ)) ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (s ω ^ (2 : ℝ)) ∂μ' := by
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall fun ω => by
          simp only [Pi.zero_apply]; linarith [hs0 ω]) (hsm.div_const 2).aemeasurable (by norm_num : (0 : ℝ) < 4),
        lintegral_rpow_eq_lintegral_meas_le_mul μ' (Eventually.of_forall hs0) hsm.aemeasurable
          (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
      have h5 : ∫⁻ t in Ioi (0 : ℝ), P {a | t < s a / 2} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1))
          ≤ ∫⁻ t in Ioi (0 : ℝ), 2 * (μ' {a | t ≤ s a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := ht
        have h6 : {a | t < s a / 2} = {a | 2 * t < s a} := by
          ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
        have h7 : t ^ ((4 : ℝ) - 1) = t ^ 2 * t := by
          rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        have h8 : t ^ ((2 : ℝ) - 1) = t := by norm_num
        rw [h6, h7, h8, ENNReal.ofReal_mul (by positivity)]
        calc P {a | 2 * t < s a} * (ENNReal.ofReal (t ^ 2) * ENNReal.ofReal t)
            = ENNReal.ofReal (t ^ 2) * P {a | 2 * t < s a} * ENNReal.ofReal t := by ring
          _ ≤ 2 * μ' {a | t ≤ s a} * ENNReal.ofReal t := mul_le_mul_left (htail t ht0) _
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal 4 * ∫⁻ t in Ioi (0 : ℝ), 2 * (μ' {a | t ≤ s a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))) := by
              gcongr
        _ = _ := by
            rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc]
            congr 1
            rw [show ENNReal.ofReal 4 = 4 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num]
    -- in terms of `y = E s⁴`
    set y : ℝ≥0∞ := ∫⁻ ω, min (runMax Y T ω) L ^ 4 ∂P with hy
    have hyt : y ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := (L : ℝ≥0∞) ^ 4) (by simp) ?_
      refine (lintegral_mono fun ω => pow_le_pow_left₀ zero_le' (min_le_right _ _) 4).trans ?_
      simp
    have h5 : ∫⁻ ω, ENNReal.ofReal ((s ω / 2) ^ (4 : ℝ)) ∂P = y / 16 := by
      rw [hy, div_eq_mul_inv, ← lintegral_mul_const' _ _ (by simp)]
      refine lintegral_congr fun ω => ?_
      rw [hsv ω, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, div_pow, ← ENNReal.ofReal_pow (hs0 ω),
        div_eq_mul_inv, ENNReal.ofReal_mul (by have := hs0 ω; positivity)]
      congr 1
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have h6 : ∫⁻ ω, ENNReal.ofReal (s ω ^ (2 : ℝ)) ∂μ' = ∫⁻ ω, A ω * min (runMax Y T ω) L ^ 2 ∂P := by
      rw [hμ', lintegral_withDensity_eq_lintegral_mul _ hAm (by fun_prop)]
      refine lintegral_congr fun ω => ?_
      simp only [Pi.mul_apply]
      rw [hsv ω, Real.rpow_two, ENNReal.ofReal_pow (hs0 ω)]
    have h7 := cs_sq P hAm.aemeasurable (b := fun ω => min (runMax Y T ω) L ^ 2) (by fun_prop)
    have h8 : ∫⁻ ω, (min (runMax Y T ω) (L : ℝ≥0∞) ^ 2) ^ 2 ∂P = y := by
      rw [hy]; refine lintegral_congr fun ω => ?_; rw [← pow_mul]
    rw [h8] at h7
    rw [h5, h6] at h4
    have h9 : y ≤ 64 * ∫⁻ ω, A ω * min (runMax Y T ω) L ^ 2 ∂P := by
      have h10 := (ENNReal.div_le_iff (by norm_num) (by norm_num)).1 h4
      refine h10.trans (le_of_eq ?_)
      ring
    have h11 : y * y ≤ (4096 * ∫⁻ ω, A ω ^ 2 ∂P) * y := by
      calc y * y = y ^ 2 := (sq y).symm
        _ ≤ (64 * ∫⁻ ω, A ω * min (runMax Y T ω) L ^ 2 ∂P) ^ 2 := by gcongr
        _ = 4096 * (∫⁻ ω, A ω * min (runMax Y T ω) L ^ 2 ∂P) ^ 2 := by rw [mul_pow]; norm_num
        _ ≤ 4096 * ((∫⁻ ω, A ω ^ 2 ∂P) * y) := by gcongr
        _ = _ := by ring
    rcases eq_or_ne y 0 with h12 | h12
    · rw [h12]; exact zero_le'
    · exact (ENNReal.mul_le_mul_iff_left h12 hyt).1 h11
  have hlim : Tendsto (fun L : ℕ => ∫⁻ ω, min (runMax Y T ω) L ^ 4 ∂P) atTop
      (𝓝 (∫⁻ ω, runMax Y T ω ^ 4 ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun L => by fun_prop)
      (Eventually.of_forall fun ω i j hij => ?_) (Eventually.of_forall fun ω => ?_)
    · exact pow_le_pow_left₀ zero_le' (min_le_min_left _ (by exact_mod_cast hij)) 4
    · refine ((ENNReal.continuous_pow 4).tendsto _).comp ?_
      simpa using (tendsto_const_nhds (x := runMax Y T ω)).min ENNReal.tendsto_nat_nhds_top
  exact le_of_tendsto' hlim key

end NoFeller.Lim
