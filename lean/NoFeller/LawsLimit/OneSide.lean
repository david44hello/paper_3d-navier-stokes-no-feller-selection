-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LocalEvent.Incr

@[expose] public section

/-!
# Fourth moments of continuous local martingales

If `N` is a continuous local martingale from zero with bracket `A = ∫ f`, then
`E sup |N|⁴ ≤ 4096 E A²`. The proof is the good inequality `l² P(sup |N| > 2l) ≤ 2 E[A; sup |N| ≥ l]`,
which needs only optional sampling at first passage times.
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {N f Y : ℝ≥0 → Ω → ℝ}

theorem isContLocalMart_neg (hN : IsContLocalMart ℱ P N) : IsContLocalMart ℱ P fun t ω => -N t ω := by
  obtain ⟨hc, σ, hσ, hM⟩ := hN
  refine ⟨hc.mono fun ω h => h.neg, σ, hσ, fun n => ?_⟩
  have h : stoppedProcess (fun i => {ω | ⊥ < σ n ω}.indicator fun ω => -N i ω) (σ n)
      = -stoppedProcess (fun i => {ω | ⊥ < σ n ω}.indicator (N i)) (σ n) := by
    ext t ω
    simp only [stoppedProcess, Pi.neg_apply]
    by_cases h1 : ω ∈ {ω | ⊥ < σ n ω}
    · rw [indicator_of_mem h1, indicator_of_mem h1]
    · rw [indicator_of_notMem h1, indicator_of_notMem h1, neg_zero]
  have h2 := (hM n).neg
  rw [← h] at h2
  exact h2

/-! ### The running maximum -/

/-- The running maximum of `|Y|` on `[0, T]`, over a countable dense set of times. -/
noncomputable def runMax (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ q : ℕ, ‖Y (min (TopologicalSpace.denseSeq ℝ≥0 q) T) ω‖ₑ

theorem measurable_runMax (hY : ∀ t, Measurable (Y t)) (T : ℝ≥0) : Measurable (runMax Y T) :=
  Measurable.iSup fun _ => (hY _).enorm

theorem le_runMax {T : ℝ≥0} {ω : Ω} (hc : Continuous fun t => Y t ω) {t : ℝ≥0} (ht : t ≤ T) :
    ‖Y t ω‖ₑ ≤ runMax Y T ω := by
  have h1 : Continuous fun s : ℝ≥0 => ‖Y (min s T) ω‖ₑ :=
    (hc.comp (continuous_id.min continuous_const)).enorm
  have h2 : IsClosed {s : ℝ≥0 | ‖Y (min s T) ω‖ₑ ≤ runMax Y T ω} := isClosed_le h1 continuous_const
  have h3 : range (TopologicalSpace.denseSeq ℝ≥0) ⊆ {s : ℝ≥0 | ‖Y (min s T) ω‖ₑ ≤ runMax Y T ω} := by
    rintro _ ⟨q, rfl⟩
    exact le_iSup (fun q : ℕ => ‖Y (min (TopologicalSpace.denseSeq ℝ≥0 q) T) ω‖ₑ) q
  have h4 := h2.closure_subset_iff.2 h3
    ((TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range ▸ mem_univ t)
  simpa [min_eq_left ht] using h4

theorem exists_of_lt_runMax {T : ℝ≥0} {ω : Ω} {c : ℝ≥0∞} (h : c < runMax Y T ω) :
    ∃ t ≤ T, c < ‖Y t ω‖ₑ := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
  exact ⟨_, min_le_right _ _, hq⟩

/-! ### The good inequality -/

/-- The mean of a continuous local martingale from zero with a lower bound at a first passage time. -/
theorem mean_opt_le [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : IsContLocalMart ℱ P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) {T : ℝ≥0} {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) (hρT : ∀ ω, ρ ω ≤ T)
    (hMi : Integrable (fun ω => M (ρ ω) ω) P) {K : Ω → ℝ} (hK : Integrable K P)
    (hlow : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, -K ω ≤ M s ω) : ∫ ω, M (ρ ω) ω ∂P ≤ 0 := by
  have h1 := fatou_opt hM hM0 hρ hρT hK hlow
  have hK0 : 0 ≤ᵐ[P] K := by
    filter_upwards [hM0, hlow] with ω h1 h2
    have := h2 0 zero_le
    rw [h1] at this
    simpa using this
  have h2 : 0 ≤ᵐ[P] fun ω => M (ρ ω) ω + K ω := by
    filter_upwards [hlow] with ω h2
    have := h2 _ le_rfl
    simp only [Pi.zero_apply]; linarith
  have h3 : Integrable (fun ω => M (ρ ω) ω + K ω) P := hMi.add hK
  rw [← ofReal_integral_eq_lintegral_ofReal hK hK0, ← ofReal_integral_eq_lintegral_ofReal h3 h2,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hK0), integral_add hMi hK] at h1
  linarith

/-- One sign. `τ` is a first passage time before which `|N| ≤ m`; the bracket is `A`. -/
theorem one_side_abs [IsProbabilityMeasure P] {A : ℝ≥0 → Ω → ℝ} (hN : IsContLocalMart ℱ P N)
    (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - A t ω)
    (hA00 : ∀ ω, A 0 ω = 0) (hA0 : ∀ t ω, 0 ≤ A t ω)
    (hAm : ∀ {ρ : Ω → ℝ≥0}, Measurable ρ → Measurable fun ω => A (ρ ω) ω)
    (hYm : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {T : ℝ≥0}
    (hATi : Integrable (A T) P) (hAmono : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → t ≤ T → A s ω ≤ A t ω)
    {τ : Ω → ℝ≥0} (hτ : IsOpt ℱ τ)
    (hτT : ∀ ω, τ ω ≤ T) {m : ℝ} (hm : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, |N s ω| ≤ m) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (l ^ 2) * P {ω | 2 * l ≤ N (τ ω) ω}
      ≤ ∫⁻ ω in {ω | first Y τ l ω < τ ω}, ENNReal.ofReal (A T ω) ∂P := by
  set ρ := first Y τ l with hρdef
  have hρ : IsOpt ℱ ρ := first_opt hYm hτ
  have hρτ : ∀ ω, ρ ω ≤ τ ω := fun ω => first_le ω
  have hρT : ∀ ω, ρ ω ≤ T := fun ω => (hρτ ω).trans (hτT ω)
  have hAi : ∀ {ρ : Ω → ℝ≥0}, Measurable ρ → (∀ ω, ρ ω ≤ T) → Integrable (fun ω => A (ρ ω) ω) P :=
    fun {ρ} hρ hT => by
      refine hATi.mono' (hAm hρ).aestronglyMeasurable ?_
      filter_upwards [hAmono] with ω hω
      rw [Real.norm_of_nonneg (hA0 _ _)]
      exact hω _ _ (hT ω) le_rfl
  have hm0 : ∀ᵐ ω ∂P, 0 ≤ m := by
    filter_upwards [hm] with ω hω using (abs_nonneg _).trans (hω 0 zero_le)
  -- the values at the two times
  have hNm : ∀ {ρ : Ω → ℝ≥0}, IsOpt ℱ ρ → (∀ ω, ρ ω ≤ τ ω) → Integrable (fun ω => N (ρ ω) ω) P ∧
      Integrable (fun ω => N (ρ ω) ω ^ 2) P := fun {ρ} hρ hle => by
    have h1 := aemeas_opt hN hρ fun ω => (hle ω).trans (hτT ω)
    refine ⟨Integrable.of_bound h1 m (hm.mono fun ω hω => hω _ (hle ω)),
      Integrable.of_bound (h1.pow 2) (m ^ 2) ?_⟩
    filter_upwards [hm] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω _ (hle ω)) 2
  have hNzero : ∀ {ρ : Ω → ℝ≥0}, IsOpt ℱ ρ → (∀ ω, ρ ω ≤ τ ω) → ∫ ω, N (ρ ω) ω ∂P = 0 :=
    fun {ρ} hρ hle => by
      have h1 := mean_opt_le hN h0 hρ (fun ω => (hle ω).trans (hτT ω)) (hNm hρ hle).1 (integrable_const m)
        (hm.mono fun ω hω s hs => (abs_le.1 (hω s (hs.trans (hle ω)))).1)
      have h2 := mean_opt_le (isContLocalMart_neg hN) (h0.mono fun ω hω => by rw [hω, neg_zero]) hρ
        (fun ω => (hle ω).trans (hτT ω)) (hNm hρ hle).1.neg (integrable_const m)
        (hm.mono fun ω hω s hs => by linarith [(abs_le.1 (hω s (hs.trans (hle ω)))).2])
      rw [integral_neg] at h2
      linarith
  have h00 : ∀ᵐ ω ∂P, N 0 ω ^ 2 - A 0 ω = 0 := by
    filter_upwards [h0] with ω hω
    rw [hω, hA00]; norm_num
  have hXi : ∀ {ρ : Ω → ℝ≥0}, IsOpt ℱ ρ → (∀ ω, ρ ω ≤ τ ω) →
      Integrable (fun ω => N (ρ ω) ω ^ 2 - A (ρ ω) ω) P := fun {ρ} hρ hle =>
    (hNm hρ hle).2.sub (hAi hρ.measurable fun ω => (hle ω).trans (hτT ω))
  have hXτ : ∫ ω, (N (τ ω) ω ^ 2 - A (τ ω) ω) ∂P ≤ 0 := by
    refine mean_opt_le hB h00 hτ hτT (hXi hτ fun ω => le_rfl) hATi ?_
    filter_upwards [hAmono] with ω hω s hs
    have := hω s T (hs.trans (hτT ω)) le_rfl
    linarith [sq_nonneg (N s ω)]
  have hXρ : ∫ ω, -(N (ρ ω) ω ^ 2 - A (ρ ω) ω) ∂P ≤ 0 := by
    refine mean_opt_le (isContLocalMart_neg hB) (h00.mono fun ω hω => by rw [hω, neg_zero]) hρ hρT
      (hXi hρ hρτ).neg (integrable_const (m ^ 2)) ?_
    filter_upwards [hm] with ω hω s hs
    have h1 := hω s (hs.trans (hρτ ω))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have h3 := hA0 s ω
    linarith
  rw [integral_neg] at hXρ
  -- the value at `ρ` on `{ρ < τ}`
  have hval : ∀ᵐ ω ∂P, ρ ω < τ ω → N (ρ ω) ω = l := by
    filter_upwards [hYe, hN.1, h0] with ω h1 h2 h3 h4
    refine le_antisymm (le_at_first h2 h1 (by rw [h3]; exact hl.le) le_rfl) ?_
    rcases first_lt_iff.1 h4 with ⟨q, -, h5, h6⟩ | h5
    · rw [h1] at h6
      exact ge_at_first h2 h1 h5.le h6
    · exact absurd h5 (lt_irrefl _)
  set E : Set Ω := {ω | ρ ω < τ ω} with hE
  have hEm : MeasurableSet E := measurableSet_lt hρ.measurable hτ.measurable
  have hD : ∫ ω, (N (τ ω) ω - N (ρ ω) ω) ^ 2 ∂P ≤ ∫ ω in E, A T ω ∂P := by
    have h1 : ∀ᵐ ω ∂P, (N (τ ω) ω - N (ρ ω) ω) ^ 2 = ((N (τ ω) ω ^ 2 - A (τ ω) ω)
        - (N (ρ ω) ω ^ 2 - A (ρ ω) ω)) - 2 * l * (N (τ ω) ω - N (ρ ω) ω) + (A (τ ω) ω - A (ρ ω) ω) := by
      filter_upwards [hval] with ω hω
      rcases (hρτ ω).lt_or_eq with h2 | h2
      · rw [hω h2]; ring
      · rw [h2]; ring
    have i1 : Integrable (fun ω => (N (τ ω) ω ^ 2 - A (τ ω) ω) - (N (ρ ω) ω ^ 2 - A (ρ ω) ω)) P :=
      (hXi hτ fun ω => le_rfl).sub (hXi hρ hρτ)
    have i2 : Integrable (fun ω => 2 * l * (N (τ ω) ω - N (ρ ω) ω)) P :=
      (((hNm hτ fun ω => le_rfl).1).sub (hNm hρ hρτ).1).const_mul (2 * l)
    have i3 : Integrable (fun ω => A (τ ω) ω - A (ρ ω) ω) P :=
      (hAi hτ.measurable hτT).sub (hAi hρ.measurable hρT)
    have i4 : Integrable (fun ω => ((N (τ ω) ω ^ 2 - A (τ ω) ω) - (N (ρ ω) ω ^ 2 - A (ρ ω) ω))
        - 2 * l * (N (τ ω) ω - N (ρ ω) ω)) P := i1.sub i2
    rw [integral_congr_ae h1, integral_add i4 i3, integral_sub i1 i2, integral_const_mul,
      integral_sub (hXi hτ fun ω => le_rfl) (hXi hρ hρτ), integral_sub (hNm hτ fun ω => le_rfl).1
      (hNm hρ hρτ).1, hNzero hτ fun ω => le_rfl, hNzero hρ hρτ]
    have h2 : ∫ ω, (A (τ ω) ω - A (ρ ω) ω) ∂P ≤ ∫ ω in E, A T ω ∂P := by
      rw [← integral_indicator hEm]
      refine integral_mono_ae i3 (hATi.indicator hEm) ?_
      filter_upwards [hAmono] with ω hω
      by_cases h3 : ω ∈ E
      · rw [indicator_of_mem h3]
        linarith [hω (τ ω) T (hτT ω) le_rfl, hA0 (ρ ω) ω]
      · rw [indicator_of_notMem h3]
        have h4 : ρ ω = τ ω := le_antisymm (hρτ ω) (not_lt.1 h3)
        rw [h4, sub_self]
    linarith
  -- Markov's inequality
  have hD2 : ∫⁻ ω, ENNReal.ofReal ((N (τ ω) ω - N (ρ ω) ω) ^ 2) ∂P
      ≤ ∫⁻ ω in E, ENNReal.ofReal (A T ω) ∂P := by
    have hi : Integrable (fun ω => (N (τ ω) ω - N (ρ ω) ω) ^ 2) P := by
      have h1 : ∀ᵐ ω ∂P, |N (τ ω) ω - N (ρ ω) ω| ≤ 2 * m := by
        filter_upwards [hm] with ω hω
        refine (abs_sub _ _).trans ?_
        linarith [hω _ le_rfl, hω _ (hρτ ω)]
      refine Integrable.of_bound (((hNm hτ fun ω => le_rfl).1.sub (hNm hρ hρτ).1).1.pow 2) ((2 * m) ^ 2) ?_
      filter_upwards [h1] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hD).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hATi.integrableOn (Eventually.of_forall fun ω => hA0 _ _)]
  have hae : AEMeasurable (fun ω => ENNReal.ofReal ((N (τ ω) ω - N (ρ ω) ω) ^ 2)) P :=
    (((hNm hτ fun ω => le_rfl).1.sub (hNm hρ hρτ).1).1.pow 2).aemeasurable.ennreal_ofReal
  have hmk := mul_meas_ge_le_lintegral₀ hae (ENNReal.ofReal (l ^ 2))
  have hsub : P {ω | 2 * l ≤ N (τ ω) ω} ≤ P {ω | ENNReal.ofReal (l ^ 2)
      ≤ ENNReal.ofReal ((N (τ ω) ω - N (ρ ω) ω) ^ 2)} := by
    refine measure_mono_ae ?_
    filter_upwards [hYe, hN.1, h0] with ω h1 h2 h3 h4
    have h4' : 2 * l ≤ N (τ ω) ω := h4
    have h5 : N (ρ ω) ω ≤ l := le_at_first h2 h1 (by rw [h3]; exact hl.le) le_rfl
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hl.le (by linarith) 2)
  exact (mul_le_mul_right hsub _).trans (hmk.trans hD2)

theorem one_side [IsProbabilityMeasure P] (hN : IsContLocalMart ℱ P N) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hYm : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {T : ℝ≥0}
    (hfi : ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {τ : Ω → ℝ≥0} (hτ : IsOpt ℱ τ)
    (hτT : ∀ ω, τ ω ≤ T) {m : ℝ} (hm : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, |N s ω| ≤ m) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (l ^ 2) * P {ω | 2 * l ≤ N (τ ω) ω}
      ≤ ∫⁻ ω in {ω | first Y τ l ω < τ ω}, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P := by
  have hAr : ∀ t ω, timeInt t (fun r => f r ω) = (timeLInt t fun r => ENNReal.ofReal (f r ω)).toReal :=
    fun t ω => timeInt_eq_toReal hf0 hfm t ω
  have hATm : Measurable fun ω => timeLInt T fun r => ENNReal.ofReal (f r ω) := measurable_timeLInt hfm T
  have hAfin : ∀ᵐ ω ∂P, timeLInt T (fun r => ENNReal.ofReal (f r ω)) < ⊤ := ae_lt_top hATm hfi.ne
  refine (one_side_abs (A := fun t ω => (timeLInt t fun r => ENNReal.ofReal (f r ω)).toReal) hN h0
    (by simpa only [hAr] using hB) (fun ω => by rw [← hAr, timeInt_zero])
    (fun t ω => ENNReal.toReal_nonneg) (fun {ρ} hρ => (measurable_timeLInt_at
      (a := fun r ω => ENNReal.ofReal (f r ω)) hfm.ennreal_ofReal hρ).ennreal_toReal) hYm hYe
    (integrable_toReal_of_lintegral_ne_top hATm.aemeasurable hfi.ne) ?_ hτ hτT hm hl).trans ?_
  · filter_upwards [hAfin] with ω hω s t hst ht
    exact ENNReal.toReal_mono ((timeLInt_mono_time ht).trans_lt hω).ne (timeLInt_mono_time hst)
  · exact lintegral_mono fun ω => ENNReal.ofReal_toReal_le

/-- **The good inequality.** -/
theorem good_tail [IsProbabilityMeasure P] (hN : IsContLocalMart ℱ P N) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hYm : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {T : ℝ≥0}
    (hfi : ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (l ^ 2) * P {ω | ENNReal.ofReal (2 * l) < runMax Y T ω}
      ≤ 2 * ∫⁻ ω in {ω | ENNReal.ofReal l ≤ runMax Y T ω},
        timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P := by
  set τ : Ω → ℝ≥0 := first (fun t ω => Y t ω ^ 2) (fun _ => T) ((2 * l) ^ 2) with hτdef
  have hτ : IsOpt ℱ τ := first_opt (fun t => (hYm t).pow_const 2) (isOpt_const T)
  have hτT : ∀ ω, τ ω ≤ T := fun ω => first_le ω
  have hm : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, |N s ω| ≤ 2 * l := by
    filter_upwards [hYe, hN.1, h0] with ω h1 h2 h3 s hs
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    exact le_at_first (X := fun t ω => N t ω ^ 2) (h2.pow 2) (fun t => by rw [h1 t])
      (by rw [h3]; nlinarith [sq_nonneg (2 * l)]) hs
  have hneg : (fun t ω => (-N t ω) ^ 2 - timeInt t fun r => f r ω)
      = fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω := by ext t ω; rw [neg_sq]
  have hp := one_side hN h0 hB hf0 hfm hYm hYe hfi hτ hτT hm hl
  have hq := one_side (N := fun t ω => -N t ω) (Y := fun t ω => -Y t ω) (f := f) (isContLocalMart_neg hN)
    (h0.mono fun ω h => by rw [h, neg_zero]) (by rw [hneg]; exact hB) hf0 hfm (fun t => (hYm t).neg)
    (hYe.mono fun ω h t => by rw [h t]) hfi hτ hτT (hm.mono fun ω h s hs => by rw [abs_neg]; exact h s hs) hl
  have hsub : ∀ {Z : ℝ≥0 → Ω → ℝ}, (∀ t ω, Z t ω = Y t ω ∨ Z t ω = -Y t ω) →
      ∫⁻ ω in {ω | first Z τ l ω < τ ω}, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P
        ≤ ∫⁻ ω in {ω | ENNReal.ofReal l ≤ runMax Y T ω}, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P := by
    intro Z hZ
    refine lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl
    filter_upwards [hYe, hN.1] with ω h1 h2 h3
    have hYc : Continuous fun t => Y t ω := by simpa only [h1] using h2
    rcases first_lt_iff.1 h3 with ⟨q, -, h5, h6⟩ | h5
    · have h7 : ‖Y q ω‖ₑ ≤ runMax Y T ω := le_runMax hYc (h5.le.trans (hτT ω))
      refine le_trans ?_ h7
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hZ q ω with h8 | h8
      · rw [h8] at h6; exact h6.le.trans (le_abs_self _)
      · rw [h8] at h6; exact h6.le.trans (neg_le_abs _)
    · exact absurd h5 (lt_irrefl _)
  have hcov : P {ω | ENNReal.ofReal (2 * l) < runMax Y T ω}
      ≤ P {ω | 2 * l ≤ N (τ ω) ω} + P {ω | 2 * l ≤ -N (τ ω) ω} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hYe, hN.1] with ω h1 h2 h3
    obtain ⟨t, ht, h4⟩ := exists_of_lt_runMax h3
    rw [h1, ← ofReal_norm_eq_enorm, Real.norm_eq_abs] at h4
    have h5 : 2 * l < |N t ω| := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h4
    have h6 : (2 * l) ^ 2 < N t ω ^ 2 := by
      rw [← sq_abs (N t ω)]; exact pow_lt_pow_left₀ h5 (by positivity) two_ne_zero
    have h7 := ge_at_first (X := fun t ω => N t ω ^ 2) (Y := fun t ω => Y t ω ^ 2) (τ := fun _ => T)
      (l := (2 * l) ^ 2) (h2.pow 2) (fun t => by rw [h1 t]) ht h6
    have h8 : 2 * l ≤ |N (τ ω) ω| := by
      have := Real.sqrt_le_sqrt h7
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at this
    exact le_abs.1 h8
  calc ENNReal.ofReal (l ^ 2) * P {ω | ENNReal.ofReal (2 * l) < runMax Y T ω}
      ≤ ENNReal.ofReal (l ^ 2) * (P {ω | 2 * l ≤ N (τ ω) ω} + P {ω | 2 * l ≤ -N (τ ω) ω}) := by gcongr
    _ ≤ _ := by
        rw [mul_add, two_mul (∫⁻ ω in _, _ ∂P)]
        exact add_le_add (hp.trans (hsub fun t ω => Or.inl rfl)) (hq.trans (hsub fun t ω => Or.inr rfl))

end NoFeller.Lim
