-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Optional

@[expose] public section

/-!
# A maximal inequality with a bound for the bracket

`P (some t ≤ T has A(t) < m and |N(t)| > l) ≤ m / l²` for a continuous local martingale `N` from zero with
bracket `A`. No moment of `A` is needed.
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem timeLInt_div {m : ℝ≥0∞} (hm : m ≠ 0) (s : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    timeLInt s (fun r => f r / m) = timeLInt s f / m := by
  simp only [timeLInt, div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hm)

theorem isOpt_hit {a : ℝ≥0 → Ω → ℝ≥0∞} (ha : ∀ s, Measurable[ℱ s] fun ω => timeLInt s fun r => a r ω)
    {m : ℝ≥0∞} (hm : m ≠ 0) (T : ℝ≥0) : IsOpt ℱ fun ω => hit (fun r => a r ω / m) T := by
  refine measurableSet_hit_lt (f := fun r ω => a r ω / m) (fun s => ?_) T
  simp only [timeLInt_div hm]
  exact (ha s).div_const m

/-- The integrated bracket at the time at which it reaches `m`. -/
theorem timeLInt_hit_div_le {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) (f : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0) :
    timeLInt (hit (fun r => f r / m) T) f ≤ m := by
  have h := timeLInt_hit_le (fun r => f r / m) T
  rw [timeLInt_div hm, ENNReal.div_le_iff hm hm', one_mul] at h
  exact h

theorem le_hit {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) {f : ℝ≥0 → ℝ≥0∞} {t T : ℝ≥0} (ht : t ≤ T)
    (h : timeLInt t f < m) : t ≤ hit (fun r => f r / m) T := by
  by_contra h1
  obtain ⟨r, h2, h3⟩ := (hit_lt_iff ht).1 (not_le.1 h1)
  rw [timeLInt_div hm, ENNReal.le_div_iff_mul_le (Or.inl hm) (Or.inl hm'), one_mul] at h3
  exact absurd (h3.trans (timeLInt_mono_time h2.le)) (not_le.2 h)

theorem measurable_timeLInt_at {a : ℝ≥0 → Ω → ℝ≥0∞} (ham : Measurable (Function.uncurry a))
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) : Measurable fun ω => timeLInt (ρ ω) fun r => a r ω :=
  (measurable_timeLInt_joint ham).comp (hρ.prodMk measurable_id)

/-- **The maximal inequality.** -/
theorem maximal [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℝ} {f : ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → Ω → ℝ≥0∞}
    (hN : IsContLocalMart ℱ P N) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (ham : Measurable (Function.uncurry a))
    (ha : ∀ s, Measurable[ℱ s] fun ω => timeLInt s fun r => a r ω)
    (hfa : ∀ᵐ ω ∂P, ∀ t, timeLInt t (fun r => a r ω) < ⊤ →
      timeInt t (fun r => f r ω) = (timeLInt t fun r => a r ω).toReal)
    (T : ℝ≥0) {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ T, timeLInt t (fun r => a r ω) < m ∧ l < |N t ω|} ≤ m / ENNReal.ofReal (l ^ 2) := by
  obtain ⟨Y, hY, hYe⟩ := exists_adapted hN
  set τ : Ω → ℝ≥0 := fun ω => hit (fun r => a r ω / m) T with hτdef
  have hτ : IsOpt ℱ τ := isOpt_hit ha hm T
  set ρ : Ω → ℝ≥0 := first (fun t ω => Y t ω ^ 2) τ (l ^ 2) with hρdef
  have hρ : IsOpt ℱ ρ := first_opt (fun t => (hY t).pow_const 2) hτ
  have hρT : ∀ ω, ρ ω ≤ T := fun ω => (first_le ω).trans (hit_le _ T)
  set K : Ω → ℝ := fun ω => (timeLInt (ρ ω) fun r => a r ω).toReal with hKdef
  have hAm : ∀ ω, timeLInt (ρ ω) (fun r => a r ω) ≤ m := fun ω =>
    (timeLInt_mono_time (first_le ω)).trans (timeLInt_hit_div_le hm hm' _ T)
  have hKi : Integrable K P := by
    refine Integrable.of_bound (measurable_timeLInt_at ham hρ.measurable).ennreal_toReal.aestronglyMeasurable
      m.toReal (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hm' (hAm ω)
  have h00 : ∀ᵐ ω ∂P, N 0 ω ^ 2 - timeInt 0 (fun r => f r ω) = 0 := by
    filter_upwards [h0] with ω hω
    rw [hω, timeInt_zero]; norm_num
  have hF := fatou_opt hB h00 hρ hρT hKi (by
    filter_upwards [hfa] with ω h1 s hs
    have h2 : timeLInt s (fun r => a r ω) ≤ timeLInt (ρ ω) fun r => a r ω := timeLInt_mono_time hs
    have h3 : timeLInt (ρ ω) (fun r => a r ω) < ⊤ := (hAm ω).trans_lt hm'.lt_top
    rw [h1 s (h2.trans_lt h3)]
    have h4 := ENNReal.toReal_mono h3.ne h2
    simp only [hKdef]
    linarith [sq_nonneg (N s ω)])
  have hK2 : ∫⁻ ω, ENNReal.ofReal (K ω) ∂P ≤ m := by
    calc ∫⁻ ω, ENNReal.ofReal (K ω) ∂P ≤ ∫⁻ _, m ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_toReal_le.trans (hAm ω)
      _ = m := by simp
  have hl2 : (0 : ℝ) < l ^ 2 := by positivity
  set g : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (N (ρ ω) ω ^ 2 - timeInt (ρ ω) (fun r => f r ω) + K ω) with hg
  have hsub : ∀ᵐ ω ∂P, (∃ t ≤ T, timeLInt t (fun r => a r ω) < m ∧ l < |N t ω|) →
      ENNReal.ofReal (l ^ 2) ≤ g ω := by
    filter_upwards [hYe, hN.1, hfa] with ω h1 h2 h3
    rintro ⟨t, ht, h4, h5⟩
    have h6 : t ≤ τ ω := le_hit hm hm' ht h4
    have h7 : l ^ 2 < N t ω ^ 2 := by
      rw [← sq_abs (N t ω)]
      exact pow_lt_pow_left₀ h5 hl.le two_ne_zero
    have h8 := ge_at_first (X := fun t ω => N t ω ^ 2) (Y := fun t ω => Y t ω ^ 2) (τ := τ)
      (l := l ^ 2) (h2.pow 2) (fun t => by rw [h1 t]) h6 h7
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h3 _ ((hAm ω).trans_lt hm'.lt_top)]
    simp only [hKdef, sub_add_cancel]
    exact h8
  have hgm : ∫⁻ ω, g ω ∂P ≤ m := hF.trans hK2
  have h1 : ENNReal.ofReal (l ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hl2).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl h1) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ hgm
  calc ENNReal.ofReal (l ^ 2) * P {ω | ∃ t ≤ T, timeLInt t (fun r => a r ω) < m ∧ l < |N t ω|}
      ≤ ENNReal.ofReal (l ^ 2) * P {ω | ENNReal.ofReal (l ^ 2) ≤ g ω} := by
        gcongr 1
        refine measure_mono_ae ?_
        filter_upwards [hsub] with ω hω using hω
    _ ≤ ∫⁻ ω, g ω ∂P := mul_meas_ge_le_lintegral₀ ?_ _
  exact ((aemeas_opt hB hρ hρT).aemeasurable.add hKi.1.aemeasurable).ennreal_ofReal

end NoFeller.Evt
