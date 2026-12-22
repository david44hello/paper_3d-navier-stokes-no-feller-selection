-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Sup

@[expose] public section

/-!
# Fourth moments of the supremum of a continuous local martingale

`E sup_{t ≤ τ} |N|⁴ ≤ 2¹⁶ E A(τ)²` with the bracket `A`, by a one-sided good lambda inequality. The only tool is
optional sampling of `N` and `N² - A` at the first passages of `l` and `2 l`.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Optional sampling for a local martingale with an integrable bound up to the time. -/
theorem bdd_opt [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMart ℱ P X)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T)
    {K : Ω → ℝ} (hK : Integrable K P) (hb : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, |X s ω| ≤ K ω) :
    Integrable (fun ω => X (ρ ω) ω) P ∧ ∫ ω, X (ρ ω) ω ∂P = 0 := by
  have hm := aemeas_opt hX hρ hT
  refine ⟨hK.mono' hm (by filter_upwards [hb] with ω h using h _ le_rfl), ?_⟩
  obtain ⟨hc, σ, hσ, hM⟩ := hX
  have hs := fun n => mart_sample_opt (hM n)
    (by filter_upwards [hc] with ω hω using continuous_loc hω) hρ hT
  have hz : ∀ n, ∫ ω, loc (σ n) X (ρ ω) ω ∂P = 0 := by
    intro n
    refine (hs n).2.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [h0] with ω hω
    exact loc_zero _ _ _ hω
  have hl : Tendsto (fun n => ∫ ω, loc (σ n) X (ρ ω) ω ∂P) atTop (𝓝 (∫ ω, X (ρ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence K (fun n => (hs n).1.1) hK (fun n => ?_) ?_
    · filter_upwards [hb] with ω h
      have h0' : 0 ≤ K ω := (abs_nonneg _).trans (h 0 zero_le)
      rcases loc_cases (σ n) X (ρ ω) ω with h1 | h1
      · rw [h1, norm_zero]; exact h0'
      · rw [h1]; exact h _ (untopA_min_le _ _)
    · filter_upwards [hσ.tendsto_top] with ω hω
      exact tendsto_const_nhds.congr' ((loc_tendsto hω X (ρ ω)).mono fun n hn => hn.symm)
  simp only [hz] at hl
  exact (tendsto_nhds_unique tendsto_const_nhds hl).symm

theorem ofReal_integral_le {g : Ω → ℝ} (hg : Integrable g P) :
    ENNReal.ofReal (∫ ω, g ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
  have h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hg.2.ne (lintegral_mono fun ω => Real.ofReal_le_enorm _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
  rw [ENNReal.ofReal_toReal h]

theorem first_mono {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {l l' : ℝ} (h : l ≤ l') (ω : Ω) :
    first Y τ l ω ≤ first Y τ l' ω := by
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨τ ω, Or.inr rfl⟩ ?_
  rintro r (⟨h1, h2⟩ | h1)
  · exact Or.inl ⟨h1, h.trans_lt h2⟩
  · exact Or.inr h1

/-- If the path never exceeds `l` before `τ`, the first passage is `τ`. -/
theorem first_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {l : ℝ} {ω : Ω} (h : ∀ t ≤ τ ω, Y t ω ≤ l) :
    first Y τ l ω = τ ω := by
  refine le_antisymm (first_le ω) (not_lt.1 fun h1 => ?_)
  rcases first_lt_iff.1 h1 with ⟨q, -, h2, h3⟩ | h2
  · exact absurd (h q h2.le) (not_le.2 h3)
  · exact lt_irrefl _ h2

/-- What is used of the bracket `a` of `N`: `N² - ∫ a` is a local martingale. -/
structure Brk (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : ℝ≥0 → Ω → ℝ) (a : ℝ≥0 → Ω → ℝ≥0∞) : Prop where
  mart : IsContLocalMart ℱ P N
  zero : ∀ᵐ ω ∂P, N 0 ω = 0
  sq : ∃ f : ℝ≥0 → Ω → ℝ, IsContLocalMart ℱ P (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) ∧
    ∀ᵐ ω ∂P, ∀ t, timeLInt t (fun r => a r ω) < ⊤ →
      timeInt t (fun r => f r ω) = (timeLInt t fun r => a r ω).toReal
  meas : Measurable (Function.uncurry a)
  adap : ∀ s, Measurable[ℱ s] fun ω => timeLInt s fun r => a r ω

theorem Brk.neg {N : ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → Ω → ℝ≥0∞} (B : Brk ℱ P N a) :
    Brk ℱ P (fun t ω => -N t ω) a where
  mart := contLocalMart_neg B.mart
  zero := by filter_upwards [B.zero] with ω h; rw [h, neg_zero]
  sq := by
    obtain ⟨f, h1, h2⟩ := B.sq
    refine ⟨f, ?_, h2⟩
    simpa only [neg_sq] using h1
  meas := B.meas
  adap := B.adap

variable {N : ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → Ω → ℝ≥0∞} {τ : Ω → ℝ≥0} {T : ℝ≥0}

/-- The good lambda inequality on the paths that stay above `-j`. -/
theorem good_lam_aux [IsProbabilityMeasure P] (B : Brk ℱ P N a) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T)
    {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) {l : ℝ} (hl : 0 < l) (j : ℕ) :
    ENNReal.ofReal (l ^ 2) * P {ω | (∃ t ≤ τ ω, 2 * l < N t ω) ∧ timeLInt (τ ω) (fun r => a r ω) < m ∧
        ∀ t ≤ τ ω, -N t ω ≤ j}
      ≤ m * P {ω | ∃ t ≤ τ ω, l < N t ω} := by
  obtain ⟨f, hB, hfa⟩ := B.sq
  obtain ⟨Y, hY, hYe⟩ := exists_adapted B.mart
  set κ₀ : Ω → ℝ≥0 := fun ω => min (τ ω) (hit (fun r => a r ω / m) T) with hκ₀
  have hκ₀o : IsOpt ℱ κ₀ := isOpt_min hτ (isOpt_hit B.adap hm T)
  set κ : Ω → ℝ≥0 := first (fun t ω => -Y t ω) κ₀ j with hκ
  have hκo : IsOpt ℱ κ := first_opt (fun t => (hY t).neg) hκ₀o
  set ρa : Ω → ℝ≥0 := first Y κ l with hρa
  set ρb : Ω → ℝ≥0 := first Y κ (2 * l) with hρb
  have hao : IsOpt ℱ ρa := first_opt hY hκo
  have hbo : IsOpt ℱ ρb := first_opt hY hκo
  have hκκ : ∀ ω, κ ω ≤ κ₀ ω := fun ω => first_le ω
  have hκT : ∀ ω, κ ω ≤ T := fun ω => (hκκ ω).trans ((min_le_left _ _).trans (hT ω))
  have hab : ∀ ω, ρa ω ≤ ρb ω := fun ω => first_mono (by linarith) ω
  have hbκ : ∀ ω, ρb ω ≤ κ ω := fun ω => first_le ω
  have hAm : ∀ ω, ∀ s ≤ κ ω, timeLInt s (fun r => a r ω) ≤ m := fun ω s hs =>
    (timeLInt_mono_time (hs.trans ((hκκ ω).trans (min_le_right _ _)))).trans (timeLInt_hit_div_le hm hm' _ T)
  -- the bounds up to the second passage
  have hup : ∀ᵐ ω ∂P, ∀ s ≤ ρb ω, |N s ω| ≤ 2 * l + j := by
    filter_upwards [hYe, B.mart.1, B.zero] with ω h1 h2 h3 s hs
    have h4 : N s ω ≤ 2 * l := le_at_first h2 h1 (by rw [h3]; positivity) hs
    have h5 : -N s ω ≤ j := le_at_first (X := fun t ω => -N t ω) (Y := fun t ω => -Y t ω) h2.neg
      (fun t => by rw [h1]) (by rw [h3]; simp) (hs.trans (hbκ ω))
    have h6 : (0 : ℝ) ≤ j := j.cast_nonneg
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsq : ∀ᵐ ω ∂P, ∀ s ≤ ρb ω, |N s ω ^ 2 - timeInt s fun r => f r ω| ≤ (2 * l + j) ^ 2 + m.toReal := by
    filter_upwards [hup, hfa] with ω h1 h2 s hs
    have h3 := hAm ω s (hs.trans (hbκ ω))
    rw [h2 s (h3.trans_lt hm'.lt_top)]
    have h4 := ENNReal.toReal_mono hm' h3
    have h5 : N s ω ^ 2 ≤ (2 * l + j) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 s hs) 2
    have h6 : 0 ≤ (timeLInt s fun r => a r ω).toReal := ENNReal.toReal_nonneg
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (N s ω)], by linarith⟩
  have h00 : ∀ᵐ ω ∂P, N 0 ω ^ 2 - timeInt 0 (fun r => f r ω) = 0 := by
    filter_upwards [B.zero] with ω hω
    rw [hω, timeInt_zero]; norm_num
  have hbT : ∀ ω, ρb ω ≤ T := fun ω => (hbκ ω).trans (hκT ω)
  have haT : ∀ ω, ρa ω ≤ T := fun ω => (hab ω).trans (hbT ω)
  have i1 := bdd_opt B.mart B.zero hbo hbT (integrable_const _) hup
  have i2 := bdd_opt B.mart B.zero hao haT (integrable_const _)
    (by filter_upwards [hup] with ω h s hs using h s (hs.trans (hab ω)))
  have i3 := bdd_opt hB h00 hbo hbT (integrable_const _) hsq
  have i4 := bdd_opt hB h00 hao haT (integrable_const _)
    (by filter_upwards [hsq] with ω h s hs using h s (hs.trans (hab ω)))
  -- the integrated bracket at the two passages
  set Ab : Ω → ℝ≥0∞ := fun ω => timeLInt (ρb ω) fun r => a r ω with hAb
  set Aa : Ω → ℝ≥0∞ := fun ω => timeLInt (ρa ω) fun r => a r ω with hAa
  have hAbm : Measurable Ab := measurable_timeLInt_at B.meas hbo.measurable
  have hAam : Measurable Aa := measurable_timeLInt_at B.meas hao.measurable
  have hAb1 : ∀ ω, Ab ω ≤ m := fun ω => hAm ω _ (hbκ ω)
  have hAa1 : ∀ ω, Aa ω ≤ m := fun ω => hAm ω _ ((hab ω).trans (hbκ ω))
  have int_of : ∀ A : Ω → ℝ≥0∞, Measurable A → (∀ ω, A ω ≤ m) → Integrable (fun ω => (A ω).toReal) P := by
    intro A h1 h2
    refine Integrable.of_bound h1.ennreal_toReal.aestronglyMeasurable m.toReal (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hm' (h2 ω)
  have iAb := int_of Ab hAbm hAb1
  have iAa := int_of Aa hAam hAa1
  set d : Ω → ℝ := fun ω => (N (ρb ω) ω - l) ^ 2 - (N (ρa ω) ω - l) ^ 2 with hd
  have hdA : ∀ᵐ ω ∂P, d ω = ((N (ρb ω) ω ^ 2 - timeInt (ρb ω) fun r => f r ω)
      - (N (ρa ω) ω ^ 2 - timeInt (ρa ω) fun r => f r ω)) + ((Ab ω).toReal - (Aa ω).toReal)
      - 2 * l * (N (ρb ω) ω - N (ρa ω) ω) := by
    filter_upwards [hfa] with ω h1
    rw [h1 _ ((hAb1 ω).trans_lt hm'.lt_top), h1 _ ((hAa1 ω).trans_lt hm'.lt_top)]
    simp only [hd, hAb, hAa]
    ring
  have hi1 := i3.1.sub i4.1
  have hi2 := iAb.sub iAa
  have hi3 := (i1.1.sub i2.1).const_mul (2 * l)
  have hdi : Integrable d P := ((hi1.add hi2).sub hi3).congr (by
    filter_upwards [hdA] with ω h; rw [h]; rfl)
  have hdint : ∫ ω, d ω ∂P = ∫ ω, ((Ab ω).toReal - (Aa ω).toReal) ∂P := by
    rw [integral_congr_ae hdA]
    have e1 := integral_sub (hi1.add hi2) hi3
    have e2 := integral_add hi1 hi2
    have e3 := integral_sub i3.1 i4.1
    have e4 := integral_sub i1.1 i2.1
    have e5 := integral_const_mul (μ := P) (2 * l) (fun ω => N (ρb ω) ω - N (ρa ω) ω)
    simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4 e5 ⊢
    rw [e1, e2, e3, e5, e4, i1.2, i2.2, i3.2, i4.2]
    ring
  -- the value at the first passage
  have hval : ∀ᵐ ω ∂P, ρa ω < κ ω → N (ρa ω) ω = l := by
    filter_upwards [hYe, B.mart.1, B.zero] with ω h1 h2 h3 h4
    refine le_antisymm (le_at_first h2 h1 (by rw [h3]; exact hl.le) le_rfl) ?_
    rcases first_lt_iff.1 h4 with ⟨q, -, h5, h6⟩ | h5
    · exact ge_at_first h2 h1 h5.le (by rw [← h1]; exact h6)
    · exact absurd h5 (lt_irrefl _)
  have hstay : ∀ ω, ¬ ρa ω < κ ω → ρb ω = ρa ω := fun ω h =>
    le_antisymm ((hbκ ω).trans (not_lt.1 h)) (hab ω)
  have hd0 : 0 ≤ᵐ[P] d := by
    filter_upwards [hval] with ω h
    by_cases h1 : ρa ω < κ ω
    · simp only [Pi.zero_apply, hd, h h1, sub_self]; nlinarith [sq_nonneg (N (ρb ω) ω - l)]
    · simp only [Pi.zero_apply, hd, hstay ω h1, sub_self, le_refl]
  have hlow : ∀ᵐ ω ∂P, ((∃ t ≤ τ ω, 2 * l < N t ω) ∧ timeLInt (τ ω) (fun r => a r ω) < m ∧
      ∀ t ≤ τ ω, -N t ω ≤ j) → ENNReal.ofReal (l ^ 2) ≤ ENNReal.ofReal (d ω) := by
    filter_upwards [hval, hYe, B.mart.1, B.zero] with ω h1 h2 h3 h0
    rintro ⟨⟨t, ht, h4⟩, h5, h6⟩
    have h7 : κ₀ ω = τ ω := min_eq_left (le_hit hm hm' (hT ω) h5)
    have h8 : κ ω = τ ω := by
      rw [hκ, first_eq, h7]
      intro s hs
      rw [h2]
      exact h6 s (by rwa [h7] at hs)
    have h9 : t ≤ κ ω := by rw [h8]; exact ht
    have h10 : ρa ω < κ ω := by
      by_contra h11
      have h12 : t ≤ ρa ω := h9.trans (not_lt.1 h11)
      have h13 : N t ω ≤ l := le_at_first h3 h2 (by rw [h0]; exact hl.le) h12
      linarith
    have h14 : 2 * l ≤ N (ρb ω) ω := ge_at_first h3 h2 h9 h4
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hd, h1 h10, sub_self]
    nlinarith
  have hhigh : ∀ᵐ ω ∂P, ENNReal.ofReal ((Ab ω).toReal - (Aa ω).toReal)
      ≤ {ω | ρa ω < κ ω}.indicator (fun _ => m) ω := by
    refine ae_of_all _ fun ω => ?_
    by_cases h1 : ρa ω < κ ω
    · rw [indicator_of_mem (show ω ∈ {ω | ρa ω < κ ω} from h1)]
      calc ENNReal.ofReal ((Ab ω).toReal - (Aa ω).toReal) ≤ ENNReal.ofReal (Ab ω).toReal :=
            ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)
        _ ≤ m := ENNReal.ofReal_toReal_le.trans (hAb1 ω)
    · simp only [hAb, hAa, hstay ω h1, sub_self, ENNReal.ofReal_zero]
      exact zero_le
  have hsub : ∀ᵐ ω ∂P, ρa ω < κ ω → ∃ t ≤ τ ω, l < N t ω := by
    filter_upwards [hYe] with ω h1 h2
    rcases first_lt_iff.1 h2 with ⟨q, -, h3, h4⟩ | h3
    · exact ⟨q, h3.le.trans ((hκκ ω).trans (min_le_left _ _)), by rw [← h1]; exact h4⟩
    · exact absurd h3 (lt_irrefl _)
  calc _ ≤ ENNReal.ofReal (l ^ 2) * P {ω | ENNReal.ofReal (l ^ 2) ≤ ENNReal.ofReal (d ω)} := by
        gcongr 1
        refine measure_mono_ae ?_
        filter_upwards [hlow] with ω hω using hω
    _ ≤ ∫⁻ ω, ENNReal.ofReal (d ω) ∂P := mul_meas_ge_le_lintegral₀ hdi.1.aemeasurable.ennreal_ofReal _
    _ = ENNReal.ofReal (∫ ω, ((Ab ω).toReal - (Aa ω).toReal) ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hdi hd0, hdint]
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((Ab ω).toReal - (Aa ω).toReal) ∂P := ofReal_integral_le hi2
    _ ≤ ∫⁻ ω, {ω | ρa ω < κ ω}.indicator (fun _ => m) ω ∂P := lintegral_mono_ae hhigh
    _ = m * P {ω | ρa ω < κ ω} := by
        rw [lintegral_indicator (measurableSet_lt hao.measurable hκo.measurable), setLIntegral_const]
    _ ≤ _ := by
        gcongr 1
        refine measure_mono_ae ?_
        filter_upwards [hsub] with ω hω using hω

/-- **The good lambda inequality.** -/
theorem good_lam [IsProbabilityMeasure P] (B : Brk ℱ P N a) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T)
    {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (l ^ 2) * P {ω | (∃ t ≤ τ ω, 2 * l < N t ω) ∧ timeLInt (τ ω) (fun r => a r ω) < m}
      ≤ m * P {ω | ∃ t ≤ τ ω, l < N t ω} := by
  set E : ℕ → Set Ω := fun j => {ω | (∃ t ≤ τ ω, 2 * l < N t ω) ∧ timeLInt (τ ω) (fun r => a r ω) < m ∧
        ∀ t ≤ τ ω, -N t ω ≤ j} with hE
  have hmono : Monotone E := fun i j hij ω h => ⟨h.1, h.2.1, fun t ht =>
    (h.2.2 t ht).trans (by exact_mod_cast hij)⟩
  have h1 : P {ω | (∃ t ≤ τ ω, 2 * l < N t ω) ∧ timeLInt (τ ω) (fun r => a r ω) < m} ≤ P (⋃ j, E j) := by
    refine measure_mono_ae ?_
    filter_upwards [B.mart.1] with ω hc h
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := τ ω)).exists_bound_of_continuousOn
      hc.continuousOn
    obtain ⟨j, hj⟩ := exists_nat_ge C
    refine mem_iUnion.2 ⟨j, h.1, h.2, fun t ht => ?_⟩
    exact ((neg_le_abs _).trans (hC t ⟨zero_le, ht⟩)).trans hj
  refine (mul_le_mul_right h1 _).trans ?_
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun j => good_lam_aux B hτ hT hm hm' hl j

/-! ### From the good lambda inequality to moments -/

theorem ofReal_rpow_four {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal (x ^ (4 : ℝ)) = ENNReal.ofReal x ^ 4 := by
  rw [← ENNReal.ofReal_pow hx]
  congr 1
  exact_mod_cast Real.rpow_natCast x 4

/-- The fourth moment of the positive part of the supremum, cut off at the level `K`. -/
theorem bdg_cut [IsProbabilityMeasure P] (B : Brk ℱ P N a) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T)
    (hA : ∫⁻ ω, (timeLInt (τ ω) fun r => a r ω) ^ 2 ∂P ≠ ⊤) (K : ℕ) :
    ∫⁻ ω, min (supTo N τ ω) K ^ 4 ∂P ≤ 2 ^ 15 * ∫⁻ ω, (timeLInt (τ ω) fun r => a r ω) ^ 2 ∂P := by
  set A : Ω → ℝ≥0∞ := fun ω => timeLInt (τ ω) fun r => a r ω with hAdef
  have hAm : Measurable A := measurable_timeLInt_at B.meas hτ.measurable
  have hAf : ∀ᵐ ω ∂P, A ω < ⊤ := by
    filter_upwards [ae_lt_top (hAm.pow_const 2) hA] with ω h
    exact lt_top_iff_ne_top.2 fun h1 => by simp [h1] at h
  set S := supTo N τ with hS
  have hSm : AEMeasurable S P := mart_supTo B.mart hτ hT
  set F : Ω → ℝ := fun ω => (min (S ω) K).toReal with hF
  have hfin : ∀ ω, min (S ω) (K : ℝ≥0∞) ≠ ⊤ := fun ω => ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hFe : ∀ ω, ENNReal.ofReal (F ω) = min (S ω) K := fun ω => ENNReal.ofReal_toReal (hfin ω)
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => ENNReal.toReal_nonneg
  have hFm : AEMeasurable F P := (hSm.min aemeasurable_const).ennreal_toReal
  set G : Ω → ℝ := fun ω => √(32 * (A ω).toReal) with hG
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => Real.sqrt_nonneg _
  have hGm : Measurable G := (hAm.ennreal_toReal.const_mul 32).sqrt
  -- the layers
  have hlt : ∀ (t : ℝ) (_ : 0 ≤ t) (ω : Ω), t < F ω ↔ ENNReal.ofReal t < S ω ∧ t < K := by
    intro t ht ω
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, hFe, lt_min_iff]
    refine and_congr_right fun _ => ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  have hlay : ∀ t ∈ Ioi (0 : ℝ), P {ω | t < F ω / 2} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1))
      ≤ 32⁻¹ * (P {ω | t < F ω} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1)))
        + P {ω | t ≤ G ω} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1)) := by
    intro t ht
    have ht : 0 < t := ht
    rw [← mul_assoc, ← add_mul]
    gcongr
    rcases le_or_gt (K : ℝ) (2 * t) with h1 | h1
    · have : {ω | t < F ω / 2} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_contra h2
        have h3 := ((hlt (2 * t) (by positivity) ω).1 (by linarith)).2
        linarith
      rw [this, measure_empty]
      exact zero_le
    set m : ℝ≥0∞ := ENNReal.ofReal (t ^ 2 / 32) with hm
    have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hg := good_lam B hτ hT hm0 ENNReal.ofReal_ne_top ht
    have ht2 : ENNReal.ofReal (t ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hm1 : m = ENNReal.ofReal (t ^ 2) * 32⁻¹ := by
      rw [hm, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hm1, mul_assoc] at hg
    have hg := (ENNReal.mul_le_mul_iff_right ht2 ENNReal.ofReal_ne_top).1 hg
    rw [← hm1] at hg
    have h2 : P {ω | t < F ω / 2} ≤ P ({ω | (∃ s ≤ τ ω, 2 * t < N s ω) ∧ timeLInt (τ ω) (fun r => a r ω) < m}
        ∪ {ω | t ≤ G ω}) := by
      refine measure_mono_ae ?_
      filter_upwards [hAf] with ω h3 h4
      have h5 := ((hlt (2 * t) (by positivity) ω).1 (by linarith [show t < F ω / 2 from h4])).1
      obtain ⟨s, hs, h6⟩ := exists_of_lt_supTo h5
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h6
      rcases lt_or_ge (A ω) m with h7 | h7
      · exact Or.inl ⟨⟨s, hs, h6⟩, h7⟩
      · refine Or.inr (Real.le_sqrt_of_sq_le ?_)
        have h8 := (ENNReal.ofReal_le_iff_le_toReal h3.ne).1 h7
        linarith
    have h9 : P {ω | ∃ s ≤ τ ω, t < N s ω} ≤ P {ω | t < F ω} := by
      refine measure_mono_ae ?_
      filter_upwards [B.mart.1] with ω hc
      rintro ⟨s, hs, h10⟩
      refine (hlt t ht.le ω).2 ⟨lt_of_lt_of_le ?_ (le_supTo hc hs), by linarith⟩
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).2 h10
    refine h2.trans ((measure_union_le _ _).trans (add_le_add (hg.trans ?_) le_rfl))
    gcongr
  -- integration over the layers
  have e1 := lintegral_rpow_eq_lintegral_meas_lt_mul P (f := fun ω => F ω / 2)
    (ae_of_all _ fun ω => div_nonneg (hF0 ω) (by norm_num)) (hFm.div_const 2) (p := 4) (by norm_num)
  have e2 := lintegral_rpow_eq_lintegral_meas_lt_mul P (f := F) (ae_of_all _ hF0) hFm (p := 4) (by norm_num)
  have e3 := lintegral_rpow_eq_lintegral_meas_le_mul P (f := G) (ae_of_all _ hG0) hGm.aemeasurable (p := 4)
    (by norm_num)
  have hmF : Measurable fun t : ℝ => P {ω | t < F ω} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1)) := by
    refine Measurable.mul (Antitone.measurable fun s t hst => measure_mono fun ω h => ?_) (by fun_prop)
    exact lt_of_le_of_lt hst h
  have h1 : ∫⁻ ω, ENNReal.ofReal ((F ω / 2) ^ (4 : ℝ)) ∂P
      ≤ 32⁻¹ * ∫⁻ ω, ENNReal.ofReal (F ω ^ (4 : ℝ)) ∂P + ∫⁻ ω, ENNReal.ofReal (G ω ^ (4 : ℝ)) ∂P := by
    rw [e1, e2, e3]
    calc _ ≤ ENNReal.ofReal 4 * ∫⁻ t in Ioi (0 : ℝ),
            (32⁻¹ * (P {ω | t < F ω} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1)))
              + P {ω | t ≤ G ω} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1))) := by
          gcongr 1
          exact setLIntegral_mono' measurableSet_Ioi hlay
      _ = _ := by
          rw [lintegral_add_left (hmF.const_mul _), lintegral_const_mul _ hmF, mul_add]
          ring
  have hG4 : ∫⁻ ω, ENNReal.ofReal (G ω ^ (4 : ℝ)) ∂P = 1024 * ∫⁻ ω, A ω ^ 2 ∂P := by
    rw [← lintegral_const_mul _ (hAm.pow_const 2)]
    refine lintegral_congr_ae ?_
    filter_upwards [hAf] with ω h
    rw [ofReal_rpow_four (hG0 ω), ← ENNReal.ofReal_pow (hG0 ω)]
    have h2 : G ω ^ 4 = 1024 * (A ω).toReal ^ 2 := by
      have h3 : G ω ^ 2 = 32 * (A ω).toReal := Real.sq_sqrt (by positivity)
      calc G ω ^ 4 = (G ω ^ 2) ^ 2 := by ring
        _ = _ := by rw [h3]; ring
    rw [h2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne]
    norm_num
  set I : ℝ≥0∞ := ∫⁻ ω, min (S ω) K ^ 4 ∂P with hI
  have hF4 : ∫⁻ ω, ENNReal.ofReal (F ω ^ (4 : ℝ)) ∂P = I := by
    refine lintegral_congr fun ω => ?_
    rw [ofReal_rpow_four (hF0 ω), hFe]
  have hF2 : ∫⁻ ω, ENNReal.ofReal ((F ω / 2) ^ (4 : ℝ)) ∂P = 16⁻¹ * I := by
    rw [← hF4, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun ω => ?_
    rw [ofReal_rpow_four (div_nonneg (hF0 ω) (by norm_num)), ofReal_rpow_four (hF0 ω),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow]
    norm_num
  rw [hF4, hF2, hG4] at h1
  have hIt : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (K : ℝ≥0∞) ^ 4) (by finiteness) ?_
    calc I ≤ ∫⁻ _, (K : ℝ≥0∞) ^ 4 ∂P := lintegral_mono fun ω => by gcongr; exact min_le_right _ _
      _ = _ := by simp
  have h16 : (16⁻¹ : ℝ≥0∞) = 32⁻¹ + 32⁻¹ := by
    rw [← two_mul, show (32 : ℝ≥0∞) = 2 * 16 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [h16, add_mul] at h1
  have h2 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp) hIt)).1 h1
  calc I = 32 * (32⁻¹ * I) := by rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 32 * (1024 * ∫⁻ ω, A ω ^ 2 ∂P) := by gcongr
    _ = _ := by rw [← mul_assoc]; norm_num; rfl

theorem bdg_pos [IsProbabilityMeasure P] (B : Brk ℱ P N a) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T) :
    ∫⁻ ω, supTo N τ ω ^ 4 ∂P ≤ 2 ^ 15 * ∫⁻ ω, (timeLInt (τ ω) fun r => a r ω) ^ 2 ∂P := by
  rcases eq_or_ne (∫⁻ ω, (timeLInt (τ ω) fun r => a r ω) ^ 2 ∂P) ⊤ with hA | hA
  · rw [hA, ENNReal.mul_top (by simp)]; exact le_top
  have hSm : AEMeasurable (supTo N τ) P := mart_supTo B.mart hτ hT
  have h1 : ∀ x : ℝ≥0∞, Tendsto (fun K : ℕ => min x K ^ 4) atTop (𝓝 (x ^ 4)) := fun x => by
    have h2 : Tendsto (fun K : ℕ => min x (K : ℝ≥0∞)) atTop (𝓝 (min x ⊤)) :=
      tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
    rw [min_top_right] at h2
    exact ((ENNReal.continuous_pow 4).tendsto x).comp h2
  calc ∫⁻ ω, supTo N τ ω ^ 4 ∂P = ∫⁻ ω, liminf (fun K : ℕ => min (supTo N τ ω) K ^ 4) atTop ∂P :=
        lintegral_congr fun ω => (h1 _).liminf_eq.symm
    _ ≤ liminf (fun K : ℕ => ∫⁻ ω, min (supTo N τ ω) K ^ 4 ∂P) atTop :=
        lintegral_liminf_le' fun K => (hSm.min aemeasurable_const).pow_const 4
    _ ≤ _ := (liminf_le_liminf (Eventually.of_forall fun K => bdg_cut B hτ hT hA K)).trans (by simp)

/-- The supremum of the absolute value. -/
noncomputable def absSup (N : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  max (supTo N τ ω) (supTo (fun t ω => -N t ω) τ ω)

theorem le_absSup {ω : Ω} (hc : Continuous fun t => N t ω) {t : ℝ≥0} (ht : t ≤ τ ω) : ‖N t ω‖ₑ ≤ absSup N τ ω := by
  rw [Real.enorm_eq_ofReal_abs]
  rcases le_total 0 (N t ω) with h | h
  · rw [abs_of_nonneg h]; exact (le_supTo hc ht).trans (le_max_left _ _)
  · rw [abs_of_nonpos h]
    exact (le_supTo (X := fun t ω => -N t ω) hc.neg ht).trans (le_max_right _ _)

theorem aemeas_absSup [IsProbabilityMeasure P] (B : Brk ℱ P N a) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T) :
    AEMeasurable (absSup N τ) P :=
  (mart_supTo B.mart hτ hT).max (mart_supTo B.neg.mart hτ hT)

/-- **Fourth moments of the supremum.** -/
theorem bdg_four [IsProbabilityMeasure P] (B : Brk ℱ P N a) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T) :
    ∫⁻ ω, absSup N τ ω ^ 4 ∂P ≤ 2 ^ 16 * ∫⁻ ω, (timeLInt (τ ω) fun r => a r ω) ^ 2 ∂P := by
  have h1 : ∀ x y : ℝ≥0∞, max x y ^ 4 ≤ x ^ 4 + y ^ 4 := fun x y => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  calc ∫⁻ ω, absSup N τ ω ^ 4 ∂P
      ≤ ∫⁻ ω, (supTo N τ ω ^ 4 + supTo (fun t ω => -N t ω) τ ω ^ 4) ∂P := lintegral_mono fun ω => h1 _ _
    _ = ∫⁻ ω, supTo N τ ω ^ 4 ∂P + ∫⁻ ω, supTo (fun t ω => -N t ω) τ ω ^ 4 ∂P :=
        lintegral_add_left' ((mart_supTo B.mart hτ hT).pow_const 4) _
    _ ≤ _ := (add_le_add (bdg_pos B hτ hT) (bdg_pos B.neg hτ hT)).trans (le_of_eq (by ring))

end NoFeller.Exa
