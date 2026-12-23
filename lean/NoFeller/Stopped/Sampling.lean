-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Stochastic

@[expose] public section

/-!
# Section 6: optional sampling for the tested noise

`N` is a continuous local martingale from zero with bracket `∫ f`, where `f ≥ 0` has finite expected
integral on bounded time intervals. Then `E N(t)² ≤ E ∫₀ᵗ f` and `E N(ρ) = 0` at bounded stopping times.
-/

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {N f : ℝ≥0 → Ω → ℝ}

/-! ### Limits under a second moment bound -/

theorem le_min_add_sq_div (x R : ℝ≥0∞) (hR : R ≠ 0) (hR' : R ≠ ⊤) : x ≤ min x R + x ^ 2 / R := by
  rcases le_total x R with h | h
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    rw [ENNReal.le_div_iff_mul_le (Or.inl hR) (Or.inl hR'), sq]
    gcongr

theorem lintegral_sq_le_of_tendsto {g : Ω → ℝ} {F : ℕ → Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P) {K : ℝ≥0∞} (hK : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ^ 2 ∂P ≤ K)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (g ω))) : ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P ≤ K := by
  have h1 : ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ∫⁻ ω, liminf (fun n => ‖F n ω‖ₑ ^ 2) atTop ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hl] with ω hω
    exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hω.enorm).liminf_eq.symm
  rw [h1]
  refine (lintegral_liminf_le' fun n => (hF n).enorm.pow_const 2).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall hK)).trans (by simp)

theorem tendsto_integral_of_sq_bound [IsProbabilityMeasure P] {g : Ω → ℝ} {F : ℕ → Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P) {K : ℝ≥0∞} (hKt : K < ⊤)
    (hK : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ^ 2 ∂P ≤ K)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hg : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae _ hF hl
  have hgK := lintegral_sq_le_of_tendsto hF hK hl
  have hint : ∀ G : Ω → ℝ, AEStronglyMeasurable G P → ∫⁻ ω, ‖G ω‖ₑ ^ 2 ∂P ≤ K →
      Integrable G P := by
    intro G hG hGK
    refine ⟨hG, ?_⟩
    have : ∫⁻ ω, ‖G ω‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖G ω‖ₑ ^ 2) ∂P := by
      refine lintegral_mono fun ω => (le_min_add_sq_div _ 1 one_ne_zero ENNReal.one_ne_top).trans ?_
      rw [div_one]
      gcongr
      exact min_le_right _ _
    refine lt_of_le_of_lt this ?_
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hGK.trans_lt hKt⟩
  refine ⟨hint g hg hgK, tendsto_integral_of_L1 g hg
    (Eventually.of_forall fun n => hint _ (hF n) (hK n)) ?_⟩
  -- the difference has a second moment bound as well
  have hd : ∀ n, ∫⁻ ω, ‖F n ω - g ω‖ₑ ^ 2 ∂P ≤ 4 * K := by
    intro n
    calc ∫⁻ ω, ‖F n ω - g ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, (2 * ‖F n ω‖ₑ ^ 2 + 2 * ‖g ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          have h1 : ‖F n ω - g ω‖ₑ ≤ ‖F n ω‖ₑ + ‖g ω‖ₑ := enorm_sub_le
          have h2 : (‖F n ω‖₊ + ‖g ω‖₊) ^ 2 ≤ 2 * ‖F n ω‖₊ ^ 2 + 2 * ‖g ω‖₊ ^ 2 := by
            rw [← mul_add]; exact add_sq_le
          refine (pow_le_pow_left' h1 2).trans ?_
          simp only [enorm_eq_nnnorm]
          exact_mod_cast h2
      _ = 2 * ∫⁻ ω, ‖F n ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left' (((hF n).enorm.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * K + 2 * K := by gcongr; exact hK n
      _ = 4 * K := by ring
  have h4K : 4 * K ≠ ⊤ := ENNReal.mul_ne_top (by simp) hKt.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hR : Tendsto (fun R : ℕ => 4 * K / (R : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr h4K)
  obtain ⟨R, hRε, hR0⟩ := ((hR.eventually (ge_mem_nhds hε2)).and (eventually_gt_atTop 0)).exists
  have hmin : Tendsto (fun n => ∫⁻ ω, min ‖F n ω - g ω‖ₑ (R : ℝ≥0∞) ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := P)
      (F := fun n ω => min ‖F n ω - g ω‖ₑ (R : ℝ≥0∞)) (f := fun _ => 0) (fun _ => (R : ℝ≥0∞))
      (fun n => (((hF n).sub hg).enorm).min aemeasurable_const)
      (fun n => ae_of_all _ fun ω => min_le_right _ _) (by simp) ?_
    · simpa using this
    · filter_upwards [hl] with ω hω
      have h1 : Tendsto (fun n => ‖F n ω - g ω‖ₑ) atTop (𝓝 0) := by
        simpa using (hω.sub_const (g ω)).enorm
      simpa using h1.min (tendsto_const_nhds (x := (R : ℝ≥0∞)))
  filter_upwards [hmin.eventually (ge_mem_nhds hε2)] with n hn
  calc ∫⁻ ω, ‖F n ω - g ω‖ₑ ∂P
      ≤ ∫⁻ ω, (min ‖F n ω - g ω‖ₑ (R : ℝ≥0∞) + ‖F n ω - g ω‖ₑ ^ 2 / R) ∂P :=
        lintegral_mono fun ω => le_min_add_sq_div _ _ (by exact_mod_cast hR0.ne') (by simp)
    _ = ∫⁻ ω, min ‖F n ω - g ω‖ₑ (R : ℝ≥0∞) ∂P + (∫⁻ ω, ‖F n ω - g ω‖ₑ ^ 2 ∂P) / R := by
        have hm : AEMeasurable (fun ω => min ‖F n ω - g ω‖ₑ (R : ℝ≥0∞)) P :=
          (((hF n).sub hg).enorm).min aemeasurable_const
        rw [lintegral_add_left' hm]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (by simp [hR0.ne'])]
    _ ≤ ε / 2 + ε / 2 := by
        exact add_le_add hn ((ENNReal.div_le_div_right (hd n) _).trans hRε)
    _ = ε := ENNReal.add_halves ε

/-! ### Sampling a martingale at times with countable range -/

theorem mart_sample [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) {T : ℝ≥0}
    (hT : ∀ ω, ρ ω ≤ T) (hc : (range ρ).Countable) :
    Integrable (fun ω => Y (ρ ω) ω) P ∧ ∫ ω, Y (ρ ω) ω ∂P = ∫ ω, Y 0 ω ∂P := by
  have hT' : ∀ ω, (ρ ω : WithTop ℝ≥0) ≤ T := fun ω => by exact_mod_cast hT ω
  have hc' : (range fun ω => (ρ ω : WithTop ℝ≥0)).Countable := by
    have : (range fun ω => (ρ ω : WithTop ℝ≥0)) = (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' range ρ := by
      rw [← range_comp]; rfl
    rw [this]; exact hc.image _
  have h := hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hρ hT' hc'
  have e : stoppedValue Y (fun ω => (ρ ω : WithTop ℝ≥0)) = fun ω => Y (ρ ω) ω := by
    ext ω; rfl
  rw [e] at h
  refine ⟨integrable_condExp.congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_condExp (hρ.measurableSpace_le_of_le hT'),
    ← integral_congr_ae (hY.condExp_ae_eq (zero_le (a := T))), integral_condExp (ℱ.le 0)]

/-! ### Approximation of a stopping time from above -/

/-- `ρ` rounded up to a multiple of `1 / (m + 1)`. -/
noncomputable def roundUp (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0 := ⌈((m : ℝ≥0) + 1) * ρ ω⌉₊ / ((m : ℝ≥0) + 1)

theorem roundUp_range (ρ : Ω → ℝ≥0) (m : ℕ) : (range (roundUp ρ m)).Countable := by
  refine (countable_range fun k : ℕ => (k : ℝ≥0) / ((m : ℝ≥0) + 1)).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨_, rfl⟩

theorem le_roundUp (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ρ ω ≤ roundUp ρ m ω := by
  unfold roundUp
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

theorem roundUp_le (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : roundUp ρ m ω ≤ ρ ω + 1 / ((m : ℝ≥0) + 1) := by
  unfold roundUp
  have hm : (m : ℝ≥0) + 1 ≠ 0 := by positivity
  rw [div_le_iff₀ (by positivity), add_mul (ρ ω), one_div, inv_mul_cancel₀ hm, mul_comm (ρ ω)]
  exact (Nat.ceil_lt_add_one zero_le).le

theorem roundUp_le_add_one (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : roundUp ρ m ω ≤ ρ ω + 1 := by
  refine (roundUp_le ρ m ω).trans ?_
  gcongr
  rw [div_le_one (by positivity)]
  exact le_add_self

theorem roundUp_tendsto (ρ : Ω → ℝ≥0) (ω : Ω) :
    Tendsto (fun m => roundUp ρ m ω) atTop (𝓝 (ρ ω)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => le_roundUp ρ m ω) (fun m => roundUp_le ρ m ω)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add (ρ ω)

theorem roundUp_stopping {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) (m : ℕ) :
    IsStoppingTime ℱ fun ω => (roundUp ρ m ω : WithTop ℝ≥0) := by
  intro t
  have hm : (0 : ℝ≥0) < (m : ℝ≥0) + 1 := by positivity
  set s : ℝ≥0 := ⌊((m : ℝ≥0) + 1) * t⌋₊ / ((m : ℝ≥0) + 1) with hs
  have hst : s ≤ t := by
    rw [hs, div_le_iff₀ hm, mul_comm t]
    exact Nat.floor_le zero_le
  have h := ℱ.mono hst _ (hρ s)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, WithTop.coe_le_coe]
  rw [hs, roundUp, div_le_iff₀ hm, le_div_iff₀ hm, mul_comm t, mul_comm (ρ ω), ← Nat.le_floor_iff zero_le,
    Nat.ceil_le]

/-! ### The time integral of the bracket density -/

theorem timeInt_eq_toReal (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f)) (s : ℝ≥0)
    (ω : Ω) : timeInt s (fun r => f r ω) = (timeLInt s fun r => ENNReal.ofReal (f r ω)).toReal := by
  unfold timeInt timeLInt
  refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => hf0 _ _) ?_
  exact (hfm.comp (measurable_real_toNNReal.prodMk measurable_const)).aestronglyMeasurable

theorem timeInt_nonneg (hf0 : ∀ r ω, 0 ≤ f r ω) (s : ℝ≥0) (ω : Ω) :
    0 ≤ timeInt s (fun r => f r ω) :=
  integral_nonneg fun _ => hf0 _ _

theorem timeInt_zero (g : ℝ≥0 → ℝ) : timeInt 0 g = 0 := by simp [timeInt]

theorem measurable_timeLInt (hfm : Measurable (Function.uncurry f)) (s : ℝ≥0) :
    Measurable fun ω => timeLInt s fun r => ENNReal.ofReal (f r ω) := by
  unfold timeLInt
  exact Measurable.lintegral_prod_right'
    (f := fun p : Ω × ℝ => ENNReal.ofReal (f p.2.toNNReal p.1))
    (hfm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal

/-! ### Values of a localized process -/

/-- The process `N` stopped at `σ`, and zero if `σ = 0`. -/
noncomputable abbrev loc (σ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (fun i => {ω | ⊥ < σ ω}.indicator (M i)) σ

theorem untopA_min_le (t : ℝ≥0) (s : WithTop ℝ≥0) : (min (t : WithTop ℝ≥0) s).untopA ≤ t := by
  have h : min (t : WithTop ℝ≥0) s ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  rw [WithTop.untopA_le_iff h]
  exact min_le_left _ _

theorem coe_untopA_min (t : ℝ≥0) (s : WithTop ℝ≥0) :
    (((min (t : WithTop ℝ≥0) s).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) s := by
  have h : min (t : WithTop ℝ≥0) s ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  lift min (t : WithTop ℝ≥0) s to ℝ≥0 using h with u
  rfl

theorem loc_cases (σ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    loc σ M t ω = 0 ∨ loc σ M t ω = M (min (t : WithTop ℝ≥0) (σ ω)).untopA ω := by
  unfold loc stoppedProcess
  by_cases h : ω ∈ {ω | ⊥ < σ ω}
  · exact Or.inr (indicator_of_mem h _)
  · exact Or.inl (indicator_of_notMem h _)

theorem loc_eq (σ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (h : (t : WithTop ℝ≥0) < σ ω) : loc σ M t ω = M t ω := by
  unfold loc
  rw [stoppedProcess_eq_of_le h.le]
  exact indicator_of_mem (show ω ∈ {ω | ⊥ < σ ω} from bot_le.trans_lt h) _

theorem loc_tendsto {σ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} (h : Tendsto (σ · ω) atTop (𝓝 ⊤))
    (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ∀ᶠ n in atTop, loc (σ n) M t ω = M t ω := by
  filter_upwards [h.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
  exact loc_eq _ _ _ _ hn

theorem loc_zero (σ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) (ω : Ω) (h : M 0 ω = 0) :
    loc σ M 0 ω = 0 := by
  rcases loc_cases σ M 0 ω with h1 | h1
  · exact h1
  · have h2 := untopA_min_le 0 (σ ω)
    rw [h1, le_antisymm h2 zero_le, h]

theorem aestronglyMeasurable_at_stop [IsProbabilityMeasure P] (hN : IsContLocalMart ℱ P N)
    {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) {T : ℝ≥0}
    (hT : ∀ ω, ρ ω ≤ T) (hc : (range ρ).Countable) :
    AEStronglyMeasurable (fun ω => N (ρ ω) ω) P := by
  obtain ⟨-, σ, hσ, hM⟩ := hN
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => loc (σ n) N (ρ ω) ω) (fun n => (mart_sample (hM n) hρ hT hc).1.1) ?_
  filter_upwards [hσ.tendsto_top] with ω hω
  exact tendsto_const_nhds.congr' ((loc_tendsto hω N (ρ ω)).mono fun n hn => hn.symm)

/-! ### Second moments -/

theorem second_moment_countable [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f)) {T : ℝ≥0}
    (hfi : ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) (hT : ∀ ω, ρ ω ≤ T)
    (hc : (range ρ).Countable) :
    ∫⁻ ω, ‖N (ρ ω) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P := by
  obtain ⟨-, σ, hσ, hM⟩ := hB
  set M : ℝ≥0 → Ω → ℝ := fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω with hMdef
  set a : Ω → ℝ≥0∞ := fun ω => timeLInt T fun r => ENNReal.ofReal (f r ω) with ha
  have ham : Measurable a := measurable_timeLInt hfm T
  have hat : ∀ᵐ ω ∂P, a ω < ⊤ := ae_lt_top ham hfi.ne
  have hai : Integrable (fun ω => (a ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top ham.aemeasurable hfi.ne
  -- the bracket up to a time before `T`
  have hle : ∀ ω, a ω < ⊤ → ∀ s ≤ T, timeInt s (fun r => f r ω) ≤ (a ω).toReal := by
    intro ω hω s hs
    rw [timeInt_eq_toReal hf0 hfm]
    refine ENNReal.toReal_mono hω.ne (lintegral_mono_set ?_)
    exact Icc_subset_Icc_right (by exact_mod_cast hs)
  have hlow : ∀ ω, a ω < ⊤ → ∀ s ≤ T, 0 ≤ M s ω + (a ω).toReal := by
    intro ω hω s hs
    have := hle ω hω s hs
    simp only [hMdef]
    nlinarith [sq_nonneg (N s ω)]
  have hs : ∀ n, Integrable (fun ω => loc (σ n) M (ρ ω) ω) P ∧
      ∫ ω, loc (σ n) M (ρ ω) ω ∂P = ∫ ω, loc (σ n) M 0 ω ∂P :=
    fun n => mart_sample (hM n) hρ hT hc
  have hz : ∀ n, ∫ ω, loc (σ n) M (ρ ω) ω ∂P = 0 := by
    intro n
    refine (hs n).2.trans ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with ω hω
    exact loc_zero _ _ _ (by simp [hMdef, hω, timeInt_zero])
  have hval : ∀ n, ∫⁻ ω, ENNReal.ofReal (loc (σ n) M (ρ ω) ω + (a ω).toReal) ∂P
      = ∫⁻ ω, a ω ∂P := by
    intro n
    have hadd : Integrable (fun ω => loc (σ n) M (ρ ω) ω + (a ω).toReal) P := (hs n).1.add hai
    rw [← ofReal_integral_eq_lintegral_ofReal hadd, integral_add (hs n).1 hai, hz n,
      zero_add, integral_toReal ham.aemeasurable hat, ENNReal.ofReal_toReal hfi.ne]
    filter_upwards [hat] with ω hω
    rcases loc_cases (σ n) M (ρ ω) ω with h1 | h1
    · simp only [Pi.zero_apply, h1, zero_add]; positivity
    · simp only [Pi.zero_apply, h1]
      exact hlow ω hω _ ((untopA_min_le _ _).trans (hT ω))
  calc ∫⁻ ω, ‖N (ρ ω) ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (loc (σ n) M (ρ ω) ω + (a ω).toReal)) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hat, hσ.tendsto_top] with ω hω hσω
        have hev : ∀ᶠ n in atTop, ENNReal.ofReal (loc (σ n) M (ρ ω) ω + (a ω).toReal)
            = ENNReal.ofReal (M (ρ ω) ω + (a ω).toReal) :=
          (loc_tendsto hσω M (ρ ω)).mono fun n hn => by rw [hn]
        rw [liminf_congr hev, liminf_const, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hle ω hω _ (hT ω)
        simp only [hMdef]
        linarith
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (loc (σ n) M (ρ ω) ω + (a ω).toReal) ∂P) atTop :=
        lintegral_liminf_le' fun n => ((hs n).1.add hai).aemeasurable.ennreal_ofReal
    _ = ∫⁻ ω, a ω ∂P := by simp only [hval, liminf_const]

theorem ae_tendsto_roundUp (hN : IsContLocalMart ℱ P N) (ρ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun m => N (roundUp ρ m ω) ω) atTop (𝓝 (N (ρ ω) ω)) := by
  filter_upwards [hN.1] with ω hω
  exact (hω.tendsto (ρ ω)).comp (roundUp_tendsto ρ ω)

theorem second_moment_at_stop [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f)) {T : ℝ≥0}
    (hfi : ∫⁻ ω, timeLInt (T + 1) (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) (hT : ∀ ω, ρ ω ≤ T) :
    ∫⁻ ω, ‖N (ρ ω) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, timeLInt (T + 1) (fun r => ENNReal.ofReal (f r ω)) ∂P := by
  have hT' : ∀ m ω, roundUp ρ m ω ≤ T + 1 := fun m ω =>
    (roundUp_le_add_one ρ m ω).trans (by gcongr; exact hT ω)
  exact lintegral_sq_le_of_tendsto
    (fun m => aestronglyMeasurable_at_stop hN (roundUp_stopping hρ m) (hT' m) (roundUp_range ρ m))
    (fun m => second_moment_countable h0 hB hf0 hfm hfi (roundUp_stopping hρ m) (hT' m)
      (roundUp_range ρ m)) (ae_tendsto_roundUp hN ρ)

theorem second_moment_le [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) (t : ℝ≥0) :
    ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, timeLInt t (fun r => ENNReal.ofReal (f r ω)) ∂P := by
  exact second_moment_countable h0 hB hf0 hfm (hfi t) (isStoppingTime_const ℱ t) (fun _ => le_rfl)
    ((countable_singleton t).mono (range_subset_iff.2 fun _ => mem_singleton t))

theorem mean_zero_countable [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f)) {T : ℝ≥0}
    (hfi : ∫⁻ ω, timeLInt (T + 1) (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) (hT : ∀ ω, ρ ω ≤ T)
    (hc : (range ρ).Countable) : ∫ ω, N (ρ ω) ω ∂P = 0 := by
  obtain ⟨σ, hσ, hM⟩ := hN.2
  have hs := fun n => mart_sample (hM n) hρ hT hc
  have hz : ∀ n, ∫ ω, loc (σ n) N (ρ ω) ω ∂P = 0 := by
    intro n
    refine (hs n).2.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [h0] with ω hω
    exact loc_zero _ _ _ hω
  have hb : ∀ n, ∫⁻ ω, ‖loc (σ n) N (ρ ω) ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, timeLInt (T + 1) (fun r => ENNReal.ofReal (f r ω)) ∂P := by
    intro n
    have hst : IsStoppingTime ℱ
        fun ω => (((min (ρ ω : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) := by
      simp only [coe_untopA_min]
      exact hρ.min (hσ.isStoppingTime n)
    refine le_trans (lintegral_mono fun ω => ?_) (second_moment_at_stop h0 hN hB hf0 hfm hfi hst
      fun ω => (untopA_min_le _ _).trans (hT ω))
    rcases loc_cases (σ n) N (ρ ω) ω with h1 | h1
    · simp [h1]
    · rw [h1]
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => loc (σ n) N (ρ ω) ω) atTop (𝓝 (N (ρ ω) ω)) := by
    filter_upwards [hσ.tendsto_top] with ω hω
    exact tendsto_const_nhds.congr' ((loc_tendsto hω N (ρ ω)).mono fun n hn => hn.symm)
  have h := (tendsto_integral_of_sq_bound (fun n => (hs n).1.1) hfi hb hl).2
  simp only [hz] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

theorem mean_zero_at_stop [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => N (ρ ω) ω) P ∧ ∫ ω, N (ρ ω) ω ∂P = 0 := by
  have hT' : ∀ m ω, roundUp ρ m ω ≤ T + 1 := fun m ω =>
    (roundUp_le_add_one ρ m ω).trans (by gcongr; exact hT ω)
  have h := tendsto_integral_of_sq_bound
    (fun m => aestronglyMeasurable_at_stop hN (roundUp_stopping hρ m) (hT' m) (roundUp_range ρ m))
    (hfi (T + 1)) (fun m => second_moment_countable h0 hB hf0 hfm (hfi (T + 1))
      (roundUp_stopping hρ m) (hT' m) (roundUp_range ρ m)) (ae_tendsto_roundUp hN ρ)
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [fun m => mean_zero_countable h0 hN hB hf0 hfm (hfi (T + 1 + 1)) (roundUp_stopping hρ m)
    (hT' m) (roundUp_range ρ m)] at h2
  exact (tendsto_nhds_unique tendsto_const_nhds h2).symm

end NoFeller.Stp
