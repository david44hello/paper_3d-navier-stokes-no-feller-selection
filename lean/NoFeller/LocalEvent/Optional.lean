-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.Sampling
public import NoFeller.Stopped.OptEnergy

@[expose] public section

/-!
# Optional sampling at first passage times

The filtration is neither complete nor right-continuous, so a first passage time `ρ` has only
`{ρ < t} ∈ ℱ_t`. Rounding up strictly gives stopping times with countable range, and optional sampling
passes to the limit for continuous paths.
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- `{ρ < t}` lies in the past of `t`. -/
def IsOpt (ℱ : Filtration ℝ≥0 mΩ) (ρ : Ω → ℝ≥0) : Prop := ∀ t, MeasurableSet[ℱ t] {ω | ρ ω < t}

theorem IsOpt.measurable {ρ : Ω → ℝ≥0} (h : IsOpt ℱ ρ) : Measurable ρ := measurable_of_lt h

theorem isOpt_const (c : ℝ≥0) : IsOpt ℱ fun _ => c := fun t => by
  by_cases h : c < t <;> simp [h]

theorem isOpt_min {ρ τ : Ω → ℝ≥0} (h : IsOpt ℱ ρ) (h' : IsOpt ℱ τ) :
    IsOpt ℱ fun ω => min (ρ ω) (τ ω) := fun t => by
  have : {ω | min (ρ ω) (τ ω) < t} = {ω | ρ ω < t} ∪ {ω | τ ω < t} := by
    ext ω; simp [min_lt_iff]
  rw [this]
  exact (h t).union (h' t)

/-! ### Rounding up strictly -/

/-- `ρ` rounded up strictly to a multiple of `1 / (m + 1)`. -/
noncomputable def up (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0 :=
  ((⌊((m : ℝ≥0) + 1) * ρ ω⌋₊ : ℝ≥0) + 1) / ((m : ℝ≥0) + 1)

theorem up_range (ρ : Ω → ℝ≥0) (m : ℕ) : (range (up ρ m)).Countable := by
  refine (countable_range fun k : ℕ => ((k : ℝ≥0) + 1) / ((m : ℝ≥0) + 1)).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨_, rfl⟩

theorem lt_up (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ρ ω < up ρ m ω := by
  unfold up
  rw [lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

theorem up_le (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : up ρ m ω ≤ ρ ω + 1 / ((m : ℝ≥0) + 1) := by
  unfold up
  have hm : (m : ℝ≥0) + 1 ≠ 0 := by positivity
  rw [div_le_iff₀ (by positivity), add_mul (ρ ω), one_div, inv_mul_cancel₀ hm, mul_comm (ρ ω)]
  gcongr
  exact Nat.floor_le zero_le

theorem up_le_add_one (ρ : Ω → ℝ≥0) (m : ℕ) (ω : Ω) : up ρ m ω ≤ ρ ω + 1 := by
  refine (up_le ρ m ω).trans ?_
  gcongr
  rw [div_le_one (by positivity)]
  exact le_add_self

theorem up_tendsto (ρ : Ω → ℝ≥0) (ω : Ω) : Tendsto (fun m => up ρ m ω) atTop (𝓝 (ρ ω)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => (lt_up ρ m ω).le) (fun m => up_le ρ m ω)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add (ρ ω)

theorem up_stopping {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) (m : ℕ) :
    IsStoppingTime ℱ fun ω => (up ρ m ω : WithTop ℝ≥0) := by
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
  rw [hs, up, div_le_iff₀ hm, lt_div_iff₀ hm, mul_comm t, mul_comm (ρ ω)]
  have e : ((⌊((m : ℝ≥0) + 1) * ρ ω⌋₊ : ℝ≥0) + 1) = ((⌊((m : ℝ≥0) + 1) * ρ ω⌋₊ + 1 : ℕ) : ℝ≥0) := by
    push_cast; rfl
  rw [e, ← Nat.le_floor_iff zero_le, Nat.succ_le_iff, Nat.floor_lt zero_le]

/-! ### Optional sampling -/

/-- Optional sampling for a martingale with continuous paths at a bounded first passage time. -/
theorem mart_sample_opt [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω) {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) {T : ℝ≥0}
    (hT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => Y (ρ ω) ω) P ∧ ∫ ω, Y (ρ ω) ω ∂P = ∫ ω, Y 0 ω ∂P := by
  have hT1 : ∀ m ω, up ρ m ω ≤ T + 1 := fun m ω =>
    (up_le_add_one ρ m ω).trans (by gcongr; exact hT ω)
  have hT' : ∀ m ω, (up ρ m ω : WithTop ℝ≥0) ≤ ((T + 1 : ℝ≥0) : WithTop ℝ≥0) := fun m ω => by
    exact_mod_cast hT1 m ω
  have hst := fun m => up_stopping hρ m
  have hc' : ∀ m, (range fun ω => (up ρ m ω : WithTop ℝ≥0)).Countable := by
    intro m
    have : (range fun ω => (up ρ m ω : WithTop ℝ≥0))
        = (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' range (up ρ m) := by rw [← range_comp]; rfl
    rw [this]; exact (up_range ρ m).image _
  have h1 : ∀ m, (fun ω => Y (up ρ m ω) ω) =ᵐ[P] P[Y (T + 1) | (hst m).measurableSpace] := fun m =>
    hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hst m) (hT' m) (hc' m)
  have hs := fun m => mart_sample hY (hst m) (hT1 m) (up_range ρ m)
  have hl : ∀ᵐ ω ∂P, Tendsto (fun m => Y (up ρ m ω) ω) atTop (𝓝 (Y (ρ ω) ω)) := by
    filter_upwards [hc] with ω hω
    exact (hω.tendsto (ρ ω)).comp (up_tendsto ρ ω)
  have hui : UniformIntegrable (fun m => P[Y (T + 1) | (hst m).measurableSpace]) 1 P :=
    (hY.integrable (T + 1)).uniformIntegrable_condExp fun m =>
      (hst m).measurableSpace_le_of_le (hT' m)
  have hui' : UniformIntegrable (fun m ω => Y (up ρ m ω) ω) 1 P := hui.ae_eq fun m => (h1 m).symm
  have hmeas : ∀ m, AEStronglyMeasurable (fun ω => Y (up ρ m ω) ω) P := fun m => (hs m).1.1
  have hlim : MemLp (fun ω => Y (ρ ω) ω) 1 P := by
    obtain ⟨C, hC⟩ := hui'.2
    refine lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ (aestronglyMeasurable_of_tendsto_ae atTop hmeas hl) hl) ?_
    exact lt_of_le_of_lt (liminf_le_liminf (Eventually.of_forall hC)) (by simp)
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hmeas hlim hui'.1 hl
  have hint : Integrable (fun ω => Y (ρ ω) ω) P := memLp_one_iff_integrable.1 hlim
  refine ⟨hint, ?_⟩
  have h2 : Tendsto (fun m => ∫ ω, Y (up ρ m ω) ω ∂P) atTop (𝓝 (∫ ω, Y (ρ ω) ω ∂P)) := by
    refine tendsto_integral_of_L1 _ hint.1 (Eventually.of_forall fun m => (hs m).1) ?_
    refine hL1.congr fun m => ?_
    rw [eLpNorm_one_eq_lintegral_enorm ((hmeas m).sub hint.1)]
    rfl
  simp only [fun m => (hs m).2] at h2
  exact (tendsto_nhds_unique tendsto_const_nhds h2).symm

/-! ### A lower bound along the path -/

theorem continuous_loc {σ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : Continuous fun t => X t ω) : Continuous fun t => loc σ X t ω := by
  unfold loc stoppedProcess
  by_cases h1 : ω ∈ {ω | ⊥ < σ ω}
  · simp only [indicator_of_mem h1]
    refine h.comp ?_
    rcases eq_or_ne (σ ω) ⊤ with h2 | h2
    · simp only [h2, min_top_right]
      exact continuous_id
    · lift σ ω to ℝ≥0 using h2 with s
      have : (fun t : ℝ≥0 => (min (t : WithTop ℝ≥0) (s : WithTop ℝ≥0)).untopA) = fun t => min t s := by
        funext t
        rw [← WithTop.coe_min]
        rfl
      rw [this]
      exact continuous_id.min continuous_const
  · simp only [indicator_of_notMem h1]
    exact continuous_const

/-- A continuous local martingale `X` from zero that is at least `-K` up to the bounded first passage
time `ρ` has `E X(ρ) ≤ 0`, in the form `E (X(ρ) + K) ≤ E K`. -/
theorem fatou_opt [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMart ℱ P X)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T)
    {K : Ω → ℝ} (hK : Integrable K P) (hlow : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, -K ω ≤ X s ω) :
    ∫⁻ ω, ENNReal.ofReal (X (ρ ω) ω + K ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (K ω) ∂P := by
  obtain ⟨hc, σ, hσ, hM⟩ := hX
  have hs := fun n => mart_sample_opt (hM n)
    (by filter_upwards [hc] with ω hω using continuous_loc hω) hρ hT
  have hz : ∀ n, ∫ ω, loc (σ n) X (ρ ω) ω ∂P = 0 := by
    intro n
    refine (hs n).2.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [h0] with ω hω
    exact loc_zero _ _ _ hω
  have hK0 : 0 ≤ᵐ[P] K := by
    filter_upwards [h0, hlow] with ω h1 h2
    have := h2 0 zero_le
    rw [h1] at this
    simpa using this
  have hval : ∀ n, ∫⁻ ω, ENNReal.ofReal (loc (σ n) X (ρ ω) ω + K ω) ∂P
      = ∫⁻ ω, ENNReal.ofReal (K ω) ∂P := by
    intro n
    have hadd : Integrable (fun ω => loc (σ n) X (ρ ω) ω + K ω) P := (hs n).1.add hK
    rw [← ofReal_integral_eq_lintegral_ofReal hadd, ← ofReal_integral_eq_lintegral_ofReal hK hK0,
      integral_add (hs n).1 hK, hz n, zero_add]
    filter_upwards [hK0, hlow] with ω h1 h2
    rcases loc_cases (σ n) X (ρ ω) ω with h3 | h3
    · simp only [Pi.zero_apply, h3, zero_add]; exact h1
    · simp only [Pi.zero_apply, h3]
      linarith [h2 _ (untopA_min_le (ρ ω) (σ n ω))]
  calc ∫⁻ ω, ENNReal.ofReal (X (ρ ω) ω + K ω) ∂P
      ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (loc (σ n) X (ρ ω) ω + K ω)) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hσ.tendsto_top] with ω hω
        have hev : ∀ᶠ n in atTop, ENNReal.ofReal (loc (σ n) X (ρ ω) ω + K ω)
            = ENNReal.ofReal (X (ρ ω) ω + K ω) := (loc_tendsto hω X (ρ ω)).mono fun n hn => by rw [hn]
        rw [liminf_congr hev, liminf_const]
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (loc (σ n) X (ρ ω) ω + K ω) ∂P) atTop :=
        lintegral_liminf_le' fun n => ((hs n).1.add hK).aemeasurable.ennreal_ofReal
    _ = ∫⁻ ω, ENNReal.ofReal (K ω) ∂P := by simp only [hval, liminf_const]

/-- A continuous local martingale at a bounded first passage time is measurable. -/
theorem aemeas_opt [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMart ℱ P X)
    {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) :
    AEStronglyMeasurable (fun ω => X (ρ ω) ω) P := by
  obtain ⟨hc, σ, hσ, hM⟩ := hX
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω => loc (σ n) X (ρ ω) ω)
    (fun n => (mart_sample_opt (hM n)
      (by filter_upwards [hc] with ω hω using continuous_loc hω) hρ hT).1.1) ?_
  filter_upwards [hσ.tendsto_top] with ω hω
  exact tendsto_const_nhds.congr' ((loc_tendsto hω X (ρ ω)).mono fun n hn => hn.symm)

/-! ### The adapted version -/

/-- A continuous local martingale agrees almost surely at all times with an adapted process. -/
theorem exists_adapted {X : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMart ℱ P X) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[ℱ t] (Y t)) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  obtain ⟨-, σ, hσ, hM⟩ := hX
  refine ⟨fun t ω => limsup (fun n => loc (σ n) X t ω) atTop, fun t => ?_, ?_⟩
  · exact Measurable.limsup fun n => ((hM n).1 t).measurable
  · filter_upwards [hσ.tendsto_top] with ω hω t
    rw [limsup_congr (loc_tendsto hω X t), limsup_const]

/-! ### First passage -/

/-- The first time in a countable dense set at which `Y` is above `l`, and `τ` if this does not happen
before. -/
noncomputable def first (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (l : ℝ) (ω : Ω) : ℝ≥0 :=
  sInf ({q | q ∈ range (TopologicalSpace.denseSeq ℝ≥0) ∧ l < Y q ω} ∪ {τ ω})

variable {Y X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {l : ℝ}

theorem first_le (ω : Ω) : first Y τ l ω ≤ τ ω := csInf_le' (Or.inr rfl)

theorem first_lt_iff {ω : Ω} {t : ℝ≥0} : first Y τ l ω < t ↔
    (∃ q ∈ range (TopologicalSpace.denseSeq ℝ≥0), q < t ∧ l < Y q ω) ∨ τ ω < t := by
  rw [first, csInf_lt_iff (OrderBot.bddBelow _) ⟨τ ω, Or.inr rfl⟩]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact Or.inl ⟨r, hr.1, h, hr.2⟩
    · rw [mem_singleton_iff.1 hr] at h; exact Or.inr h
  · rintro (⟨r, h1, h2, h3⟩ | h)
    · exact ⟨r, Or.inl ⟨h1, h3⟩, h2⟩
    · exact ⟨_, Or.inr rfl, h⟩

theorem first_opt (hY : ∀ t, Measurable[ℱ t] (Y t)) (hτ : IsOpt ℱ τ) : IsOpt ℱ (first Y τ l) := by
  intro t
  have h : {ω | first Y τ l ω < t}
      = (⋃ q ∈ range (TopologicalSpace.denseSeq ℝ≥0) ∩ Iio t, {ω | l < Y q ω}) ∪ {ω | τ ω < t} := by
    ext ω
    simp only [mem_ofPred_eq, first_lt_iff, mem_union, mem_iUnion, exists_prop, mem_inter_iff, mem_Iio,
      and_assoc]
  rw [h]
  refine MeasurableSet.union ?_ (hτ t)
  refine MeasurableSet.biUnion ((countable_range _).mono inter_subset_left) fun q hq => ?_
  exact ℱ.mono (le_of_lt hq.2) _ (measurableSet_lt measurable_const (hY q))

/-- Before the first passage the path is at most `l`. -/
theorem le_of_lt_first {ω : Ω} (hc : Continuous fun t => X t ω) (he : ∀ t, Y t ω = X t ω) {t : ℝ≥0}
    (ht : t < first Y τ l ω) : X t ω ≤ l := by
  by_contra h
  have h1 : IsOpen ({s | l < X s ω} ∩ Iio (first Y τ l ω)) :=
    (isOpen_lt continuous_const hc).inter isOpen_Iio
  obtain ⟨q, h3, h4⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open h1
    ⟨t, not_le.1 h, ht⟩
  have h2 : first Y τ l ω < first Y τ l ω :=
    first_lt_iff.2 (Or.inl ⟨_, ⟨q, rfl⟩, h4, by rw [he]; exact h3⟩)
  exact absurd h2 (lt_irrefl _)

theorem le_at_first {ω : Ω} (hc : Continuous fun t => X t ω) (he : ∀ t, Y t ω = X t ω)
    (h0 : X 0 ω ≤ l) {t : ℝ≥0} (ht : t ≤ first Y τ l ω) : X t ω ≤ l := by
  rcases eq_or_ne t 0 with rfl | h1
  · exact h0
  · have h2 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h1⟩
    refine le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact le_of_lt_first hc he (lt_of_lt_of_le hs ht)

/-- If the path is above `l` somewhere before `τ`, then it is at least `l` at the first passage. -/
theorem ge_at_first {ω : Ω} (hc : Continuous fun t => X t ω) (he : ∀ t, Y t ω = X t ω) {t : ℝ≥0}
    (ht : t ≤ τ ω) (hl : l < X t ω) : l ≤ X (first Y τ l ω) ω := by
  by_contra h
  rw [not_le] at h
  have h1 : first Y τ l ω ≤ t := by
    by_contra h2
    exact absurd (le_of_lt_first hc he (not_le.1 h2)) (not_le.2 hl)
  have h3 : first Y τ l ω < t := lt_of_le_of_ne h1 fun h4 => by rw [h4] at h; linarith
  -- the path stays below `l` for some time after the first passage
  have h5 := (hc.tendsto (first Y τ l ω)).eventually (gt_mem_nhds h)
  obtain ⟨u, hu, hu'⟩ := (nhdsGE_basis_Ico (first Y τ l ω)).eventually_iff.1
    (h5.filter_mono (nhdsWithin_le_nhds (s := Ici (first Y τ l ω))))
  have h6 : first Y τ l ω < min u t := lt_min hu h3
  rcases first_lt_iff.1 h6 with ⟨q, -, h7, h8⟩ | h7
  · rw [he] at h8
    have h9 : first Y τ l ω ≤ q := by
      by_contra h10
      exact absurd (le_of_lt_first hc he (not_le.1 h10)) (not_le.2 h8)
    exact absurd (hu' ⟨h9, h7.trans_le (min_le_left _ _)⟩) (not_lt.2 h8.le)
  · exact absurd (h7.trans_le (min_le_right _ _)) (not_lt.2 ht)

end NoFeller.Evt
