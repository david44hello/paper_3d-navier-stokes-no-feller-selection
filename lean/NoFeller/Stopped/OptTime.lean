-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Stochastic

@[expose] public section

/-!
# Section 6: the first time at which an integrated density reaches one

The filtration is neither right continuous nor complete, so this time `τ` need not be a stopping time.
But `{τ < s}` lies in the past of `s`, hence `τ + δ` is a stopping time for every `δ > 0`.
-/

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

theorem timeLInt_mono_time {f : ℝ≥0 → ℝ≥0∞} {s t : ℝ≥0} (h : s ≤ t) : timeLInt s f ≤ timeLInt t f :=
  lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast h))

theorem timeLInt_eq_Ioo (s : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    timeLInt s f = ∫⁻ r in Ioo (0 : ℝ) s, f r.toNNReal :=
  setLIntegral_congr Ioo_ae_eq_Icc.symm

/-- Left continuity of the integrated density. -/
theorem timeLInt_le_of_lt {f : ℝ≥0 → ℝ≥0∞} {s : ℝ≥0} {c : ℝ≥0∞} (h : ∀ r < s, timeLInt r f ≤ c) :
    timeLInt s f ≤ c := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [timeLInt]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ≥0) < s from pos_iff_ne_zero.2 hs)
  have hU : Ioo (0 : ℝ) s = ⋃ n, Ioo (0 : ℝ) (u n) := by
    ext x
    simp only [mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : Tendsto (fun n => ((u n : ℝ≥0) : ℝ)) atTop (𝓝 (s : ℝ)) := NNReal.tendsto_coe.2 hu2
      obtain ⟨n, hn⟩ := (h3.eventually_const_lt h2).exists
      exact ⟨n, h1, hn⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, h2.trans (by exact_mod_cast (hu1 n).2)⟩
  rw [timeLInt_eq_Ioo, hU, setLIntegral_iUnion_of_directed]
  · refine iSup_le fun n => ?_
    rw [← timeLInt_eq_Ioo]
    exact h _ (hu1 n).2
  · refine Monotone.directed_le fun m n hmn => Ioo_subset_Ioo_right ?_
    exact_mod_cast hu.monotone hmn

/-- Right continuity of the integrated density. -/
theorem le_timeLInt_of_gt {f : ℝ≥0 → ℝ≥0∞} {s S : ℝ≥0} {c : ℝ≥0∞} (hsS : s < S)
    (hfin : timeLInt S f ≠ ⊤) (h : ∀ r, s < r → r ≤ S → c ≤ timeLInt r f) : c ≤ timeLInt s f := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictAnti_tendsto' hsS
  have hU : Icc (0 : ℝ) s = ⋂ n, Icc (0 : ℝ) (u n) := by
    ext x
    simp only [mem_Icc, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ n
      exact ⟨h1, h2.trans (by exact_mod_cast (hu1 n).1.le)⟩
    · intro h1
      have h3 : Tendsto (fun n => ((u n : ℝ≥0) : ℝ)) atTop (𝓝 (s : ℝ)) := NNReal.tendsto_coe.2 hu2
      exact ⟨(h1 0).1, ge_of_tendsto' h3 fun n => (h1 n).2⟩
  set m : Measure ℝ := (volume.restrict (Icc (0 : ℝ) S)).withDensity fun r => f r.toNNReal with hm
  have hms : ∀ r ≤ S, m (Icc (0 : ℝ) r) = timeLInt r f := by
    intro r hr
    rw [hm, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Icc_inter_Icc, max_self, min_eq_left (by exact_mod_cast hr)]
    rfl
  rw [← hms s hsS.le, hU, measure_iInter_eq_iInf_measure_iInter_le]
  · refine le_iInf fun n => ?_
    have h4 : ⋂ i, ⋂ (_ : i ≤ n), Icc (0 : ℝ) (u i) = Icc (0 : ℝ) (u n) := by
      refine Subset.antisymm
        (iInter₂_subset (s := fun i (_ : i ≤ n) => Icc (0 : ℝ) (u i)) n le_rfl) (subset_iInter₂ fun i hi => ?_)
      exact Icc_subset_Icc_right (by exact_mod_cast hu.antitone hi)
    rw [h4, hms _ (hu1 n).2.le]
    exact h _ (hu1 n).1 (hu1 n).2.le
  · exact fun n => measurableSet_Icc.nullMeasurableSet
  · exact ⟨0, by rw [hms _ (hu1 0).2.le]; exact ne_top_of_le_ne_top hfin (timeLInt_mono_time (hu1 0).2.le)⟩

/-- The first time at which the integrated density reaches one, and `S` if this does not happen before. -/
noncomputable def hit (f : ℝ≥0 → ℝ≥0∞) (S : ℝ≥0) : ℝ≥0 := sInf ({s | 1 ≤ timeLInt s f} ∪ {S})

theorem hit_le (f : ℝ≥0 → ℝ≥0∞) (S : ℝ≥0) : hit f S ≤ S := csInf_le' (Or.inr rfl)

theorem hit_lt_iff {f : ℝ≥0 → ℝ≥0∞} {S s : ℝ≥0} (hs : s ≤ S) :
    hit f S < s ↔ ∃ r < s, 1 ≤ timeLInt r f := by
  rw [hit, csInf_lt_iff (OrderBot.bddBelow _) ⟨S, Or.inr rfl⟩]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact ⟨r, h, hr⟩
    · rw [mem_singleton_iff.1 hr] at h
      exact absurd h (not_lt.2 hs)
  · rintro ⟨r, h, hr⟩
    exact ⟨r, Or.inl hr, h⟩

theorem timeLInt_hit_le (f : ℝ≥0 → ℝ≥0∞) (S : ℝ≥0) : timeLInt (hit f S) f ≤ 1 := by
  refine timeLInt_le_of_lt fun r hr => ?_
  by_contra h
  exact absurd ((hit_lt_iff (S := S) (hit_le f S)).2 ⟨r, hr, (not_le.1 h).le⟩) (lt_irrefl _)

theorem one_le_timeLInt_hit {f : ℝ≥0 → ℝ≥0∞} {S : ℝ≥0} (hfin : timeLInt S f ≠ ⊤) (h : hit f S < S) :
    1 ≤ timeLInt (hit f S) f := by
  refine le_timeLInt_of_gt h hfin fun r hr hrS => ?_
  obtain ⟨r', h1, h2⟩ := (hit_lt_iff hrS).1 hr
  exact h2.trans (timeLInt_mono_time h1.le)

/-- `{τ < s}` lies in the past of `s`. -/
theorem measurableSet_hit_lt {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ≥0∞}
    (hf : ∀ s, Measurable[ℱ s] fun ω => timeLInt s fun r => f r ω) (S s : ℝ≥0) :
    MeasurableSet[ℱ s] {ω | hit (fun r => f r ω) S < s} := by
  rcases le_or_gt s S with hs | hs
  · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have h : {ω | hit (fun r => f r ω) S < s}
        = ⋃ r ∈ D ∩ Iio s, {ω | 1 ≤ timeLInt r fun r => f r ω} := by
      ext ω
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro h
        obtain ⟨r, h1, h2⟩ := (hit_lt_iff hs).1 h
        obtain ⟨r', h3, h4⟩ := hDd.exists_between h1
        exact ⟨r', ⟨h3, h4.2⟩, h2.trans (timeLInt_mono_time h4.1.le)⟩
      · rintro ⟨r, h1, h2⟩
        exact (hit_lt_iff hs).2 ⟨r, h1.2, h2⟩
    rw [h]
    refine MeasurableSet.biUnion (hDc.mono inter_subset_left) fun r hr => ?_
    exact ℱ.mono (le_of_lt hr.2) _ (measurableSet_le measurable_const (hf r))
  · have h : {ω | hit (fun r => f r ω) S < s} = univ :=
      eq_univ_of_forall fun ω => (hit_le _ S).trans_lt hs
    rw [h]
    exact MeasurableSet.univ

/-- `τ + δ` is a stopping time. -/
theorem isStoppingTime_add {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[ℱ s] {ω | τ ω < s}) {δ : ℝ≥0} (hδ : 0 < δ) :
    IsStoppingTime ℱ fun ω => ((τ ω + δ : ℝ≥0) : WithTop ℝ≥0) := by
  intro s
  have h0 : {ω | ((τ ω + δ : ℝ≥0) : WithTop ℝ≥0) ≤ s} = {ω | τ ω + δ ≤ s} := by
    ext ω; exact WithTop.coe_le_coe
  rw [h0]
  rcases lt_or_ge s δ with hs | hs
  · have : {ω | τ ω + δ ≤ s} = ∅ := by
      ext ω
      simp only [mem_empty_iff_false, iff_false]
      exact fun h => absurd ((le_add_of_nonneg_left (zero_le : 0 ≤ τ ω)).trans h) (not_le.2 hs)
    rw [this]; exact @MeasurableSet.empty _ (ℱ s)
  · have h1 : {ω | τ ω + δ ≤ s} = ⋂ n : ℕ, {ω | τ ω < s - δ + δ / (n + 1)} := by
      ext ω
      simp only [mem_iInter]
      have e : τ ω + δ ≤ s ↔ τ ω ≤ s - δ := (le_tsub_iff_right hs).symm
      constructor
      · intro h n
        exact (e.1 h).trans_lt (lt_add_of_pos_right _ (by positivity))
      · intro h
        have h3 : Tendsto (fun n : ℕ => s - δ + δ / ((n : ℝ≥0) + 1)) atTop (𝓝 (s - δ + 0)) := by
          refine tendsto_const_nhds.add ?_
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul δ
          simpa [div_eq_mul_inv] using this
        rw [add_zero] at h3
        exact e.2 (ge_of_tendsto' h3 fun n => (h n).le)
    rw [h1]
    refine MeasurableSet.iInter fun n => ℱ.mono ?_ _ (hτ _)
    calc s - δ + δ / ((n : ℝ≥0) + 1) ≤ s - δ + δ := by
          gcongr
          exact div_le_self zero_le (by simp)
      _ = s := tsub_add_cancel_of_le hs

end NoFeller.Stp
