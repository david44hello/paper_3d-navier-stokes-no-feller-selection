-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.Laws.Approx
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

@[expose] public section

/-!
# The limit of a sequence of probability spaces along an ultrafilter (Loeb space)

The points are the sequences of points. A sequence of events `A n` gives the event that `ω n ∈ A n` for
`U`-almost all `n`, and its probability is the limit of the probabilities of `A n` along `U`. On this
space random variables converge pointwise along `U`, so that no theorem of Prokhorov or Skorokhod is
needed.
-/

namespace NoFeller.Loeb

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The points: sequences of points. -/
def Om (Ωn : ℕ → Type) : Type := ∀ n, Ωn n

variable {Ωn : ℕ → Type} {U : Ultrafilter ℕ}

/-- The event that `ω n ∈ A n` for almost all `n`. -/
def box (U : Ultrafilter ℕ) (A : ∀ n, Set (Ωn n)) : Set (Om Ωn) := {ω | ∀ᶠ n in U, ω n ∈ A n}

theorem mem_box {A : ∀ n, Set (Ωn n)} {ω : Om Ωn} : ω ∈ box U A ↔ ∀ᶠ n in U, ω n ∈ A n := Iff.rfl

theorem box_inter (A B : ∀ n, Set (Ωn n)) : box U A ∩ box U B = box U fun n => A n ∩ B n := by
  ext ω; simp [box, eventually_and]

theorem box_union (A B : ∀ n, Set (Ωn n)) : box U A ∪ box U B = box U fun n => A n ∪ B n := by
  ext ω; simp [box, Ultrafilter.eventually_or]

theorem box_compl (A : ∀ n, Set (Ωn n)) : (box U A)ᶜ = box U fun n => (A n)ᶜ := by
  ext ω; exact Ultrafilter.eventually_not.symm

theorem box_empty : box U (fun n => (∅ : Set (Ωn n))) = ∅ := by
  ext ω; simp [box, U.neBot.ne]

theorem box_univ : box U (fun n => (univ : Set (Ωn n))) = univ := by ext ω; simp [box]

theorem box_sdiff (A B : ∀ n, Set (Ωn n)) : box U A \ box U B = box U fun n => A n \ B n := by
  rw [sdiff_eq, box_compl, box_inter]; rfl

theorem eventually_subset [∀ n, Nonempty (Ωn n)] {A B : ∀ n, Set (Ωn n)} (h : box U A ⊆ box U B) :
    ∀ᶠ n in U, A n ⊆ B n := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have hx : ∀ n, ∃ x, ¬ A n ⊆ B n → x ∈ A n ∧ x ∉ B n := fun n => by
    by_cases hn : A n ⊆ B n
    · exact ⟨Classical.arbitrary _, fun h => absurd hn h⟩
    · obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
  choose ω hω using hx
  have h1 : (ω : Om Ωn) ∈ box U A := hc.mono fun n hn => (hω n hn).1
  obtain ⟨n, hn1, hn2⟩ := ((mem_box.1 (h h1)).and hc).exists
  exact (hω n hn2).2 hn1

/-- Countable saturation. -/
theorem saturated [∀ n, Nonempty (Ωn n)] (hU : (U : Filter ℕ) ≤ atTop) {A : ℕ → ∀ n, Set (Ωn n)}
    (h : ∀ k, ∀ᶠ n in U, ∃ x, ∀ j ≤ k, x ∈ A j n) : ∃ ω : Om Ωn, ∀ k, ω ∈ box U (A k) := by
  have key : ∀ n, ∃ x : Ωn n, ∀ k ≤ n, (∃ y, ∀ j ≤ k, y ∈ A j n) → x ∈ A k n := fun n => by
    classical
    by_cases hn : ∃ k ≤ n, ∃ y, ∀ j ≤ k, y ∈ A j n
    · obtain ⟨k₀, hk₀, hk₀'⟩ := hn
      have hg := Nat.findGreatest_spec (P := fun k => ∃ y, ∀ j ≤ k, y ∈ A j n) hk₀ hk₀'
      obtain ⟨y, hy⟩ := hg
      exact ⟨y, fun k hk hy' => hy k (Nat.le_findGreatest hk hy')⟩
    · push Not at hn
      refine ⟨Classical.arbitrary _, fun k hk ⟨y, hy⟩ => ?_⟩
      obtain ⟨j, hj, hj'⟩ := hn k hk y
      exact absurd (hy j hj) hj'
  choose ω hω using key
  exact ⟨ω, fun k => by
    filter_upwards [h k, hU (eventually_ge_atTop k)] with n h1 h2 using hω n k h2 h1⟩

/-- The limit along `U` in a compact space. -/
noncomputable def ulim (U : Ultrafilter ℕ) (x : ℕ → ℝ≥0∞) : ℝ≥0∞ := (U.map x).lim

theorem tendsto_ulim (x : ℕ → ℝ≥0∞) : Tendsto x U (𝓝 (ulim U x)) := (U.map x).le_nhds_lim

theorem ulim_eq {x : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (h : Tendsto x U (𝓝 a)) : ulim U x = a :=
  tendsto_nhds_unique (tendsto_ulim x) h

section Measure

variable [mn : ∀ n, MeasurableSpace (Ωn n)] (Pn : ∀ n, Measure (Ωn n))

/-- The internal events. -/
def internal (U : Ultrafilter ℕ) (m : ∀ n, MeasurableSpace (Ωn n)) : Set (Set (Om Ωn)) :=
  {S | ∃ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet[m n] (A n)) ∧ S = box U A}

omit mn in
theorem isSetRing_internal (m : ∀ n, MeasurableSpace (Ωn n)) : IsSetRing (internal U m) where
  empty_mem := ⟨fun _ => ∅, fun _ => @MeasurableSet.empty _ (m _), box_empty.symm⟩
  union_mem := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun n => @MeasurableSet.union _ (m n) _ _ (hA n) (hB n), box_union A B⟩
  sdiff_mem := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun n => @MeasurableSet.diff _ (m n) _ _ (hA n) (hB n), box_sdiff A B⟩

open Classical in
/-- The limit probability of an internal event. -/
noncomputable def cont (U : Ultrafilter ℕ) (S : Set (Om Ωn)) : ℝ≥0∞ :=
  if h : S ∈ internal U mn then ulim U fun n => Pn n (h.choose n) else 0

theorem tendsto_cont [∀ n, Nonempty (Ωn n)] {A : ∀ n, Set (Ωn n)} (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => Pn n (A n)) U (𝓝 (cont Pn U (box U A))) := by
  have h : box U A ∈ internal U mn := ⟨A, hA, rfl⟩
  have h2 := h.choose_spec.2
  have h3 : ∀ᶠ n in U, A n = h.choose n := by
    filter_upwards [eventually_subset h2.subset, eventually_subset h2.symm.subset] with n h1 h2
      using h1.antisymm h2
  rw [cont, dite_eq_left h]
  refine (tendsto_ulim _).congr' ?_
  filter_upwards [h3] with n hn
  exact (congrArg (Pn n) hn).symm

theorem cont_union [∀ n, Nonempty (Ωn n)] {S T : Set (Om Ωn)} (hS : S ∈ internal U mn)
    (hT : T ∈ internal U mn) (hd : Disjoint S T) : cont Pn U (S ∪ T) = cont Pn U S + cont Pn U T := by
  obtain ⟨A, hA, rfl⟩ := hS
  obtain ⟨B, hB, rfl⟩ := hT
  rw [box_union]
  refine tendsto_nhds_unique (tendsto_cont Pn fun n => (hA n).union (hB n)) ?_
  refine ((tendsto_cont Pn hA).add (tendsto_cont Pn hB)).congr' ?_
  have h : box U (fun n => A n ∩ B n) ⊆ box U fun _ => ∅ := by
    rw [← box_inter, box_empty]; exact (disjoint_iff_inter_eq_empty.1 hd).subset
  filter_upwards [eventually_subset h] with n hn
  exact (measure_union (disjoint_iff_inter_eq_empty.2 (subset_empty_iff.1 hn)) (hB n)).symm

/-- The content on the internal events. -/
noncomputable def content [∀ n, Nonempty (Ωn n)] (U : Ultrafilter ℕ) :
    AddContent ℝ≥0∞ (internal U mn) :=
  (isSetRing_internal mn).addContent_of_union (cont Pn U)
    (by
      rw [← box_empty (U := U)]
      refine tendsto_nhds_unique (tendsto_cont Pn fun _ => MeasurableSet.empty) ?_
      simp)
    fun hS hT hd => cont_union Pn hS hT hd

theorem content_eq [∀ n, Nonempty (Ωn n)] (S : Set (Om Ωn)) : content Pn U S = cont Pn U S := rfl

theorem content_subadd [∀ n, Nonempty (Ωn n)] [∀ n, IsProbabilityMeasure (Pn n)]
    (hU : (U : Filter ℕ) ≤ atTop) : (content Pn U).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum (isSetRing_internal mn) fun f hf hf' hd =>
    addContent_iUnion_eq_sum_of_tendsto_zero (isSetRing_internal mn) _ ?_ ?_ hf hf' hd
  · rintro _ ⟨A, hA, rfl⟩
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact le_of_tendsto (tendsto_cont Pn hA) (Eventually.of_forall fun n => prob_le_one)
  · intro s hs hanti hempty
    choose A hA hsA using hs
    have : ∃ k, s k = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨ω, hω⟩ := saturated (U := U) hU (A := A) fun k => by
        obtain ⟨ω, hω⟩ := hne k
        have h1 : ∀ j ∈ Iic k, ∀ᶠ n in U, ω n ∈ A j n := fun j hj => by
          have := hanti hj hω
          rwa [hsA j] at this
        filter_upwards [(eventually_all_finite (finite_Iic k)).2 h1] with n hn using ⟨ω n, hn⟩
      have : ω ∈ ⋂ n, s n := mem_iInter.2 fun k => by rw [hsA k]; exact hω k
      rw [hempty] at this
      exact this
    obtain ⟨k, hk⟩ := this
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [subset_empty_iff.1 ((hanti hn).trans hk.subset), addContent_empty]

end Measure

/-- `P` is the limit of the probabilities `Pn` along the ultrafilter `U`, complete. -/
structure IsLoeb [∀ n, MeasurableSpace (Ωn n)] (U : Ultrafilter ℕ) (Pn : ∀ n, Measure (Ωn n))
    {mΩ : MeasurableSpace (Om Ωn)} (P : Measure (Om Ωn)) : Prop where
  le_atTop : (U : Filter ℕ) ≤ atTop
  probn : ∀ n, IsProbabilityMeasure (Pn n)
  prob : IsProbabilityMeasure P
  complete : P.IsComplete
  meas : ∀ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet (A n)) → MeasurableSet (box U A)
  lim : ∀ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet (A n)) →
    Tendsto (fun n => Pn n (A n)) U (𝓝 (P (box U A)))

theorem exists_loeb [mn : ∀ n, MeasurableSpace (Ωn n)] (hU : (U : Filter ℕ) ≤ atTop)
    (Pn : ∀ n, Measure (Ωn n)) [hP : ∀ n, IsProbabilityMeasure (Pn n)] :
    ∃ (mΩ : MeasurableSpace (Om Ωn)) (P : Measure (Om Ωn)), IsLoeb U Pn P := by
  have hne : ∀ n, Nonempty (Ωn n) := fun n => (Pn n).nonempty_of_neZero
  have hC := (isSetRing_internal (U := U) mn).isSetSemiring
  have hs := content_subadd Pn hU
  let mΩ : MeasurableSpace (Om Ωn) := (inducedOuterMeasure (fun x _ => content Pn U x) hC.empty_mem
    addContent_empty).caratheodory
  let P : Measure (Om Ωn) := (content Pn U).measureCaratheodory hC hs
  have hmeas : ∀ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet (A n)) → MeasurableSet (box U A) :=
    fun A hA => AddContent.isCaratheodory_inducedOuterMeasure_of_mem hC _ ⟨A, hA, rfl⟩
  have hval : ∀ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet (A n)) → P (box U A) = cont Pn U (box U A) :=
    fun A hA => AddContent.measureCaratheodory_eq _ hC hs ⟨A, hA, rfl⟩
  have hlim : ∀ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => Pn n (A n)) U (𝓝 (P (box U A))) := fun A hA => by
    rw [hval A hA]; exact tendsto_cont Pn hA
  refine ⟨mΩ, P, hU, hP, ⟨?_⟩, ⟨fun s hs => ?_⟩, hmeas, hlim⟩
  · have h1 := hlim (fun _ => univ) fun _ => MeasurableSet.univ
    rw [box_univ] at h1
    exact tendsto_nhds_unique h1 (by simp)
  · change (inducedOuterMeasure (fun x _ => content Pn U x) hC.empty_mem addContent_empty).IsCaratheodory s
    refine (OuterMeasure.isCaratheodory_iff_le' _).2 fun t => ?_
    have h0 : (inducedOuterMeasure (fun x _ => content Pn U x) hC.empty_mem addContent_empty) (t ∩ s)
        = 0 := le_antisymm ((measure_mono inter_subset_right).trans_eq hs) zero_le'
    rw [h0, zero_add]
    exact measure_mono sdiff_subset

end NoFeller.Loeb
