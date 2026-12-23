-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Stochastic
public import NoFeller.Wiener.Exists
import Mathlib

@[expose] public section

/-!
# Independent Brownian motions from one

From one Brownian motion on `(Ω₀, P₀)` the product space `Ω₀^ι` carries a family indexed by `ι`, with the
filtration that it generates.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- A Brownian motion with measurable values: pass to the completed probability space. -/
theorem wiener_measurable : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ ∀ t, Measurable (B t) := by
  obtain ⟨Ω, mΩ, P, B, hP, hB⟩ := exists_brownian
  have hm : ∀ t, @Measurable (NullMeasurableSpace Ω P) ℝ _ _ (B t) := fun t =>
    (hB.toIsPreBrownianReal.aemeasurable t).nullMeasurable.measurable'
  refine ⟨NullMeasurableSpace Ω P, inferInstance, P.completion, B, ⟨hP.measure_univ⟩, ?_, hm⟩
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ?_⟩
  · have h2 : @Measurable (NullMeasurableSpace Ω P) (I → ℝ) _ _ fun ω => I.restrict (B · ω) :=
      measurable_pi_iff.2 fun i => hm i
    exact h2.aemeasurable
  · have h1 := (hB.hasLaw I)
    refine Measure.ext fun S hS => ?_
    have h2 : @Measurable (NullMeasurableSpace Ω P) (I → ℝ) _ _ fun ω => I.restrict (B · ω) :=
      measurable_pi_iff.2 fun i => hm i
    rw [Measure.map_apply h2 hS, ← h1.map_eq, Measure.map_apply_of_aemeasurable h1.aemeasurable hS]
    rfl
  · exact hB.cont

/-- **Independent Brownian motions exist.** -/
theorem exists_cylBrownian (ι : Type) : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
      IsCylBrownian ℱ P W := by
  obtain ⟨Ω₀, m₀, P₀, B, hP, hB, hm⟩ := wiener_measurable
  set P : Measure (ι → Ω₀) := Measure.infinitePi fun _ => P₀ with hPd
  set W : ι → ℝ≥0 → (ι → Ω₀) → ℝ := fun k t ω => B t (ω k) with hWd
  have hWm : ∀ k t, Measurable (W k t) := fun k t => (hm t).comp (measurable_pi_apply k)
  have hpath : Measurable fun (ω : Ω₀) (t : ℝ≥0) => B t ω := measurable_pi_iff.2 hm
  set ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → Ω₀)) :=
    { seq := fun s => ⨆ (k : ι) (r : Iic s), MeasurableSpace.comap (W k r) inferInstance
      mono' := fun s t hst => iSup_le fun k => iSup_le fun r =>
        le_iSup₂_of_le k ⟨r.1, (mem_Iic.1 r.2).trans hst⟩ le_rfl
      le' := fun s => iSup₂_le fun k r => (hWm k r).comap_le } with hℱ
  have hev : ∀ k, MeasurePreserving (fun ω : ι → Ω₀ => ω k) P P₀ := fun k =>
    measurePreserving_eval_infinitePi (fun _ => P₀) k
  refine ⟨ι → Ω₀, inferInstance, P, ℱ, W, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨⟨fun I => ?_⟩, ?_⟩
    · exact (hB.hasLaw I).comp (hev k).hasLaw
    · exact (hev k).quasiMeasurePreserving.ae hB.cont
  · exact iIndepFun_infinitePi (P := fun _ : ι => P₀) (X := fun _ (ω : Ω₀) (t : ℝ≥0) => B t ω) fun _ => hpath
  · intro k t
    refine Measurable.stronglyMeasurable ?_
    have h1 : MeasurableSpace.comap (W k t) inferInstance ≤ ℱ t :=
      le_iSup₂_of_le (f := fun (k : ι) (r : Iic t) => MeasurableSpace.comap (W k r) inferInstance)
        k ⟨t, mem_Iic.2 le_rfl⟩ le_rfl
    exact (comap_measurable _).mono h1 le_rfl
  · intro s
    -- the future and the past of each coordinate, as two random functions
    set X : ι → Bool → (ι → Ω₀) → ℝ≥0 → ℝ := fun k j ω t =>
      if j then B (s + t) (ω k) - B s (ω k) else B (min t s) (ω k) with hX
    have hY : ∀ j : Bool, Measurable fun (ω : Ω₀) (t : ℝ≥0) =>
        if j then B (s + t) ω - B s ω else B (min t s) ω := by
      intro j
      refine measurable_pi_iff.2 fun t => ?_
      cases j
      · change Measurable fun ω => B (min t s) ω
        exact hm _
      · change Measurable fun ω => B (s + t) ω - B s ω
        exact (hm _).sub (hm _)
    have hXm : ∀ k j, Measurable (X k j) := fun k j => (hY j).comp (measurable_pi_apply k)
    have h1 : iIndepFun (fun k ω => (X k · ω)) P :=
      iIndepFun_infinitePi (P := fun _ : ι => P₀) (X := fun _ (ω : Ω₀) (j : Bool) (t : ℝ≥0) =>
        if j then B (s + t) ω - B s ω else B (min t s) ω) fun _ => measurable_pi_iff.2 hY
    have h2 : ∀ k, iIndepFun (X k) P := by
      intro k
      have a := hB.toIsPreBrownianReal.indepFun_shift s
      have b : IndepFun (X k true) (X k false) P := by
        have c := a.comp (φ := id) (ψ := fun (f : Iic s → ℝ) (t : ℝ≥0) => f ⟨min t s, min_le_right _ _⟩)
          measurable_id (measurable_pi_iff.2 fun t => measurable_pi_apply _)
        have d : IndepFun (fun (ω : Ω₀) (t : ℝ≥0) => B (s + t) ω - B s ω) (fun ω t => B (min t s) ω) P₀ := c
        have m1 : Measurable fun (ω : Ω₀) (t : ℝ≥0) => B (s + t) ω - B s ω :=
          measurable_pi_iff.2 fun t => (hm _).sub (hm _)
        have m2 : Measurable fun (ω : Ω₀) (t : ℝ≥0) => B (min t s) ω := measurable_pi_iff.2 fun t => hm _
        have e1 : X k true = (fun (ω : Ω₀) (t : ℝ≥0) => B (s + t) ω - B s ω) ∘ fun ω : ι → Ω₀ => ω k := by
          funext ω t; simp [hX]
        have e2 : X k false = (fun (ω : Ω₀) (t : ℝ≥0) => B (min t s) ω) ∘ fun ω : ι → Ω₀ => ω k := by
          funext ω t; simp [hX]
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro S T hS hT
        have f1 := (indepFun_iff_measure_inter_preimage_eq_mul.1 d) S T hS hT
        rw [e1, e2, preimage_comp, preimage_comp, ← preimage_inter,
          (hev k).measure_preimage ((m1 hS).inter (m2 hT)).nullMeasurableSet,
          (hev k).measure_preimage (m1 hS).nullMeasurableSet,
          (hev k).measure_preimage (m2 hT).nullMeasurableSet, f1]
      refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun S sets hsets => ?_
      have b' := indepFun_iff_measure_inter_preimage_eq_mul.1 b
      have hcase : ∀ S : Finset Bool, S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = {true, false} := by decide
      rcases hcase S with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · rw [Finset.prod_insert (by simp), Finset.prod_singleton, Finset.set_biInter_insert,
          Finset.set_biInter_singleton]
        exact b' _ _ (hsets true (by simp)) (hsets false (by simp))
    have h3 := iIndepFun_uncurry (P := P) (X := X) hXm h1 h2
    have h4 := indep_iSup_of_disjoint (fun p : (_ : ι) × Bool => (hXm p.1 p.2).comap_le) h3
      (S := {p | p.2 = true}) (T := {p | p.2 = false})
      (disjoint_left.2 fun p hp hp' => by simp only [mem_setOf_eq] at hp hp'; rw [hp] at hp'; cases hp')
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h4 ?_) ?_
    · refine iSup₂_le fun k r => ?_
      refine le_trans ?_ (le_iSup₂_of_le (f := fun (p : (_ : ι) × Bool) (_ : p ∈ {p : (_ : ι) × Bool | p.2 = false}) =>
        MeasurableSpace.comap (X p.1 p.2) inferInstance) ⟨k, false⟩ rfl le_rfl)
      rw [← measurable_iff_comap_le]
      have e : W k r = (fun f : ℝ≥0 → ℝ => f r) ∘ X k false := by
        funext ω
        simp [hX, hWd, min_eq_left (mem_Iic.1 r.2)]
      rw [e]
      exact (measurable_pi_apply _).comp (comap_measurable _)
    · refine iSup₂_le fun k t => ?_
      refine le_trans ?_ (le_iSup₂_of_le (f := fun (p : (_ : ι) × Bool) (_ : p ∈ {p : (_ : ι) × Bool | p.2 = true}) =>
        MeasurableSpace.comap (X p.1 p.2) inferInstance) ⟨k, true⟩ rfl le_rfl)
      rw [← measurable_iff_comap_le]
      have e : (fun ω => W k (s + t) ω - W k s ω) = (fun f : ℝ≥0 → ℝ => f t) ∘ X k true := by
        funext ω
        simp [hX, hWd]
      rw [e]
      exact (measurable_pi_apply _).comp (comap_measurable _)

end NoFeller.Sch
