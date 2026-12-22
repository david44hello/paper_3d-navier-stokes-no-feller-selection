-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Integrals for measures that agree on a smaller sigma field
-/

namespace NoFeller

open MeasureTheory

theorem integral_of_agree {Ω : Type} {m₁ m₂ : MeasurableSpace Ω} {P₁ : @Measure Ω m₁} {P₂ : @Measure Ω m₂}
    (h : ∀ S, MeasurableSet[m₁] S → MeasurableSet[m₂] S ∧ P₂ S = P₁ S) {f : Ω → ℝ}
    (hf : Measurable[m₁] f) : @integral Ω ℝ _ _ m₂ P₂ f = @integral Ω ℝ _ _ m₁ P₁ f := by
  have hf2 : Measurable[m₂] f := fun S hS => (h _ (hf hS)).1
  have e : @Measure.map Ω ℝ m₂ _ f P₂ = @Measure.map Ω ℝ m₁ _ f P₁ := by
    refine Measure.ext fun S hS => ?_
    rw [@Measure.map_apply Ω ℝ m₂ _ P₂ f hf2 S hS, @Measure.map_apply Ω ℝ m₁ _ P₁ f hf S hS]
    exact (h _ (hf hS)).2
  have i2 := @integral_map Ω ℝ _ _ m₂ P₂ ℝ _ f (@Measurable.aemeasurable Ω ℝ m₂ _ f P₂ hf2) id
    (by fun_prop)
  have i1 := @integral_map Ω ℝ _ _ m₁ P₁ ℝ _ f (@Measurable.aemeasurable Ω ℝ m₁ _ f P₁ hf) id
    (by fun_prop)
  simp only [id] at i1 i2
  rw [← i2, ← i1, e]

end NoFeller
