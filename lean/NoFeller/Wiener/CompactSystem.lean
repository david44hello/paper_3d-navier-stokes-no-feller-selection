-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
public import Mathlib.Topology.Compactness.CompactSystem

/-!
# Cylinders with a compact closed base form a compact system

This file is not taken over. It replaces the file `CompactSystem.lean` of
github.com/RemyDegenne/kolmogorov_extension4, which needs a newer Mathlib than v4.35.0.
-/

@[expose] public section

open Set Filter MeasureTheory

/-- Cylinders with a compact closed base form a compact system. -/
theorem isCompactSystem_closedCompactCylinders {ι : Type*} (α : ι → Type*)
    [∀ i, TopologicalSpace (α i)] : IsCompactSystem (closedCompactCylinders α) := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC hne ↦ ?_
  choose J K hK_closed hK_compact hCJ using fun n ↦ (mem_closedCompactCylinders _).1 (hC n)
  choose x hx using hne
  have hxK {n m : ℕ} (hnm : n ≤ m) : (J n).restrict (x m) ∈ K n := by
    have := mem_iInter₂.1 (hx m) n hnm
    rwa [hCJ n] at this
  -- along a free ultrafilter `U`, each coordinate that occurs in some `J n` converges
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hlim (i : ι) : ∃ a : α i, (∃ n, i ∈ J n) → Tendsto (fun m ↦ x m i) U (nhds a) := by
    by_cases hi : ∃ n, i ∈ J n
    · obtain ⟨n, hn⟩ := hi
      have hcomp : IsCompact ((fun y : ∀ j : J n, α j ↦ y ⟨i, hn⟩) '' K n) :=
        (hK_compact n).image (continuous_apply _)
      obtain ⟨a, -, ha⟩ := hcomp.ultrafilter_le_nhds (U.map fun m ↦ x m i) <| by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        filter_upwards [hU (eventually_ge_atTop n)] with m hm using ⟨_, hxK hm, rfl⟩
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨x 0 i, fun h ↦ absurd h hi⟩
  choose a ha using hlim
  refine ⟨a, mem_iInter.2 fun n ↦ ?_⟩
  rw [hCJ n]
  change (J n).restrict a ∈ K n
  refine (hK_closed n).mem_of_tendsto (b := (U : Filter ℕ))
    (f := fun m ↦ (J n).restrict (x m)) ?_ ?_
  · exact tendsto_pi_nhds.2 fun j ↦ ha j ⟨n, j.2⟩
  · filter_upwards [hU (eventually_ge_atTop n)] with m hm using hxK hm
