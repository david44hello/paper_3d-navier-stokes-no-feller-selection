-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Noise

@[expose] public section

/-!
# The supremum of a continuous process up to a random time
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The supremum of the positive part of `X` up to the time `ρ`, over a countable dense set of times. -/
noncomputable def supTo (X : ℝ≥0 → Ω → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (X (min (TopologicalSpace.denseSeq ℝ≥0 n) (ρ ω)) ω)

variable {X : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0} {ω : Ω}

theorem le_supTo (hc : Continuous fun t => X t ω) {t : ℝ≥0} (ht : t ≤ ρ ω) :
    ENNReal.ofReal (X t ω) ≤ supTo X ρ ω := by
  have hg : Continuous fun s : ℝ≥0 => ENNReal.ofReal (X (min s (ρ ω)) ω) :=
    ENNReal.continuous_ofReal.comp (hc.comp (continuous_id.min continuous_const))
  have h := (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on
    (p := fun s : ℝ≥0 => ENNReal.ofReal (X (min s (ρ ω)) ω) ≤ supTo X ρ ω) t
    (isClosed_le hg continuous_const) fun n =>
      le_iSup (fun n : ℕ => ENNReal.ofReal (X (min (TopologicalSpace.denseSeq ℝ≥0 n) (ρ ω)) ω)) n
  simpa only [min_eq_left ht] using h

theorem supTo_le {c : ℝ≥0∞} (h : ∀ t ≤ ρ ω, ENNReal.ofReal (X t ω) ≤ c) : supTo X ρ ω ≤ c :=
  iSup_le fun _ => h _ (min_le_right _ _)

theorem exists_of_lt_supTo {c : ℝ≥0∞} (h : c < supTo X ρ ω) : ∃ t ≤ ρ ω, c < ENNReal.ofReal (X t ω) := by
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 h
  exact ⟨_, min_le_right _ _, hn⟩

theorem supTo_congr {X' : ℝ≥0 → Ω → ℝ} (h : ∀ t, X t ω = X' t ω) : supTo X ρ ω = supTo X' ρ ω := by
  simp only [supTo, h]

theorem aemeasurable_supTo (h : ∀ c : ℝ≥0, AEMeasurable (fun ω => X (min c (ρ ω)) ω) P) :
    AEMeasurable (supTo X ρ) P :=
  AEMeasurable.iSup fun n => (h _).ennreal_ofReal

/-- For a continuous local martingale at a bounded first passage time. -/
theorem mart_supTo [IsProbabilityMeasure P] (hX : IsContLocalMart ℱ P X) (hρ : IsOpt ℱ ρ) {T : ℝ≥0}
    (hT : ∀ ω, ρ ω ≤ T) : AEMeasurable (supTo X ρ) P :=
  aemeasurable_supTo fun c => (aemeas_opt hX (isOpt_min (isOpt_const c) hρ) (T := T)
    fun ω => (min_le_right _ _).trans (hT ω)).aemeasurable

theorem loc_neg (σ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → ℝ) :
    loc σ (fun t ω => -X t ω) = fun t ω => -loc σ X t ω := by
  funext t ω
  unfold loc stoppedProcess
  by_cases h : ω ∈ {ω | ⊥ < σ ω}
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, neg_zero]

theorem contLocalMart_neg (hX : IsContLocalMart ℱ P X) : IsContLocalMart ℱ P fun t ω => -X t ω := by
  obtain ⟨hc, σ, hσ, hM⟩ := hX
  refine ⟨by filter_upwards [hc] with ω h using h.neg, σ, hσ, fun n => ?_⟩
  have h1 := (hM n).neg
  have h2 := loc_neg (σ n) X
  unfold loc at h2
  rw [h2]
  exact h1

end NoFeller.Exa
