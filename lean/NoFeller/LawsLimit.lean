-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
public import NoFeller.LawsLimit.Soft

@[expose] public section

/-!
# The limit theorem for approximate suitable solutions (Proposition 4.2 of the paper)
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The mean of a bounded continuous function of finitely many linear observations at finitely many
times. -/
noncomputable def WeakSol.meanMany {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type}
    (X : WeakSol Φ h Ω) {m : ℕ} (t : Fin m → ℝ≥0) (ℓ : Fin m → D.H) (f : (Fin m → ℝ) →ᵇ ℝ) : ℝ :=
  letI := X.mΩ
  ∫ ω, f (fun j => inner ℝ (ℓ j) (X.u (t j) ω)) ∂X.P

/-- The same for an approximate solution. -/
noncomputable def ApproxSol.meanMany {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type}
    (X : ApproxSol Φ h Ω) {m : ℕ} (t : Fin m → ℝ≥0) (ℓ : Fin m → D.H) (f : (Fin m → ℝ) →ᵇ ℝ) : ℝ :=
  letI := X.mΩ
  ∫ ω, f (fun j => inner ℝ (ℓ j) (X.u (t j) ω)) ∂X.P

/-- **The limit theorem.** A sequence of approximate suitable solutions with uniform moments and errors
that tend to zero has a subsequence whose observations converge in law to those of a suitable solution
from the limiting datum. -/
theorem laws_limit {D : Dom} {ι : Type} [Countable ι] (Φ : Diffusion D ι) {h : D.H} {hn : ℕ → D.H}
    {Ωn : ℕ → Type} (X : ∀ n, ApproxSol Φ (hn n) (Ωn n)) (hX : IsApproxSeq Φ h X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω : Type) (Y : MartSol Φ h Ω), Y.IsSuitable ∧
      ∀ (m : ℕ) (t : Fin m → ℝ≥0) (ℓ : Fin m → D.H) (f : (Fin m → ℝ) →ᵇ ℝ),
        Tendsto (fun n => (X (φ n)).meanMany t ℓ f) atTop (𝓝 (Y.toWeakSol.meanMany t ℓ f)) := by
  obtain ⟨φ, hφ, Y, hY, hYm⟩ := Lim.limit_seq X hX
  refine ⟨φ, hφ, _, Y, hY, fun m t ℓ f => ?_⟩
  -- the finite family as a part of a sequence
  let d : ℕ → ℝ≥0 × D.H := fun j => if hj : j < m then (t ⟨j, hj⟩, ℓ ⟨j, hj⟩) else (0, 0)
  let g : (ℕ → ℝ) →ᵇ ℝ := f.compContinuous ⟨fun x (j : Fin m) => x j, by fun_prop⟩
  have hd : ∀ j : Fin m, d j = (t j, ℓ j) := fun j => dite_eq_left j.2
  have hg : ∀ {Ω : Type} (mΩ : MeasurableSpace Ω) (P : Measure Ω) (u : ℝ≥0 → Ω → D.H),
      Lim.mSeq mΩ P u d g = ∫ ω, f (fun j => inner ℝ (ℓ j) (u (t j) ω)) ∂P := fun mΩ P u => by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change f (fun j : Fin m => inner ℝ (d j).2 (u (d j).1 ω)) = _
    simp only [hd]
  have h1 := hYm d g
  simp only [hg] at h1
  exact h1

end NoFeller
