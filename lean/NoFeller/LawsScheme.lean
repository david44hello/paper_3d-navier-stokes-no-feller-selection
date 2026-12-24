-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
public import NoFeller.LawsScheme.Wiener
public import NoFeller.LawsScheme.SeqLim

@[expose] public section

/-!
# A splitting scheme for the stochastic Navier--Stokes equations

Implicit steps for the Laplacian (the resolvent `(1 - τ Δ)⁻¹`), explicit steps for the transport by the
mollified velocity and for the noise. The velocity is constant between the grid times. The files in
`LawsScheme/` prove the energy estimates of one step, the uniform moments and the bounds for both errors.
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **The scheme.** For every datum there is a sequence of approximate suitable solutions with uniform
moments and errors that tend to zero. The Brownian motions are built from the one of `exists_brownian`. -/
theorem scheme_exists {D : Dom} {ι : Type} [Countable ι] (Φ : Diffusion D ι) (h : D.H) :
    ∃ (Ωn : ℕ → Type) (X : ∀ n, ApproxSol Φ h (Ωn n)), IsApproxSeq Φ h X := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hP, hBW⟩ := Sch.exists_cylBrownian ι
  obtain ⟨Q, hQ⟩ := Sch.exists_seq Φ h
  exact ⟨fun _ => Ω, _, Sch.scheme_isApproxSeq hBW Φ h hQ⟩

end NoFeller
