-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Profile
public import NoFeller.Cut.Build

@[expose] public section

/-!
# One localized trace and different approaches to it (Section 3 of the paper)
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **Proposition 3.1.** Localized families exist on every domain at every small radius, with a
trace that is arbitrarily small in `H^s`, `0 ≤ s < 1/2`, and attained in `H^s`. -/
theorem prop_3_1 {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → ∃ F : CutFamily Q D ρ, D.sobNorm s F.ψ < η ∧
      ∀ b ∈ Icc (0 : ℝ) 1, Tendsto (fun t => D.sobNorm s (F.VH b t - F.ψ)) (𝓝[>] 0) (𝓝 0) := by
  have _ := h8
  exact Cut.main h0 Q D hs hs' hη

end NoFeller
