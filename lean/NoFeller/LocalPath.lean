-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Local.Interface
public import NoFeller.LocalPath.Final

@[expose] public section

/-!
# The deterministic part of the local estimate (Section 5 of the paper)
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **The centered estimate for one path.** There is a number `Λ` that depends only on the family and
on `g`, and for every bound `B` a time `T₀`, such that every path with the properties `NearPath` up to a time
`T ≤ T₀` stays close to `V_b(t)` on the balls of radius `R √t`, with a constant that does not depend on
`b`, `ε`, `T` or the path. -/
theorem near_path_bound {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (F : CutFamily Q D ρ) {a κ : ℝ} (ha : lam < a)
    (ha' : a < 2 * lam) (hκ : 0 < κ) (hκ' : 1 / 2 + 2 * a + κ < 1) {g : D.H} (hg : D.Centered g)
    {ι : Type} [Countable ι] (Φ : Diffusion D ι) :
    ∃ Λ > (0 : ℝ), ∀ B : ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ R ≥ (1 : ℝ), ∃ C : ℝ,
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ (ε : ℝ≥0) (hε : 0 < ε), ∀ T : ℝ, T ≤ T₀ → (ε : ℝ) ≤ T →
        ∀ (u M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℕ → ℝ≥0 → ℝ),
          NearPath F Φ b ε (F.VH b ε + D.mollH ε hε g) a κ Λ B T u M p N →
          ∀ t : ℝ≥0, ε ≤ t → (t : ℝ) ≤ T →
            ∫ x in Metric.ball (0 : E3) (R * √t), ‖(u (t - ε) - F.VH b t).1 x‖ ^ 2 ∂D.vol
              ≤ C * (t : ℝ) ^ (1 / 2 + 2 * a) := by
  exact Pth.path_bound h0 h8 hρ hρ' F ha ha' hκ hκ' hg Φ

end NoFeller
