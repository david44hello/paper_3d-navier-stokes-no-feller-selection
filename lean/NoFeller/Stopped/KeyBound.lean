-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.DomGrad
public import NoFeller.Stopped.KeyBoundEnd

@[expose] public section

/-!
# Section 6: the energy identity at one time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem aemeasurable_res2 (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    AEMeasurable (fun q => res2 F f b q) (volume.restrict (Ioc 0 1)) :=
  aemeasurable_res2' F hf hb

theorem res2_int (h0 : 0 < lam) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) :
    ∃ C, 0 ≤ C ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫⁻ q in Ioc 0 t, res2 F f b q ≤ ENNReal.ofReal (C * (t + t ^ (1 / 2 + 4 * lam))) :=
  res2_int' F hf

/-- The energy identity for `w = u - V_b(q) - g` at one time, after Young's inequality. The smooth
solenoidal test `ψ` replaces `g` in the drift. -/
theorem key_bound (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ, D.IsSolTest ψ ∧ eLpNorm (fun x => g.1 x - ψ x) 2 D.vol ≤ ENNReal.ofReal δ ∧
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, ∀ u : D.H, D.dissip u < ⊤ → res2 F f b q < ⊤ →
        D.dissip (dev F g b q u) < ⊤ ∧ pot F f b q (dev F g b q u) < ⊤ ∧
        (D.dissip (dev F g b q u)).toReal ≤ 2 * (D.dissip u).toReal
          + 2 * (D.drift u (vb F b q) + D.drift u ψ + D.pair (dev F g b q u) (dvb F b q))
          + 2 * (pot F f b q (dev F g b q u)).toReal + 2 * (res2 F f b q).toReal
          + δ * (1 + ‖u‖ ^ 2 + (D.dissip u).toReal) := by
  obtain ⟨ψ, h1, h2, h3⟩ := key_bound' (F := F) hρ' hf hδ
  exact ⟨ψ, h1, h2, fun b hb q hq u hu _ => h3 b hb q hq u hu⟩

end NoFeller.Stp
