-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Center.Prevalent
public import NoFeller.Center.Solutions

@[expose] public section

/-!
# Any center: prevalence, and translation of solutions (last part of Section 7 of the paper)
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- These data are prevalent in `H^s_σ`. The witness is the law of `ψ(· - y)` for uniform `y`. -/
theorem centered_prevalent (D : Dom) {s : ℝ} {ψ : D.H} (hψ : ψ ∈ D.Hs s) :
    D.Prevalent s (centeredData D s ψ) := centered_prevalent_aux D hψ

/-- The translated diffusion `u ↦ τ_y G(τ_{-y} u)`. It is globally Lipschitz with the same constant. -/
theorem exists_translate {D : Dom} {ι : Type} (Φ : Diffusion D ι) (y : E3) :
    ∃ Φ' : Diffusion D ι, ∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k) := exists_translate_aux Φ y

/-- Suitable solutions can be translated: the translated path is a suitable solution for the
translated diffusion on the same probability space. -/
theorem translate_suitable {D : Dom} {ι : Type} {Φ Φ' : Diffusion D ι} {y : E3}
    (hΦ : ∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k)) {h h' : D.H} (hh : h' = D.trH y h)
    {Ω : Type} (X : MartSol Φ h Ω) (hX : X.IsSuitable) :
    ∃ Y : MartSol Φ' h' Ω, Y.IsSuitable ∧ (∀ t ω, Y.u t ω = D.trH y (X.u t ω)) ∧
      ∀ S, MeasurableSet[X.mΩ] S → MeasurableSet[Y.mΩ] S ∧ Y.P S = X.P S :=
  translate_suitable_aux hΦ hh X hX

end NoFeller
