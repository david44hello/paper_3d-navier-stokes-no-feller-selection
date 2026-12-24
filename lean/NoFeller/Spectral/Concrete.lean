-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Compact
public import NoFeller.Spectral.Evolution
import Mathlib

@[expose] public section

/-!
# The free linear flow in similarity variables as an instance of `FreeSys`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology

/-- The free linear flow at viscosity one. -/
noncomputable def freeSys : FreeSys EnergySpace Ten where
  S := freeT
  K := KT
  C := 54
  C_pos := by norm_num
  S_zero := freeT_zero
  S_add _ _ hs ht := freeT_add hs ht
  S_norm _ hs := norm_freeT_le hs
  S_cont := continuousOn_freeT
  S_adj := continuousOn_adjoint_freeT
  K_norm := norm_KT_le'
  K_zero _ hh := KT_of_nonpos hh
  K_add _ _ hs ht := KT_add hs ht

/-- Bounded backgrounds that are continuous in time in the uniform norm and vanish at infinity. -/
structure Bg (U : ℝ → Space3 → Space3) (C : ℝ) : Prop where
  pos : 0 < C
  bdd : ∀ τ, Bdd (U τ) C
  van : ∀ τ, Van (U τ)
  unif : ∀ τ₀, ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ y, ‖U τ y - U τ₀ y‖ ≤ ε

/-- The coefficient of the linearized equation. -/
noncomputable def coef (U : ℝ → Space3 → Space3) (τ : ℝ) : EnergySpace →L[ℝ] Ten :=
  (fluxT (U τ)).comp SolenoidalSubmodule.subtypeL

theorem coef_apply (U : ℝ → Space3 → Space3) (τ : ℝ) (u : EnergySpace) : coef U τ u = fluxT (U τ) u.1 := rfl

theorem norm_coef_sub_le {V W : Space3 → Space3} {C D ε : ℝ} (hV : Bdd V C) (hW : Bdd W D) (hε : 0 ≤ ε)
    (h : ∀ y, ‖V y - W y‖ ≤ ε) :
    ‖(fluxT V).comp SolenoidalSubmodule.subtypeL - (fluxT W).comp SolenoidalSubmodule.subtypeL‖ ≤ 2 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  exact (fluxT V - fluxT W).le_of_opNorm_le (norm_fluxT_sub_le hV hW h) u.1

theorem Bg.good {U : ℝ → Space3 → Space3} {C : ℝ} (hU : Bg U C) : freeSys.Good (coef U) (2 * C) where
  cont := by
    refine Metric.continuous_iff'.2 fun τ₀ ε hε => ?_
    filter_upwards [hU.unif τ₀ (ε / 4) (by positivity)] with τ hτ
    rw [dist_eq_norm]
    exact (norm_coef_sub_le (hU.bdd τ) (hU.bdd τ₀) (by positivity) hτ).trans_lt (by linarith)
  pos := by have := hU.pos; positivity
  bound r := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hU.pos; positivity) fun u => ?_
    exact (fluxT (U r)).le_of_opNorm_le (norm_fluxT_le (hU.bdd r)) u.1
  compact r h _ := isCompactOperator_KU (hU.bdd r) (hU.van r) h

end NoFeller.Spectral
