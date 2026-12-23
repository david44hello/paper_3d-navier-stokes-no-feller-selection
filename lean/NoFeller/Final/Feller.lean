-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Separate

@[expose] public section

/-!
# No selection is Feller

The sentence "In particular no such selection is Feller, even with the stronger initial topology" of
Theorem 1.1, for any class of solutions.
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {D : Dom} {ι : Type}

/-- At a datum with separated approximations no selection has the Feller property. -/
theorem Selection.not_fellerAt {Φ : Diffusion D ι} {s : ℝ}
    {Cl : ∀ {h : D.H} {Ω : Type}, WeakSol Φ h Ω → Prop} (S : Selection Φ s Cl) (h : D.Hs s)
    {h₀ h₁ : ℕ → D.H} (ha : Approximate D s h.1 h₀ h₁)
    (hs : Separated Φ (fun X => Cl X) h₀ h₁) : ¬ S.FellerAt h := by
  intro hF
  obtain ⟨T, hT, hs⟩ := hs
  obtain ⟨ℓ, θ, hθ, hθ2, N, hs⟩ := hs (T / 2) (by positivity) (NNReal.half_lt_self hT.ne')
  obtain ⟨mem, lim0, lim1⟩ := ha
  let f : D.H →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => θ (inner ℝ ℓ v))
    (hθ.comp (continuous_const.inner continuous_id)) 1 fun v => by
      rw [Real.norm_of_nonneg (hθ2 _).1]; exact (hθ2 _).2
  have l0 := hF (T / 2) (by positivity) f (fun n => ⟨h₀ n, (mem n).2.2.1⟩) lim0
  have l1 := hF (T / 2) (by positivity) f (fun n => ⟨h₁ n, (mem n).2.2.2⟩) lim1
  have key := le_of_tendsto_of_tendsto (l0.add_const (1 / 2)) l1 (by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hs n hn n hn _ _ _ _ (S.mem ⟨h₀ n, (mem n).2.2.1⟩) (S.mem ⟨h₁ n, (mem n).2.2.2⟩))
  linarith

end NoFeller
