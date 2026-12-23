-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly
public import NoFeller.Romito
public import NoFeller.Final.AnyCenter
public import NoFeller.Final.Classes

@[expose] public section

/-!
# The main theorem

`stopped_dense` in `NoFeller/Assembly.lean` is the third main assertion. This file has the other three.
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **Theorem 1.1, (i) and (ii).** From results of the preprint of Buckmaster, Coiculescu and Li: on `ℝ³`
and on the torus, for every `0 ≤ s < 1/2`, there is a prevalent set in `H^s_σ`, independent of the
diffusion, such that from each of its points `h` and for every globally Lipschitz diffusion (i) there is
a continuum of global suitable solutions with pairwise mutually singular laws on every initial interval of positive length,
and (ii) two sequences of smooth data converge to `h` in `H^s_σ`, and for each small fixed `t > 0` some
bounded continuous function of one linear observation, which may depend on `t`, has means at time `t` that
differ by at least `1/2` along them, for all late indices and every choice of suitable solutions. In particular no selection of suitable solutions has the Feller property
at `h`, also with the topology of `H^s_σ` for the data. -/
theorem prevalent_no_feller {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) (O : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ S : Set O.H, O.Prevalent s S ∧ ∀ h ∈ S,
      (∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι), SingularContinuum Φ h) ∧
      (∃ h₀ h₁ : ℕ → O.H, Approximate O s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι), Separated Φ (fun X => X.InSuitable) h₀ h₁) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι) (X : Selection Φ s fun Y => Y.InSuitable)
        (hh : h ∈ O.Hs s), ¬ X.FellerAt ⟨h, hh⟩ := by
  obtain ⟨R⟩ := exists_ray Z Y W H G
  obtain ⟨lam, h0, h8, ⟨Q⟩⟩ := exists_profile_of_ray R (δ := 1 / 16) (by norm_num)
  obtain ⟨S, hS, key⟩ := prevalent_of_profile h0 h8 Q O hs hs'
  refine ⟨S, hS, fun h hh => ?_⟩
  obtain ⟨a, h₀, h₁, b, c⟩ := key h hh
  exact ⟨a, ⟨h₀, h₁, b, c⟩, fun ι _ Φ X hs => X.not_fellerAt ⟨h, hs⟩ b (c ι Φ)⟩

/-- **Theorem 1.1, last paragraph, second part.** From results of the preprint of Buckmaster, Coiculescu
and Li: for every `0 ≤ s < 1/2` the discontinuity holds on a dense set in `H^s_σ` for Romito's
heat-subtracted additive class on the mean-zero torus. At these data no selection of such solutions has the Feller property, also with the topology of `H^s_σ` for the data. -/
theorem romito_dense {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ A : Set Dom.torusZero.H, Dom.torusZero.DenseHs s A ∧ ∀ h ∈ A,
      (∃ h₀ h₁ : ℕ → Dom.torusZero.H, Approximate .torusZero s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion .torusZero ι), Φ.IsAdditive →
          Separated Φ (fun X => X.IsHeatSubtracted) h₀ h₁) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion .torusZero ι), Φ.IsAdditive →
        ∀ (X : Selection Φ s fun Y => Y.IsHeatSubtracted) (hh : h ∈ Dom.torusZero.Hs s),
          ¬ X.FellerAt ⟨h, hh⟩ := by
  obtain ⟨R⟩ := exists_ray Z Y W H G
  obtain ⟨lam, h0, h8, ⟨Q⟩⟩ := exists_profile_of_ray R (δ := 1 / 8) (by norm_num)
  refine ⟨goodData Q .torusZero s, goodData_dense h0 h8 Q .torusZero hs hs', fun h hh => ?_⟩
  obtain ⟨ρ, F, g, ε, hρ0, hρ, hg, ε0, εlim, happ⟩ := goodData_sequences Q .torusZero hh
  suffices sep : ∀ (ι : Type) [Countable ι] (Φ : Diffusion .torusZero ι), Φ.IsAdditive →
      Separated Φ (fun X => X.IsHeatSubtracted) (fun n => F.VH 0 (ε n) + g) (fun n => F.VH 1 (ε n) + g) from
    ⟨⟨_, _, happ, sep⟩, fun ι _ Φ hΦ X hs => X.not_fellerAt ⟨h, hs⟩ happ (sep ι Φ hΦ)⟩
  intro ι _ Φ hΦ
  refine separated_of_near h0 hρ0 hρ F (a := 3 / 2 * lam) (by linarith) (fun X => X.IsHeatSubtracted)
    (data := fun b n => F.VH b (ε n) + g) (g := g) εlim fun R _ => ?_
  obtain ⟨T0, hT0, hT1, key⟩ := romito_estimate h0 h8 Q hρ0 hρ F (a := 3 / 2 * lam) (by linarith)
    (by linarith) hg Φ hΦ (η := 1 / 4) (by norm_num)
  refine ⟨1, T0, zero_le_one, hT0, fun b hb n t hnt htT Ω X hX => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans (key b hb (ε n) t (ε0 n) hnt htT Ω X hX)
  have h2 := lt_of_lt_of_le hω (Dom.torusZero.ballNorm_le _ _)
  rwa [one_mul, ← sub_sub] at h2

end NoFeller
