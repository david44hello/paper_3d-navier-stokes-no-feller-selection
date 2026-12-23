-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Separate
public import NoFeller.Final.Feller
public import NoFeller.Spectral
public import NoFeller.RayExists

@[expose] public section

/-!
# Incompatible limits (Section 7 of the paper), stopped-energy solutions
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The set of data and the two sequences of the stopped-energy assertion. -/
theorem stopped_dense_of_profile {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam)
    (D : Dom) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ A : Set D.H, D.DenseHs s A ∧ ∀ h ∈ A, ∃ h₀ h₁ : ℕ → D.H,
      (∀ n, D.HasSmoothRep (h₀ n) ∧ D.HasSmoothRep (h₁ n) ∧ h₀ n ∈ D.Hs s ∧ h₁ n ∈ D.Hs s) ∧
      Tendsto (fun n => D.sobNorm s (h₀ n - h)) atTop (𝓝 0) ∧
      Tendsto (fun n => D.sobNorm s (h₁ n - h)) atTop (𝓝 0) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion D ι), Separated Φ (fun X => X.IsStopped) h₀ h₁ :=
  ⟨goodData Q D s, goodData_dense h0 h8 Q D hs hs', fun _ hh => by
    obtain ⟨h₀, h₁, ⟨a, b, c⟩, d⟩ := goodData_separated h0 h8 Q D hh
    exact ⟨h₀, h₁, a, b, c, d⟩⟩

/-- **Theorem 1.1, last paragraph, first part.** From results of the preprint of Buckmaster, Coiculescu
and Li: on `ℝ³` and on the torus, for every `0 ≤ s < 1/2`, there is a dense set of data in `H^s_σ`,
independent of the diffusion, at which the separation of Theorem 1.1 (ii) holds for all weak
solutions with the expected energy inequality at bounded stopping times. At these data no selection of
such solutions has the Feller property, also with the topology of `H^s_σ` for the data. -/
theorem stopped_dense {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) (O : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ A : Set O.H, O.DenseHs s A ∧ ∀ h ∈ A,
      (∃ h₀ h₁ : ℕ → O.H, Approximate O s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι), Separated Φ (fun X => X.IsStopped) h₀ h₁) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι) (X : Selection Φ s fun Y => Y.IsStopped)
        (hh : h ∈ O.Hs s), ¬ X.FellerAt ⟨h, hh⟩ := by
  obtain ⟨R⟩ := exists_ray Z Y W H G
  obtain ⟨lam, h0, h8, ⟨Q⟩⟩ := exists_profile_of_ray R (δ := 1 / 8) (by norm_num)
  obtain ⟨A, hA, key⟩ := stopped_dense_of_profile h0 h8 Q O hs hs'
  refine ⟨A, hA, fun h hh => ?_⟩
  obtain ⟨h₀, h₁, a, b, c, d⟩ := key h hh
  exact ⟨⟨h₀, h₁, ⟨a, b, c⟩, d⟩, fun ι _ Φ X hs => X.not_fellerAt ⟨h, hs⟩ ⟨a, b, c⟩ (d ι Φ)⟩

end NoFeller
