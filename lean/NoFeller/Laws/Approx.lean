-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Suitable

@[expose] public section

/-!
# Approximate suitable solutions

One structure for exact suitable solutions and for the solutions of a splitting scheme, with explicit
error terms. The limit theorem (`laws_limit`), the scheme (`scheme_exists`) and the reduction of the
closure theorem (`suitable_seq`) are proved independently of each other on this interface.
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

/-- The pressure `∑ R_i R_j (u_i b_j)` of the flux `u ⊗ b`. -/
structure Dom.IsPressure₂ (D : Dom) (u b : D.H) (p : E3 → ℝ) : Prop where
  mem : MemLp p 2 D.vol
  equation : ∀ φ : E3 → ℝ, D.IsTest φ → ∫ x, p x * lapS φ x ∂D.vol
    = -∫ x, ∑ i, ∑ j, u.1 x i * b.1 x j * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) ∂D.vol
  mean : D ≠ .space → ∫ x, p x ∂D.vol = 0

/-- Bounded weights: nonnegative smooth functions with bounded derivatives of every order. They contain
the weights of `Dom.IsWeight`. -/
structure Dom.IsBddWeight (D : Dom) (χ : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  nonneg : ∀ x, 0 ≤ χ x
  bounded : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ C
  periodic : D ≠ .space → ∀ (k : Fin 3 → ℤ) x, χ (x + latt k) = χ x

/-- The drift with the advecting velocity `b`: `∫ u · Δφ + ∫ (u ⊗ b) : ∇φ`. -/
noncomputable def Dom.drift₂ (D : Dom) (u b : D.H) (φ : E3 → E3) : ℝ :=
  ∫ x, (inner ℝ (u.1 x) (lap3 φ x) + inner ℝ (u.1 x) (fderiv ℝ φ x (b.1 x))) ∂D.vol

/-- `∫ [e Δχ + (e b + p u)·∇χ]` with `e = |u|²/2`. -/
noncomputable def Dom.fluxOn₂ (D : Dom) (χ : E3 → ℝ) (u b : D.H) (p : E3 → ℝ) : ℝ :=
  ∫ x, (‖u.1 x‖ ^ 2 / 2 * lapS χ x + fderiv ℝ χ x ((‖u.1 x‖ ^ 2 / 2) • b.1 x + p x • u.1 x)) ∂D.vol

/-- The local energy inequality from time `s` to time `t` on one path, up to the error `e`. Only the
noise directions in `F` are used, and the coefficient is taken at the velocity `v`. -/
def EnergyIneq₂ (Φ : Diffusion D ι) (F : Set ι) (χ : E3 → ℝ) (u v b : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ)
    (N : ℝ≥0 → ℝ) (e : ℝ≥0∞) (s t : ℝ≥0) : Prop :=
  ENNReal.ofReal (D.energyOn χ (u t) + timeIntFrom s t (fun r => D.dissipOn χ (u r))
    - (D.energyOn χ (u s) + timeIntFrom s t (fun r => D.fluxOn₂ χ (u r) (b r) (p r)
        + ∑' k, F.indicator (fun k => D.energyOn χ (Φ.G (v r) k)) k) + (N t - N s))) ≤ e

/-- An approximate suitable solution from the datum `h`: `u` is the velocity, `v` the velocity at which
the coefficient is taken, `b` the advecting velocity, `F` the set of noise directions in use. `errEq` and
`errEn` bound the errors in the weak equation and in the energy inequality on `[0, T]`. -/
structure ApproxSol (Φ : Diffusion D ι) (h : D.H) (Ω : Type) where
  /-- the events -/
  mΩ : MeasurableSpace Ω
  /-- the probability -/
  P : Measure Ω
  prob : IsProbabilityMeasure P
  /-- the filtration -/
  ℱ : Filtration ℝ≥0 mΩ
  /-- the Brownian motions -/
  W : ι → ℝ≥0 → Ω → ℝ
  brownian : IsCylBrownian ℱ P W
  /-- the noise directions in use -/
  F : Set ι
  /-- the velocity -/
  u : ℝ≥0 → Ω → D.H
  /-- the velocity in the coefficient -/
  v : ℝ≥0 → Ω → D.H
  /-- the advecting velocity -/
  b : ℝ≥0 → Ω → D.H
  /-- the pressure -/
  p : ℝ≥0 → Ω → E3 → ℝ
  /-- the error in the weak equation -/
  errEq : (E3 → E3) → ℝ≥0 → Ω → ℝ≥0∞
  /-- the error in the energy inequality -/
  errEn : (E3 → ℝ) → ℝ≥0 → Ω → ℝ≥0∞
  u_prog : IsProgressive ℱ u
  v_prog : IsProgressive ℱ v
  b_prog : IsProgressive ℱ b
  p_meas : Measurable fun z : ℝ≥0 × Ω × E3 => p z.1 z.2.1 z.2.2
  initial : ∀ᵐ ω ∂P, u 0 ω = h
  gradient : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => D.dissip (u r ω)) < ⊤
  b_norm : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖b r.toNNReal ω‖ ≤ ‖u r.toNNReal ω‖
  b_grad : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
    D.dissip (b r.toNNReal ω) ≤ D.dissip (u r.toNNReal ω)
  pressure : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
    D.IsPressure₂ (u r.toNNReal ω) (b r.toNNReal ω) (p r.toNNReal ω)
  equation : ∀ φ, D.IsSolTest φ → ∃ N : ℝ≥0 → Ω → ℝ,
    IsItoIntegral ℱ P W (fun k r ω => F.indicator (fun k => D.pair (Φ.G (v r ω) k) φ) k) N ∧
    ∀ᵐ ω ∂P, ∀ T, ∀ t ≤ T, ENNReal.ofReal |D.pair (u t ω) φ - (D.pair h φ
      + timeInt t (fun r => D.drift₂ (u r ω) (b r ω) φ) + N t ω)| ≤ errEq φ T ω
  energy : ∀ χ, D.IsBddWeight χ → ∃ N : ℝ≥0 → Ω → ℝ,
    IsItoIntegral ℱ P W (fun k r ω => F.indicator (fun k => ∫ x, χ x * inner ℝ ((v r ω).1 x)
      ((Φ.G (v r ω) k).1 x) ∂D.vol) k) N ∧
    ∀ᵐ ω ∂P, ∀ T,
      (∀ t ≤ T, EnergyIneq₂ Φ F χ (fun r => u r ω) (fun r => v r ω) (fun r => b r ω) (fun r => p r ω)
        (fun r => N r ω) (errEn χ T ω) 0 t) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t, s.toNNReal ≤ t → t ≤ T →
        EnergyIneq₂ Φ F χ (fun r => u r ω) (fun r => v r ω) (fun r => b r ω) (fun r => p r ω)
          (fun r => N r ω) (errEn χ T ω) s.toNNReal t

/-- Convergence to zero in probability, for random variables on different probability spaces. -/
def SmallInProb {Ω : ℕ → Type} {m : ∀ n, MeasurableSpace (Ω n)} (P : ∀ n, @Measure (Ω n) (m n))
    (X : ∀ n, Ω n → ℝ≥0∞) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n => P n {ω | δ < X n ω}) atTop (𝓝 0)

/-- A sequence of approximate solutions with uniform moments whose errors tend to zero. -/
structure IsApproxSeq (Φ : Diffusion D ι) (h : D.H) {hn : ℕ → D.H} {Ω : ℕ → Type}
    (X : ∀ n, ApproxSol Φ (hn n) (Ω n)) : Prop where
  data : Tendsto hn atTop (𝓝 h)
  directions : ∀ k, ∀ᶠ n in atTop, k ∈ (X n).F
  moment_u : ∀ T : ℝ≥0, ∃ (C : ℝ≥0) (Y : ∀ n, Ω n → ℝ≥0∞), ∀ n,
    Measurable[(X n).mΩ] (Y n) ∧ (∀ᵐ ω ∂(X n).P, ∀ t ≤ T, ‖(X n).u t ω‖ₑ ≤ Y n ω) ∧
      ∫⁻ ω, Y n ω ^ 4 ∂(X n).P ≤ C
  moment_grad : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n,
    ∫⁻ ω, (timeLInt T fun r => D.dissip ((X n).u r ω)) ^ 2 ∂(X n).P ≤ C
  moment_v : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∀ t ≤ T, ∫⁻ ω, ‖(X n).v t ω‖ₑ ^ 8 ∂(X n).P ≤ C
  close_v : ∀ T : ℝ≥0, SmallInProb (fun n => (X n).P)
    fun n ω => timeLInt T fun r => ‖(X n).v r ω - (X n).u r ω‖ₑ ^ 2
  close_b : ∀ T : ℝ≥0, SmallInProb (fun n => (X n).P)
    fun n ω => timeLInt T fun r => ‖(X n).b r ω - (X n).u r ω‖ₑ ^ 2
  small_eq : ∀ φ, D.IsSolTest φ → ∀ T : ℝ≥0, SmallInProb (fun n => (X n).P) fun n => (X n).errEq φ T
  small_en : ∀ χ, D.IsBddWeight χ → ∀ T : ℝ≥0, SmallInProb (fun n => (X n).P) fun n => (X n).errEn χ T

end NoFeller
