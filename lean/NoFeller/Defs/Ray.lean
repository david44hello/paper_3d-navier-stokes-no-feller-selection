-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Background
public import NoFeller.Defs.Profile

@[expose] public section

/-!
# The ray of exact backgrounds

`BackgroundRay` is what Section 2.1 of the paper proves: at one fixed viscosity the exact
background of BCL continues to every lifting radius `R ≥ R₀`, with the properties (5) and (6) of the
paper, and at `R₀` it has the growing mode. It is an object that the project constructs, not an
input.
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The heat evolution of a datum in similarity variables at viscosity `ν`, `e^{νΔ} A_τ`. -/
noncomputable def heatVisc (ν : ℝ) (f : E3 → E3) (y : E3) : E3 :=
  ∫ z, ((4 * Real.pi * ν) ^ (-(3 / 2) : ℝ) * Real.exp (-‖y - z‖ ^ 2 / (4 * ν))) • f z

/-- Exact unforced backgrounds `U_R`, `R ≥ R₀`, at viscosity `ν`, with period `P_R = 2 c / R`. -/
structure BackgroundRay where
  /-- the viscosity -/
  ν : ℝ
  /-- the cell length -/
  c : ℝ
  /-- the first lifting radius -/
  R₀ : ℝ
  /-- the background `U_R(τ, y)` -/
  U : ℝ → ℝ → E3 → E3
  /-- the datum for `U_R` -/
  A : ℝ → E3 → E3
  ν_pos : 0 < ν
  c_pos : 0 < c
  R₀_pos : 0 < R₀
  /-- the periods are at most one -/
  per_le : 2 * c / R₀ ≤ 1
  smooth : ∀ R ≥ R₀, ContDiff ℝ ∞ (Function.uncurry (U R))
  periodic : ∀ R ≥ R₀, ∀ τ, U R (τ + 2 * c / R) = U R τ
  div_free : ∀ R ≥ R₀, ∀ τ y, div3 (U R τ) y = 0
  /-- `∂_τ U = ν Δ U + (y·∇ + 1) U / 2 - P div (U ⊗ U)`. -/
  equation : ∀ R ≥ R₀, ∀ τ φ, Dom.space.IsSolTest φ →
    ∫ y, inner ℝ (deriv (fun r => U R r y) τ - ν • lap3 (U R τ) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (U R τ) y y + U R τ y)) (φ y)
      = ∫ y, inner ℝ (U R τ y) (fderiv ℝ φ y (U R τ y))
  /-- The spatial derivatives of each `U_R` of each fixed order are bounded. -/
  bounded : ∀ R ≥ R₀, ∀ k : ℕ, ∃ C, ∀ τ y, ‖iteratedFDeriv ℝ k (U R τ) y‖ ≤ C
  /-- (5): `R ↦ U_R(P_R ·, ·)` is continuous with values in `C(ℝ/ℤ; C₀(ℝ³))`. -/
  vanishing : ∀ R ≥ R₀, ∀ r > 0, ∃ L, ∀ τ y, L ≤ ‖y‖ → ‖U R τ y‖ ≤ r
  continuous : ∀ R ≥ R₀, ∀ r > 0, ∃ δ > 0, ∀ R' ≥ R₀, |R' - R| < δ → ∀ θ y,
    ‖U R' (2 * c / R' * θ) y - U R (2 * c / R * θ) y‖ ≤ r
  /-- (6), first part: a bound in `L^∞_τ W^{1,∞}_y` for all `R`. -/
  uniform : ∃ C, ∀ R ≥ R₀, ∀ τ y, ‖U R τ y‖ ≤ C ∧ ‖fderiv ℝ (U R τ) y‖ ≤ C
  /-- (6), second part: for large `R` the gradient is small outside the rings
  `R/L ≤ ρ ≤ L R`. -/
  rings : ∀ r > 0, ∃ L ≥ 1, ∃ R₁ ≥ R₀, ∀ R ≥ R₁, ∀ τ y,
    (cylRad y < R / L ∨ L * R < cylRad y) → ‖fderiv ℝ (U R τ) y‖ ≤ r
  /-- The datum: smooth off zero, nonzero, discretely homogeneous, `|∇^j A(x)| ≤ C_j |x|^{-1-j}`. -/
  A_smooth : ∀ R ≥ R₀, ContDiffOn ℝ ∞ (A R) {0}ᶜ
  A_bound : ∀ R ≥ R₀, ∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 →
    ‖iteratedFDeriv ℝ j (A R) x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ)
  A_homogeneous : ∀ R ≥ R₀, ∀ x, A R (Real.exp (c / R) • x) = Real.exp (-c / R) • A R x
  A_ne_zero : ∀ R ≥ R₀, ∃ x, x ≠ 0 ∧ A R x ≠ 0
  /-- The difference from the heat evolution of the datum is continuous in `H²`. -/
  remainder : ∀ R ≥ R₀, ∀ k ≤ 2,
    (∀ τ, MemLp (iteratedFDeriv ℝ k fun y => U R τ y - heatVisc ν (zoom (A R) τ) y) 2
      (volume : Measure E3)) ∧ ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y =>
        iteratedFDeriv ℝ k (fun z => U R τ z - heatVisc ν (zoom (A R) τ) z) y
          - iteratedFDeriv ℝ k (fun z => U R τ₀ z - heatVisc ν (zoom (A R) τ₀) z) y) 2
        (volume : Measure E3)) (𝓝 τ₀) (𝓝 0)
  /-- the exponent of the mode at `R₀` -/
  σ : ℝ
  σ_pos : 0 < σ
  σ_lt : σ < 1 / 4
  mode : ∃ b, IsEnergyMode ν (2 * c / R₀) σ (U R₀) b

end NoFeller
