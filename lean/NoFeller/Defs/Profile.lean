-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Fluid

@[expose] public section

/-!
# The unstable background and the localized families

`Profile lam` is the conclusion of Proposition 2.1 of the paper and `CutFamily` that of
Proposition 3.1. Both are objects that the project constructs, not inputs.
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- `ψ₊(y) = e^{τ/2} A(e^{τ/2} y)`. -/
noncomputable def zoom (A : E3 → E3) (τ : ℝ) (y : E3) : E3 :=
  Real.exp (τ / 2) • A (Real.exp (τ / 2) • y)

/-- The heat semigroup at time one, `e^Δ f`. -/
noncomputable def heatOne (f : E3 → E3) (y : E3) : E3 :=
  ∫ z, ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-‖y - z‖ ^ 2 / 4)) • f z

/-- `f` solves the equation linearized at `U` on `[σ, T]` in similarity variables,
`∂_τ f = Δ f + (y·∇ + 1) f / 2 - P div (U ⊗ f + f ⊗ U)`: it is continuous with values in `H`, its
gradient is square integrable and the equation holds on solenoidal tests. -/
structure IsLinSol (U : ℝ → E3 → E3) (σ T : ℝ) (f : ℝ → Dom.space.H) : Prop where
  continuous : ContinuousOn f (Icc σ T)
  gradient : ∫⁻ τ in Icc σ T, Dom.space.dissip (f τ) < ⊤
  equation : ∀ φ, Dom.space.IsSolTest φ → ∀ τ ∈ Icc σ T,
    Dom.space.pair (f τ) φ = Dom.space.pair (f σ) φ + ∫ r in σ..τ, ∫ y,
      (inner ℝ ((f r).1 y) (lap3 φ y - (2⁻¹ : ℝ) • fderiv ℝ φ y y - φ y)
        + inner ℝ (U r y) (fderiv ℝ φ y ((f r).1 y)) + inner ℝ ((f r).1 y) (fderiv ℝ φ y (U r y)))

/-- The range of `τ ↦ f τ` is relatively compact in every `H^k`. -/
def CompactRange (f : ℝ → E3 → E3) : Prop :=
  ∀ k : ℕ, (∀ τ, MemLp (iteratedFDeriv ℝ k (f τ)) 2 volume) ∧
    TotallyBounded {F : Lp (E3 [×k]→L[ℝ] E3) 2 (volume : Measure E3) |
      ∃ τ, F =ᵐ[volume] iteratedFDeriv ℝ k (f τ)}

/-- A background and a mode as in Proposition 2.1, at viscosity one and with growth exponent
`lam`. -/
structure Profile (lam : ℝ) where
  /-- the period `P` in similarity time -/
  per : ℝ
  /-- the background `U` -/
  U : ℝ → E3 → E3
  /-- the mode `B` without its growth factor -/
  B : ℝ → E3 → E3
  /-- the datum `A` -/
  A : E3 → E3
  per_pos : 0 < per
  U_smooth : ContDiff ℝ ∞ (Function.uncurry U)
  U_periodic : ∀ τ, U (τ + per) = U τ
  U_div : ∀ τ y, div3 (U τ) y = 0
  /-- The spatial derivatives of `U` of each fixed order are bounded. -/
  U_bounded : ∀ k : ℕ, ∃ C, ∀ τ y, ‖iteratedFDeriv ℝ k (U τ) y‖ ≤ C
  /-- `∂_τ U = Δ U + (y·∇ + 1) U / 2 - P div (U ⊗ U)`. -/
  U_equation : ∀ τ φ, Dom.space.IsSolTest φ →
    ∫ y, inner ℝ (deriv (fun r => U r y) τ - lap3 (U τ) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (U τ) y y + U τ y)) (φ y)
      = ∫ y, inner ℝ (U τ y) (fderiv ℝ φ y (U τ y))
  /-- `u_*(t, x) = t^{-1/2} U(log t, x/√t)` has the datum `A`, smooth off zero, nonzero, discretely
  homogeneous, with `|∇^j A(x)| ≤ C_j |x|^{-1-j}`. -/
  A_smooth : ContDiffOn ℝ ∞ A {0}ᶜ
  A_bound : ∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ j A x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ)
  A_homogeneous : ∀ x, A (Real.exp (per / 2) • x) = Real.exp (-per / 2) • A x
  A_ne_zero : ∃ x, x ≠ 0 ∧ A x ≠ 0
  /-- The difference from the heat evolution of `A` is continuous and periodic in `H²`. -/
  remainder : ∀ k ≤ 2, (∀ τ, MemLp (iteratedFDeriv ℝ k fun y => U τ y - heatOne (zoom A τ) y) 2
      (volume : Measure E3)) ∧ ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y =>
        iteratedFDeriv ℝ k (fun z => U τ z - heatOne (zoom A τ) z) y
          - iteratedFDeriv ℝ k (fun z => U τ₀ z - heatOne (zoom A τ₀) z) y) 2
        (volume : Measure E3)) (𝓝 τ₀) (𝓝 0)
  B_smooth : ContDiff ℝ ∞ (Function.uncurry B)
  B_div : ∀ τ y, div3 (B τ) y = 0
  B_compact : CompactRange B
  /-- `e^{λτ} B(τ)` solves the linearized equation. -/
  B_equation : ∀ f : ℝ → Dom.space.H, (∀ τ, (f τ).1 =ᵐ[volume] fun y => Real.exp (lam * τ) • B τ y) →
    ∀ σ T, σ ≤ T → IsLinSol U σ T f
  B_mem : ∀ τ, ∃ f : Dom.space.H, f.1 =ᵐ[volume] B τ
  /-- `inf_τ ‖B(τ)‖_{L²(B_{R_*})} > 0`. -/
  B_lower : ∃ R > 0, ∃ c > 0, ∀ τ, c ≤ ∫ y in Metric.ball (0 : E3) R, ‖B τ y‖ ^ 2
  /-- (3): every solution of the linearized equation, from any datum in `H`, grows at most like
  `e^{β(τ-σ)}` for every `β > λ`. -/
  growth : ∀ β > lam, ∃ C, ∀ σ T, σ ≤ T → ∀ f, IsLinSol U σ T f →
    ‖f T‖ ≤ C * Real.exp (β * (T - σ)) * ‖f σ‖
  /-- The linearized evolution exists for every datum in `H`. -/
  evolution : ∀ σ (f₀ : Dom.space.H), ∃ f, f σ = f₀ ∧ ∀ T, σ ≤ T → IsLinSol U σ T f

variable {lam : ℝ}

/-- `u_*(t, x) = t^{-1/2} U(log t, x/√t)`. -/
noncomputable def Profile.uStar (Q : Profile lam) (t : ℝ) (x : E3) : E3 :=
  (√t)⁻¹ • Q.U (Real.log t) ((√t)⁻¹ • x)

/-- `X(t, x) = t^{λ-1/2} B(log t, x/√t)`. -/
noncomputable def Profile.X (Q : Profile lam) (t : ℝ) (x : E3) : E3 :=
  t ^ (lam - 1 / 2) • Q.B (Real.log t) ((√t)⁻¹ • x)

/-- The localized fields of Proposition 3.1 on the domain `D`, with support in the ball of radius
`ρ`. The columns `defect b t j` form the tensor `D_b`. -/
structure CutFamily (Q : Profile lam) (D : Dom) (ρ : ℝ) where
  /-- the fields `V_b(t)` -/
  V : ℝ → ℝ → E3 → E3
  /-- the same fields as elements of `H` -/
  VH : ℝ → ℝ → D.H
  /-- the common trace `ψ` -/
  ψ : D.H
  /-- the tensor `D_b` -/
  defect : ℝ → ℝ → Fin 3 → D.L2
  /-- the constant -/
  C : ℝ
  VH_eq : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, (VH b t).1 =ᵐ[D.vol] V b t
  smooth : ∀ b ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (Function.uncurry (V b)) (Ioc 0 1 ×ˢ univ)
  div_free : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, div3 (V b t) x = 0
  support : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, tsupport (V b t) ⊆ Metric.ball 0 ρ
  core : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E3) (ρ / 4),
    V b t x = Q.uStar t x + b • Q.X t x
  size : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ‖V b t x‖ ≤ C / (√t + ‖x‖)
  gradient : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    eLpNorm (fderiv ℝ (V b t)) 2 volume ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))
  trace : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ‖VH b t - ψ‖ ≤ C * t ^ (1 / 4 : ℝ)
  /-- `∂_t V - ΔV + div (V ⊗ V) + ∇p = div D_b`, on solenoidal tests. -/
  equation : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ φ, D.IsSolTest φ →
    ∫ x, (inner ℝ (deriv (fun r => V b r x) t - lap3 (V b t) x) (φ x)
        - inner ℝ (V b t x) (fderiv ℝ φ x (V b t x))) ∂D.vol
      = -∫ x, ∑ j, inner ℝ (defect b t j x) (fderiv ℝ φ x (EuclideanSpace.single j 1)) ∂D.vol
  defect_meas : ∀ b ∈ Icc (0 : ℝ) 1, ∀ j,
    AEStronglyMeasurable (fun r => defect b r j) (volume.restrict (Ioc 0 1))
  defect_bound : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    ∫⁻ r in Ioc 0 t, ∑ j, ‖defect b r j‖ₑ ^ 2 ≤ ENNReal.ofReal (C * (t + t ^ (1 / 2 + 4 * lam)))

end NoFeller
