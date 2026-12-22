-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.DomInt

@[expose] public section

/-!
# Section 6: the background with the smooth field added, its residual, and the deviation
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- `f` is the representative of `g` in `Dom.Nice`, with one bound for `f` and `∇f`. -/
structure NiceRep (D : Dom) (g : D.H) (f : E3 → E3) (C₀ : ℝ) : Prop where
  per : Per D f
  ae : g.1 =ᵐ[D.vol] f
  bound : ∀ x, ‖f x‖ ≤ C₀
  dbound : ∀ x, ‖fderiv ℝ f x‖ ≤ C₀
  grad : MemLp (fderiv ℝ f) 2 D.vol

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

/-- The field `V_b(q)` as a periodic test. -/
noncomputable def vb (F : CutFamily Q D ρ) (b q : ℝ) : E3 → E3 := D.ext (F.V b q)

/-- Its time derivative as a periodic test. -/
noncomputable def dvb (F : CutFamily Q D ρ) (b q : ℝ) : E3 → E3 :=
  D.ext fun x => deriv (fun r => F.V b r x) q

/-- `V = V_b + g`. -/
noncomputable def vt (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) (x : E3) : E3 := vb F b q x + f x

/-- The columns of `D' = D_b - ∇g + g ⊗ V + V_b ⊗ g`. -/
noncomputable def resid (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) (j : Fin 3) (x : E3) : E3 :=
  F.defect b q j x - fderiv ℝ f x (ej j) + vt F f b q x j • f x + f x j • vb F b q x

/-- `‖V w‖²`. -/
noncomputable def pot (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) (w : D.H) : ℝ≥0∞ :=
  ∫⁻ x, ‖vt F f b q x‖ₑ ^ 2 * ‖w.1 x‖ₑ ^ 2 ∂D.vol

/-- `‖D'‖²`. -/
noncomputable def res2 (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) : ℝ≥0∞ :=
  ∑ j, ∫⁻ x, ‖resid F f b q j x‖ₑ ^ 2 ∂D.vol

/-- The deviation `w = u - V_b(q) - g`. -/
noncomputable def dev (F : CutFamily Q D ρ) (g : D.H) (b q : ℝ) (u : D.H) : D.H := u - F.VH b q - g

/-- The weighted energy density `q^{-d} (‖∇w‖² + q⁻¹ ‖w‖²)`, `d = 1/2 + 2a`. -/
noncomputable def den {D : Dom} (a q : ℝ) (w : D.H) : ℝ≥0∞ :=
  ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * (D.dissip w + ENNReal.ofReal q⁻¹ * ‖w‖ₑ ^ 2)

/-- The right side of the equation of `w`, tested with `φ`. -/
noncomputable def flux (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) (w : D.H) (φ : E3 → E3) : ℝ :=
  ∫ x, (inner ℝ (w.1 x) (lap3 φ x) + inner ℝ (vt F f b q x) (fderiv ℝ φ x (w.1 x))
    + inner ℝ (w.1 x) (fderiv ℝ φ x (vt F f b q x)) + inner ℝ (w.1 x) (fderiv ℝ φ x (w.1 x))
    + ∑ j, inner ℝ (resid F f b q j x) (fderiv ℝ φ x (ej j))) ∂D.vol

/-- The tested noise of a path, defined by the equation. -/
noncomputable def noise {D : Dom} (h : D.H) (u : ℝ≥0 → D.H) (φ : E3 → E3) (t : ℝ≥0) : ℝ :=
  D.pair (u t) φ - D.pair h φ - timeInt t fun r => D.drift (u r) φ

end NoFeller.Stp
