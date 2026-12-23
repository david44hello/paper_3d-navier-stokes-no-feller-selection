-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.JointVer
import Mathlib

@[expose] public section

/-!
# The algebra of the local energy identity at one point

The letters stand for values at one point: `χ, χd, lχ` for the weight, its gradient and its Laplacian; `V, V', lV, dV`
for the background, its derivatives, its Laplacian and its time derivative; `w, g` for the deviation and its derivatives;
`D` for the tensor and `p, pV` for the two pressures.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem inn3 (a b : E3) : (inner ℝ a b : ℝ) = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem nsq3 (a : E3) : ‖a‖ ^ 2 = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
  rw [← real_inner_self_eq_norm_sq, inn3]

/-- `V · ∇(χ w·φ)`, in the form with one derivative on each factor. -/
noncomputable def Apt (χ : ℝ) (χd : Fin 3 → ℝ) (V w φ : E3) (g φ' : Fin 3 → E3) : ℝ :=
  χ * (∑ j, V j * (inner ℝ (g j) φ + inner ℝ w (φ' j))) + (∑ j, χd j * V j) * inner ℝ w φ

/-- `w · ∇(χ V·φ)`. -/
noncomputable def Bpt (χ : ℝ) (χd : Fin 3 → ℝ) (V w φ : E3) (V' φ' : Fin 3 → E3) : ℝ :=
  (∑ j, χd j * w j) * inner ℝ V φ + χ * ∑ j, w j * (inner ℝ (V' j) φ + inner ℝ V (φ' j))

/-- `∑ ∂_j(w · χ ∂_j V)`. -/
noncomputable def Xpt (χ : ℝ) (χd : Fin 3 → ℝ) (V' : Fin 3 → E3) (lV w : E3) (g : Fin 3 → E3) : ℝ :=
  χ * inner ℝ w lV + ∑ j, (χd j * inner ℝ w (V' j) + χ * inner ℝ (g j) (V' j))

/-- `∑ ∂_j(½|V|² ∂_jχ)`. -/
noncomputable def Ypt (χd : Fin 3 → ℝ) (lχ : ℝ) (V : E3) (V' : Fin 3 → E3) : ℝ :=
  (∑ j, χd j * inner ℝ V (V' j)) + ‖V‖ ^ 2 / 2 * lχ

/-- The equation of the background tested with `χ w`. -/
noncomputable def Fpt (χ : ℝ) (χd : Fin 3 → ℝ) (V dV lV : E3) (D : Fin 3 → E3) (pV : ℝ) (w : E3) (g : Fin 3 → E3) : ℝ :=
  χ * inner ℝ (dV - lV) w - (∑ j, V j * inner ℝ V (χ • g j + χd j • w)) + (∑ j, inner ℝ (D j) (χ • g j + χd j • w))
    - pV * ∑ j, χd j * w j

variable (χ lχ p pV : ℝ) (χd : Fin 3 → ℝ) (V dV lV w : E3) (V' g D : Fin 3 → E3)

theorem alg_visc :
    -(χ * ∑ j, ‖g j + V' j‖ ^ 2) + ‖w + V‖ ^ 2 / 2 * lχ - inner ℝ (w + V) (χ • lV + (2 : ℝ) • (∑ j, χd j • V' j) + lχ • V)
      = -(χ * ∑ j, ‖g j‖ ^ 2) + ‖w‖ ^ 2 / 2 * lχ - 2 * Xpt χ χd V' lV w g - Xpt χ χd V' lV V V' - Ypt χd lχ V V'
        + χ * inner ℝ lV w := by
  simp only [Xpt, Ypt, nsq3, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem alg_nl :
    ‖w + V‖ ^ 2 / 2 * (∑ j, χd j * (w + V) j) - ∑ j, (w + V) j * inner ℝ (w + V) (χ • V' j + χd j • V)
      = ‖w‖ ^ 2 / 2 * (∑ j, χd j * w j) + (∑ j, inner ℝ (w j • V + V j • w) (χ • g j + χd j • w))
        - (Apt χ χd V w w g g / 2 + Bpt χ χd V w w V' g + Bpt χ χd V w V V' V' / 2 + Apt χ χd V w V g V'
            + Apt χ χd V V V V' V' / 2) + ∑ j, V j * inner ℝ V (χ • g j + χd j • w) := by
  simp only [Apt, Bpt, nsq3, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem alg_rest :
    p * (∑ j, χd j * (w + V) j) - p * (∑ j, χd j * V j) + inner ℝ V (χ • dV) - inner ℝ (w + V) (χ • dV)
      = (p - pV) * (∑ j, χd j * w j) + (∑ j, inner ℝ (D j) (χ • g j + χd j • w)) - Fpt χ χd V dV lV D pV w g
        - χ * inner ℝ lV w - ∑ j, V j * inner ℝ V (χ • g j + χd j • w) := by
  simp only [Fpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The identity at one point.** -/
theorem alg_all :
    -(χ * ∑ j, ‖g j + V' j‖ ^ 2) + (‖w + V‖ ^ 2 / 2 * lχ + (‖w + V‖ ^ 2 / 2 + p) * ∑ j, χd j * (w + V) j)
      - (inner ℝ (w + V) (χ • lV + (2 : ℝ) • (∑ j, χd j • V' j) + lχ • V)
        + (∑ j, (w + V) j * inner ℝ (w + V) (χ • V' j + χd j • V)) + p * ∑ j, χd j * V j)
      + inner ℝ V (χ • dV) - inner ℝ (w + V) (χ • dV)
      = -(χ * ∑ j, ‖g j‖ ^ 2) + (‖w‖ ^ 2 / 2 * lχ + (‖w‖ ^ 2 / 2 + (p - pV)) * (∑ j, χd j * w j)
          + ∑ j, inner ℝ (w j • V + V j • w + D j) (χ • g j + χd j • w))
        - (2 * Xpt χ χd V' lV w g + Xpt χ χd V' lV V V' + Ypt χd lχ V V'
          + (Apt χ χd V w w g g / 2 + Bpt χ χd V w w V' g + Bpt χ χd V w V V' V' / 2 + Apt χ χd V w V g V'
            + Apt χ χd V V V V' V' / 2) + Fpt χ χd V dV lV D pV w g) := by
  have h1 := alg_visc χ lχ χd V lV w V' g
  have h2 := alg_nl χ χd V w V' g
  have h3 := alg_rest χ p pV χd V dV lV w g D
  have h4 : ∑ j, (inner ℝ (w j • V + V j • w + D j) (χ • g j + χd j • w) : ℝ)
      = (∑ j, inner ℝ (w j • V + V j • w) (χ • g j + χd j • w)) + ∑ j, inner ℝ (D j) (χ • g j + χd j • w) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => inner_add_left _ _ _
  rw [h4]
  linarith

end NoFeller.Pth
