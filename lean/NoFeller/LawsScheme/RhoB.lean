-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.EnBound
import Mathlib

@[expose] public section

/-!
# The mollifier in front of a test and in front of a weighted velocity
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {χ : E3 → ℝ} (hχ : D.IsBddWeight χ)

/-- The weak gradient of the projection of `χ u`. -/
theorem wX_grad {u : D.H} {g : Fin 3 → D.L2} (hg : D.IsWeakGrad u.1 g) :
    ∃ k : Fin 3 → D.L2, D.IsWeakGrad (wX hχ u).1 k ∧ gsq k ≤ 2 * cX hχ ^ 2 * gsq g + 6 * cX' hχ ^ 2 * ‖u‖ ^ 2 := by
  have hw := wt_of_bdd hχ
  have h1 : D.IsWeakGrad (mulB D E3 hw.bd u.1) fun i => mulB D E3 hw.bd (g i) + mulB D E3 (hw.bd' (ej i)) u.1 :=
    weakGrad_iff.2 fun i => (weakGrad_iff.1 hg i).mulW hw
  refine ⟨_, weakGrad_proj h1, ?_⟩
  have c0 := cX_nonneg hχ
  have c1 := cX'_nonneg hχ
  have h2 : ∀ i, ‖D.sol.starProjection (mulB D E3 hw.bd (g i) + mulB D E3 (hw.bd' (ej i)) u.1)‖ ^ 2
      ≤ 2 * cX hχ ^ 2 * ‖g i‖ ^ 2 + 2 * cX' hχ ^ 2 * ‖u‖ ^ 2 := fun i => by
    have a1 : ‖D.sol.starProjection (mulB D E3 hw.bd (g i) + mulB D E3 (hw.bd' (ej i)) u.1)‖
        ≤ cX hχ * ‖g i‖ + cX' hχ * ‖u‖ := by
      refine (proj_norm_le _).trans ((norm_add_le _ _).trans (add_le_add (norm_mulB_le hw.bd (cX_spec hχ) (g i)) ?_))
      refine norm_mulB_le (hw.bd' (ej i)) (fun x => ?_) u.1
      have a2 := (fderiv ℝ χ x).le_opNorm (ej i)
      have a3 : ‖ej i‖ = 1 := by simp [ej]
      rw [a3, mul_one] at a2
      exact a2.trans (cX'_spec hχ x)
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans ?_
    nlinarith [sq_nonneg (cX hχ * ‖g i‖ - cX' hχ * ‖u‖)]
  refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, gsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]; push_cast; ring

/-- The constant of the weight. -/
noncomputable def cW : ℝ := 2 * cX hχ ^ 2 + 6 * cX' hχ ^ 2

theorem cW_nonneg : 0 ≤ cW hχ := by unfold cW; positivity

theorem moll_wX_le (q : Par ι) (z : D.H) :
    ‖mollH D q.n (wX hχ (vel q z)) - wX hχ (vel q z)‖ ^ 2 ≤ ((bump q.n).rOut ^ 2 * cW hχ) * en2 q z := by
  obtain ⟨k, hk, hk2⟩ := wX_grad hχ (gr_weakGrad q z)
  have h1 : ‖mollH D q.n (wX hχ (vel q z)) - wX hχ (vel q z)‖ ≤ (bump q.n).rOut * √(gsq k) := norm_mollL_sub_le q.n hk
  have h0 : 0 ≤ gsq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, Real.sq_sqrt h0] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hk2.trans ?_) (sq_nonneg _)
  have h3 : gsq (gr q z) ≤ en2 q z := le_add_of_nonneg_left (en1_nonneg q z)
  have h4 : ‖vel q z‖ ^ 2 ≤ en2 q z := by
    have := one_le_en1 q z
    have := ds_nonneg q z
    unfold en2; linarith
  calc _ ≤ 2 * cX hχ ^ 2 * en2 q z + 6 * cX' hχ ^ 2 * en2 q z := by gcongr
    _ = _ := by unfold cW; ring

theorem lin_moll_wX (n : ℕ) : Lin (fun u => mollH D n (wX hχ u) - wX hχ u) (2 * cX hχ) where
  cont := ((mollH D n).continuous.comp (wX hχ).continuous).sub (wX hχ).continuous
  le := fun u => by
    have h1 := (norm_sub_le (mollH D n (wX hχ u)) (wX hχ u)).trans (add_le_add (norm_mollH_le n _) le_rfl)
    have h2 := wX_le hχ u
    have h3 := cX_nonneg hχ
    linarith

theorem moll_tf_le (q : Par ι) (x : D.H) (z : D.H) :
    ‖(fun _ : D.H => mollH D q.n x - x) (vel q z)‖ ^ 2 ≤ ‖mollH D q.n x - x‖ ^ 2 * en2 q z := by
  have h1 : 1 ≤ en2 q z := by
    have := one_le_en1 q z
    have := ds_nonneg q z
    unfold en2; nlinarith [sq_nonneg ‖vel q z‖]
  exact le_mul_of_one_le_right (sq_nonneg _) h1

end NoFeller.Sch
