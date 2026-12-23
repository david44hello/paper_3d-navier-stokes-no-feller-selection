-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.TransCalc
import Mathlib

@[expose] public section

/-!
# The resolvent `(1 - τ Δ)⁻¹`

It is the first component of the orthogonal projection of `(z, 0)` on the closed subspace of the pairs
`(u, √τ ∇u)`. So existence, linearity and the bound need no further argument.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- Triples of fields. -/
abbrev G3 (D : Dom) : Type := PiLp 2 fun _ : Fin 3 => D.L2

/-- Pairs of a field and a triple of fields. -/
abbrev Gr (D : Dom) : Type := WithLp 2 (D.L2 × G3 D)

/-- The pairs `(u, √τ ∇u)`. -/
noncomputable def graphS (D : Dom) (τ : ℝ) : Submodule ℝ (Gr D) where
  carrier := {p | D.IsWeakGrad p.fst fun i => (√τ)⁻¹ • p.snd i}
  zero_mem' := by
    have : D.IsWeakGrad (0 : D.L2) 0 := weakGrad_zero
    refine weakGrad_of_tder fun i => ?_
    simpa using TDer.zero (D := D) (G := E3) (ej i)
  add_mem' := by
    intro p q hp hq
    have := weakGrad_add hp hq
    refine weakGrad_of_tder fun i => ?_
    have h1 := tder_of_weakGrad this i
    simpa [smul_add] using h1
  smul_mem' := by
    intro c p hp
    refine weakGrad_of_tder fun i => ?_
    have h1 := tder_of_weakGrad (weakGrad_smul c hp) i
    simpa [smul_comm c] using h1

theorem mem_graphS {τ : ℝ} {p : Gr D} :
    p ∈ graphS D τ ↔ D.IsWeakGrad p.fst fun i => (√τ)⁻¹ • p.snd i := Iff.rfl

theorem isClosed_graphS (D : Dom) (τ : ℝ) : IsClosed (graphS D τ : Set (Gr D)) := by
  have e : (graphS D τ : Set (Gr D)) = ⋂ (φ : E3 → E3) (h : D.IsTest φ) (i : Fin 3),
      {p : Gr D | (inner ℝ ((√τ)⁻¹ • p.snd i) ((h.memLp 2).toLp φ) : ℝ)
        = -inner ℝ p.fst (((h.fderiv_apply (ej i)).memLp 2).toLp _)} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq, SetLike.mem_coe, mem_graphS]
    refine forall_congr' fun φ => forall_congr' fun h => forall_congr' fun i => ?_
    rw [inner_test _ h, inner_test _ (h.fderiv_apply (ej i))]
  rw [e]
  refine isClosed_iInter fun φ => isClosed_iInter fun h => isClosed_iInter fun i => ?_
  refine isClosed_eq ?_ ?_
  · exact ((continuous_const_smul _).comp
      ((PiLp.continuous_apply 2 _ i).comp (WithLp.prod_continuous_ofLp 2 _ _).snd)).inner continuous_const
  · exact ((WithLp.prod_continuous_ofLp 2 _ _).fst.inner continuous_const).neg

instance (τ : ℝ) : CompleteSpace (graphS D τ) := (isClosed_graphS D τ).completeSpace_coe

instance (τ : ℝ) : (graphS D τ).HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The projection of `(z, 0)`. -/
noncomputable def resP (D : Dom) (τ : ℝ) : D.L2 →L[ℝ] Gr D :=
  (graphS D τ).starProjection ∘L ((WithLp.prodContinuousLinearEquiv 2 ℝ D.L2 (G3 D)).symm.toContinuousLinearMap
    ∘L ContinuousLinearMap.inl ℝ D.L2 (G3 D))

/-- The resolvent `(1 - τ Δ)⁻¹`. -/
noncomputable def Res (D : Dom) (τ : ℝ) : D.L2 →L[ℝ] D.L2 :=
  ContinuousLinearMap.fst ℝ D.L2 (G3 D) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ D.L2 (G3 D)).toContinuousLinearMap ∘L resP D τ)

/-- The gradient of the resolvent. -/
noncomputable def ResG (D : Dom) (τ : ℝ) (i : Fin 3) : D.L2 →L[ℝ] D.L2 :=
  (√τ)⁻¹ • ((PiLp.proj 2 (fun _ : Fin 3 => D.L2) i) ∘L (ContinuousLinearMap.snd ℝ D.L2 (G3 D) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ D.L2 (G3 D)).toContinuousLinearMap ∘L resP D τ)))

theorem res_weakGrad (τ : ℝ) (z : D.L2) : D.IsWeakGrad (Res D τ z) fun i => ResG D τ i z :=
  mem_graphS.1 (Submodule.starProjection_apply_mem (graphS D τ) _)

/-- The equation of the resolvent, tested with every field that has a weak gradient. -/
theorem res_weak {τ : ℝ} (hτ : 0 < τ) (z : D.L2) {v : D.L2} {k : Fin 3 → D.L2} (hv : D.IsWeakGrad v k) :
    (inner ℝ (Res D τ z) v : ℝ) + τ * ∑ i, inner ℝ (ResG D τ i z) (k i) = inner ℝ z v := by
  have hs : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  set q : Gr D := WithLp.toLp 2 (v, WithLp.toLp 2 fun i => √τ • k i) with hq
  have hqm : q ∈ graphS D τ := by
    rw [mem_graphS]
    have e : (fun i => (√τ)⁻¹ • q.snd i) = k := by
      funext i
      simp [hq, smul_smul, inv_mul_cancel₀ hs]
    rw [e]; exact hv
  have h1 := Submodule.starProjection_inner_eq_zero (K := graphS D τ) (WithLp.toLp 2 (z, (0 : G3 D))) q hqm
  rw [inner_sub_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply] at h1
  have h2 : ∀ i, (inner ℝ (ResG D τ i z) (k i) : ℝ) * τ = inner ℝ ((resP D τ z).snd i) (√τ • k i) := by
    intro i
    have e : ResG D τ i z = (√τ)⁻¹ • (resP D τ z).snd i := rfl
    have h5 : (√τ)⁻¹ * τ = √τ := by
      rw [inv_mul_eq_iff_eq_mul₀ hs]; exact (Real.mul_self_sqrt hτ.le).symm
    rw [e, real_inner_smul_left, real_inner_smul_right, mul_right_comm, h5]
  have h3 : (inner ℝ z v : ℝ) - (inner ℝ (Res D τ z) v + ∑ i, inner ℝ ((resP D τ z).snd i) (√τ • k i)) = 0 := by
    have h4 := h1
    simp only [hq, WithLp.ofLp_zero, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero] at h4
    exact h4
  rw [Finset.mul_sum]
  have h5 : ∑ i, τ * (inner ℝ (ResG D τ i z) (k i) : ℝ) = ∑ i, inner ℝ ((resP D τ z).snd i) (√τ • k i) :=
    Finset.sum_congr rfl fun i _ => by rw [← h2]; ring
  rw [h5]; linarith

/-- The equation determines the solution. -/
theorem res_unique {τ : ℝ} (hτ : 0 < τ) {z u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g)
    (h : ∀ (v : D.L2) (k : Fin 3 → D.L2), D.IsWeakGrad v k →
      (inner ℝ u v : ℝ) + τ * ∑ i, inner ℝ (g i) (k i) = inner ℝ z v) : u = Res D τ z := by
  have hd := weakGrad_sub hu (res_weakGrad τ z)
  have h1 := h _ _ hd
  have h2 := res_weak hτ z hd
  have h3 : ‖u - Res D τ z‖ ^ 2 + τ * ∑ i, ‖g i - ResG D τ i z‖ ^ 2 = 0 := by
    have e1 : ‖u - Res D τ z‖ ^ 2 = inner ℝ u (u - Res D τ z) - inner ℝ (Res D τ z) (u - Res D τ z) := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have e2 : ∑ i, ‖g i - ResG D τ i z‖ ^ 2 = ∑ i, (inner ℝ (g i) (g i - ResG D τ i z) : ℝ)
        - ∑ i, inner ℝ (ResG D τ i z) (g i - ResG D τ i z) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [e1, e2]
    simp only [Pi.sub_apply] at h1 h2
    linarith
  have h4 : 0 ≤ τ * ∑ i, ‖g i - ResG D τ i z‖ ^ 2 := by positivity
  have h5 : ‖u - Res D τ z‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h5))

/-- The resolvent maps `H` to `H`. -/
theorem res_mem_sol {τ : ℝ} (hτ : 0 < τ) {z : D.L2} (hz : z ∈ D.sol) : Res D τ z ∈ D.sol := by
  have h1 := weakGrad_proj (res_weakGrad (D := D) τ z)
  have h2 : D.sol.starProjection (Res D τ z) = Res D τ z := by
    refine res_unique hτ h1 fun v k hv => ?_
    have h3 := res_weak hτ z (weakGrad_proj hv)
    have e : ∀ x y : D.L2, (inner ℝ (D.sol.starProjection x) y : ℝ) = inner ℝ x (D.sol.starProjection y) :=
      fun x y => Submodule.inner_starProjection_left_eq_right _ _ _
    simp only [e]
    rw [h3, ← e, Submodule.starProjection_eq_self_iff.2 hz]
  rw [← h2]
  exact Submodule.starProjection_apply_mem _ _

/-- The resolvent on `H`. -/
noncomputable def ResH (D : Dom) {τ : ℝ} (hτ : 0 < τ) : D.H →L[ℝ] D.H :=
  ((Res D τ) ∘L D.sol.subtypeL).codRestrict D.sol fun z => res_mem_sol hτ z.2

theorem resH_val {τ : ℝ} (hτ : 0 < τ) (z : D.H) : (ResH D hτ z).1 = Res D τ z.1 := rfl

/-- The square of the norm of a gradient. -/
noncomputable def gsq (g : Fin 3 → D.L2) : ℝ := ∑ i, ‖g i‖ ^ 2

theorem gsq_nonneg (g : Fin 3 → D.L2) : 0 ≤ gsq g := Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The gradients of the resolvent and of the datum: `|∇Rz|² + |Rz - z|²/τ ≤ ⟨∇Rz, ∇z⟩`. -/
theorem res_grad {τ : ℝ} (hτ : 0 < τ) {z : D.L2} {k : Fin 3 → D.L2} (hz : D.IsWeakGrad z k) :
    τ * gsq (fun i => ResG D τ i z) + ‖Res D τ z - z‖ ^ 2 = τ * ∑ i, inner ℝ (ResG D τ i z) (k i) := by
  have h1 := res_weak hτ z (weakGrad_sub hz (res_weakGrad τ z))
  simp only [Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖Res D τ z - z‖ ^ 2 = ‖Res D τ z‖ ^ 2 - 2 * inner ℝ (Res D τ z) z + ‖z‖ ^ 2 := norm_sub_sq_real _ _
  rw [h2, gsq]
  rw [real_inner_comm (Res D τ z) z] at h1
  linarith

/-- The energy identity of the resolvent. -/
theorem res_energy {τ : ℝ} (hτ : 0 < τ) (z : D.L2) :
    ‖Res D τ z‖ ^ 2 + τ * gsq (fun i => ResG D τ i z) = inner ℝ z (Res D τ z) := by
  have h1 := res_weak hτ z (res_weakGrad τ z)
  simp only [real_inner_self_eq_norm_sq] at h1
  exact h1

theorem norm_res_le {τ : ℝ} (hτ : 0 < τ) (z : D.L2) : ‖Res D τ z‖ ≤ ‖z‖ := by
  have h1 := res_energy hτ z
  have h2 := real_inner_le_norm z (Res D τ z)
  have h3 : 0 ≤ τ * gsq (fun i => ResG D τ i z) := mul_nonneg hτ.le (gsq_nonneg _)
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [norm_nonneg z]

end NoFeller.Sch
