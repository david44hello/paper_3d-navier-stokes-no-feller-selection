-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PotSum

@[expose] public section

/-!
# The two parts of the mild formula solve the weak equation

The heat flow of a function of polynomial growth, and the potential of a tensor, tested in time and
space.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The derivatives of a test commute. -/
theorem fderiv_comm2 {th : ℝ × E3 → ℝ} (h : Cc th) (uu ww : ℝ × E3) (pp : ℝ × E3) :
    fderiv ℝ (fun p => fderiv ℝ th p uu) pp ww = fderiv ℝ (fun p => fderiv ℝ th p ww) pp uu := by
  have hd : DifferentiableAt ℝ (fderiv ℝ th) pp :=
    (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) pp
  have e : ∀ vv, fderiv ℝ (fun p => fderiv ℝ th p vv) pp = (fderiv ℝ (fderiv ℝ th) pp).flip vv := by
    intro vv
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add]
  rw [e, e]
  exact (h.smooth.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem fderiv_add_fun {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {p1 p2 : EE → ℝ}
    (h1 : Cc p1) (h2 : Cc p2) (vv : EE) (x : EE) :
    fderiv ℝ (fun y => p1 y + p2 y) x vv = fderiv ℝ p1 x vv + fderiv ℝ p2 x vv := by
  rw [fderiv_fun_add (h1.smooth.differentiable (by simp) x) (h2.smooth.differentiable (by simp) x)]
  rfl

theorem fderiv_sum_fun {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {p1 : Fin 3 → EE → ℝ}
    (h1 : ∀ i, Cc (p1 i)) (vv : EE) (x : EE) :
    fderiv ℝ (fun y => ∑ i, p1 i y) x vv = ∑ i, fderiv ℝ (p1 i) x vv := by
  rw [fderiv_fun_sum fun i _ => (h1 i).smooth.differentiable (by simp) x]
  simp

theorem dX_dT {th : ℝ × E3 → ℝ} (h : Cc th) (k : Fin 3) : dX k (dT th) = dT (dX k th) :=
  funext fun pp => fderiv_comm2 h _ _ pp

theorem dX_dX {th : ℝ × E3 → ℝ} (h : Cc th) (k l : Fin 3) : dX k (dX l th) = dX l (dX k th) :=
  funext fun pp => fderiv_comm2 h _ _ pp

/-- A derivative in space commutes with the backward heat operator. -/
theorem dX_adjH {th : ℝ × E3 → ℝ} (h : Cc th) (k : Fin 3) (pp : ℝ × E3) :
    dX k (adjH th) pp = adjH (dX k th) pp := by
  have e : dX k (adjH th) pp = dX k (dT th) pp + ∑ l, dX k (dX l (dX l th)) pp := by
    rw [dX]
    have := fderiv_add_fun h.dT (Cc.sum fun l => (h.dX l).dX l) ((0, ue k) : ℝ × E3) pp
    refine this.trans ?_
    rw [fderiv_sum_fun fun l => (h.dX l).dX l]; rfl
  rw [e, adjH, dX_dT h]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dX_dX (h.dX l) k l, dX_dX h k l]

theorem adjH_sum {th : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i, Cc (th i)) (pp : ℝ × E3) :
    adjH (fun p => ∑ i, th i p) pp = ∑ i, adjH (th i) pp := by
  have e1 : dT (fun p => ∑ i, th i p) pp = ∑ i, dT (th i) pp := fderiv_sum_fun h _ _
  have e2 : ∀ k, dX k (fun p => ∑ i, th i p) = fun p => ∑ i, dX k (th i) p := fun k =>
    funext fun p => fderiv_sum_fun h _ _
  have e3 : ∀ k, dX k (dX k (fun p => ∑ i, th i p)) pp = ∑ i, dX k (dX k (th i)) pp := fun k => by
    rw [e2]; exact fderiv_sum_fun (fun i => (h i).dX k) _ _
  simp only [adjH]
  rw [e1, Finset.sum_add_distrib]
  simp only [e3]
  rw [Finset.sum_comm]

/-- The slices of `(∂_t + Δ) η` are solenoidal if those of `η` are. -/
theorem adjH_sol {et : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i, Cc (et i)) (hd : ∀ p, ∑ i, dX i (et i) p = 0)
    (tt : ℝ) (x : E3) : ∑ i, fderiv ℝ (fun x => adjH (et i) (tt, x)) x (ue i) = 0 := by
  have e : ∀ i, fderiv ℝ (fun x => adjH (et i) (tt, x)) x (ue i) = adjH (dX i (et i)) (tt, x) :=
    fun i => by rw [fderiv_slice (h i).adjH, dX_adjH (h i)]
  simp only [e]
  rw [← adjH_sum fun i => (h i).dX i]
  have z : (fun p => ∑ i, dX i (et i) p) = fun _ => 0 := funext hd
  rw [z]
  simp only [adjH]
  have z1 : dT (fun _ : ℝ × E3 => (0 : ℝ)) (tt, x) = 0 := by simp [dT]
  have z2 : ∀ k, dX k (fun _ : ℝ × E3 => (0 : ℝ)) = fun _ => 0 := fun k => funext fun p => by simp [dX]
  rw [z1]
  simp only [z2]
  simp

/-- The heat flow solves the weak equation. -/
theorem heat_part_weak {aa bb : ℝ} (hab : aa < bb) {ff : E3 → ℝ} {CC : ℝ} (hf : LG ff CC)
    {th : ℝ × E3 → ℝ} (h : Cc th) (h0 : ∀ x, th (aa, x) = 0) (h1 : ∀ x, th (bb, x) = 0) :
    ∫ t in Ioo aa bb, ∫ x, ht (t - aa) ff x * adjH th (t, x) = 0 := by
  obtain ⟨rho, MM, r0, hz⟩ := h.adjH.tb_slices
  have cad := h.adjH.smooth.continuous
  let mu : Measure ℝ := volume.restrict (Ioo aa bb)
  -- clip the time so that the family is bounded
  have hfub := fubini_family (mu := mu) (FF := fun _ => ff) (ZZ := fun t x => adjH th (t, x))
    (hf.sm.comp measurable_snd) (fun _ => hf) cad.measurable r0 hz
    (tau := fun t => min (t - aa) (bb - aa)) (AA := bb - aa) (by fun_prop) (fun t => min_le_right _ _)
  have e1 : ∀ t ∈ Ioo aa bb, ∫ x, ht (t - aa) ff x * adjH th (t, x)
      = ∫ y, ff y * ht (min (t - aa) (bb - aa)) (fun x => adjH th (t, x)) y := fun t ht' => by
    rw [hf.symm r0 (hz t), min_eq_left (by linarith [ht'.2])]
  rw [setIntegral_congr_fun measurableSet_Ioo e1]
  rw [integral_integral_swap (f := fun t y => ff y * ht (min (t - aa) (bb - aa))
    (fun x => adjH th (t, x)) y) hfub]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero E3 ℝ)
  rw [integral_const_mul]
  have e2 : ∫ t in Ioo aa bb, ht (min (t - aa) (bb - aa)) (fun x => adjH th (t, x)) y
      = ∫ s in (0 : ℝ)..(bb - aa), ht s (fun x => adjH th (aa + s, x)) y := by
    have sh := intervalIntegral.integral_comp_add_left (a := 0) (b := bb - aa)
      (fun t => ht (t - aa) (fun x => adjH th (t, x)) y) aa
    simp only [add_sub_cancel_left, add_zero, add_sub_cancel] at sh
    rw [sh, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht' => ?_
    rw [min_eq_left (by linarith [ht'.2])]
  rw [e2, heat_test h hab.le h1 y, h0, neg_zero, mul_zero]

end NoFeller.Ray
