-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.PathEqBack

@[expose] public section

/-!
# Section 6: the flux of the deviation is the drift minus the motion of the background
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The algebra at one point. -/
theorem flux_algebra (u v f l : E3) (L : E3 →L[ℝ] E3) (d df : Fin 3 → E3) :
    (inner ℝ (u - v - f) l + inner ℝ (v + f) (L (u - v - f)) + inner ℝ (u - v - f) (L (v + f))
      + inner ℝ (u - v - f) (L (u - v - f))
      + ∑ j, inner ℝ (d j - df j + (v + f) j • f + f j • v) (L (ej j)) : ℝ)
    = (inner ℝ u l + inner ℝ u (L u)) - (inner ℝ v l + inner ℝ f l + inner ℝ v (L v)
      - ∑ j, inner ℝ (d j) (L (ej j)) + ∑ j, inner ℝ (df j) (L (ej j))) := by
  have h1 : ∀ a c : E3, (∑ j, inner ℝ (a j • c) (L (ej j)) : ℝ) = inner ℝ c (L a) := by
    intro a c
    rw [clm_eq_sum L a, inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right]
  have h2 : (∑ j, inner ℝ (d j - df j + (v + f) j • f + f j • v) (L (ej j)) : ℝ)
      = ∑ j, inner ℝ (d j) (L (ej j)) - ∑ j, inner ℝ (df j) (L (ej j))
        + inner ℝ f (L (v + f)) + inner ℝ v (L f) := by
    rw [← h1 (v + f) f, ← h1 f v, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_add_left, inner_add_left, inner_sub_left]
  rw [h2]
  simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  ring

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem flux_eq (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u : D.H) {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    flux F f b r (dev F g b r u) φ = D.drift u φ - backDot F b r φ := by
  have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  have hv : D.IsTest (vb F b r) := (vb_solTest F hρ' hb hr').1
  have hl := isTest_lap3 hφ.1
  have i1 : Integrable (fun x => (inner ℝ (vb F b r x) (lap3 φ x) : ℝ)) D.vol :=
    (hv.innerPer hl.per).integrable
  have i2 : Integrable (fun x => (inner ℝ (f x) (lap3 φ x) : ℝ)) D.vol :=
    (hl.innerPer hf.per).integrable.congr (Eventually.of_forall fun x => real_inner_comm _ _)
  have i3 : Integrable (fun x => (inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x)) : ℝ)) D.vol :=
    test_quad hv hv.per hφ.1.per
  have i4 : Integrable (fun x => (∑ j, inner ℝ (F.defect b r j x) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol :=
    integrable_finsetSum _ fun j _ => integrable_inner_test _ (hφ.1.fderiv_apply (ej j))
  have i5j : ∀ j, Integrable (fun x => (inner ℝ (fderiv ℝ f x (ej j)) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol :=
    fun j => ((hφ.1.fderiv_apply (ej j)).innerPer (hf.per.fderiv_apply (ej j))).integrable.congr
      (Eventually.of_forall fun x => real_inner_comm _ _)
  have i5 : Integrable (fun x => (∑ j, inner ℝ (fderiv ℝ f x (ej j)) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol :=
    integrable_finsetSum _ fun j _ => i5j j
  have e5 : ∫ x, inner ℝ (f x) (lap3 φ x) ∂D.vol
      + ∫ x, ∑ j, inner ℝ (fderiv ℝ f x (ej j)) (fderiv ℝ φ x (ej j)) ∂D.vol = 0 := by
    have h1 : ∫ x, inner ℝ (f x) (lap3 φ x) ∂D.vol = ∫ x, inner ℝ (lap3 φ x) (f x) ∂D.vol :=
      integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
    rw [h1, integral_lap_parts hφ.1 hf.per, integral_finsetSum _ fun j _ => i5j j, neg_add_eq_zero]
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae
      (Eventually.of_forall fun x => real_inner_comm _ _)
  have h1 : flux F f b r (dev F g b r u) φ
      = ∫ x, ((inner ℝ (u.1 x) (lap3 φ x) + inner ℝ (u.1 x) (fderiv ℝ φ x (u.1 x)))
        - (inner ℝ (vb F b r x) (lap3 φ x) + inner ℝ (f x) (lap3 φ x)
          + inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x))
          - ∑ j, inner ℝ (F.defect b r j x) (fderiv ℝ φ x (ej j))
          + ∑ j, inner ℝ (fderiv ℝ f x (ej j)) (fderiv ℝ φ x (ej j)))) ∂D.vol := by
    refine integral_congr_ae ?_
    have e1 : (dev F g b r u).1 = u.1 - (F.VH b r).1 - g.1 := rfl
    have e2 := Lp.coeFn_sub (u.1 - (F.VH b r).1) g.1
    have e3 := Lp.coeFn_sub u.1 (F.VH b r).1
    filter_upwards [e2, e3, VH_ae F hb hr', hf.ae] with x h2 h3 h4 h5
    have h6 : (dev F g b r u).1 x = u.1 x - vb F b r x - f x := by
      rw [e1, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, h5]
    rw [h6]
    exact flux_algebra (u.1 x) (vb F b r x) (f x) (lap3 φ x) (fderiv ℝ φ x)
      (fun j => F.defect b r j x) (fun j => fderiv ℝ f x (ej j))
  have i12 : Integrable (fun x => (inner ℝ (vb F b r x) (lap3 φ x) + inner ℝ (f x) (lap3 φ x) : ℝ))
      D.vol := i1.add i2
  have i123 : Integrable (fun x => (inner ℝ (vb F b r x) (lap3 φ x) + inner ℝ (f x) (lap3 φ x)
      + inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x)) : ℝ)) D.vol := i12.add i3
  have i1234 : Integrable (fun x => (inner ℝ (vb F b r x) (lap3 φ x) + inner ℝ (f x) (lap3 φ x)
      + inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x))
      - ∑ j, inner ℝ (F.defect b r j x) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol := i123.sub i4
  have iall : Integrable (fun x => (inner ℝ (vb F b r x) (lap3 φ x) + inner ℝ (f x) (lap3 φ x)
      + inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x))
      - ∑ j, inner ℝ (F.defect b r j x) (fderiv ℝ φ x (ej j))
      + ∑ j, inner ℝ (fderiv ℝ f x (ej j)) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol := i1234.add i5
  rw [h1, integral_sub (drift_integrable hφ.1 u) iall, integral_add i1234 i5,
    integral_sub i123 i4, integral_add i12 i3, integral_add i1 i2, backDot_eq F hρ' hb hr hφ, Dom.drift]
  linarith

end NoFeller.Stp
