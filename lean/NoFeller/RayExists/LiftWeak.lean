-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.ChartTest

@[expose] public section

/-!
# Weak derivatives of a lifted response, off the axis
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The radial derivative. -/
noncomputable def dRo (th : ℝ × E3 → ℝ) (p : ℝ × E3) : ℝ := er 0 p * dX 0 th p + er 1 p * dX 1 th p

theorem PT.dX {per : ℝ} {th : ℝ × E3 → ℝ} (h : PT per th) (k : Fin 3) : PT per (dX k th) := by
  refine ⟨contDiff_dX h.smooth k, fun p => ?_, ?_⟩
  · have e : (fun q : ℝ × E3 => th (q + (per, 0))) = th := funext fun q => by
      have := h.periodic q
      have e2 : q + (per, 0) = (q.1 + per, q.2) := by ext <;> simp
      rw [e2, this]
    have h1 : fderiv ℝ th (p + (per, 0)) = fderiv ℝ th p := by
      rw [← fderiv_comp_add_right (f := th) (x := p) (per, 0), e]
    have e2 : ((p.1 + per, p.2) : ℝ × E3) = p + (per, 0) := by ext <;> simp
    simp only [Ray.dX]
    rw [e2, h1]
  · obtain ⟨r, hr⟩ := h.support
    refine ⟨r, fun p hp => ?_⟩
    by_contra hc
    push Not at hc
    refine hp ?_
    have : th =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hc] with q hq
      by_contra h2
      exact absurd (hr q h2) (not_le.2 hq)
    simp only [Ray.dX, this.fderiv_eq]
    simp

/-- A bounded periodic test. -/
theorem PT.bounded {per : ℝ} (hP : 0 < per) {th : ℝ × E3 → ℝ} (h : PT per th) : ∃ C, 0 ≤ C ∧ ∀ p, |th p| ≤ C := by
  obtain ⟨r, hr⟩ := h.support
  have hc : IsCompact (Icc (0 : ℝ) per ×ˢ Metric.closedBall (0 : E3) r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  by_cases hp : th p = 0
  · rw [hp, abs_zero]; exact le_max_right _ _
  · obtain ⟨m, hm⟩ := exists_shift hP p.1
    have hper : Function.Periodic (fun t => th (t, p.2)) per := fun t => h.periodic (t, p.2)
    have e : th (p.1 + m * per, p.2) = th p := hper.int_mul m p.1
    have h2 := hC (p.1 + m * per, p.2) ⟨hm, by simpa using hr p hp⟩
    rw [e] at h2
    exact h2.trans (le_max_left _ _)

section
variable {nu ep : ℝ} {th : ℝ × E3 → ℝ}

theorem er_Psi (he : 0 < ep) (aa : ℝ) {x : Pt} (hx : x ∈ ages) :
    er 0 (Psi ep aa x) = Real.cos aa ∧ er 1 (Psi ep aa x) = Real.sin aa := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  constructor
  · rw [er, cylRad_Psi he]; simp only [Psi, cyl_zero]; field_simp
  · rw [er, cylRad_Psi he]; simp only [Psi, cyl_one]; field_simp

theorem rpow_m2 {s : ℝ} (hs : 0 < s) : s ^ (-(3 / 2) : ℝ) = (√s)⁻¹ * s⁻¹ ∧ s ^ (-(5 / 2) : ℝ) = (√s)⁻¹ * s⁻¹ * s⁻¹ := by
  constructor
  · rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hs, Real.rpow_neg hs.le,
      ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
  · rw [show (-(5 / 2) : ℝ) = -(1 / 2) + -1 + -1 by norm_num, Real.rpow_add hs, Real.rpow_add hs, Real.rpow_neg hs.le,
      ← Real.sqrt_eq_rpow, Real.rpow_neg_one]

/-- The chart test as a product of smooth functions. -/
theorem cht_eq (ep aa : ℝ) (th : ℝ × E3 → ℝ) {x : Pt} (hx : x ∈ ages) :
    cht ep aa th x = x.2.2 ^ (-(3 / 2) : ℝ) * th (Psi ep aa x) := by
  rw [cht, if_pos (show 0 < x.2.2 from hx)]

theorem sm_rpow (a : ℝ) : Sm fun x => x.2.2 ^ a := fun x hx =>
  (sm_age x hx).rpow_const_of_ne (ne_of_gt hx)

theorem pd_rpow (a : ℝ) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (fun y => y.2.2 ^ a) x = if i = 2 then a * x.2.2 ^ (a - 1) else 0 := by
  have h1 : HasFDerivAt (fun y : Pt => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 := h1.rpow_const (p := a) (Or.inl (ne_of_gt hx))
  rw [pd, h2.fderiv]
  fin_cases i <;> simp [dir]

/-- The adjoint of the radial derivative on a chart test. -/
theorem rad_cht (he : 0 < ep) (h : ContDiff ℝ ∞ th) (aa : ℝ) {x : Pt} (hx : x ∈ ages) :
    pd 0 (cht ep aa th) x - ep * (2 * pd 2 (fun y => y.2.2 * cht ep aa th y) x
        + pd 1 (fun y => y.2.1 * cht ep aa th y) x - cht ep aa th x)
      = ep * (wPsi ep x * √x.2.2 * (dRo th (Psi ep aa x) + th (Psi ep aa x) / cylRad (Psi ep aa x).2)) := by
  have hs : 0 < x.2.2 := hx
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hs
  have hh : √x.2.2 * √x.2.2 = x.2.2 := Real.mul_self_sqrt hs.le
  have sT : Sm fun x => th (Psi ep aa x) := fun x hx =>
    (h.contDiffAt.comp x (contDiffAt_Psi he aa hx)).contDiffWithinAt
  have e0 : ∀ y ∈ ages, cht ep aa th y = y.2.2 ^ (-(3 / 2) : ℝ) * th (Psi ep aa y) := fun y hy => cht_eq ep aa th hy
  have sC : Sm (cht ep aa th) := ((sm_rpow _).mul sT).congr e0
  have pC : ∀ i, pd i (cht ep aa th) x = (if i = 2 then (-(3 / 2)) * x.2.2 ^ (-(3 / 2) - 1 : ℝ) else 0) * th (Psi ep aa x)
      + x.2.2 ^ (-(3 / 2) : ℝ) * pd i (fun x => th (Psi ep aa x)) x := fun i => by
    rw [pd_congr e0 i x hx, pd_mul (sm_rpow _) sT i hx, pd_rpow _ i hx]
  obtain ⟨d0, d1, d2⟩ := pd_comp_Psi he h aa hx
  obtain ⟨r1, r2⟩ := rpow_m2 hs
  obtain ⟨c0, c1⟩ := er_Psi he aa hx
  rw [pd_mul sm_age sC 2 hx, pd_mul sm_eta sC 1 hx, pd_age, pd_eta, pC, pC, pC, d0, d1, d2, e0 x hx, wPsi, r2,
    show (-(3 / 2) - 1 : ℝ) = -(5 / 2) by norm_num, r2, r1, cylRad_Psi he, dRo, c0, c1, Fin.sum_univ_three]
  have y0 : (Psi ep aa x).2 0 = (ep * √x.2.2)⁻¹ * Real.cos aa := rfl
  have y1 : (Psi ep aa x).2 1 = (ep * √x.2.2)⁻¹ * Real.sin aa := rfl
  have y2 : (Psi ep aa x).2 2 = x.2.1 / √x.2.2 := rfl
  rw [y0, y1, y2]
  generalize dT th (Psi ep aa x) = t0
  generalize dX 0 th (Psi ep aa x) = t1
  generalize dX 1 th (Psi ep aa x) = t2
  generalize dX 2 th (Psi ep aa x) = t3
  generalize th (Psi ep aa x) = t4
  generalize Real.cos aa = cc
  generalize Real.sin aa = ss
  norm_num
  generalize √x.2.2 = r at *
  rw [← hh]
  field_simp
  ring

theorem ax_cht (he : 0 < ep) (h : ContDiff ℝ ∞ th) (aa : ℝ) {x : Pt} (hx : x ∈ ages) :
    pd 1 (cht ep aa th) x = ep * (wPsi ep x * √x.2.2 * dX 2 th (Psi ep aa x)) := by
  have hs : 0 < x.2.2 := hx
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hs
  have hh : √x.2.2 * √x.2.2 = x.2.2 := Real.mul_self_sqrt hs.le
  have sT : Sm fun x => th (Psi ep aa x) := fun x hx =>
    (h.contDiffAt.comp x (contDiffAt_Psi he aa hx)).contDiffWithinAt
  have e0 : ∀ y ∈ ages, cht ep aa th y = y.2.2 ^ (-(3 / 2) : ℝ) * th (Psi ep aa y) := fun y hy => cht_eq ep aa th hy
  obtain ⟨d0, d1, d2⟩ := pd_comp_Psi he h aa hx
  obtain ⟨r1, r2⟩ := rpow_m2 hs
  rw [pd_congr e0 1 x hx, pd_mul (sm_rpow _) sT 1 hx, pd_rpow _ 1 hx, d1, wPsi, r2, r1]
  norm_num
  generalize √x.2.2 = r at *
  rw [← hh]
  field_simp

theorem val_cht (he : 0 < ep) (aa : ℝ) {x : Pt} (hx : x ∈ ages) :
    (√x.2.2)⁻¹ * cht ep aa th x = ep * (wPsi ep x * √x.2.2 * th (Psi ep aa x)) := by
  have hs : 0 < x.2.2 := hx
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hs
  have hh : √x.2.2 * √x.2.2 = x.2.2 := Real.mul_self_sqrt hs.le
  obtain ⟨r1, r2⟩ := rpow_m2 hs
  rw [cht_eq ep aa th hx, wPsi, r2, r1]
  generalize √x.2.2 = r at *
  rw [← hh]
  field_simp

/-- The factor of the angle in the components of a lifted pair. -/
noncomputable def tf (aa : ℝ) (j : Fin 3) : ℝ := ![Real.cos aa, Real.sin aa, 1] j

/-- The component of the pair that enters. -/
def ci (j : Fin 3) : Fin 2 := ![0, 0, 1] j

theorem lift_Psi (hn : 0 < nu) (he : 0 < ep) (bb : Pt → V2) {x : Pt} (hx : x ∈ chartDomain nu) (aa : ℝ) (j : Fin 3) :
    lift nu ep bb (Psi ep aa x).1 (Psi ep aa x).2 j = tf aa j * (√x.2.2 * bb x (ci j)) := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx.2
  have h2 : (ep * cylRad (Psi ep aa x).2)⁻¹ = √x.2.2 := by rw [cylRad_Psi he]; field_simp
  have h3 : (Psi ep aa x).2 0 / cylRad (Psi ep aa x).2 = Real.cos aa := (er_Psi he aa hx.2).1
  have h4 : (Psi ep aa x).2 1 / cylRad (Psi ep aa x).2 = Real.sin aa := (er_Psi he aa hx.2).2
  simp only [lift, chartOf_Psi hn he hx, h2, h3, h4]
  fin_cases j
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, tf, ci]; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, tf, ci]; ring
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, tf, ci]; ring

end

end NoFeller.Ray
