-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PolarMap
public import NoFeller.RayExists.ChartFwd
public import NoFeller.RayExists.Periodize

@[expose] public section

/-!
# Chart tests from tests in `(τ, y)` that vanish near the axis
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A periodic test that vanishes near the axis. -/
structure PTo (per : ℝ) (th : ℝ × E3 → ℝ) : Prop extends PT per th where
  off : ∃ d > 0, ∀ p : ℝ × E3, th p ≠ 0 → d ≤ cylRad p.2

/-- The test on the chart for the angle `a`. -/
noncomputable def cht (ep aa : ℝ) (th : ℝ × E3 → ℝ) (x : Pt) : ℝ :=
  if 0 < x.2.2 then x.2.2 ^ (-(3 / 2) : ℝ) * th (Psi ep aa x) else 0

theorem cylRad_Psi {ep : ℝ} (he : 0 < ep) (aa : ℝ) (x : Pt) : cylRad (Psi ep aa x).2 = (ep * √x.2.2)⁻¹ := by
  simp only [Psi]
  rw [cylRad_cyl (by positivity)]

theorem Psi_ax (ep aa : ℝ) (x : Pt) : (Psi ep aa x).2 2 = x.2.1 / √x.2.2 := rfl

theorem contDiffAt_Psi {ep : ℝ} (he : 0 < ep) (aa : ℝ) {x : Pt} (hx : x ∈ ages) : ContDiffAt ℝ ∞ (Psi ep aa) x := by
  have hs : x.2.2 ≠ 0 := ne_of_gt hx
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  have c1 : ContDiffAt ℝ ∞ (fun x : Pt => x.2.2) x := (contDiff_snd.comp contDiff_snd).contDiffAt
  have c2 : ContDiffAt ℝ ∞ (fun x : Pt => √x.2.2) x := c1.sqrt hs
  have c3 : ContDiffAt ℝ ∞ (fun x : Pt => (ep * √x.2.2)⁻¹) x := (contDiffAt_const.mul c2).inv (by positivity)
  have c4 : ContDiffAt ℝ ∞ (fun x : Pt => x.2.1) x := (contDiff_fst.comp contDiff_snd).contDiffAt
  refine ContDiffAt.prodMk ((contDiffAt_const.mul contDiffAt_fst).add (c1.log hs)) ?_
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)).contDiffAt.comp x (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  · exact c3.mul contDiffAt_const
  · exact c3.mul contDiffAt_const
  · exact c4.div c2 h0.ne'

theorem norm_Psi_ge {ep : ℝ} (he : 0 < ep) (aa : ℝ) (x : Pt) :
    (ep * √x.2.2)⁻¹ ≤ ‖(Psi ep aa x).2‖ ∧ |x.2.1 / √x.2.2| ≤ ‖(Psi ep aa x).2‖ := by
  have h1 : ∀ y : E3, cylRad y ≤ ‖y‖ := by
    intro y
    rw [EuclideanSpace.norm_eq, cylRad]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 2)]
  constructor
  · rw [← cylRad_Psi he aa x]; exact h1 _
  · have := PiLp.norm_apply_le (Psi ep aa x).2 2
    rwa [Psi_ax, Real.norm_eq_abs] at this

section
variable {nu ep : ℝ} {th : ℝ × E3 → ℝ}

theorem cht_test (hn : 0 < nu) (he : 0 < ep) (h : PTo (period nu ep) th) (aa : ℝ) : IsTest nu (cht ep aa th) := by
  obtain ⟨rr, hr⟩ := h.support
  obtain ⟨d, hd, ho⟩ := h.off
  -- the bounds for the support
  have key : ∀ x : Pt, cht ep aa th x ≠ 0 → 0 < x.2.2 ∧ d ≤ (ep * √x.2.2)⁻¹ ∧ (ep * √x.2.2)⁻¹ ≤ rr
      ∧ |x.2.1 / √x.2.2| ≤ rr := by
    intro x hx
    unfold cht at hx
    split_ifs at hx with hs
    · have h1 := right_ne_zero_of_mul hx
      have h2 := hr _ h1
      have h3 := ho _ h1
      rw [cylRad_Psi he] at h3
      exact ⟨hs, h3, (norm_Psi_ge he aa x).1.trans h2, (norm_Psi_ge he aa x).2.trans h2⟩
    · exact absurd rfl hx
  set R0 := max rr 1 with hR0
  have hR1 : 0 < R0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key2 : ∀ x : Pt, cht ep aa th x ≠ 0 → ((ep * R0)⁻¹) ^ 2 ≤ x.2.2 ∧ x.2.2 ≤ ((ep * d)⁻¹) ^ 2 ∧
      |x.2.1| ≤ R0 * (ep * d)⁻¹ := by
    intro x hx
    obtain ⟨hs, h1, h2, h3⟩ := key x hx
    have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hs
    have h4 : (ep * √x.2.2)⁻¹ ≤ R0 := h2.trans (le_max_left _ _)
    have h5 : (ep * R0)⁻¹ ≤ √x.2.2 := by
      rw [inv_le_comm₀ (by positivity) h0, mul_comm ep R0]
      rw [mul_inv] at h4
      have : (√x.2.2)⁻¹ = ep * (ep⁻¹ * (√x.2.2)⁻¹) := by field_simp
      rw [this, mul_comm R0]
      exact mul_le_mul_of_nonneg_left h4 he.le
    have h6 : √x.2.2 ≤ (ep * d)⁻¹ := by
      rw [le_inv_comm₀ h0 (by positivity)]
      rw [mul_inv] at h1
      have : (√x.2.2)⁻¹ = ep * (ep⁻¹ * (√x.2.2)⁻¹) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 he.le
    have e : x.2.2 = √x.2.2 ^ 2 := (Real.sq_sqrt hs.le).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact pow_le_pow_left₀ (by positivity) h5 2
    · rw [e]; exact pow_le_pow_left₀ h0.le h6 2
    · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0] at h3
      exact h3.trans (mul_le_mul (le_max_left _ _) h6 h0.le hR1.le)
  refine ⟨?_, ?_, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x.2.2
    · have e : cht ep aa th =ᶠ[𝓝 x] fun x => x.2.2 ^ (-(3 / 2) : ℝ) * th (Psi ep aa x) := by
        filter_upwards [isOpen_ages.mem_nhds (show x ∈ ages from hx)] with z hz
        rw [cht, if_pos (show 0 < z.2.2 from hz)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ e
      have c1 : ContDiffAt ℝ ∞ (fun x : Pt => x.2.2) x := (contDiff_snd.comp contDiff_snd).contDiffAt
      exact (c1.rpow_const_of_ne hx.ne').mul (h.smooth.contDiffAt.comp x (contDiffAt_Psi he aa hx))
    · have e : cht ep aa th =ᶠ[𝓝 x] fun _ => 0 := by
        have h2 : x.2.2 < ((ep * R0)⁻¹) ^ 2 := lt_of_le_of_lt (not_lt.1 hx) (by positivity)
        filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).mem_nhds h2] with z hz
        by_contra hc
        exact absurd (key2 z hc).1 (not_le.2 hz)
      exact contDiffAt_const.congr_of_eventuallyEq e
  · intro x
    have e : Psi ep aa (x.1 + cell nu, x.2) = ((Psi ep aa x).1 + period nu ep, (Psi ep aa x).2) := by
      refine Prod.ext ?_ rfl
      simp only [Psi, period]; ring
    simp only [cht, e, h.periodic]
  · set A := ((ep * R0)⁻¹) ^ 2
    have hA : 0 < A := by positivity
    refine ⟨A⁻¹ + ((ep * d)⁻¹) ^ 2 + R0 * (ep * d)⁻¹, by positivity, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := key2 x hx
    have p1 : 0 < ((ep * d)⁻¹) ^ 2 := by positivity
    have p2 : 0 < R0 * (ep * d)⁻¹ := by positivity
    have p3 : 0 < A⁻¹ := by positivity
    refine ⟨by linarith, ?_, by linarith⟩
    refine le_trans ?_ h1
    rw [inv_le_comm₀ (by positivity) hA]
    linarith

/-! ### Derivatives of the chart test -/

theorem hasDerivAt_Psi0 (ep aa : ℝ) (x : Pt) :
    HasDerivAt (fun t : ℝ => Psi ep aa (x + t • dir 0)) (2 * ep, 0) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * ep * (x.1 + t) + Real.log x.2.2) (2 * ep) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add x.1).const_mul (2 * ep)).add_const (Real.log x.2.2)
    simpa using this
  have h2 := h1.prodMk (hasDerivAt_const (0 : ℝ) (Psi ep aa x).2)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [Psi, dir]

theorem hasDerivAt_Psi1 (ep aa : ℝ) (x : Pt) :
    HasDerivAt (fun t : ℝ => Psi ep aa (x + t • dir 1)) (0, (√x.2.2)⁻¹ • ue 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (Psi ep aa x).2 + t • ((√x.2.2)⁻¹ • ue 2)) ((√x.2.2)⁻¹ • ue 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((√x.2.2)⁻¹ • ue 2)).const_add (Psi ep aa x).2
  have h2 := (hasDerivAt_const (0 : ℝ) (Psi ep aa x).1).prodMk h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  refine Prod.ext (by simp [Psi, dir]) ?_
  ext i
  fin_cases i <;> simp [Psi, dir, cyl, ue]
  ring

theorem hasDerivAt_Psi2 {ep : ℝ} (he : 0 < ep) (aa : ℝ) {x : Pt} (hx : 0 < x.2.2) :
    HasDerivAt (fun t : ℝ => Psi ep aa (x + t • dir 2)) (x.2.2⁻¹, (-(2 * x.2.2)⁻¹) • (Psi ep aa x).2) 0 := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  have hh : √x.2.2 * √x.2.2 = x.2.2 := Real.mul_self_sqrt hx.le
  have b0 : HasDerivAt (fun t : ℝ => x.2.2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x.2.2
  have n0 : x.2.2 + 0 ≠ 0 := by simpa using hx.ne'
  have b1 : HasDerivAt (fun t : ℝ => 2 * ep * x.1 + Real.log (x.2.2 + t)) (x.2.2⁻¹) 0 := by
    have := (b0.log n0).const_add (2 * ep * x.1)
    simpa using this
  have b2 := b0.sqrt n0
  have n2 : √(x.2.2 + 0) ≠ 0 := by simpa using h0.ne'
  have b3 := (b2.const_mul ep).inv (mul_ne_zero he.ne' n2)
  have b4 := (hasDerivAt_const (0 : ℝ) x.2.1).div b2 n2
  have b5 : HasDerivAt (fun t : ℝ => cyl (ep * √(x.2.2 + t))⁻¹ aa (x.2.1 / √(x.2.2 + t)))
      ((-(2 * x.2.2)⁻¹) • (Psi ep aa x).2) 0 := by
    have : HasDerivAt (fun t : ℝ => ![(ep * √(x.2.2 + t))⁻¹ * Real.cos aa, (ep * √(x.2.2 + t))⁻¹ * Real.sin aa,
        x.2.1 / √(x.2.2 + t)]) (fun i => ((-(2 * x.2.2)⁻¹) • (Psi ep aa x).2) i) 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · refine (b3.mul_const (Real.cos aa)).congr_deriv ?_
        simp only [add_zero, Psi, cyl, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        generalize Real.cos aa = cc
        rw [show (2 * x.2.2)⁻¹ = (2 * (√x.2.2 * √x.2.2))⁻¹ by rw [hh]]
        field_simp
      · refine (b3.mul_const (Real.sin aa)).congr_deriv ?_
        simp only [add_zero, Psi, cyl, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show (2 * x.2.2)⁻¹ = (2 * (√x.2.2 * √x.2.2))⁻¹ by rw [hh]]
        field_simp
      · refine b4.congr_deriv ?_
        simp only [add_zero, Psi, cyl, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
        rw [show (2 * x.2.2)⁻¹ = (2 * (√x.2.2 * √x.2.2))⁻¹ by rw [hh]]
        field_simp
        ring
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) this
  refine (b1.prodMk b5).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [Psi, dir]

theorem pd_of_line {FF : Pt → ℝ} {x : Pt} (hd : DifferentiableAt ℝ FF x) {i : Fin 3} {w : ℝ}
    (h : HasDerivAt (fun t : ℝ => FF (x + t • dir i)) w 0) : pd i FF x = w := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • dir i) (dir i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir i)).const_add x
  have h2 : HasFDerivAt FF (fderiv ℝ FF x) (x + (0 : ℝ) • dir i) := by simpa using hd.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

theorem pd_comp_Psi (he : 0 < ep) (h : ContDiff ℝ ∞ th) (aa : ℝ) {x : Pt} (hx : x ∈ ages) :
    pd 0 (fun x => th (Psi ep aa x)) x = 2 * ep * dT th (Psi ep aa x) ∧
    pd 1 (fun x => th (Psi ep aa x)) x = (√x.2.2)⁻¹ * dX 2 th (Psi ep aa x) ∧
    pd 2 (fun x => th (Psi ep aa x)) x = x.2.2⁻¹ * dT th (Psi ep aa x)
      - (2 * x.2.2)⁻¹ * ∑ k, (Psi ep aa x).2 k * dX k th (Psi ep aa x) := by
  have hd : DifferentiableAt ℝ (fun x => th (Psi ep aa x)) x :=
    (h.contDiffAt.comp x (contDiffAt_Psi he aa hx)).differentiableAt (by simp)
  have h1 : ∀ i, HasFDerivAt th (fderiv ℝ th (Psi ep aa x)) (Psi ep aa (x + (0 : ℝ) • dir i)) := fun i => by
    simpa using (h.differentiable (by simp) (Psi ep aa x)).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · refine pd_of_line hd (((h1 0).comp_hasDerivAt (0 : ℝ) (hasDerivAt_Psi0 ep aa x)).congr_deriv ?_)
    rw [fderiv_pair]; simp
  · refine pd_of_line hd (((h1 1).comp_hasDerivAt (0 : ℝ) (hasDerivAt_Psi1 ep aa x)).congr_deriv ?_)
    rw [fderiv_pair]; simp [Fin.sum_univ_three, ue]
  · refine pd_of_line hd (((h1 2).comp_hasDerivAt (0 : ℝ) (hasDerivAt_Psi2 he aa hx)).congr_deriv ?_)
    rw [fderiv_pair, Finset.mul_sum]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

end

end NoFeller.Ray
