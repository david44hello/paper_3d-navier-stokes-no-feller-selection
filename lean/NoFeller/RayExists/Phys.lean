-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.SimPhys

@[expose] public section

/-!
# The physical field of a periodic similarity solution is a weak solution on `(0, 1)`

`u(t, x) = (ν t)^{-1/2} U(log t, √(ν/t) x)`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- `λ(τ) = e^{τ/2}/√ν`. -/
noncomputable def lam (nu tau : ℝ) : ℝ := (√nu)⁻¹ * Real.exp (tau / 2)

/-- `(τ, y) ↦ (e^τ, λ(τ) y)`. -/
noncomputable def Phi (nu : ℝ) (pp : ℝ × E3) : ℝ × E3 := (Real.exp pp.1, lam nu pp.1 • pp.2)

/-- The lift of a physical test with the weight `w`. -/
noncomputable def tl (nu : ℝ) (ww : ℝ → ℝ) (gg : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ := ww pp.1 * gg (Phi nu pp)

/-- The physical field. -/
noncomputable def phys (nu : ℝ) (UU : Fin 3 → ℝ → E3 → ℝ) (i : Fin 3) (tt : ℝ) (xx : E3) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun t => (√(nu * t))⁻¹ * UU i (Real.log t) (√(nu / t) • xx)) tt

section
variable {nu : ℝ}

theorem lam_pos (hn : 0 < nu) (tau : ℝ) : 0 < lam nu tau :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 hn)) (Real.exp_pos _)

theorem contDiff_lam : ContDiff ℝ ∞ (lam nu) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))

theorem contDiff_Phi : ContDiff ℝ ∞ (Phi nu) :=
  (Real.contDiff_exp.comp contDiff_fst).prodMk ((contDiff_lam.comp contDiff_fst).smul contDiff_snd)

theorem lam_sq (hn : 0 < nu) (tau : ℝ) : nu * lam nu tau ^ 2 = Real.exp tau := by
  rw [lam, mul_pow, inv_pow, Real.sq_sqrt hn.le, ← Real.exp_nat_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  congr 1; push_cast; ring

theorem lam_log (hn : 0 < nu) {t : ℝ} (ht : 0 < t) : √(nu / t) = (lam nu (Real.log t))⁻¹ := by
  rw [lam, Real.exp_half, Real.exp_log ht, mul_inv, inv_inv, Real.sqrt_div hn.le, div_eq_mul_inv]

theorem lam_sqrt (hn : 0 < nu) (tau : ℝ) : √(nu * Real.exp tau) = nu * lam nu tau := by
  have h0 := lam_pos hn tau
  rw [← lam_sq hn, ← mul_assoc, ← sq, ← mul_pow, Real.sqrt_sq (by positivity)]

theorem hasDerivAt_lam (tau : ℝ) : HasDerivAt (lam nu) (1 / 2 * lam nu tau) tau := by
  have := (((hasDerivAt_id tau).div_const 2).exp).const_mul (√nu)⁻¹
  refine this.congr_deriv ?_
  simp only [lam, id]; ring

/-- The similarity field through the physical field. -/
theorem phys_Phi (hn : 0 < nu) (UU : Fin 3 → ℝ → E3 → ℝ) (i : Fin 3) {tau : ℝ} (ht : tau < 0) (y : E3) :
    UU i tau y = nu * lam nu tau * phys nu UU i (Real.exp tau) (lam nu tau • y) := by
  have h0 := lam_pos hn tau
  have hm : Real.exp tau ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht⟩
  rw [phys, indicator_of_mem hm, lam_sqrt hn, lam_log hn (Real.exp_pos _), Real.log_exp, smul_smul,
    inv_mul_cancel₀ h0.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The change of variables. -/
theorem integral_Phi (hn : 0 < nu) (FF : ℝ × E3 → ℝ) :
    ∫ tau, ∫ y, Real.exp tau * lam nu tau ^ 3 * FF (Phi nu (tau, y)) = ∫ t in Ioi 0, ∫ x, FF (t, x) := by
  have h1 : ∀ tau, ∫ y, Real.exp tau * lam nu tau ^ 3 * FF (Phi nu (tau, y))
      = |Real.exp tau| • ∫ x, FF (Real.exp tau, x) := fun tau => by
    have h0 := lam_pos hn tau
    have := Measure.integral_comp_smul volume (fun x : E3 => FF (Real.exp tau, x)) (lam nu tau)
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    simp only [Phi]
    rw [integral_const_mul, this, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), smul_eq_mul,
      mul_assoc, ← mul_assoc (lam nu tau ^ 3), mul_inv_cancel₀ (by positivity), one_mul]
  simp only [h1]
  have := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t => ∫ x, FF (t, x))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at this
  exact this.symm

/-! ### Lifted tests -/

theorem fderiv_Phi_comp {gg : ℝ × E3 → ℝ} (hg : Cc gg) (p : ℝ × E3) :
    dT (gg ∘ Phi nu) p = Real.exp p.1 * dT gg (Phi nu p)
      + 1 / 2 * lam nu p.1 * ∑ k, p.2 k * dX k gg (Phi nu p) ∧
    ∀ k, dX k (gg ∘ Phi nu) p = lam nu p.1 * dX k gg (Phi nu p) := by
  have h1 := (hg.smooth.differentiable (by simp) (Phi nu p)).hasFDerivAt
  have hP := ((contDiff_Phi (nu := nu)).differentiable (by simp) p).hasFDerivAt
  have hc := h1.comp p hP
  have e : fderiv ℝ (gg ∘ Phi nu) p = _ := hc.fderiv
  -- directional derivatives of the change of variables
  have d1 : fderiv ℝ (Phi nu) p (1, 0) = (Real.exp p.1, (1 / 2 * lam nu p.1) • p.2) := by
    have hl : HasDerivAt (fun s : ℝ => ((p.1 + s, p.2) : ℝ × E3)) (1, 0) 0 := by
      exact ((hasDerivAt_id 0).const_add p.1).prodMk (hasDerivAt_const _ _)
    have h2 := HasFDerivAt.comp_hasDerivAt (l := Phi nu) (0 : ℝ) (by simpa using hP) hl
    have h3 : HasDerivAt (fun s : ℝ => Phi nu (p.1 + s, p.2)) (Real.exp p.1, (1 / 2 * lam nu p.1) • p.2) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · have := (Real.hasDerivAt_exp (p.1 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add p.1)
        rw [add_zero, mul_one] at this
        exact this
      · have := (hasDerivAt_lam (nu := nu) (p.1 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add p.1)
        rw [add_zero, mul_one] at this
        exact this.smul_const p.2
    exact h2.unique h3
  have d2 : ∀ k, fderiv ℝ (Phi nu) p (0, ue k) = (0, lam nu p.1 • ue k) := by
    intro k
    have hl : HasDerivAt (fun s : ℝ => ((p.1, p.2 + s • ue k) : ℝ × E3)) (0, ue k) 0 := by
      have : HasDerivAt (fun s : ℝ => p.2 + s • ue k) (ue k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ue k)).const_add p.2
      exact (hasDerivAt_const _ _).prodMk this
    have h2 := HasFDerivAt.comp_hasDerivAt (l := Phi nu) (0 : ℝ) (by simpa using hP) hl
    have h3 : HasDerivAt (fun s : ℝ => Phi nu (p.1, p.2 + s • ue k)) (0, lam nu p.1 • ue k) 0 := by
      refine HasDerivAt.prodMk (f₁ := fun _ => Real.exp p.1) (hasDerivAt_const _ _) ?_
      have : HasDerivAt (fun s : ℝ => p.2 + s • ue k) (ue k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ue k)).const_add p.2
      exact this.const_smul (lam nu p.1)
    exact h2.unique h3
  constructor
  · rw [dT, e, ContinuousLinearMap.comp_apply, d1, fderiv_pair]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro k
    rw [dX, e, ContinuousLinearMap.comp_apply, d2]
    have : ((0, lam nu p.1 • ue k) : ℝ × E3) = lam nu p.1 • ((0, ue k) : ℝ × E3) := by simp
    rw [this, map_smul, smul_eq_mul]; rfl

theorem Cc.tl (hn : 0 < nu) {gg : ℝ × E3 → ℝ} (hg : Cc gg) (hs : tsupport gg ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    {ww : ℝ → ℝ} (hw : ContDiff ℝ ∞ ww) : Cc (tl nu ww gg) := by
  refine ⟨(hw.comp contDiff_fst).mul (hg.smooth.comp contDiff_Phi), ?_⟩
  have cc : ContinuousOn (fun q : ℝ × E3 => ((Real.log q.1, (lam nu (Real.log q.1))⁻¹ • q.2) : ℝ × E3))
      (tsupport gg) := by
    have c1 : ContinuousOn (fun q : ℝ × E3 => Real.log q.1) (tsupport gg) :=
      continuousOn_fst.log fun q hq => (hs hq).1.1.ne'
    have c2 : ContinuousOn (fun q : ℝ × E3 => lam nu (Real.log q.1)) (tsupport gg) :=
      (contDiff_lam.continuous).comp_continuousOn c1
    exact c1.prodMk ((c2.inv₀ fun q _ => (lam_pos hn _).ne').smul continuousOn_snd)
  refine HasCompactSupport.intro (hg.compact.isCompact.image_of_continuousOn cc) fun p hp => ?_
  rw [Ray.tl, image_eq_zero_of_notMem_tsupport (f := gg), mul_zero]
  intro h'
  refine hp ⟨Phi nu p, h', ?_⟩
  simp only [Phi, Real.log_exp]
  rw [smul_smul, inv_mul_cancel₀ (lam_pos hn _).ne', one_smul]

theorem dX_tl {gg : ℝ × E3 → ℝ} (hg : Cc gg) {ww : ℝ → ℝ} (hw : ContDiff ℝ ∞ ww) (k : Fin 3) :
    dX k (tl nu ww gg) = tl nu (fun tau => ww tau * lam nu tau) (dX k gg) := by
  funext p
  have h1 : DifferentiableAt ℝ (fun q : ℝ × E3 => ww q.1) p :=
    (hw.comp contDiff_fst).differentiable (by simp) p
  have h2 : DifferentiableAt ℝ (gg ∘ Phi nu) p := (hg.smooth.comp contDiff_Phi).differentiable (by simp) p
  have e : fderiv ℝ (tl nu ww gg) p = _ := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
  have z : fderiv ℝ (fun q : ℝ × E3 => ww q.1) p (0, ue k) = 0 := by
    have := ((hw.differentiable (by simp) p.1).hasFDerivAt).comp p (hasFDerivAt_fst (𝕜 := ℝ))
    have e2 : fderiv ℝ (fun q : ℝ × E3 => ww q.1) p = _ := this.fderiv
    rw [e2]; simp
  rw [dX, e]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [z, mul_zero, add_zero]
  have := (fderiv_Phi_comp (nu := nu) hg p).2 k
  rw [dX] at this
  rw [this, tl]; ring

theorem dT_tl {gg : ℝ × E3 → ℝ} (hg : Cc gg) (p : ℝ × E3) :
    dT (tl nu Real.exp gg) p = tl nu Real.exp gg p + Real.exp p.1 * (Real.exp p.1 * dT gg (Phi nu p)
      + 1 / 2 * lam nu p.1 * ∑ k, p.2 k * dX k gg (Phi nu p)) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × E3 => Real.exp q.1) p := by fun_prop
  have h2 : DifferentiableAt ℝ (gg ∘ Phi nu) p := (hg.smooth.comp contDiff_Phi).differentiable (by simp) p
  have e : fderiv ℝ (tl nu Real.exp gg) p = _ := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
  have z : fderiv ℝ (fun q : ℝ × E3 => Real.exp q.1) p (1, 0) = Real.exp p.1 := by
    have := (Real.hasDerivAt_exp p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))
    have e2 : fderiv ℝ (fun q : ℝ × E3 => Real.exp q.1) p = _ := this.fderiv
    rw [e2]; simp
  rw [dT, e]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have := (fderiv_Phi_comp (nu := nu) hg p).1
  rw [dT] at this
  rw [z, this, tl]
  simp only [Function.comp]; ring

/-- The adjoint operator on a lifted test. -/
theorem Lst_tl (hn : 0 < nu) {gg : ℝ × E3 → ℝ} (hg : Cc gg) (p : ℝ × E3) :
    Lst nu (tl nu Real.exp gg) p = -(Real.exp p.1 ^ 2 * adjH gg (Phi nu p)) := by
  have e1 := dX_tl (nu := nu) hg Real.contDiff_exp
  have hw : ContDiff ℝ ∞ fun tau => Real.exp tau * lam nu tau := Real.contDiff_exp.mul contDiff_lam
  have e2 := fun k => dX_tl (nu := nu) (hg.dX k) hw k
  rw [Lst, dT_tl hg, adjH]
  simp only [e1, e2]
  simp only [tl]
  have s1 : ∑ k, p.2 k * (Real.exp p.1 * lam nu p.1 * dX k gg (Phi nu p))
      = Real.exp p.1 * lam nu p.1 * ∑ k, p.2 k * dX k gg (Phi nu p) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [s1, ← Finset.mul_sum]
  have h3 := lam_sq hn p.1
  linear_combination (-Real.exp p.1 * ∑ k, dX k (dX k gg) (Phi nu p)) * h3

end

end NoFeller.Ray
