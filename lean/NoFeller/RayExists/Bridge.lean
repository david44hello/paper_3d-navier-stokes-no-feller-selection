-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Pointwise

@[expose] public section

/-!
# Vector fields and their components, and the equation at every time
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The component `i` as a function of time and space. -/
def cmp3 (WW : ℝ → E3 → E3) (i : Fin 3) (pp : ℝ × E3) : ℝ := WW pp.1 pp.2 i

section
variable {WW : ℝ → E3 → E3}

theorem contDiff_cmp3 (h : ContDiff ℝ ∞ (Function.uncurry WW)) (i : Fin 3) : ContDiff ℝ ∞ (cmp3 WW i) :=
  (contDiff_coord3 i).comp h

theorem contDiff_dX {FF : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ FF) (k : Fin 3) : ContDiff ℝ ∞ (dX k FF) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_dT {FF : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ FF) : ContDiff ℝ ∞ (dT FF) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_uncurry_comp (h : ContDiff ℝ ∞ (Function.uncurry WW)) (i : Fin 3) (p vv : ℝ × E3) :
    fderiv ℝ (cmp3 WW i) p vv = fderiv ℝ (Function.uncurry WW) p vv i := by
  have h1 := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp p
    (h.differentiable (by simp) p).hasFDerivAt
  have e : fderiv ℝ (cmp3 WW i) p = _ := h1.fderiv
  rw [e]; rfl

theorem bridge_dt (h : ContDiff ℝ ∞ (Function.uncurry WW)) (tau : ℝ) (y : E3) (i : Fin 3) :
    deriv (fun r => WW r y) tau i = dT (cmp3 WW i) (tau, y) := by
  have h1 := (h.differentiable (by simp) (tau, y)).hasFDerivAt.comp_hasDerivAt tau
    ((hasDerivAt_id tau).prodMk (hasDerivAt_const tau y))
  have e : deriv (fun r => WW r y) tau = _ := h1.deriv
  rw [e, dT, fderiv_uncurry_comp h]

theorem bridge_dx (h : ContDiff ℝ ∞ (Function.uncurry WW)) (tau : ℝ) (y vv : E3) (i : Fin 3) :
    fderiv ℝ (WW tau) y vv i = ∑ k, vv k * dX k (cmp3 WW i) (tau, y) := by
  have h1 := (h.differentiable (by simp) (tau, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) tau y)
  have e : fderiv ℝ (WW tau) y = _ := h1.fderiv
  rw [e]
  have h2 : (fderiv ℝ (Function.uncurry WW) (tau, y)) (0, vv) i = fderiv ℝ (cmp3 WW i) (tau, y) (0, vv) :=
    (fderiv_uncurry_comp h i _ _).symm
  refine (show _ = (fderiv ℝ (Function.uncurry WW) (tau, y)) (0, vv) i from rfl).trans ?_
  rw [h2, fderiv_pair, zero_mul, zero_add]

theorem bridge_dk (h : ContDiff ℝ ∞ (Function.uncurry WW)) (tau : ℝ) (y : E3) (k i : Fin 3) :
    fderiv ℝ (WW tau) y (ue k) i = dX k (cmp3 WW i) (tau, y) := by
  rw [bridge_dx h, Finset.sum_eq_single k]
  · rw [coord_ue, dl, ite_eq_left rfl, one_mul]
  · intro b _ hb
    rw [coord_ue, dl, ite_eq_right (Ne.symm hb), zero_mul]
  · simp

theorem bridge_div (h : ContDiff ℝ ∞ (Function.uncurry WW)) (tau : ℝ) (y : E3) :
    div3 (WW tau) y = ∑ i, dX i (cmp3 WW i) (tau, y) :=
  Finset.sum_congr rfl fun i _ => bridge_dk h tau y i i

theorem bridge_lap (h : ContDiff ℝ ∞ (Function.uncurry WW)) (tau : ℝ) (y : E3) (i : Fin 3) :
    lap3 (WW tau) y i = ∑ k, dX k (dX k (cmp3 WW i)) (tau, y) := by
  have hW : ∀ k, ContDiff ℝ ∞ (Function.uncurry fun t z => fderiv ℝ (WW t) z (ue k)) := by
    intro k
    have e : (Function.uncurry fun t z => fderiv ℝ (WW t) z (ue k))
        = fun p => fderiv ℝ (Function.uncurry WW) p (0, ue k) := by
      funext p
      have h1 := (h.differentiable (by simp) p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      have e2 : fderiv ℝ (WW p.1) p.2 = _ := h1.fderiv
      simp only [Function.uncurry]
      rw [e2]; rfl
    rw [e]
    exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [lap3]
  have sm : (∑ k, fderiv ℝ (fun z => fderiv ℝ (WW tau) z (EuclideanSpace.single k 1)) y
      (EuclideanSpace.single k 1)) i = ∑ k, (fderiv ℝ (fun z => fderiv ℝ (WW tau) z (ue k)) y (ue k)) i := by
    simp [Fin.sum_univ_three]
  rw [sm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bridge_dk (WW := fun t z => fderiv ℝ (WW t) z (ue k)) (hW k) tau y k i]
  congr 1
  funext p
  exact bridge_dk h p.1 p.2 k i

theorem inner_eq_sum (uu ww : E3) : inner ℝ uu ww = ∑ i, uu i * ww i := by
  simp [PiLp.inner_apply, mul_comm]

end

/-! ### The equation at every time -/

theorem Cc.prod_time {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {phi : E3 → ℝ}
    (hp : Cc phi) : Cc fun p : ℝ × E3 => g p.1 * phi p.2 := by
  refine ⟨(hg.comp contDiff_fst).mul (hp.smooth.comp contDiff_snd), ?_⟩
  refine HasCompactSupport.intro (hc.isCompact.prod hp.compact.isCompact) fun p hp' => ?_
  by_cases h1 : p.1 ∈ tsupport g
  · have h2 : p.2 ∉ tsupport phi := fun h2 => hp' ⟨h1, h2⟩
    rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]

theorem dX_prod_time {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {phi : E3 → ℝ}
    (hp : Cc phi) (i : Fin 3) (p : ℝ × E3) :
    dX i (fun p : ℝ × E3 => g p.1 * phi p.2) p = g p.1 * fderiv ℝ phi p.2 (ue i) := by
  rw [← fderiv_slice (Cc.prod_time hg hc hp) p.1 p.2 i]
  have e : (fun x => (fun p : ℝ × E3 => g p.1 * phi p.2) (p.1, x)) = fun x => g p.1 * phi x := rfl
  rw [e, fderiv_const_mul (hp.smooth.differentiable (by simp) _)]
  rfl

/-- `∂_τ F - ν Δ F - (y·∇ F + F)/2`. -/
noncomputable def Fwd (nu : ℝ) (FF : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ :=
  dT FF pp - nu * ∑ k, dX k (dX k FF) pp - 1 / 2 * (∑ k, pp.2 k * dX k FF pp + FF pp)

theorem contDiff_Fwd (nu : ℝ) {FF : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ FF) : ContDiff ℝ ∞ (Fwd nu FF) :=
  ((contDiff_dT h).sub (contDiff_const.mul (ContDiff.sum fun k _ => contDiff_dX (contDiff_dX h k) k))).sub
    (contDiff_const.mul ((ContDiff.sum fun k _ => ((contDiff_coord3 k).comp contDiff_snd).mul
      (contDiff_dX h k)).add h))

theorem cont_int {FF th : ℝ × E3 → ℝ} (hF : Continuous FF) (h : Cc th) :
    Integrable (fun p => FF p * th p) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
  (hF.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left

/-- The adjoint identity for smooth functions. -/
theorem adjoint_Lst (nu : ℝ) {FF th : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ FF) (h : Cc th) :
    ∫ t, ∫ y, FF (t, y) * Lst nu th (t, y) = ∫ t, ∫ y, Fwd nu FF (t, y) * th (t, y) := by
  have hk : ∀ k, ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 k * FF p := fun k =>
    ((contDiff_coord3 k).comp contDiff_snd).mul hF
  have ck : ∀ k (p : ℝ × E3), dX k (fun p : ℝ × E3 => p.2 k * FF p) p = FF p + p.2 k * dX k FF p := by
    intro k p
    have h1 : HasFDerivAt (fun p : ℝ × E3 => p.2 k)
        ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E3)) p :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hasFDerivAt_snd
    have h2 := h1.mul (hF.differentiable (by simp) p).hasFDerivAt
    have e : fderiv ℝ (fun p : ℝ × E3 => p.2 k * FF p) p = _ := h2.fderiv
    rw [dX, e]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    have : (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) ((ContinuousLinearMap.snd ℝ ℝ E3) (0, ue k)) = 1 := by
      change (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) (ue k) = 1
      rw [proj_ue, dl, ite_eq_left rfl]
    rw [this, dX]; ring
  -- the pieces
  have a1 := ibp_st hF h ((1, 0) : ℝ × E3)
  have a2 := fun k => ibp_st (hk k) h ((0, ue k) : ℝ × E3)
  have a3 := fun k => ibp_st hF (h.dX k) ((0, ue k) : ℝ × E3)
  have a4 := fun k => ibp_st (contDiff_dX hF k) h ((0, ue k) : ℝ × E3)
  have cF := hF.continuous
  have i1 := cont_int cF h.dT
  have i2 := fun k => cont_int (hk k).continuous (h.dX k)
  have i3 := cont_int cF h
  have i4 := fun k => cont_int cF ((h.dX k).dX k)
  have j1 := cont_int (contDiff_dT hF).continuous h
  have j2 := fun k => cont_int (contDiff_dX (hk k) k).continuous h
  have j4 := fun k => cont_int (contDiff_dX (contDiff_dX hF k) k).continuous h
  rw [← integral_prod (f := fun p => FF p * Lst nu th p) (cont_int cF (h.lst nu)),
    ← integral_prod (f := fun p => Fwd nu FF p * th p) (cont_int (contDiff_Fwd nu hF).continuous h)]
  have e1 : ∀ p : ℝ × E3, FF p * Lst nu th p = (-(FF p * dT th p) + 1 / 2 * ∑ k, p.2 k * FF p * dX k th p)
      + (FF p * th p - nu * ∑ k, FF p * dX k (dX k th) p) := fun p => by
    simp only [Lst, Finset.mul_sum, mul_add, mul_sub]
    have q1 : ∀ k, FF p * (1 / 2 * (p.2 k * dX k th p)) = 1 / 2 * (p.2 k * FF p * dX k th p) := fun k => by ring
    have q2 : ∀ k, FF p * (nu * dX k (dX k th) p) = nu * (FF p * dX k (dX k th) p) := fun k => by ring
    simp only [q1, q2]; ring
  have e2 : ∀ p : ℝ × E3, Fwd nu FF p * th p = (dT FF p * th p
      - 1 / 2 * ∑ k, dX k (fun p : ℝ × E3 => p.2 k * FF p) p * th p)
      + (FF p * th p - nu * ∑ k, dX k (dX k FF) p * th p) := fun p => by
    simp only [Fwd, ck, Fin.sum_univ_three]; ring
  simp only [e1, e2]
  have k1 := (i1.neg.add ((integrable_finsetSum Finset.univ fun k _ => i2 k).const_mul (1 / 2)))
  have k2 := i3.sub ((integrable_finsetSum Finset.univ fun k _ => i4 k).const_mul nu)
  have k3 := j1.sub ((integrable_finsetSum Finset.univ fun k _ => j2 k).const_mul (1 / 2))
  have k4 := i3.sub ((integrable_finsetSum Finset.univ fun k _ => j4 k).const_mul nu)
  have r1 := integral_add k1 k2
  have r2 := integral_add k3 k4
  have r3 := integral_add i1.neg ((integrable_finsetSum Finset.univ fun k _ => i2 k).const_mul (1 / 2))
  have r4 := integral_sub i3 ((integrable_finsetSum Finset.univ fun k _ => i4 k).const_mul nu)
  have r5 := integral_sub j1 ((integrable_finsetSum Finset.univ fun k _ => j2 k).const_mul (1 / 2))
  have r6 := integral_sub i3 ((integrable_finsetSum Finset.univ fun k _ => j4 k).const_mul nu)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at r1 r2 r3 r4 r5 r6
  refine r1.trans (Eq.trans ?_ r2.symm)
  rw [r3, r4, r5, r6, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finset_sum _ fun k _ => i2 k, integral_finset_sum _ fun k _ => i4 k,
    integral_finset_sum _ fun k _ => j2 k, integral_finset_sum _ fun k _ => j4 k, integral_neg]
  have b1 : ∫ p, FF p * dT th p ∂((volume : Measure ℝ).prod (volume : Measure E3))
      = -∫ p, dT FF p * th p ∂((volume : Measure ℝ).prod (volume : Measure E3)) := by
    rw [integral_prod _ i1, integral_prod _ j1]; exact a1
  have b2 : ∀ k, ∫ p, p.2 k * FF p * dX k th p ∂((volume : Measure ℝ).prod (volume : Measure E3))
      = -∫ p, dX k (fun p : ℝ × E3 => p.2 k * FF p) p * th p ∂((volume : Measure ℝ).prod (volume : Measure E3)) := by
    intro k
    rw [integral_prod _ (i2 k), integral_prod _ (j2 k)]; exact a2 k
  have b4 : ∀ k, ∫ p, FF p * dX k (dX k th) p ∂((volume : Measure ℝ).prod (volume : Measure E3))
      = ∫ p, dX k (dX k FF) p * th p ∂((volume : Measure ℝ).prod (volume : Measure E3)) := by
    intro k
    rw [integral_prod _ (i4 k), integral_prod _ (j4 k)]
    refine (a3 k).trans ?_
    have := a4 k
    rw [neg_eq_iff_eq_neg]
    exact this
  rw [b1, neg_neg]
  simp only [b2, b4, Finset.sum_neg_distrib]
  ring

end NoFeller.Ray
