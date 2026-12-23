-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LinHeat
public import NoFeller.Stopped.LinScale

@[expose] public section

/-!
# Section 6: solutions of the linearized equation in similarity variables
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The curve `v` in similarity variables: `f(τ)(y) = √s v(s)(√s y)`, `s = e^{τ-θ}`. -/
noncomputable def simCurve (θ : ℝ) (v : ℝ → EnergySpace) (τ : ℝ) : Dom.space.H :=
  ⟨HeatDrift.dil (Real.exp ((τ - θ) / 2)) (v (Real.exp (τ - θ))).1,
    (mem_sol_space _).2 (HeatDrift.isWeaklyDivFree_dil (Real.exp_pos _) (v _).2)⟩

theorem continuous_simCurve (θ : ℝ) {v : ℝ → EnergySpace} (hv : Continuous v) :
    Continuous (simCurve θ v) := by
  refine Continuous.subtype_mk ?_ _
  exact HeatDrift.continuous_dil (by fun_prop) (fun _ => Real.exp_pos _)
    (continuous_subtype_val.comp (hv.comp (by fun_prop)))

/-! ## The gradient -/

/-- The dilation of the weak gradient. -/
theorem isWeakGrad_dil {c : ℝ} (hc : 0 < c) {u : L2Field} {g : Fin 3 → L2Field}
    (hg : Dom.space.IsWeakGrad u g) :
    Dom.space.IsWeakGrad (HeatDrift.dil c u : L2Field) fun i => c • HeatDrift.dil c (g i) := by
  rw [isWeakGrad_space] at hg ⊢
  intro i η hη
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  -- the test `η(x / c)`
  have h1 : IsSmoothCompactVec (scT c⁻¹ η) :=
    ⟨contDiff_scT hη.1 _, (hη.2.comp_smul hci.ne').smul_left (f := fun _ => c⁻¹ ^ 2)⟩
  have h2 := hg i _ h1
  have h3 := integral_inner_scT (g i) hci η
  have h4 := integral_inner_scT u hci (partialDerivVec i η)
  rw [inv_inv] at h3 h4
  have h5 : ∫ y, inner ℝ ((c • HeatDrift.dil c (g i) : L2Field) y) (η y)
      = c * ∫ y, inner ℝ (HeatDrift.dil c (g i) y) (η y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (HeatDrift.dil c (g i))] with y hy
    rw [hy, Pi.smul_apply, inner_smul_left, conj_trivial]
  have h6 : ∀ x, partialDerivVec i (scT c⁻¹ η) x = c⁻¹ • scT c⁻¹ (partialDerivVec i η) x := by
    intro x
    simp only [partialDerivVec, fderiv_scT hη.1, scT, smul_smul, smul_apply]
    congr 1
    ring
  simp only [h6, inner_smul_right, integral_const_mul] at h2
  rw [h5, ← h3, h2, h4]
  field_simp

theorem enorm_smul_dil_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (w : L2Field) :
    ‖c • HeatDrift.dil c w‖ₑ ≤ ‖w‖ₑ := by
  rw [enorm_le_iff_norm_le, norm_smul, HeatDrift.norm_dil_apply, Real.norm_of_nonneg hc.le, abs_of_pos hc,
    ← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
  exact Real.sqrt_le_one.2 hc1

theorem dissip_simCurve_le (θ : ℝ) (v : ℝ → EnergySpace) {τ : ℝ} (hτ : τ ≤ θ) :
    Dom.space.dissip (simCurve θ v τ) ≤ Dom.space.dissip (toH (v (Real.exp (τ - θ)))) := by
  have hc := Real.exp_pos ((τ - θ) / 2)
  have hc1 : Real.exp ((τ - θ) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine le_iInf₂ fun g hg => ?_
  refine (iInf₂_le _ (isWeakGrad_dil hc hg)).trans (Finset.sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ zero_le (enorm_smul_dil_le hc hc1 (g i)) 2

theorem lintegral_dissip_simCurve {θ σ h : ℝ} (hσ : 0 < σ) (hσh : σ < h) (h1 : h ≤ 1)
    {v : ℝ → EnergySpace} (hgr : ∫⁻ s in Ioo σ h, Dom.space.dissip (toH (v s)) < ⊤) :
    ∫⁻ τ in Icc (θ + Real.log σ) (θ + Real.log h), Dom.space.dissip (simCurve θ v τ) < ⊤ := by
  have hh : 0 < h := hσ.trans hσh
  have himg : (fun τ => Real.exp (τ - θ)) '' Ioo (θ + Real.log σ) (θ + Real.log h) = Ioo σ h := by
    ext s
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨(Real.log_lt_iff_lt_exp hσ).1 (by linarith [hτ.1]), (Real.lt_log_iff_exp_lt hh).1 (by linarith [hτ.2])⟩
    · intro hs
      have hs0 : 0 < s := hσ.trans hs.1
      refine ⟨θ + Real.log s, ⟨?_, ?_⟩, ?_⟩
      · linarith [Real.log_lt_log hσ hs.1]
      · linarith [Real.log_lt_log hs0 hs.2]
      · simp only [add_sub_cancel_left, Real.exp_log hs0]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (θ + Real.log σ) (θ + Real.log h))
    (f := fun τ => Real.exp (τ - θ)) (f' := fun τ => Real.exp (τ - θ)) measurableSet_Ioo
    (fun τ _ => by
      have := ((hasDerivAt_id τ).sub_const θ).exp
      simp only [id, mul_one] at this
      exact this.hasDerivWithinAt)
    (fun τ _ τ' _ h => by simpa using h) fun s => Dom.space.dissip (toH (v s))
  rw [himg] at hsub
  have hle : ENNReal.ofReal σ * ∫⁻ τ in Icc (θ + Real.log σ) (θ + Real.log h),
      Dom.space.dissip (simCurve θ v τ) ≤ ∫⁻ s in Ioo σ h, Dom.space.dissip (toH (v s)) := by
    rw [hsub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    have h2 : σ ≤ Real.exp (τ - θ) := (Real.log_le_iff_le_exp hσ).1 (by linarith [hτ.1])
    have h3 : Real.log h ≤ 0 := Real.log_nonpos hh.le h1
    rw [abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) (dissip_simCurve_le θ v (by linarith [hτ.2]))
  exact ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hgr).ne (ENNReal.ofReal_pos.2 hσ).ne'

/-! ## The equation -/

/-- The background in the variable `s = e^{τ-θ}`. -/
theorem ust_exp (U : ℝ → E3 → E3) (θ τ : ℝ) :
    ust U θ (Real.exp (τ - θ))
      = fun y => Real.exp (-((τ - θ) / 2)) • U τ (Real.exp (-((τ - θ) / 2)) • y) := by
  funext y
  rw [ust, Real.log_exp, add_sub_cancel, ← Real.exp_half, Real.exp_neg]

/-- The right side of the equation of `IsLinSol`. -/
noncomputable def simRhs (U : ℝ → E3 → E3) (f : ℝ → Dom.space.H) (φ : E3 → E3) (r : ℝ) : ℝ :=
  ∫ y, (inner ℝ ((f r).1 y) (lap3 φ y - (2⁻¹ : ℝ) • fderiv ℝ φ y y - φ y)
    + inner ℝ (U r y) (fderiv ℝ φ y ((f r).1 y)) + inner ℝ ((f r).1 y) (fderiv ℝ φ y (U r y)))

theorem genT_test {ψ : E3 → E3} (hψ : IsSmoothCompactVec ψ) : MemLp (genT ψ) 2 (volume : Measure E3) :=
  (continuous_genT hψ.1).memLp_of_hasCompactSupport
    (HasCompactSupport.intro hψ.2.isCompact fun _ hx => genT_eq_zero_off hx)

theorem simRhs_point (z V φ : E3 → E3) (y : E3) :
    inner ℝ (z y) (lap3 φ y - (2⁻¹ : ℝ) • fderiv ℝ φ y y - φ y) + inner ℝ (V y) (fderiv ℝ φ y (z y))
      + inner ℝ (z y) (fderiv ℝ φ y (V y)) = inner ℝ (z y) (linK V φ y) - inner ℝ (z y) (genT φ y) := by
  simp only [inner_linK, genT, inner_sub_right, inner_add_right]
  ring

theorem simRhs_eq {U : ℝ → E3 → E3} (hU : Continuous (Function.uncurry U)) (f : ℝ → Dom.space.H)
    {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (r : ℝ) :
    simRhs U f φ r = inner ℝ (f r).1 (toL2 (linK (U r) φ)) - inner ℝ (f r).1 (toL2 (genT φ)) := by
  have hK := (linK_curve (V := U) (a := r) (b := r) hU.continuousOn hφ).1 r (left_mem_Icc.2 le_rfl)
  have hG := genT_test hφ
  have i1 := Recovery.integrable_inner_memLp (Lp.memLp (f r).1) hK
  have i2 := Recovery.integrable_inner_memLp (Lp.memLp (f r).1) hG
  refine Eq.trans ?_ (congrArg₂ (· - ·) (inner_toL2 (f r).1 hK) (inner_toL2 (f r).1 hG)).symm
  refine Eq.trans ?_ (integral_sub i1 i2)
  exact integral_congr_ae (Eventually.of_forall fun y => simRhs_point (f r).1 (U r) φ y)

theorem continuous_simRhs {U : ℝ → E3 → E3} (hU : Continuous (Function.uncurry U)) {f : ℝ → Dom.space.H}
    (hf : Continuous f) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (a b : ℝ) :
    ContinuousOn (simRhs U f φ) (Icc a b) := by
  have h1 := (linK_curve (V := U) (a := a) (b := b) hU.continuousOn hφ).2
  have h2 : Continuous fun r => ((f r).1 : L2Field) := continuous_subtype_val.comp hf
  refine ContinuousOn.congr ?_ fun r _ => simRhs_eq hU f hφ r
  exact (h2.continuousOn.inner (𝕜 := ℝ) h1).sub (h2.inner continuous_const).continuousOn

theorem inner_scT {w : L2Field} {τ θ : ℝ} {K : E3 → E3}
    (hK : MemLp (scT (Real.exp (-((τ - θ) / 2))) K) 2 (volume : Measure E3)) :
    inner ℝ w (toL2 (scT (Real.exp (-((τ - θ) / 2))) K))
      = ∫ y, inner ℝ (HeatDrift.dil (Real.exp ((τ - θ) / 2)) w y) (K y) := by
  rw [inner_toL2 _ hK, integral_inner_scT _ (Real.exp_pos _), ← Real.exp_neg, neg_neg]

/-- The pairing in similarity variables is the pairing with the rescaled test. -/
theorem pair_simCurve (θ : ℝ) (v : ℝ → EnergySpace) {φ : E3 → E3} (hφ : IsSmoothCompactSolenoidal φ)
    (τ : ℝ) : Dom.space.pair (simCurve θ v τ) φ
      = inner ℝ (v (Real.exp (τ - θ))).1 (toL2 (scT (Real.exp (-((τ - θ) / 2))) φ)) :=
  (inner_scT (memLp_test (scT_test hφ (Real.exp_pos _).ne').1)).symm

/-- The drift of the rescaled test. -/
theorem linD_scT {U : ℝ → E3 → E3} (hU : Continuous (Function.uncurry U)) (θ τ : ℝ)
    (v : ℝ → EnergySpace) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    linD (v (Real.exp (τ - θ))).1 (ust U θ (Real.exp (τ - θ))) (scT (Real.exp (-((τ - θ) / 2))) φ)
      * Real.exp (τ - θ) = inner ℝ (simCurve θ v τ).1 (toL2 (linK (U τ) φ)) := by
  have hK := (linK_curve (V := U) (a := τ) (b := τ) hU.continuousOn hφ).1 τ (left_mem_Icc.2 le_rfl)
  refine Eq.trans ?_ (inner_toL2 (simCurve θ v τ).1 hK).symm
  have h1 := integral_inner_scT (v (Real.exp (τ - θ))).1 (Real.exp_pos (-((τ - θ) / 2))) (linK (U τ) φ)
  rw [← Real.exp_neg, neg_neg] at h1
  refine Eq.trans ?_ h1
  rw [linD_eq, ust_exp]
  simp only [linK_scT hφ.1, inner_smul_right, integral_const_mul]
  have h2 : Real.exp (-((τ - θ) / 2)) ^ 2 * Real.exp (τ - θ) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  rw [mul_right_comm, h2, one_mul]

/-- A continuous solution of the linearized equation solves it in similarity variables. -/
theorem isLinSol_simCurve {U : ℝ → E3 → E3} (hU : Continuous (Function.uncurry U)) {θ σ h : ℝ}
    (hσ : 0 < σ) (hσh : σ < h) (h1 : h ≤ 1) (hV : ContinuousOn (Function.uncurry (ust U θ)) (Icc σ h ×ˢ univ))
    {v : ℝ → EnergySpace} (hv : Continuous v)
    (hgr : ∫⁻ s in Ioo σ h, Dom.space.dissip (toH (v s)) < ⊤)
    (heq : ∀ φ, IsSmoothCompactSolenoidal φ → ∀ t ∈ Icc σ h,
      inner ℝ (v t).1 (toL2 φ) = inner ℝ (v σ).1 (toL2 φ) + ∫ r in σ..t, linD (v r).1 (ust U θ r) φ) :
    IsLinSol U (θ + Real.log σ) (θ + Real.log h) (simCurve θ v) := by
  have hh : 0 < h := hσ.trans hσh
  have hf := continuous_simCurve θ hv
  have hvc : Continuous fun s => (v s).1 := continuous_subtype_val.comp hv
  refine ⟨hf.continuousOn, lintegral_dissip_simCurve hσ hσh h1 hgr, fun φ hφ' τ hτ => ?_⟩
  have hφ := isSolTest_space.1 hφ'
  -- the equation in physical variables, differentiated
  have hder : ∀ ψ, IsSmoothCompactSolenoidal ψ → ∀ s ∈ Ioo σ h,
      HasDerivAt (fun r => inner ℝ (v r).1 (toL2 ψ)) (linD (v s).1 (ust U θ s) ψ) s := by
    intro ψ hψ s hs
    have hc : ContinuousOn (fun r => linD (v r).1 (ust U θ r) ψ) (Icc σ h) :=
      continuousOn_linD hV hψ.1 hvc.continuousOn
    have h2 := (intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))).const_add (inner ℝ (v σ).1 (toL2 ψ))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact heq ψ hψ r (Ioo_subset_Icc_self hr)
  have hpair : ∀ r, HasDerivAt (fun q => toL2 (scT (Real.exp (-((q - θ) / 2))) φ))
      (toL2 fun x => -scT (Real.exp (-((r - θ) / 2))) (genT φ) x) r := hasDerivAt_toL2_scT hφ.1 θ
  have hd : ∀ r ∈ Ioo (θ + Real.log σ) τ,
      HasDerivAt (fun q => Dom.space.pair (simCurve θ v q) φ) (simRhs U (simCurve θ v) φ r) r := by
    intro r hr
    have hs : Real.exp (r - θ) ∈ Ioo σ h :=
      ⟨(Real.log_lt_iff_lt_exp hσ).1 (by linarith [hr.1]),
        (Real.lt_log_iff_exp_lt hh).1 (by linarith [hr.2, hτ.2])⟩
    have hexp : HasDerivAt (fun q => Real.exp (q - θ)) (Real.exp (r - θ)) r := by
      simpa using ((hasDerivAt_id r).sub_const θ).exp
    have hw := (hder _ (scT_test hφ (Real.exp_pos (-((r - θ) / 2))).ne') _ hs).comp r hexp
    have h3 := hasDerivAt_inner_of_weak (v := fun q => (v (Real.exp (q - θ))).1)
      (hvc.comp (by fun_prop)).continuousAt (hpair r) hw
    have h4 : MemLp (scT (Real.exp (-((r - θ) / 2))) (genT φ)) 2 (volume : Measure E3) := by
      refine ((continuous_uncurry_scT (continuous_genT hφ.1.1) θ).comp
        (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport (f := fun x =>
          scT (Real.exp (-((r - θ) / 2))) (genT φ) x) ?_
      obtain ⟨K, hK, h0⟩ := scT_eq_zero_off hφ.1.2 θ r
      exact HasCompactSupport.intro hK (h0 _ (fun x hx => genT_eq_zero_off hx) r le_rfl)
    have h5 : inner ℝ (v (Real.exp (r - θ))).1 (toL2 fun x => -scT (Real.exp (-((r - θ) / 2))) (genT φ) x)
        = -inner ℝ (simCurve θ v r).1 (toL2 (genT φ)) := by
      refine (inner_toL2 (f := fun x => -scT (Real.exp (-((r - θ) / 2))) (genT φ) x) _ h4.neg).trans ?_
      refine Eq.trans ?_ (congrArg Neg.neg ((inner_toL2 _ h4).symm.trans ((inner_scT h4).trans
        (inner_toL2 (simCurve θ v r).1 (genT_test hφ.1)).symm)))
      rw [← integral_neg]
      simp only [inner_neg_right]
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => pair_simCurve θ v hφ q)
    rw [h5, linD_scT hU θ r v hφ.1, simRhs_eq hU _ hφ.1, sub_eq_add_neg]
  have hcont : Continuous fun q => Dom.space.pair (simCurve θ v q) φ := by
    have h6 : (fun q => Dom.space.pair (simCurve θ v q) φ)
        = fun q => inner ℝ (simCurve θ v q).1 (toL2 φ : L2Field) :=
      funext fun q => (inner_toL2 (simCurve θ v q).1 (memLp_test hφ.1)).symm
    rw [h6]
    exact (continuous_subtype_val.comp hf).inner continuous_const
  have h7 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hcont.continuousOn hd
    ((continuous_simRhs hU hf hφ.1 _ _).intervalIntegrable_of_Icc hτ.1)
  exact (sub_eq_iff_eq_add'.1 h7.symm)

end NoFeller.Stp
