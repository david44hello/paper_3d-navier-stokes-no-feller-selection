-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LinSimilar

@[expose] public section

/-!
# Section 6: weak solutions of the limit equation obey the growth bound of the profile
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- `z` is a square integrable curve in `H` that solves the equation linearized at `ust U θ` on
`(σ, h)` from the value `z0`, on solenoidal tests and for almost every time. -/
structure LimSol (U : ℝ → E3 → E3) (θ σ h : ℝ) (z0 : L2Field) (z : ℝ → L2Field) : Prop where
  init : IsWeaklyDivFree z0
  meas : AEStronglyMeasurable z (volume.restrict (Ioo σ h))
  sq : ∫⁻ s in Ioo σ h, ‖z s‖ₑ ^ 2 < ⊤
  mem : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), IsWeaklyDivFree (z s)
  eq : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), ∀ φ, IsSmoothCompactSolenoidal φ →
    ∫ y, inner ℝ (z s y) (φ y) = (∫ y, inner ℝ (z0 y) (φ y))
      + ∫ r in σ..s, linD (z r) (ust U θ r) φ

theorem continuousOn_ust {U : ℝ → E3 → E3} (hU : Continuous (Function.uncurry U)) (θ : ℝ) {σ h : ℝ}
    (hσ : 0 < σ) : ContinuousOn (Function.uncurry (ust U θ)) (Icc σ h ×ˢ univ) := by
  have hpos : ∀ p ∈ Icc σ h ×ˢ (univ : Set E3), 0 < p.1 := fun p hp => hσ.trans_le hp.1.1
  have h1 : ContinuousOn (fun p : ℝ × E3 => (√p.1)⁻¹) (Icc σ h ×ˢ univ) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun p hp =>
      (Real.sqrt_pos.2 (hpos p hp)).ne'
  have h2 : ContinuousOn (fun p : ℝ × E3 => θ + Real.log p.1) (Icc σ h ×ˢ univ) :=
    continuousOn_const.add (continuous_fst.continuousOn.log fun p hp => (hpos p hp).ne')
  exact h1.smul (hU.comp_continuousOn (h2.prodMk (h1.smul continuous_snd.continuousOn)))

theorem norm_ust_le_lin {U : ℝ → E3 → E3} {CU : ℝ} (hCU : ∀ τ y, ‖U τ y‖ ≤ CU) (θ : ℝ) {σ r : ℝ}
    (hσ : 0 < σ) (hr : σ ≤ r) (y : E3) : ‖ust U θ r y‖ ≤ (√σ)⁻¹ * CU := by
  rw [ust, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.2 hσ) (Real.sqrt_le_sqrt hr)) (hCU _ _) (norm_nonneg _)
    (inv_nonneg.2 (Real.sqrt_nonneg _))

theorem norm_simCurve (θ : ℝ) (v : ℝ → EnergySpace) {s : ℝ} (hs : 0 < s) :
    ‖simCurve θ v (θ + Real.log s)‖ = Real.exp (-Real.log s / 4) * ‖(v s).1‖ := by
  change ‖HeatDrift.dil (Real.exp ((θ + Real.log s - θ) / 2)) (v (Real.exp (θ + Real.log s - θ))).1‖ = _
  rw [HeatDrift.norm_dil_apply, HeatDrift.sqrt_abs_exp, add_sub_cancel_left, Real.exp_log hs]

/-- The growth bound of the profile, in rescaled physical variables. -/
theorem LimSol.growth {lam : ℝ} (Q : Profile lam) {β : ℝ} (hβ : lam < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ σ h : ℝ) (z0 : L2Field) (z : ℝ → L2Field), 0 < σ → σ < h → h ≤ 1 →
      LimSol Q.U θ σ h z0 z →
      ∀ᵐ s ∂(volume.restrict (Ioo σ h)), ‖z s‖ ≤ C * (s / σ) ^ (1 / 4 + β) * ‖z0‖ := by
  obtain ⟨C, hC⟩ := Q.growth β hβ
  obtain ⟨CU, hCU⟩ := Q.U_bounded 0
  simp only [norm_iteratedFDeriv_zero] at hCU
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun θ σ h z0 z hσ hσh h1 H => ?_⟩
  have hU : Continuous (Function.uncurry Q.U) := Q.U_smooth.continuous
  obtain ⟨v, hvc, hvσ, hzv, hgr, heq⟩ := exists_continuous_version hσ.le hσh h1
    (continuousOn_ust hU θ hσ) (fun r hr y => norm_ust_le_lin hCU θ hσ hr.1 y) H.init
    ((memLp_two_iff_lintegral H.meas).2 H.sq) H.mem H.eq
  -- the curve is constant outside the interval
  let w : ℝ → EnergySpace := fun s => v (projIcc σ h hσh.le s)
  have hw : Continuous w := hvc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun s => (projIcc σ h hσh.le s).2
  have hwv : ∀ s ∈ Icc σ h, w s = v s := fun s hs => by
    simp only [w, projIcc_of_mem hσh.le hs]
  filter_upwards [hzv, ae_restrict_mem measurableSet_Ioo] with s hzs hs
  have hs0 : 0 < s := hσ.trans hs.1
  have hσI : σ ∈ Icc σ h := left_mem_Icc.2 hσh.le
  have hsol : IsLinSol Q.U (θ + Real.log σ) (θ + Real.log s) (simCurve θ w) := by
    refine isLinSol_simCurve hU hσ hs.1 (hs.2.le.trans h1) (continuousOn_ust hU θ hσ) hw ?_ ?_
    · refine lt_of_le_of_lt ?_ hgr
      refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le))
      rw [hwv r ⟨hr.1.le, hr.2.le.trans hs.2.le⟩]
    · intro φ hφ t ht
      have ht' : t ∈ Icc σ h := ⟨ht.1, ht.2.trans hs.2.le⟩
      rw [hwv t ht', hwv σ hσI, hvσ, heq φ hφ t ht']
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht.1] at hr
      simp only [hwv r ⟨hr.1, hr.2.trans ht'.2⟩]
  have hlog : Real.log σ ≤ Real.log s := Real.log_le_log hσ hs.1.le
  have key := hC _ _ (by linarith) _ hsol
  rw [norm_simCurve θ w hs0, norm_simCurve θ w hσ, hwv s (Ioo_subset_Icc_self hs), hwv σ hσI, hvσ] at key
  have e1 : (s / σ) ^ (1 / 4 + β) = Real.exp ((Real.log s - Real.log σ) * (1 / 4 + β)) := by
    rw [Real.rpow_def_of_pos (div_pos hs0 hσ), Real.log_div hs0.ne' hσ.ne']
  have e2 : ‖(v s).1‖ = Real.exp (Real.log s / 4) * (Real.exp (-Real.log s / 4) * ‖(v s).1‖) := by
    rw [← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hzs, e2]
  refine (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le).trans ?_
  have e3 : Real.exp (Real.log s / 4) * (C * Real.exp (β * (θ + Real.log s - (θ + Real.log σ)))
      * (Real.exp (-Real.log σ / 4) * ‖z0‖)) = C * ((s / σ) ^ (1 / 4 + β) * ‖z0‖) := by
    have e4 : (Real.log s - Real.log σ) * (1 / 4 + β)
        = Real.log s / 4 + β * (θ + Real.log s - (θ + Real.log σ)) + -Real.log σ / 4 := by ring
    rw [e1, e4, Real.exp_add, Real.exp_add]
    ring
  rw [e3, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Real.rpow_nonneg (div_pos hs0 hσ).le _) (norm_nonneg _))

end NoFeller.Stp
