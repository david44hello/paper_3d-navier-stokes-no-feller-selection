-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundOps

@[expose] public section

/-!
# Section 6: the residual as an element of `L²`, its time integral
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- The matrix `v ↦ v_j c(x)`. -/
noncomputable def colA (c : E3 → E3) (j : Fin 3) (x : E3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).smulRight (c x)

theorem colA_apply (c : E3 → E3) (j : Fin 3) (x v : E3) : colA c j x v = v j • c x := rfl

theorem colA_memLp {c : E3 → E3} (hc : Continuous c) {K : ℝ} (hK : ∀ x, ‖c x‖ ≤ K) (j : Fin 3) :
    MemLp (colA c j) ⊤ D.vol := by
  refine memLp_top_of_cont (C := K) ?_ fun x => ?_
  · exact ((ContinuousLinearMap.smulRightL ℝ E3 E3
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)).continuous).comp hc
  · refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hK x)) fun v => ?_
    rw [colA_apply, norm_smul, mul_comm]
    exact mul_le_mul (hK x) (by simpa using PiLp.norm_apply_le v j) (norm_nonneg _)
      ((norm_nonneg _).trans (hK x))

/-- The matrix `v ↦ v_j f(x) + f_j(x) v`. -/
noncomputable def crossA (f : E3 → E3) (j : Fin 3) (x : E3) : E3 →L[ℝ] E3 :=
  colA f j x + f x j • ContinuousLinearMap.id ℝ E3

theorem crossA_apply (f : E3 → E3) (j : Fin 3) (x v : E3) :
    crossA f j x v = v j • f x + f x j • v := rfl

theorem crossA_memLp {f : E3 → E3} (hc : Continuous f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) (j : Fin 3) :
    MemLp (crossA f j) ⊤ D.vol := by
  refine (colA_memLp hc hK j).add (memLp_top_of_cont (C := K) ?_ fun x => ?_)
  · exact ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp hc).smul continuous_const
  · rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    exact (PiLp.norm_apply_le (f x) j).trans (hK x)

/-- The part of the residual without the defect, as an element of `L²`. -/
noncomputable def restL (hf : NiceRep D g f C₀) (b q : ℝ) (j : Fin 3) : D.L2 :=
  mulL2 (crossA_memLp hf.cont hf.bound j) (F.VH b q).1
    + (mulL2 (colA_memLp hf.cont hf.bound j) g.1 - hf.dL j)

/-- The residual as an element of `L²`. -/
noncomputable def residL (hf : NiceRep D g f C₀) (b q : ℝ) (j : Fin 3) : D.L2 :=
  F.defect b q j + restL F hf b q j

variable {F}

theorem residL_ae (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1)
    (j : Fin 3) : ∀ᵐ x ∂D.vol, residL F hf b q j x = resid F f b q j x := by
  filter_upwards [Lp.coeFn_add (F.defect b q j) (restL F hf b q j),
    Lp.coeFn_add (mulL2 (crossA_memLp hf.cont hf.bound j) (F.VH b q).1)
      (mulL2 (colA_memLp hf.cont hf.bound j) g.1 - hf.dL j),
    Lp.coeFn_sub (mulL2 (colA_memLp hf.cont hf.bound j) g.1) (hf.dL j),
    mulL2_ae (crossA_memLp hf.cont hf.bound j) (F.VH b q).1,
    mulL2_ae (colA_memLp hf.cont hf.bound j) g.1, hf.dL_ae j, hf.ae, VH_ae F hb hq]
    with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [residL, h1, Pi.add_apply, restL, h2, Pi.add_apply, h3, Pi.sub_apply, h4, h5, h6, h7, h8,
    crossA_apply, colA_apply, resid, vt, PiLp.add_apply, add_smul]
  abel

theorem res2_eq (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) :
    res2 F f b q = ∑ j, ‖residL F hf b q j‖ₑ ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [enorm_sq_L2]
  refine lintegral_congr_ae ?_
  filter_upwards [residL_ae hf hb hq j] with x hx
  rw [hx]

variable (F)

theorem aemeasurable_res2' (hf : NiceRep D g f C₀) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    AEMeasurable (fun q => res2 F f b q) (volume.restrict (Ioc 0 1)) := by
  have h1 : AEMeasurable (fun q => ∑ j, ‖residL F hf b q j‖ₑ ^ 2) (volume.restrict (Ioc 0 1)) := by
    refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
    have hV : AEStronglyMeasurable (fun q => (F.VH b q).1) (volume.restrict (Ioc 0 1)) :=
      (continuous_subtype_val.comp_continuousOn (continuousOn_VH F hb)).aestronglyMeasurable
        measurableSet_Ioc
    have h2 : AEStronglyMeasurable (fun q => residL F hf b q j) (volume.restrict (Ioc 0 1)) :=
      (F.defect_meas b hb j).add
        (((mulL2 (crossA_memLp hf.cont hf.bound j)).continuous.comp_aestronglyMeasurable hV).add
          aestronglyMeasurable_const)
    exact h2.enorm.pow_const 2
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact (res2_eq hf hb hq).symm

theorem norm_VH_le {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) :
    ‖(F.VH b q).1‖ ≤ ‖F.ψ‖ + F.C := by
  have h1 : ‖F.VH b q‖ ≤ ‖F.ψ‖ + ‖F.VH b q - F.ψ‖ := norm_le_norm_add_norm_sub' _ _
  have h2 : q ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hq.1.le hq.2 (by norm_num)
  have h3 := F.trace b hb q hq
  have h4 : F.C * q ^ (1 / 4 : ℝ) ≤ F.C := mul_le_of_le_one_right (C_nonneg F) h2
  change ‖F.VH b q‖ ≤ _
  linarith

theorem res2_int' (hf : NiceRep D g f C₀) :
    ∃ C, 0 ≤ C ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫⁻ q in Ioc 0 t, res2 F f b q ≤ ENNReal.ofReal (C * (t + t ^ (1 / 2 + 4 * lam))) := by
  set K : Fin 3 → ℝ := fun j => ‖mulL2 (D := D) (crossA_memLp hf.cont hf.bound j)‖ * (‖F.ψ‖ + F.C)
    + ‖mulL2 (colA_memLp hf.cont hf.bound j) g.1 - hf.dL j‖ with hK
  have hK0 : ∀ j, 0 ≤ K j := fun j => by have := C_nonneg F; positivity
  have hC := C_nonneg F
  have hS : 0 ≤ ∑ j, 2 * K j ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨2 * F.C + ∑ j, 2 * K j ^ 2, by positivity, fun b hb t ht => ?_⟩
  have h1 : ∀ q ∈ Ioc 0 t, res2 F f b q
      ≤ 2 * ∑ j, ‖F.defect b q j‖ₑ ^ 2 + ENNReal.ofReal (∑ j, 2 * K j ^ 2) := by
    intro q hq
    have hq' : q ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans ht.2⟩
    rw [res2_eq hf hb hq', ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : ‖restL F hf b q j‖ ≤ K j := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_VH_le F hb hq') (norm_nonneg _))
    have h3 : ‖residL F hf b q j‖ ^ 2 ≤ 2 * ‖F.defect b q j‖ ^ 2 + 2 * K j ^ 2 := by
      have h4 : ‖residL F hf b q j‖ ≤ ‖F.defect b q j‖ + K j :=
        (norm_add_le _ _).trans (by linarith)
      calc ‖residL F hf b q j‖ ^ 2 ≤ (‖F.defect b q j‖ + K j) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖F.defect b q j‖ - K j)]
    have h5 : ∀ v : D.L2, ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h5, h5]
    refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  calc ∫⁻ q in Ioc 0 t, res2 F f b q
      ≤ ∫⁻ q in Ioc 0 t, (2 * ∑ j, ‖F.defect b q j‖ₑ ^ 2 + ENNReal.ofReal (∑ j, 2 * K j ^ 2)) :=
        setLIntegral_mono' measurableSet_Ioc h1
    _ = 2 * (∫⁻ q in Ioc 0 t, ∑ j, ‖F.defect b q j‖ₑ ^ 2)
          + ENNReal.ofReal (∑ j, 2 * K j ^ 2) * ENNReal.ofReal t := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ 2 * ENNReal.ofReal (F.C * (t + t ^ (1 / 2 + 4 * lam)))
          + ENNReal.ofReal (∑ j, 2 * K j ^ 2) * ENNReal.ofReal (t + t ^ (1 / 2 + 4 * lam)) := by
        gcongr
        · exact F.defect_bound b hb t ht
        · linarith [Real.rpow_nonneg ht.1.le (1 / 2 + 4 * lam)]
    _ = _ := by
        have h0 : 0 ≤ t + t ^ (1 / 2 + 4 * lam) :=
          add_nonneg ht.1.le (Real.rpow_nonneg ht.1.le _)
        rw [← ENNReal.ofReal_mul hS, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
          mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp

end NoFeller.Stp
