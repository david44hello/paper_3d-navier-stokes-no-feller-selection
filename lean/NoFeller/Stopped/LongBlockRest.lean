-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockBack
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: bound of the rest of the flux, and measurability in time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem lb_rtest_fderiv {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2))
    {x : E3} (hx : x ∈ cell D) : fderiv ℝ (D.ext (rtest T n)) x
      = (T ^ (-(3 / 4) : ℝ) * (√T)⁻¹) • fderiv ℝ (testSeq n) ((√T)⁻¹ • x) := by
  rw [(ext_eventuallyEq D hn hx).fderiv_eq, rtest_eq, csc_fderiv (testSeq_sol n).1.1]

/-- The derivative of a reduced test has a smaller norm in `L²`. -/
theorem lb_rtest_dL2 {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2)) (j : Fin 3) :
    ∫⁻ x, ‖fderiv ℝ (D.ext (rtest T n)) x (ej j)‖ₑ ^ 2 ∂D.vol
      ≤ ENNReal.ofReal T⁻¹ * ∫⁻ y, ‖fderiv ℝ (testSeq n) y (ej j)‖ₑ ^ 2 := by
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  rw [lb_lintegral_cell hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases h : √T • y ∈ cell D
  · rw [indicator_of_mem h, lb_rtest_fderiv hT hn h, lb_inv_smul_smul' hT, smul_apply, enorm_smul,
      Real.enorm_of_nonneg (by positivity), mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq ?_
    congr 2
    have e1 : ((√T)⁻¹) ^ 2 = T⁻¹ := by rw [inv_pow, Real.sq_sqrt hT.le]
    have e2 : √T ^ 3 * (T ^ (-(3 / 4) : ℝ)) ^ 2 = 1 := by
      rw [lb_sqrt_cube hT, sq, mul_mul_mul_comm, ← Real.rpow_add hT]
      norm_num
    rw [mul_pow, e1, ← mul_assoc, e2, one_mul]
  · rw [indicator_of_notMem h]; simp

/-- The rest of the flux is small. -/
theorem lb_rest_le (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ b ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ioc (0 : ℝ) 1, ∀ T : ℝ, 0 < T → tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) →
      ∀ w : D.H, ‖restF F f b q w (D.ext (rtest T n))‖ₑ
        ≤ ENNReal.ofReal (K * T ^ (-(5 / 4) : ℝ)) * ‖w‖ₑ ^ 2
          + ENNReal.ofReal (K * T ^ (-(1 / 2) : ℝ)) * res2 F f b q ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := lb_test_clm_bound (isTest_space_vec.2 (testSeq_sol n).1)
  set c : Fin 3 → ℝ := fun j => (∫⁻ y, ‖fderiv ℝ (testSeq n) y (ej j)‖ₑ ^ 2).toReal with hc
  have hcj : ∀ j, ∫⁻ y, ‖fderiv ℝ (testSeq n) y (ej j)‖ₑ ^ 2 = ENNReal.ofReal (c j) := fun j => by
    rw [hc, ENNReal.ofReal_toReal]
    have h := test_memLp (test_deriv (testSeq_sol n).1 j)
    have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      h.aestronglyMeasurable).1 (memLp_iff.1 h)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h1
    exact h1.ne
  refine ⟨B + ∑ j, √(c j), by positivity, fun b hb q hq T hT hn w => ?_⟩
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  set φ := D.ext (rtest T n) with hφ
  have hφt : D.IsTest φ := (rtest_solTest hT hn).1
  have hexp : T ^ (-(3 / 4) : ℝ) * (√T)⁻¹ = T ^ (-(5 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le, ← Real.rpow_add hT]; norm_num
  have h1 : ∀ᵐ x ∂D.vol, ‖(inner ℝ (w.1 x) (fderiv ℝ φ x (w.1 x)) : ℝ)
      + ∑ j, inner ℝ (resid F f b q j x) (fderiv ℝ φ x (ej j))‖ₑ
      ≤ ENNReal.ofReal (B * T ^ (-(5 / 4) : ℝ)) * ‖w.1 x‖ₑ ^ 2
        + ∑ j, ‖resid F f b q j x‖ₑ * ‖fderiv ℝ φ x (ej j)‖ₑ := by
    filter_upwards [ae_mem_cell D] with x hx
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h2 : ‖(inner ℝ (w.1 x) (fderiv ℝ φ x (w.1 x)) : ℝ)‖ ≤ B * T ^ (-(5 / 4) : ℝ) * ‖w.1 x‖ ^ 2 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hφ, lb_rtest_fderiv hT hn hx, hexp, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := hB ((√T)⁻¹ • x) (w.1 x)
        calc ‖w.1 x‖ * (T ^ (-(5 / 4) : ℝ) * ‖fderiv ℝ (testSeq n) ((√T)⁻¹ • x) (w.1 x)‖)
            ≤ ‖w.1 x‖ * (T ^ (-(5 / 4) : ℝ) * (B * ‖w.1 x‖)) := by gcongr
          _ = _ := by ring
      rw [← ofReal_norm, ← ofReal_norm (w.1 x), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h2
    · refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  have h3 : ∀ j, ∫⁻ x, ‖resid F f b q j x‖ₑ * ‖fderiv ℝ φ x (ej j)‖ₑ ∂D.vol
      ≤ ENNReal.ofReal (√(c j) * T ^ (-(1 / 2) : ℝ)) * res2 F f b q ^ (1 / 2 : ℝ) := by
    intro j
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq D.vol Real.HolderConjugate.two_two
      (lb_resid_memLp F hρ' hf hb hq j).aestronglyMeasurable.enorm
      ((hφt.fderiv_apply (ej j)).smooth.continuous.aestronglyMeasurable (μ := D.vol)).enorm
    refine h4.trans ?_
    rw [mul_comm]
    simp only [ENNReal.rpow_ofNat]
    refine mul_le_mul' ?_ (ENNReal.rpow_le_rpow ?_ (by norm_num))
    · refine (ENNReal.rpow_le_rpow (lb_rtest_dL2 hT hn j) (by norm_num)).trans (le_of_eq ?_)
      rw [hcj, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, Real.sqrt_eq_rpow, Real.inv_rpow hT.le,
        ← Real.rpow_neg hT.le, mul_comm]
    · exact Finset.single_le_sum (f := fun j => ∫⁻ x, ‖resid F f b q j x‖ₑ ^ 2 ∂D.vol)
        (fun _ _ => bot_le) (Finset.mem_univ j)
  calc ‖restF F f b q w φ‖ₑ ≤ ∫⁻ x, (ENNReal.ofReal (B * T ^ (-(5 / 4) : ℝ)) * ‖w.1 x‖ₑ ^ 2
        + ∑ j, ‖resid F f b q j x‖ₑ * ‖fderiv ℝ φ x (ej j)‖ₑ) ∂D.vol :=
        (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae h1)
    _ = ENNReal.ofReal (B * T ^ (-(5 / 4) : ℝ)) * ‖w‖ₑ ^ 2
        + ∑ j, ∫⁻ x, ‖resid F f b q j x‖ₑ * ‖fderiv ℝ φ x (ej j)‖ₑ ∂D.vol := by
        have hm : AEMeasurable (fun x => ENNReal.ofReal (B * T ^ (-(5 / 4) : ℝ)) * ‖w.1 x‖ₑ ^ 2) D.vol :=
          ((Lp.aestronglyMeasurable w.1).enorm.pow_const 2).const_mul _
        have hj : ∀ j ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (fun x => ‖resid F f b q j x‖ₑ
            * ‖fderiv ℝ φ x (ej j)‖ₑ) D.vol := fun j _ =>
          (lb_resid_memLp F hρ' hf hb hq j).aestronglyMeasurable.enorm.mul
            ((hφt.fderiv_apply (ej j)).smooth.continuous.aestronglyMeasurable (μ := D.vol)).enorm
        rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← enorm_sq_L2,
          lintegral_finsetSum' _ hj]
        rfl
    _ ≤ ENNReal.ofReal (B * T ^ (-(5 / 4) : ℝ)) * ‖w‖ₑ ^ 2
        + ∑ j, ENNReal.ofReal (√(c j) * T ^ (-(1 / 2) : ℝ)) * res2 F f b q ^ (1 / 2 : ℝ) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => h3 j)
    _ ≤ _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_mul]
        have h5 : 0 ≤ ∑ j, √(c j) := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
        gcongr
        · linarith
        · linarith

theorem lb_secondCountable (D : Dom) : SecondCountableTopology D.L2 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SigmaFinite D.vol := by rw [vol_eq]; infer_instance
  infer_instance

/-- The flux along a measurable curve is measurable in time. -/
theorem lb_flux_meas (hf : NiceRep D g f C₀) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJ1 : J ⊆ Ioc 0 1) {w : ℝ → D.H} (hw : AEStronglyMeasurable w (volume.restrict J))
    {φ : E3 → E3} (hφ : D.IsTest φ) :
    AEStronglyMeasurable (fun r => flux F f b r (w r) φ) (volume.restrict J) := by
  have := lb_secondCountable D
  obtain ⟨W, hW, hWe⟩ := ForcedHeat.exists_uncurry (ν := D.vol)
    (continuous_subtype_val.comp_stronglyMeasurable hw.stronglyMeasurable_mk)
  have hdm := fun j => (F.defect_meas b hb j).mono_measure (Measure.restrict_mono hJ1 le_rfl)
  choose E hE hEe using fun j => ForcedHeat.exists_uncurry (ν := D.vol) (hdm j).stronglyMeasurable_mk
  have hV : StronglyMeasurable fun p : ℝ × E3 => Vr F f b 1 p.1 p.2 :=
    (Vr_meas F hf hb one_pos le_rfl).stronglyMeasurable
  have hd : Continuous fun p : ℝ × E3 => fderiv ℝ φ p.2 :=
    (hφ.smooth.continuous_fderiv (by simp)).comp continuous_snd
  have happ : ∀ {A : ℝ × E3 → E3}, StronglyMeasurable A →
      StronglyMeasurable fun p : ℝ × E3 => fderiv ℝ φ p.2 (A p) := fun hA =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := E3)).continuous.comp_stronglyMeasurable
      (hd.stronglyMeasurable.prodMk hA)
  have hf1 : StronglyMeasurable fun p : ℝ × E3 => f p.2 :=
    (hf.per.smooth.continuous.comp continuous_snd).stronglyMeasurable
  have hcoord : ∀ (j : Fin 3) {A : ℝ × E3 → E3}, StronglyMeasurable A → StronglyMeasurable fun p => A p j :=
    fun j _ hA => (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hA
  let Φ : ℝ → E3 → ℝ := fun r x => inner ℝ (W (r, x)) (lap3 φ x)
    + inner ℝ (Vr F f b 1 r x) (fderiv ℝ φ x (W (r, x)))
    + inner ℝ (W (r, x)) (fderiv ℝ φ x (Vr F f b 1 r x)) + inner ℝ (W (r, x)) (fderiv ℝ φ x (W (r, x)))
    + ∑ j, inner ℝ (E j (r, x) - fderiv ℝ f x (ej j) + Vr F f b 1 r x j • f x
        + f x j • (Vr F f b 1 r x - f x)) (fderiv ℝ φ x (ej j))
  have hΦ : StronglyMeasurable (Function.uncurry Φ) := by
    refine (((StronglyMeasurable.add ?_ ?_).add ?_).add ?_).add ?_
    · exact hW.inner ((isTest_lap3 hφ).smooth.continuous.comp continuous_snd).stronglyMeasurable
    · exact hV.inner (happ hW)
    · exact hW.inner (happ hV)
    · exact hW.inner (happ hW)
    · refine Finset.stronglyMeasurable_fun_sum _ fun j _ => StronglyMeasurable.inner ?_
        ((hφ.fderiv_apply (ej j)).smooth.continuous.comp continuous_snd).stronglyMeasurable
      refine StronglyMeasurable.add (StronglyMeasurable.add (StronglyMeasurable.sub (hE j) ?_) ?_) ?_
      · exact ((hf.per.fderiv_apply (ej j)).smooth.continuous.comp continuous_snd).stronglyMeasurable
      · exact (hcoord j hV).smul hf1
      · exact (hcoord j hf1).smul (hV.sub hf1)
  refine (hΦ.integral_prod_right (ν := D.vol)).aestronglyMeasurable.congr ?_
  filter_upwards [hw.ae_eq_mk, ae_all_iff.2 fun j => (hdm j).ae_eq_mk, ae_restrict_mem hJ] with r h1 h2 h3
  refine integral_congr_ae ?_
  filter_upwards [hWe r, ae_all_iff.2 fun j => hEe j r, ae_mem_cell D] with x h4 h5 h6
  have h7 : Vr F f b 1 r x = vt F f b r x := by
    have h8 : √(1 : ℝ) • x ∈ cell D := by simpa using h6
    have := Vr_cell F (f := f) (hJ1 h3) (b := b) h8
    simpa using this
  have h9 : W (r, x) = (w r).1 x := by rw [h4, h1]
  have h10 : ∀ j, E j (r, x) = F.defect b r j x := fun j => by rw [h5 j, h2 j]
  have h11 : vt F f b r x - f x = vb F b r x := by simp [vt]
  simp only [Φ, h7, h9, h10, h11, resid]

end NoFeller.Stp
