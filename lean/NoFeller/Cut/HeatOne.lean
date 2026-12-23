-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Heat

@[expose] public section

/-!
# The heat evolution of a datum of size `1/|x|`, second part
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {a : E3 → E3} {C₀ C₁ : ℝ}

theorem heatOne_eq (a : E3 → E3) (y : E3) : heatOne a y = ∫ z, Gk 1 (y - z) • a z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  have hpi : 0 ≤ 4 * Real.pi := by positivity
  rw [Gk, cW, show -(1 ^ 2 * ‖y - z‖ ^ 2) / 4 = -‖y - z‖ ^ 2 / 4 by ring]
  ring

theorem Gk_le_Pm : ∃ C, 0 < C ∧ ∀ w : E3, Gk 1 w ≤ C * Pm w ∧ ‖w‖ * Gk 1 w ≤ C * Pm w ∧
    ‖w‖ ^ 2 * Gk 1 w ≤ C * Pm w := by
  obtain ⟨C, hC, h⟩ := exists_Gk_Pm
  refine ⟨C, hC, fun w => ?_⟩
  have h1 := h w
  have h2 := Gk_nonneg zero_le_one w
  have h3 := norm_nonneg w
  refine ⟨le_trans ?_ h1, le_trans ?_ h1, le_trans ?_ h1⟩
  · exact le_mul_of_one_le_left h2 (one_le_pow₀ (by linarith))
  · exact mul_le_mul_of_nonneg_right (by nlinarith) h2
  · exact mul_le_mul_of_nonneg_right (by nlinarith) h2

/-- An integral against the datum. -/
theorem kernel_size {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Hom1 a C₀ C₁) {k : E3 → F} {K : ℝ} (hK : 0 ≤ K) {y : E3}
    (hk : ∀ z, z ≠ 0 → ‖k z‖ ≤ K * Pm (y - z) * ‖a z‖) (hkm : AEStronglyMeasurable k volume) :
    Integrable k ∧ ∀ C, (∀ y : E3, Integrable (fun z => Pm (y - z) * ‖z‖⁻¹) ∧
      ∫ z, Pm (y - z) * ‖z‖⁻¹ ≤ C * (1 + ‖y‖)⁻¹) → ‖∫ z, k z‖ ≤ K * C₀ * (C * (1 + ‖y‖)⁻¹) := by
  obtain ⟨C, hC, hP⟩ := exists_Pm_inv
  have hb : ∀ᵐ z : E3, ‖k z‖ ≤ K * C₀ * (Pm (y - z) * ‖z‖⁻¹) := by
    filter_upwards [Measure.ae_ne volume (0 : E3)] with z hz
    refine (hk z hz).trans ?_
    have h1 := h.size z hz
    have h2 := (Pm_pos (y - z)).le
    calc K * Pm (y - z) * ‖a z‖ ≤ K * Pm (y - z) * (C₀ * ‖z‖⁻¹) := by gcongr
      _ = _ := by ring
  have hC₀ := h.C₀_nonneg
  refine ⟨((hP y).1.const_mul _).mono' hkm hb, fun C' hP' => ?_⟩
  refine (norm_integral_le_of_norm_le ((hP' y).1.const_mul _) hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hP' y).2 (by positivity)

theorem meas_Gk (y : E3) : Continuous fun z => Gk 1 (y - z) :=
  (smooth_Gk 1).continuous.comp (by fun_prop)

theorem integrable_heat (h : Hom1 a C₀ C₁) (y : E3) : Integrable fun z => Gk 1 (y - z) • a z := by
  obtain ⟨C, hC, hG⟩ := Gk_le_Pm
  refine (kernel_size h (y := y) hC.le (fun z _ => ?_)
    ((meas_Gk y).aestronglyMeasurable.smul h.meas)).1
  change ‖Gk 1 (y - z) • a z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Gk_nonneg zero_le_one _)]
  exact mul_le_mul_of_nonneg_right (hG _).1 (norm_nonneg _)

theorem heat_size : ∃ C, 0 < C ∧ ∀ {a : E3 → E3} {C₀ C₁ : ℝ}, Hom1 a C₀ C₁ → ∀ y,
    ‖heatOne a y‖ ≤ C * C₀ * (1 + ‖y‖)⁻¹ := by
  obtain ⟨C, hC, hG⟩ := Gk_le_Pm
  obtain ⟨C', hC', hP⟩ := exists_Pm_inv
  refine ⟨C * C', by positivity, fun {a C₀ C₁} h y => ?_⟩
  rw [heatOne_eq]
  refine ((kernel_size h (y := y) hC.le (fun z _ => ?_)
    ((meas_Gk y).aestronglyMeasurable.smul h.meas)).2 C' hP).trans (le_of_eq (by ring))
  change ‖Gk 1 (y - z) • a z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Gk_nonneg zero_le_one _)]
  exact mul_le_mul_of_nonneg_right (hG _).1 (norm_nonneg _)

/-- An integral of the increments of the datum against a kernel. -/
theorem kernel_incr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ y : E3, Integrable (fun z => Pm (y - z) * ‖z‖⁻¹) ∧
      ∫ z, Pm (y - z) * ‖z‖⁻¹ ≤ C * (1 + ‖y‖)⁻¹) (h : Hom1 a C₀ C₁) {k : E3 → F} {K : ℝ}
    (hK : 0 ≤ K) {y : E3} (hy : y ≠ 0) {g : E3 → ℝ} (hg0 : ∀ w, 0 ≤ g w)
    (hg : ∀ w, ‖w‖ * g w ≤ K * Pm w)
    (hk : ∀ z, z ≠ 0 → ‖k z‖ ≤ g (y - z) * ‖a z - a y‖) :
    ‖∫ z, k z‖ ≤ 4 * (C₀ + C₁) * K * ((∫ w, Pm w) + C) * ‖y‖⁻¹ ^ 2 := by
  have h0 := h.C₀_nonneg
  have h1 := h.C₁_nonneg
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have iP : Integrable fun z => Pm (y - z) := integrable_Pm.comp_sub_left y
  have hb : ∀ᵐ z : E3, ‖k z‖ ≤ 4 * (C₀ + C₁) * K * ‖y‖⁻¹
      * (‖y‖⁻¹ * Pm (y - z) + Pm (y - z) * ‖z‖⁻¹) := by
    filter_upwards [Measure.ae_ne volume (0 : E3)] with z hz
    have h2 := h.incr hy hz
    have h3 := hg (y - z)
    rw [norm_sub_rev z y] at h2
    have h4 : 0 ≤ ‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹) := by positivity
    calc ‖k z‖ ≤ g (y - z) * ‖a z - a y‖ := hk z hz
      _ ≤ g (y - z) * (4 * (C₀ + C₁) * (‖y - z‖ * ‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹))) :=
          mul_le_mul_of_nonneg_left h2 (hg0 _)
      _ = 4 * (C₀ + C₁) * (‖y - z‖ * g (y - z)) * (‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹)) := by ring
      _ ≤ 4 * (C₀ + C₁) * (K * Pm (y - z)) * (‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹)) := by gcongr
      _ = _ := by ring
  have i1 : Integrable fun z => ‖y‖⁻¹ * Pm (y - z) + Pm (y - z) * ‖z‖⁻¹ :=
    (iP.const_mul _).add (hP y).1
  refine (norm_integral_le_of_norm_le (i1.const_mul _) hb).trans ?_
  rw [integral_const_mul, integral_add (iP.const_mul _) (hP y).1, integral_const_mul,
    integral_sub_left_eq_self (fun z => Pm z) volume y]
  have h5 : (1 + ‖y‖)⁻¹ ≤ ‖y‖⁻¹ := inv_anti₀ hy' (by linarith)
  have h6 : ∫ z, Pm (y - z) * ‖z‖⁻¹ ≤ C * ‖y‖⁻¹ :=
    (hP y).2.trans (mul_le_mul_of_nonneg_left h5 hC)
  calc 4 * (C₀ + C₁) * K * ‖y‖⁻¹ * (‖y‖⁻¹ * (∫ w, Pm w) + ∫ z, Pm (y - z) * ‖z‖⁻¹)
      ≤ 4 * (C₀ + C₁) * K * ‖y‖⁻¹ * (‖y‖⁻¹ * (∫ w, Pm w) + C * ‖y‖⁻¹) := by gcongr
    _ = _ := by ring

theorem heat_diff : ∃ C, 0 < C ∧ ∀ {a : E3 → E3} {C₀ C₁ : ℝ}, Hom1 a C₀ C₁ → ∀ y, y ≠ 0 →
    ‖heatOne a y - a y‖ ≤ C * (C₀ + C₁) * ‖y‖⁻¹ ^ 2 := by
  obtain ⟨C, hC, hG⟩ := Gk_le_Pm
  obtain ⟨C', hC', hP⟩ := exists_Pm_inv
  have hI : 0 ≤ ∫ w, Pm w := integral_nonneg fun w => (Pm_pos w).le
  refine ⟨4 * C * ((∫ w, Pm w) + C'), by positivity, fun {a C₀ C₁} h y hy => ?_⟩
  have iG : Integrable fun z => Gk 1 (y - z) := (integrable_Gk one_pos).comp_sub_left y
  have e : heatOne a y - a y = ∫ z, Gk 1 (y - z) • (a z - a y) := by
    simp only [smul_sub]
    rw [integral_sub (integrable_heat h y) (iG.smul_const _), integral_smul_const,
      integral_sub_left_eq_self (fun z => Gk 1 z) volume y, integral_Gk one_pos, one_smul,
      heatOne_eq]
  rw [e]
  refine (kernel_incr hC'.le hP h hC.le hy (Gk_nonneg zero_le_one) (fun w => (hG w).2.1)
    fun z _ => ?_).trans (le_of_eq (by ring))
  rw [norm_smul, Real.norm_of_nonneg (Gk_nonneg zero_le_one _)]

/-! ### The gradient -/

/-- The gradient of the heat kernel at time one. -/
noncomputable def gG (w : E3) : E3 →L[ℝ] ℝ := (-(1 / 2) * Gk 1 w) • innerSL ℝ w

theorem hasFDerivAt_Gk (w : E3) : HasFDerivAt (Gk 1) (gG w) w := by
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) (2 • (innerSL ℝ w)) w := by
    simpa using (hasFDerivAt_id w).norm_sq
  have h2 := ((h1.const_mul (-(1 / 4))).exp).const_mul (cW / 2)
  have e : Gk 1 = fun y => cW / 2 * Real.exp (-(1 / 4) * ‖y‖ ^ 2) := by
    funext y; rw [Gk]; congr 1
    · ring
    · congr 1; ring
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp [gG, e]; ring

theorem norm_gG (w : E3) : ‖gG w‖ ≤ ‖w‖ * Gk 1 w := by
  have h := Gk_nonneg zero_le_one w
  rw [gG, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
  have : |(-(1 / 2) : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_pos] <;> norm_num
  calc |(-(1 / 2) : ℝ)| * Gk 1 w * ‖w‖ ≤ 1 * Gk 1 w * ‖w‖ := by gcongr
    _ = ‖w‖ * Gk 1 w := by ring

theorem continuous_gG : Continuous gG :=
  (continuous_const.mul (smooth_Gk 1).continuous).smul (innerSL ℝ).continuous

theorem gG_neg (w : E3) : gG (-w) = -gG w := by
  rw [gG, gG, map_neg, smul_neg]; congr 2
  simp only [Gk, norm_neg]

theorem integrable_gG : Integrable gG := by
  obtain ⟨C, hC, hG⟩ := Gk_le_Pm
  exact (integrable_Pm.const_mul C).mono' continuous_gG.aestronglyMeasurable
    (Eventually.of_forall fun w => (norm_gG w).trans (hG w).2.1)

theorem integral_gG : ∫ w, gG w = 0 := by
  have h := integral_neg_eq_self gG (volume : Measure E3)
  simp only [gG_neg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ w, gG w = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem Pm_shift {w w₀ : E3} (h : ‖w₀ - w‖ ≤ 1) : Pm w ≤ 9 * Pm w₀ := by
  have h1 : ‖w₀‖ ≤ ‖w‖ + 1 := by
    have := norm_add_le (w₀ - w) w; rw [sub_add_cancel] at this; linarith
  have h2 : 1 + ‖w₀‖ ^ 2 ≤ 3 * (1 + ‖w‖ ^ 2) := by
    nlinarith [norm_nonneg w₀, norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  rw [Pm_eq, Pm_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
    div_le_iff₀ (by positivity)]
  calc (1 + ‖w₀‖ ^ 2) ^ 2 ≤ (3 * (1 + ‖w‖ ^ 2)) ^ 2 := by gcongr
    _ = 9 * (1 + ‖w‖ ^ 2) ^ 2 := by ring

/-- The gradient of the heat evolution. -/
noncomputable def gH (a : E3 → E3) (y : E3) : E3 →L[ℝ] E3 := ∫ z, (gG (y - z)).smulRight (a z)

theorem meas_gH (h : Hom1 a C₀ C₁) (y : E3) :
    AEStronglyMeasurable (fun z => (gG (y - z)).smulRight (a z)) volume := by
  have h1 : AEStronglyMeasurable (fun z => gG (y - z)) volume :=
    (continuous_gG.comp (by fun_prop)).aestronglyMeasurable
  exact (ContinuousLinearMap.smulRightL ℝ E3 E3).aestronglyMeasurable_comp₂ h1 h.meas

theorem heat_hasFDerivAt (h : Hom1 a C₀ C₁) (y : E3) :
    HasFDerivAt (heatOne a) (gH a y) y := by
  obtain ⟨C, hC, hG⟩ := Gk_le_Pm
  obtain ⟨C', hC', hP⟩ := exists_Pm_inv
  have e : heatOne a = fun y => ∫ z, Gk 1 (y - z) • a z := funext fun y => heatOne_eq a y
  rw [e]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure E3))
    (F := fun y z => Gk 1 (y - z) • a z) (F' := fun y z => (gG (y - z)).smulRight (a z))
    (bound := fun z => 9 * C * C₀ * (Pm (y - z) * ‖z‖⁻¹)) (s := ball y 1) (ball_mem_nhds y one_pos)
    (Eventually.of_forall fun y => (meas_Gk y).aestronglyMeasurable.smul h.meas)
    (integrable_heat h y) (meas_gH h y) ?_ ((hP y).1.const_mul _) ?_
  · filter_upwards [Measure.ae_ne volume (0 : E3)] with z hz y' hy'
    have h1 : Pm (y' - z) ≤ 9 * Pm (y - z) := Pm_shift (by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]
      exact (mem_ball.1 hy').le)
    have h2 := (Pm_pos (y' - z)).le
    have h3 := h.C₀_nonneg
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖gG (y' - z)‖ * ‖a z‖ ≤ (C * Pm (y' - z)) * (C₀ * ‖z‖⁻¹) :=
          mul_le_mul ((norm_gG _).trans (hG _).2.1) (h.size z hz) (norm_nonneg _) (by positivity)
      _ ≤ (C * (9 * Pm (y - z))) * (C₀ * ‖z‖⁻¹) := by gcongr
      _ = _ := by ring
  · refine Eventually.of_forall fun z y' _ => ?_
    have h1 := (hasFDerivAt_Gk (y' - z)).comp y' ((hasFDerivAt_id y').sub_const z)
    have h2 := h1.smul_const (a z)
    refine h2.congr_fderiv ?_
    ext v; simp

theorem heat_grad : ∃ C, 0 < C ∧ ∀ {a : E3 → E3} {C₀ C₁ : ℝ}, Hom1 a C₀ C₁ → ∀ y,
    ‖fderiv ℝ (heatOne a) y‖ ≤ C * C₀ ∧
      (y ≠ 0 → ‖fderiv ℝ (heatOne a) y‖ ≤ C * (C₀ + C₁) * ‖y‖⁻¹ ^ 2) := by
  obtain ⟨C, hC, hG⟩ := Gk_le_Pm
  obtain ⟨C', hC', hP⟩ := exists_Pm_inv
  have hI : 0 ≤ ∫ w, Pm w := integral_nonneg fun w => (Pm_pos w).le
  refine ⟨4 * C * ((∫ w, Pm w) + C'), by positivity, fun {a C₀ C₁} h y => ?_⟩
  rw [(heat_hasFDerivAt h y).fderiv]
  have h0 := h.C₀_nonneg
  constructor
  · refine ((kernel_size h (y := y) hC.le (fun z _ => ?_) (meas_gH h y)).2 C' hP).trans ?_
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right ((norm_gG _).trans (hG _).2.1) (norm_nonneg _)
    · have h1 : (1 + ‖y‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])
      calc C * C₀ * (C' * (1 + ‖y‖)⁻¹) ≤ C * C₀ * (C' * 1) := by gcongr
        _ ≤ 4 * C * ((∫ w, Pm w) + C') * C₀ := by
            have : 0 ≤ C * C₀ * C' := by positivity
            have : 0 ≤ C * C₀ * ∫ w, Pm w := by positivity
            linarith
  · intro hy
    have iG : Integrable fun z => gG (y - z) := integrable_gG.comp_sub_left y
    have i1 : Integrable fun z => (gG (y - z)).smulRight (a y) :=
      ((ContinuousLinearMap.smulRightL ℝ E3 E3).flip (a y)).integrable_comp iG
    have i2 : Integrable fun z => (gG (y - z)).smulRight (a z) :=
      (kernel_size h (y := y) hC.le (fun z _ => by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right ((norm_gG _).trans (hG _).2.1) (norm_nonneg _))
        (meas_gH h y)).1
    have cs1 : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.complete ℝ _
    have cs2 : CompleteSpace (E3 →L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
    have e0 : ∫ z, (gG (y - z)).smulRight (a y) = 0 := by
      have := ((ContinuousLinearMap.smulRightL ℝ E3 E3).flip (a y)).integral_comp_comm iG
      rw [integral_sub_left_eq_self gG volume y, integral_gG, map_zero] at this
      exact this
    have e : gH a y = ∫ z, (gG (y - z)).smulRight (a z - a y) := by
      have e1 : ∀ z, (gG (y - z)).smulRight (a z - a y)
          = (gG (y - z)).smulRight (a z) - (gG (y - z)).smulRight (a y) := fun z => by
        ext v; simp [smul_sub]
      simp only [e1]
      rw [integral_sub i2 i1, e0, sub_zero, gH]
    rw [e]
    refine (kernel_incr hC'.le hP h hC.le hy (g := fun w => ‖w‖ * Gk 1 w)
      (fun w => mul_nonneg (norm_nonneg _) (Gk_nonneg zero_le_one _)) (fun w => ?_)
      fun z _ => ?_).trans (le_of_eq (by ring))
    · have := (hG w).2.2
      rwa [pow_two, mul_assoc] at this
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (norm_gG _) (norm_nonneg _)

/-! ### Square integrability -/

/-- `1/(|y| (1 + |y|))`, a square integrable function. -/
noncomputable def mm (y : E3) : ℝ := ‖y‖⁻¹ * (1 + ‖y‖)⁻¹

theorem mm_nonneg (y : E3) : 0 ≤ mm y := by unfold mm; positivity

theorem memLp_mm : MemLp mm 2 volume := by
  have hm : AEStronglyMeasurable mm volume :=
    (by unfold mm; fun_prop : Measurable mm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have i1 : Integrable ((closedBall (0 : E3) 1).indicator fun z => (‖z‖⁻¹) ^ 2) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (intOn_inv_sq 1)
  refine (i1.add (integrable_Pm.const_mul 4)).mono' (hm.pow 2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have h0 := norm_nonneg z
  have hP := (Pm_pos z).le
  by_cases hz : z ∈ closedBall (0 : E3) 1
  · rw [indicator_of_mem hz, mm, mul_pow]
    have h1 : (1 + ‖z‖)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h2 : 0 ≤ ‖z‖⁻¹ ^ 2 := by positivity
    nlinarith
  · rw [indicator_of_notMem hz, zero_add, Pm_eq, mm]
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ 4 * (‖z‖ * (1 + ‖z‖)) ^ 2 := by
      have h3 : 1 + ‖z‖ ^ 2 ≤ 2 * (‖z‖ * (1 + ‖z‖)) := by nlinarith
      calc (1 + ‖z‖ ^ 2) ^ 2 ≤ (2 * (‖z‖ * (1 + ‖z‖))) ^ 2 := by gcongr
        _ = _ := by ring
    have hz0 : 0 < ‖z‖ := by linarith
    rw [← mul_inv, inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul]
    exact h1

/-- A pointwise bound by the two powers gives a bound by `mm`. -/
theorem le_mm {y : E3} (hy : y ≠ 0) {x K : ℝ} (hK : 0 ≤ K) (h1 : x ≤ K * ‖y‖⁻¹)
    (h2 : x ≤ K * ‖y‖⁻¹ ^ 2) : x ≤ 2 * K * mm y := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [mm]
  rcases le_total ‖y‖ 1 with h | h
  · refine h1.trans ?_
    have h3 : 1 ≤ 2 * (1 + ‖y‖)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    calc K * ‖y‖⁻¹ = K * ‖y‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ K * ‖y‖⁻¹ * (2 * (1 + ‖y‖)⁻¹) := by gcongr
      _ = _ := by ring
  · refine h2.trans ?_
    have h3 : ‖y‖⁻¹ ≤ 2 * (1 + ‖y‖)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hy' (by positivity)]; linarith
    calc K * ‖y‖⁻¹ ^ 2 = K * ‖y‖⁻¹ * ‖y‖⁻¹ := by ring
      _ ≤ K * ‖y‖⁻¹ * (2 * (1 + ‖y‖)⁻¹) := by gcongr
      _ = _ := by ring

/-- The `L²` norm of `mm`. -/
noncomputable def Nm : ℝ := (eLpNorm mm 2 volume).toReal

theorem Nm_nonneg : 0 ≤ Nm := ENNReal.toReal_nonneg

theorem eLpNorm_le_of_mm {F : Type*} [NormedAddCommGroup F] {g : E3 → F} {K : ℝ} (hK : 0 ≤ K)
    (hg : AEStronglyMeasurable g volume) (h : ∀ y, y ≠ 0 → ‖g y‖ ≤ K * mm y) : eLpNorm g 2 volume ≤ ENNReal.ofReal (K * Nm) := by
  have h1 : eLpNorm g 2 volume ≤ ENNReal.ofReal K * eLpNorm mm 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg (by
      filter_upwards [Measure.ae_ne volume (0 : E3)] with y hy
      rw [Real.norm_of_nonneg (mm_nonneg y)]; exact h y hy) 2
  rwa [ENNReal.ofReal_mul hK, Nm, ENNReal.ofReal_toReal (memLp_iff.1 memLp_mm).ne]

/-- **The heat evolution differs from the datum by a square integrable field, and its gradient is
square integrable.** -/
theorem heat_L2 : ∃ C, 0 < C ∧ ∀ {a : E3 → E3} {C₀ C₁ : ℝ}, Hom1 a C₀ C₁ →
    eLpNorm (fun y => heatOne a y - a y) 2 volume ≤ ENNReal.ofReal (C * (C₀ + C₁)) ∧
      eLpNorm (fderiv ℝ (heatOne a)) 2 volume ≤ ENNReal.ofReal (C * (C₀ + C₁)) := by
  obtain ⟨Ca, hCa, ha⟩ := heat_size
  obtain ⟨Cb, hCb, hb⟩ := heat_diff
  obtain ⟨Cc, hCc, hc⟩ := heat_grad
  have hN := Nm_nonneg
  refine ⟨4 * (1 + Ca + Cb + Cc) * Nm + 1, by positivity, fun {a C₀ C₁} h => ?_⟩
  have h0 := h.C₀_nonneg
  have h1 := h.C₁_nonneg
  set K := (1 + Ca + Cb + Cc) * (C₀ + C₁) with hK
  have hK0 : 0 ≤ K := by positivity
  have s1 : ∀ {c d : ℝ}, 0 ≤ c → c ≤ 1 + Ca + Cb + Cc → 0 ≤ d → d ≤ C₀ + C₁ → c * d ≤ K :=
    fun hc hc' hd hd' => mul_le_mul hc' hd' hd (by positivity)
  have hcont : Continuous (heatOne a) :=
    continuous_iff_continuousAt.2 fun y => (heat_hasFDerivAt h y).continuousAt
  have fin : ENNReal.ofReal (2 * (2 * K) * Nm) ≤ ENNReal.ofReal
      ((4 * (1 + Ca + Cb + Cc) * Nm + 1) * (C₀ + C₁)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hK]; nlinarith
  constructor
  · refine (eLpNorm_le_of_mm (K := 2 * (2 * K)) (by positivity)
      (hcont.aestronglyMeasurable.sub h.meas) fun y hy => ?_).trans fin
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hmm := mm_nonneg y
    refine (le_mm hy hK0 ?_ ?_).trans (by nlinarith [mul_nonneg hK0 hmm])
    · have h2 : (1 + ‖y‖)⁻¹ ≤ ‖y‖⁻¹ := inv_anti₀ hy' (by linarith)
      calc ‖heatOne a y - a y‖ ≤ ‖heatOne a y‖ + ‖a y‖ := norm_sub_le _ _
        _ ≤ Ca * C₀ * (1 + ‖y‖)⁻¹ + C₀ * ‖y‖⁻¹ := add_le_add (ha h y) (h.size y hy)
        _ ≤ Ca * C₀ * ‖y‖⁻¹ + C₀ * ‖y‖⁻¹ := by gcongr
        _ = ((1 + Ca) * C₀) * ‖y‖⁻¹ := by ring
        _ ≤ K * ‖y‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right (s1 (by positivity) (by linarith) h0 (by linarith))
              (by positivity)
    · refine (hb h y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact s1 hCb.le (by linarith) (by positivity) le_rfl
  · refine (eLpNorm_le_of_mm (K := 2 * (2 * K)) (by positivity)
      (measurable_fderiv ℝ _).aestronglyMeasurable fun y hy => ?_).trans fin
    · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
      have h3 := (hc h y).2 hy
      have h4 := (hc h y).1
      have h5 : ‖fderiv ℝ (heatOne a) y‖ ≤ K * ‖y‖⁻¹ ^ 2 :=
        h3.trans (mul_le_mul_of_nonneg_right (s1 hCc.le (by linarith) (by positivity) le_rfl)
          (by positivity))
      have h6 : ‖fderiv ℝ (heatOne a) y‖ ≤ K :=
        h4.trans (s1 hCc.le (by linarith) h0 (by linarith))
      refine le_mm hy (by positivity) ?_ ?_
      · rcases le_total ‖y‖ 1 with h | h
        · refine h6.trans ?_
          have : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hy').2 h
          nlinarith
        · refine h5.trans ?_
          have h7 : ‖y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
          have h8 : 0 < ‖y‖⁻¹ := inv_pos.2 hy'
          have h9 : ‖y‖⁻¹ ^ 2 ≤ ‖y‖⁻¹ := by nlinarith
          nlinarith
      · refine h5.trans ?_
        have : 0 ≤ K * ‖y‖⁻¹ ^ 2 := by positivity
        linarith

end NoFeller.Cut
