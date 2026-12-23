-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Family

@[expose] public section

/-!
# The Poincaré inequality on a ball of radius one half
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-- The ball of radius one half. -/
abbrev hB : Set E3 := ball 0 (1 / 2)

/-- Averages along segments, one end point integrated. -/
theorem seg_lintegral {h : E3 → ℝ≥0∞} (a : E3) {s : ℝ} (hs : 1 / 2 ≤ s) :
    ∫⁻ x, h (a + s • x) ≤ 8 * ∫⁻ x, h x := by
  have hs0 : 0 < s := by linarith
  have h1 := lintegral_comp_smul' (fun x => h (a + x)) hs0.ne'
  rw [lintegral_add_left_eq_self] at h1
  rw [h1, finrank_euclideanSpace_fin]
  gcongr
  rw [abs_of_pos (by positivity)]
  have h2 : (s ^ 3)⁻¹ ≤ 8 := by
    have h3 : (1 / 2 : ℝ) ^ 3 ≤ s ^ 3 := by gcongr
    calc (s ^ 3)⁻¹ ≤ ((1 / 2 : ℝ) ^ 3)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 8 := by norm_num
  calc ENNReal.ofReal (s ^ 3)⁻¹ ≤ ENNReal.ofReal 8 := ENNReal.ofReal_le_ofReal h2
    _ = 8 := by norm_num

theorem poincare {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ c : ℝ, ∫⁻ x in hB, ‖f x - c‖ₑ ^ 2 ≤ 8 * ∫⁻ x in hB, ‖fderiv ℝ f x‖ₑ ^ 2 := by
  set μ := (volume : Measure E3).restrict hB with hμ
  have hBm : MeasurableSet hB := isOpen_ball.measurableSet
  have hcf : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  set g : E3 → ℝ≥0∞ := fun x => ‖fderiv ℝ f x‖ₑ ^ 2 with hg
  have hgm : Measurable g := hcf.measurable.enorm.pow_const 2
  set h : E3 → ℝ≥0∞ := hB.indicator g with hh
  have hhm : Measurable h := hgm.indicator hBm
  have hG : ∫⁻ x in hB, g x = ∫⁻ x, h x := (lintegral_indicator hBm g).symm
  set I := (volume : Measure ℝ).restrict (Icc 0 1) with hI
  have hIp : IsProbabilityMeasure I := ⟨by simp [hI]⟩
  -- the increment along a segment
  have pt : ∀ z ∈ hB, ∀ x ∈ hB, ‖f x - f z‖ₑ ^ 2 ≤ ∫⁻ s, h ((1 - s) • z + s • x) ∂I := by
    intro z hz x hx
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • z + s • x ∈ hB := fun s hs =>
      (convex_ball (0 : E3) (1 / 2)) hz hx (sub_nonneg.2 hs.2) hs.1 (by ring)
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f ((1 - s) • z + s • x))
        (fderiv ℝ f ((1 - s) • z + s • x) (x - z)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • z + s • x) (x - z) s := by
        have h2 := (((hasDerivAt_id s).const_sub 1).smul_const z).add
          ((hasDerivAt_id s).smul_const x)
        refine h2.congr_deriv ?_
        rw [neg_one_smul, one_smul]; abel
      exact (diff_of_smooth hf _).hasFDerivAt.comp_hasDerivAt s h1
    have hcs : Continuous fun s : ℝ => fderiv ℝ f ((1 - s) • z + s • x) := hcf.comp (by fun_prop)
    have e1 : f x - f z = ∫ s, fderiv ℝ f ((1 - s) • z + s • x) (x - z) ∂I := by
      rw [hI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          ((hcs.clm_apply continuous_const).intervalIntegrable _ _)]
      · simp
    have hxz : ‖x - z‖ₑ ≤ 1 := by
      have h1 : ‖x - z‖ ≤ 1 := by
        rw [mem_ball_zero_iff] at hx hz
        linarith [norm_sub_le x z]
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1
    have e2 : ‖f x - f z‖ₑ ≤ ∫⁻ s, 1 * ‖fderiv ℝ f ((1 - s) • z + s • x)‖ₑ ∂I := by
      rw [e1]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
      rw [one_mul]
      refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
      calc ‖fderiv ℝ f ((1 - s) • z + s • x)‖ₑ * ‖x - z‖ₑ
          ≤ ‖fderiv ℝ f ((1 - s) • z + s • x)‖ₑ * 1 := by gcongr
        _ = _ := mul_one _
    have e3 := lintegral_sq_mul_le (μ := I) (K := fun _ => 1)
      (G := fun s => ‖fderiv ℝ f ((1 - s) • z + s • x)‖ₑ) aemeasurable_const
      hcs.measurable.enorm.aemeasurable
    rw [lintegral_const, measure_univ, one_mul, one_mul] at e3
    refine ((pow_le_pow_left' e2 2).trans e3).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [one_mul, hh]
    rw [indicator_of_mem (hseg s hs)]
  -- the double integral
  have hm3 : Measurable fun p : (E3 × E3) × ℝ => h ((1 - p.2) • p.1.1 + p.2 • p.1.2) :=
    hhm.comp (by fun_prop)
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∫⁻ z, ∫⁻ x, h ((1 - s) • z + s • x) ∂μ ∂μ
      ≤ 8 * (∫⁻ x, h x) * volume hB := by
    intro s hs
    rcases le_total (1 / 2) s with h1 | h1
    · calc ∫⁻ z, ∫⁻ x, h ((1 - s) • z + s • x) ∂μ ∂μ ≤ ∫⁻ _z : E3, (8 * ∫⁻ x, h x) ∂μ := by
            refine lintegral_mono fun z => ?_
            exact (setLIntegral_le_lintegral _ _).trans (seg_lintegral _ h1)
        _ = _ := by rw [lintegral_const, hμ, Measure.restrict_apply_univ]
    · have hm2 : Measurable (uncurry fun z x : E3 => h ((1 - s) • z + s • x)) :=
        hhm.comp (by fun_prop)
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      calc ∫⁻ x, ∫⁻ z, h ((1 - s) • z + s • x) ∂μ ∂μ ≤ ∫⁻ _x : E3, (8 * ∫⁻ x, h x) ∂μ := by
            refine lintegral_mono fun x => ?_
            refine (setLIntegral_le_lintegral _ _).trans ?_
            simp only [add_comm _ (s • x)]
            exact seg_lintegral _ (by linarith)
        _ = _ := by rw [lintegral_const, hμ, Measure.restrict_apply_univ]
  have hm4 : Measurable fun p : E3 × E3 => ∫⁻ s, h ((1 - s) • p.1 + s • p.2) ∂I :=
    hm3.lintegral_prod_right'
  have dbl : ∫⁻ z in hB, ∫⁻ x in hB, ‖f x - f z‖ₑ ^ 2 ≤ 8 * (∫⁻ x, h x) * volume hB := by
    calc ∫⁻ z in hB, ∫⁻ x in hB, ‖f x - f z‖ₑ ^ 2
        ≤ ∫⁻ z in hB, ∫⁻ x in hB, ∫⁻ s, h ((1 - s) • z + s • x) ∂I :=
          setLIntegral_mono' hBm fun z hz => setLIntegral_mono' hBm fun x hx => pt z hz x hx
      _ = ∫⁻ z, ∫⁻ s, ∫⁻ x, h ((1 - s) • z + s • x) ∂μ ∂I ∂μ := by
          refine lintegral_congr fun z => ?_
          rw [lintegral_lintegral_swap]
          exact (hhm.comp (by fun_prop : Measurable fun p : E3 × ℝ =>
            (1 - p.2) • z + p.2 • p.1)).aemeasurable
      _ = ∫⁻ s, ∫⁻ z, ∫⁻ x, h ((1 - s) • z + s • x) ∂μ ∂μ ∂I := by
          rw [lintegral_lintegral_swap]
          have h5 : Measurable fun p : (E3 × ℝ) × E3 => h ((1 - p.1.2) • p.1.1 + p.1.2 • p.2) :=
            hhm.comp (by fun_prop)
          exact (h5.lintegral_prod_right').aemeasurable
      _ ≤ ∫⁻ _s, 8 * (∫⁻ x, h x) * volume hB ∂I :=
          setLIntegral_mono' measurableSet_Icc fun s hs => key s hs
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  -- a good base point
  have hv0 : volume hB ≠ 0 := (measure_ball_pos volume (0 : E3) (by norm_num)).ne'
  have hvt : volume hB ≠ ⊤ := measure_ball_lt_top.ne
  have hm5 : Measurable fun z : E3 => ∫⁻ x in hB, ‖f x - f z‖ₑ ^ 2 := by
    have h5 : Measurable fun p : E3 × E3 => ‖f p.2 - f p.1‖ₑ ^ 2 :=
      ((hf.continuous.measurable.comp measurable_snd).sub
        (hf.continuous.measurable.comp measurable_fst)).enorm.pow_const 2
    exact h5.lintegral_prod_right'
  obtain ⟨z, _, hz⟩ := exists_le_setLAverage hv0 hvt hm5.aemeasurable
  refine ⟨f z, hz.trans ?_⟩
  rw [setLAverage_eq, hG]
  exact ENNReal.div_le_of_le_mul dbl

theorem norm_fderiv_le_sum (f : E3 → ℝ) (x : E3) : ‖fderiv ℝ f x‖ ≤ ∑ j, |dd j f x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => abs_nonneg _)
    fun w => ?_
  rw [fderiv_eq_sum, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_coord_le w j) (abs_nonneg _)

/-- The Poincaré inequality in terms of the partial derivatives. -/
theorem poincare' {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ j, eLpNorm (dd j f) 2 (volume.restrict hB) ≤ ENNReal.ofReal H) :
    ∃ c : ℝ, eLpNorm (fun x => f x - c) 2 (volume.restrict hB) ≤ ENNReal.ofReal (9 * H) := by
  obtain ⟨c, hc⟩ := poincare hf
  refine ⟨c, eLpNorm_of_lintegral (hf.continuous.sub continuous_const).aestronglyMeasurable
    (by positivity) (hc.trans ?_)⟩
  have h1 : eLpNorm (fderiv ℝ f) 2 (volume.restrict hB) ≤ ENNReal.ofReal (3 * H) := by
    have e : (fun x => ∑ j, |dd j f x|) = ∑ j, fun x => |dd j f x| := by funext x; simp
    have h2 : eLpNorm (fun x => ∑ j, |dd j f x|) 2 (volume.restrict hB) ≤ ENNReal.ofReal (3 * H) := by
      rw [e]
      refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun j _ => ?_).trans
        (le_of_eq (by rw [ENNReal.ofReal_mul (by norm_num)]; simp :
          ∑ _j : Fin 3, ENNReal.ofReal H = ENNReal.ofReal (3 * H))))
      refine (eLpNorm_mono (smooth_dd hf j).continuous.abs.aestronglyMeasurable fun x => ?_).trans
        (h j)
      simp
    refine (eLpNorm_mono (hf.fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable
      fun x => ?_).trans h2
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
    exact norm_fderiv_le_sum f x
  refine (mul_le_mul_right (lintegral_sq_le (by positivity) h1) _).trans ?_
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg H]

end NoFeller.Cut
