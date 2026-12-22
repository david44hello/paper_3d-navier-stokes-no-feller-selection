-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Base
import Mathlib

@[expose] public section

/-!
# Radial averages of smooth functions

For a smooth function `φ` on `ℝ³` the radial average of `φ` at scale `b` differs from `φ` by the Laplacian of a
smooth function, which has compact support, or is periodic, when `φ` has this property. This replaces the mean
value property and the fundamental solution.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Laplacian of a function with values in any space; `lap3` and `lapS` are special cases. -/
noncomputable def lapG (φ : E3 → G) (x : E3) : G := ∑ i, fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) x (ej i)

theorem lapG_eq_lap3 (φ : E3 → E3) : lapG φ = lap3 φ := rfl

theorem lapG_eq_lapS (φ : E3 → ℝ) : lapG φ = lapS φ := rfl

/-! ### Averages with a finite measure -/

section Average

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {wt : X → ℝ} {τ : X → E3} {M R : ℝ}

theorem avg_integrable (hwt : Measurable wt) (hM : ∀ t, |wt t| ≤ M) (hτ : Measurable τ) (hR : ∀ t, ‖τ t‖ ≤ R)
    {φ : E3 → G} (hφ : Continuous φ) (x : E3) : Integrable (fun t => wt t • φ (x - τ t)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hφ.continuousOn
  have hm : AEStronglyMeasurable (fun t => wt t • φ (x - τ t)) μ :=
    hwt.stronglyMeasurable.aestronglyMeasurable.smul
      (hφ.comp_stronglyMeasurable (measurable_const.sub hτ).stronglyMeasurable).aestronglyMeasurable
  refine Integrable.of_bound hm (M * C) (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul (hM t) (hC _ (by simpa [dist_eq_norm] using hR t)) (norm_nonneg _)
    ((abs_nonneg _).trans (hM t))

theorem avg_hasFDerivAt (hwt : Measurable wt) (hM : ∀ t, |wt t| ≤ M) (hτ : Measurable τ) (hR : ∀ t, ‖τ t‖ ≤ R)
    {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    HasFDerivAt (fun x => ∫ t, wt t • φ (x - τ t) ∂μ) (∫ t, wt t • fderiv ℝ φ (x - τ t) ∂μ) x := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (R + 1)).exists_bound_of_continuousOn hc.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M * C)
    (F' := fun x t => wt t • fderiv ℝ φ (x - τ t)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (avg_integrable hwt hM hτ hR hφ.continuous y).aestronglyMeasurable)
    (avg_integrable hwt hM hτ hR hφ.continuous x) (avg_integrable hwt hM hτ hR hc x).aestronglyMeasurable
    (Eventually.of_forall fun t y hy => ?_) (integrable_const _) (Eventually.of_forall fun t y _ => ?_)
  · rw [norm_smul]
    refine mul_le_mul (hM t) (hC _ ?_) (norm_nonneg _) ((abs_nonneg _).trans (hM t))
    rw [mem_closedBall_iff_norm]
    calc ‖y - τ t - x‖ = ‖(y - x) - τ t‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖τ t‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith [hR t, mem_ball_iff_norm.1 hy]
  · exact (((hφ.differentiable (by simp) _).hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const _)).const_smul (wt t)

theorem avg_contDiff (hwt : Measurable wt) (hM : ∀ t, |wt t| ≤ M) (hτ : Measurable τ) (hR : ∀ t, ‖τ t‖ ≤ R)
    {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun x => ∫ t, wt t • φ (x - τ t) ∂μ := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (avg_hasFDerivAt hwt hM hτ hR hφ x).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_fderiv (n := (n : WithTop ℕ∞))).2
      ⟨fun x => (avg_hasFDerivAt hwt hM hτ hR hφ x).differentiableAt, fun h => by simp at h, ?_⟩
    have : fderiv ℝ (fun x => ∫ t, wt t • φ (x - τ t) ∂μ) = fun x => ∫ t, wt t • fderiv ℝ φ (x - τ t) ∂μ :=
      funext fun x => (avg_hasFDerivAt hwt hM hτ hR hφ x).fderiv
    rw [this]
    exact ih (hφ.fderiv_right (by simp))

theorem avg_fderiv_apply (hwt : Measurable wt) (hM : ∀ t, |wt t| ≤ M) (hτ : Measurable τ) (hR : ∀ t, ‖τ t‖ ≤ R)
    {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x v : E3) :
    fderiv ℝ (fun x => ∫ t, wt t • φ (x - τ t) ∂μ) x v = ∫ t, wt t • fderiv ℝ φ (x - τ t) v ∂μ := by
  rw [(avg_hasFDerivAt hwt hM hτ hR hφ x).fderiv, ContinuousLinearMap.integral_apply
    (avg_integrable hwt hM hτ hR (hφ.continuous_fderiv (by simp)) x)]
  rfl

theorem avg_lapG (hwt : Measurable wt) (hM : ∀ t, |wt t| ≤ M) (hτ : Measurable τ) (hR : ∀ t, ‖τ t‖ ≤ R)
    {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    lapG (fun x => ∫ t, wt t • φ (x - τ t) ∂μ) x = ∫ t, wt t • lapG φ (x - τ t) ∂μ := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun z => fderiv ℝ φ z (ej i) := fun i =>
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h2 : ∀ i, ContDiff ℝ ∞ fun z => fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) z (ej i) := fun i =>
    ((h1 i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [lapG, Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => avg_integrable hwt hM hτ hR (h2 i).continuous x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun z => fderiv ℝ (fun x => ∫ t, wt t • φ (x - τ t) ∂μ) z (ej i))
      = fun z => ∫ t, wt t • fderiv ℝ φ (z - τ t) (ej i) ∂μ :=
    funext fun z => avg_fderiv_apply hwt hM hτ hR hφ z (ej i)
  rw [this, avg_fderiv_apply hwt hM hτ hR (h1 i)]

end Average

/-! ### The radial kernel -/

/-- The normalizing constant of the kernel. -/
noncomputable def radC : ℝ := (∫ z : E3, 2 * deriv expNegInvGlue (1 - ‖z‖ ^ 2))⁻¹

/-- The kernel of the radial average, with support in the unit ball. -/
noncomputable def radK (z : E3) : ℝ := radC * (2 * deriv expNegInvGlue (1 - ‖z‖ ^ 2))

/-- A function with gradient `radK z • z`. -/
noncomputable def radP (z : E3) : ℝ := -(radC * expNegInvGlue (1 - ‖z‖ ^ 2))

theorem contDiff_deriv_glue : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
  (contDiff_infty_iff_deriv.1 (expNegInvGlue.contDiff (n := ⊤))).2

theorem deriv_glue_zero {y : ℝ} (hy : y ≤ 0) : deriv expNegInvGlue y = 0 := by
  have h1 : ∀ y < 0, deriv expNegInvGlue y = 0 := fun y hy => by
    have : expNegInvGlue =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with t ht using expNegInvGlue.zero_of_nonpos (le_of_lt ht)
    rw [this.deriv_eq, deriv_const]
  rcases hy.lt_or_eq with h | rfl
  · exact h1 y h
  · have h2 : Tendsto (deriv expNegInvGlue) (𝓝[<] 0) (𝓝 (deriv expNegInvGlue 0)) :=
      contDiff_deriv_glue.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm))

theorem deriv_glue_pos {y : ℝ} (hy : 0 < y) : 0 < deriv expNegInvGlue y := by
  have h1 : expNegInvGlue =ᶠ[𝓝 y] fun t => Real.exp (-t⁻¹) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [expNegInvGlue, if_neg (not_le.2 ht)]
  have h2 : HasDerivAt (fun t => Real.exp (-t⁻¹)) (Real.exp (-y⁻¹) * -(-(y ^ 2)⁻¹)) y :=
    ((hasDerivAt_inv hy.ne').neg).exp
  rw [h1.deriv_eq, h2.deriv, neg_neg]
  positivity

theorem deriv_glue_nonneg (y : ℝ) : 0 ≤ deriv expNegInvGlue y := by
  rcases le_or_gt y 0 with h | h
  · exact (deriv_glue_zero h).ge
  · exact (deriv_glue_pos h).le

theorem radC_int_pos : 0 < ∫ z : E3, 2 * deriv expNegInvGlue (1 - ‖z‖ ^ 2) := by
  have hc : Continuous fun z : E3 => 2 * deriv expNegInvGlue (1 - ‖z‖ ^ 2) :=
    continuous_const.mul (contDiff_deriv_glue.continuous.comp (by fun_prop))
  have hs : HasCompactSupport fun z : E3 => 2 * deriv expNegInvGlue (1 - ‖z‖ ^ 2) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [deriv_glue_zero (by nlinarith), mul_zero]
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs
    (fun z => mul_nonneg two_pos.le (deriv_glue_nonneg _)) (x := 0) ?_
  have := deriv_glue_pos (y := 1) one_pos
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  positivity

theorem continuous_radK : Continuous radK :=
  continuous_const.mul (continuous_const.mul (contDiff_deriv_glue.continuous.comp (by fun_prop)))

theorem contDiff_radP : ContDiff ℝ ∞ radP :=
  (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))).neg

theorem radK_zero {z : E3} (hz : 1 ≤ ‖z‖) : radK z = 0 := by
  rw [radK, deriv_glue_zero (by nlinarith), mul_zero, mul_zero]

theorem radP_zero {z : E3} (hz : 1 ≤ ‖z‖) : radP z = 0 := by
  rw [radP, expNegInvGlue.zero_of_nonpos (by nlinarith), mul_zero, neg_zero]

theorem integral_radK : ∫ z, radK z = 1 := by
  simp only [radK]
  rw [integral_const_mul, radC, inv_mul_cancel₀ radC_int_pos.ne']

theorem fderiv_radP (z v : E3) : fderiv ℝ radP z v = radK z * inner ℝ z v := by
  have h1 : HasFDerivAt (fun z : E3 => 1 - ‖z‖ ^ 2) (-(2 • innerSL ℝ z)) z := by
    simpa using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have h2 := (expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp) (1 - ‖z‖ ^ 2)
  have h3 := ((h2.hasDerivAt.comp_hasFDerivAt z h1).const_mul radC).neg
  have h4 : HasFDerivAt radP _ z := h3
  rw [h4.fderiv]
  simp only [radK, neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! ### The average and the potential -/

/-- Lebesgue measure on the unit ball. -/
noncomputable abbrev ballM : Measure E3 := (volume : Measure E3).restrict (Metric.closedBall 0 1)

instance : IsFiniteMeasure ballM := ⟨by
  rw [Measure.restrict_apply_univ]
  exact measure_closedBall_lt_top⟩

/-- The radial average of `φ` at scale `b`. -/
noncomputable def avgK (b : ℝ) (φ : E3 → G) (x : E3) : G := ∫ z, radK z • φ (x - b • z) ∂ballM

/-- The function whose Laplacian is the average minus the function. -/
noncomputable def potP (b : ℝ) (φ : E3 → G) (x : E3) : G :=
  ∫ p, (-(p.1 * radP p.2)) • φ (x - p.1 • p.2) ∂((volume.restrict (Icc 0 b)).prod ballM)

theorem exists_radK_bound : ∃ M, 0 ≤ M ∧ ∀ z, |radK z| ≤ M := by
  have hs : HasCompactSupport radK := HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact radK_zero hz.le
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous continuous_radK
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem exists_radP_bound : ∃ M, 0 ≤ M ∧ ∀ z, |radP z| ≤ M := by
  have hs : HasCompactSupport radP := HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact radP_zero hz.le
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous contDiff_radP.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

end NoFeller.Pth
