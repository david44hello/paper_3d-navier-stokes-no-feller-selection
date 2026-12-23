-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Radial
import Mathlib

@[expose] public section

/-!
# The average minus the function is a Laplacian
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ballM_ae : ∀ᵐ z ∂ballM, ‖z‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz using mem_closedBall_zero_iff.1 hz

/-- `z` on the unit ball and `0` outside. -/
noncomputable def clipB (z : E3) : E3 := (Metric.closedBall (0 : E3) 1).indicator id z

theorem measurable_clipB : Measurable clipB := measurable_id.indicator measurableSet_closedBall

theorem norm_clipB_le (z : E3) : ‖clipB z‖ ≤ 1 := by
  by_cases hz : z ∈ Metric.closedBall (0 : E3) 1
  · rw [clipB, indicator_of_mem hz]
    exact mem_closedBall_zero_iff.1 hz
  · rw [clipB, indicator_of_notMem hz, norm_zero]
    exact zero_le_one

theorem clipB_of_le {z : E3} (hz : ‖z‖ ≤ 1) : clipB z = z :=
  indicator_of_mem (mem_closedBall_zero_iff.2 hz) _

/-- `t` clipped to `[0, b]`. -/
noncomputable def clipI (b t : ℝ) : ℝ := max 0 (min b t)

theorem clipI_of_mem {b t : ℝ} (ht : t ∈ Icc 0 b) : clipI b t = t := by
  rw [clipI, min_eq_right ht.2, max_eq_right ht.1]

theorem abs_clipI_le {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : |clipI b t| ≤ b := by
  rw [clipI, abs_of_nonneg (le_max_left _ _)]
  exact max_le hb (min_le_left _ _)

theorem measurable_clipI (b : ℝ) : Measurable (clipI b) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem avgK_eq (b : ℝ) (φ : E3 → G) :
    avgK b φ = fun x => ∫ z, radK z • φ (x - b • clipB z) ∂ballM := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [ballM_ae] with z hz
  rw [clipB_of_le hz]

theorem pot_ae (b : ℝ) : ∀ᵐ p ∂((volume.restrict (Icc 0 b)).prod ballM), p.1 ∈ Icc 0 b ∧ ‖p.2‖ ≤ 1 := by
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with p hp
  exact ⟨hp.1, mem_closedBall_zero_iff.1 hp.2⟩

theorem potP_eq (b : ℝ) (φ : E3 → G) :
    potP b φ = fun x => ∫ p, (-(clipI b p.1 * radP p.2)) • φ (x - clipI b p.1 • clipB p.2)
      ∂((volume.restrict (Icc 0 b)).prod ballM) := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [pot_ae b] with p hp
  rw [clipB_of_le hp.2, clipI_of_mem hp.1]

theorem norm_smul_clip {b : ℝ} (z : E3) : ‖b • clipB z‖ ≤ |b| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_clipB_le z)

theorem norm_smul_clip' {b : ℝ} (hb : 0 ≤ b) (p : ℝ × E3) : ‖clipI b p.1 • clipB p.2‖ ≤ b :=
  (norm_smul_clip _).trans (abs_clipI_le hb _)

theorem measurable_shiftK (b : ℝ) : Measurable fun z : E3 => b • clipB z := measurable_clipB.const_smul b

theorem measurable_shiftP (b : ℝ) : Measurable fun p : ℝ × E3 => clipI b p.1 • clipB p.2 :=
  ((measurable_clipI b).comp measurable_fst).smul (measurable_clipB.comp measurable_snd)

theorem measurable_wtP (b : ℝ) : Measurable fun p : ℝ × E3 => -(clipI b p.1 * radP p.2) :=
  (((measurable_clipI b).comp measurable_fst).mul (contDiff_radP.continuous.measurable.comp measurable_snd)).neg

theorem exists_wtP_bound {b : ℝ} (hb : 0 ≤ b) : ∃ M, ∀ p : ℝ × E3, |-(clipI b p.1 * radP p.2)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_radP_bound
  refine ⟨b * M, fun p => ?_⟩
  rw [abs_neg, abs_mul]
  exact mul_le_mul (abs_clipI_le hb _) (hM _) (abs_nonneg _) hb

theorem contDiff_avgK (b : ℝ) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (avgK b φ) := by
  obtain ⟨M, _, hM⟩ := exists_radK_bound
  rw [avgK_eq]
  exact avg_contDiff continuous_radK.measurable hM (measurable_shiftK b) norm_smul_clip hφ

theorem contDiff_potP {b : ℝ} (hb : 0 ≤ b) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (potP b φ) := by
  obtain ⟨M, hM⟩ := exists_wtP_bound hb
  rw [potP_eq]
  exact avg_contDiff (measurable_wtP b) hM (measurable_shiftP b) (norm_smul_clip' hb) hφ

theorem fderiv_avgK (b : ℝ) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x v : E3) :
    fderiv ℝ (avgK b φ) x v = avgK b (fun y => fderiv ℝ φ y v) x := by
  obtain ⟨M, _, hM⟩ := exists_radK_bound
  rw [avgK_eq, avgK_eq]
  exact avg_fderiv_apply continuous_radK.measurable hM (measurable_shiftK b) norm_smul_clip hφ x v

theorem lapG_avgK (b : ℝ) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    lapG (avgK b φ) x = avgK b (lapG φ) x := by
  obtain ⟨M, _, hM⟩ := exists_radK_bound
  rw [avgK_eq, avgK_eq]
  exact avg_lapG continuous_radK.measurable hM (measurable_shiftK b) norm_smul_clip hφ x

theorem lapG_potP {b : ℝ} (hb : 0 ≤ b) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    lapG (potP b φ) x = potP b (lapG φ) x := by
  obtain ⟨M, hM⟩ := exists_wtP_bound hb
  rw [potP_eq, potP_eq]
  exact avg_lapG (measurable_wtP b) hM (measurable_shiftP b) (norm_smul_clip' hb) hφ x

theorem fderiv_potP {b : ℝ} (hb : 0 ≤ b) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x v : E3) :
    fderiv ℝ (potP b φ) x v = potP b (fun y => fderiv ℝ φ y v) x := by
  obtain ⟨M, hM⟩ := exists_wtP_bound hb
  rw [potP_eq, potP_eq]
  exact avg_fderiv_apply (measurable_wtP b) hM (measurable_shiftP b) (norm_smul_clip' hb) hφ x v

theorem contDiff_lapG {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lapG φ) :=
  ContDiff.sum fun i _ => (((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiff_const

/-- Integration by parts on the unit ball. -/
theorem radial_parts {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x : E3) (t : ℝ) :
    ∫ z, radK z • fderiv ℝ φ (x - t • z) z = t • ∫ z, radP z • lapG φ (x - t • z) := by
  have hP : HasCompactSupport radP := HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact radP_zero hz.le
  have hd : ∀ i, ContDiff ℝ ∞ fun z => fderiv ℝ φ z (ej i) := fun i =>
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ fun z : E3 => x - t • z := by fun_prop
  have hc : ∀ i, ContDiff ℝ ∞ fun z => fderiv ℝ φ (x - t • z) (ej i) := fun i => (hd i).comp hs
  have hf : ∀ i z, fderiv ℝ (fun z => fderiv ℝ φ (x - t • z) (ej i)) z (ej i)
      = -(t • fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) (x - t • z) (ej i)) := fun i z => by
    have h1 : HasFDerivAt (fun z : E3 => x - t • z) (-(t • ContinuousLinearMap.id ℝ E3)) z := by
      simpa using ((hasFDerivAt_id z).const_smul t).const_sub x
    have h2 := (((hd i).differentiable (by simp) (x - t • z)).hasFDerivAt).comp z h1
    have h3 : fderiv ℝ (fun z => fderiv ℝ φ (x - t • z) (ej i)) z = _ := h2.fderiv
    rw [h3]
    simp
  have hsupp : ∀ (g : E3 → G), Continuous g → Integrable (fun z => radP z • g z) := fun g hg =>
    (contDiff_radP.continuous.smul hg).integrable_of_hasCompactSupport hP.smul_right
  have hP' : ∀ i, HasCompactSupport fun z => fderiv ℝ radP z (ej i) := fun i => hP.fderiv_apply ℝ (ej i)
  have hsupp' : ∀ i, Integrable (fun z => fderiv ℝ radP z (ej i) • fderiv ℝ φ (x - t • z) (ej i)) := fun i =>
    (((contDiff_radP.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      (hc i).continuous).integrable_of_hasCompactSupport (hP' i).smul_right
  have key : ∀ i, ∫ z, fderiv ℝ radP z (ej i) • fderiv ℝ φ (x - t • z) (ej i)
      = t • ∫ z, radP z • fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) (x - t • z) (ej i) := fun i => by
    have h1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure E3)) (𝕜 := ℝ)
      (f := radP) (g := fun z => fderiv ℝ φ (x - t • z) (ej i)) (v := ej i) (hsupp' i)
      (hsupp _ (((hc i).continuous_fderiv (by simp)).clm_apply continuous_const)) (hsupp _ (hc i).continuous)
      (fun z _ => contDiff_radP.differentiable (by simp) z) (fun z _ => (hc i).differentiable (by simp) z)
    rw [← neg_eq_iff_eq_neg] at h1
    rw [← h1, ← integral_neg, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hf]
    rw [smul_neg, neg_neg, smul_comm]
  have h2 : ∀ z, radK z • fderiv ℝ φ (x - t • z) z
      = ∑ i, fderiv ℝ radP z (ej i) • fderiv ℝ φ (x - t • z) (ej i) := fun z => by
    conv_lhs => rw [clm_eq_sum (fderiv ℝ φ (x - t • z)) z]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_radP, smul_smul]
    congr 2
    simp [EuclideanSpace.inner_single_right]
  have hint : ∀ i, Integrable fun z => radP z • fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) (x - t • z) (ej i) :=
    fun i => hsupp _ ((((hd i).continuous_fderiv (by simp)).clm_apply continuous_const).comp hs.continuous)
  have h4 : ∫ z, radP z • lapG φ (x - t • z)
      = ∑ i, ∫ z, radP z • fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) (x - t • z) (ej i) := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    simp only [lapG, Finset.smul_sum]
  simp only [h2]
  rw [h4, integral_finsetSum _ fun i _ => hsupp' i, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => key i

/-- An integral against a function that vanishes outside the unit ball. -/
theorem integral_ballM {k : E3 → ℝ} (hk : ∀ z, 1 ≤ ‖z‖ → k z = 0) (g : E3 → G) :
    ∫ z, k z • g z ∂ballM = ∫ z, k z • g z := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  rw [hk z hz.le, zero_smul]

variable [CompleteSpace G]

theorem avgK_zero (φ : E3 → G) (x : E3) : avgK 0 φ x = φ x := by
  rw [avgK, integral_ballM fun z => radK_zero]
  simp only [zero_smul, sub_zero]
  rw [integral_smul_const, integral_radK, one_smul]

/-- **The average minus the function is a Laplacian.** -/
theorem avgK_sub {b : ℝ} (hb : 0 ≤ b) {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    avgK b φ x - φ x = lapG (potP b φ) x := by
  have hL : ContDiff ℝ ∞ (lapG φ) := contDiff_lapG hφ
  obtain ⟨M, hM0, hM⟩ := exists_radK_bound
  -- the derivative of the average in the scale
  have hder : ∀ t : ℝ, HasDerivAt (fun t => avgK t φ x) (-(t • ∫ z, radP z • lapG φ (x - t • z) ∂ballM)) t := by
    intro t
    have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (|t| + 1)).exists_bound_of_continuousOn hc.continuousOn
    have hg : ∀ (s : ℝ) (g : E3 → G), Continuous g → AEStronglyMeasurable (fun z => radK z • g z) ballM :=
      fun s g hg => (continuous_radK.smul hg).aestronglyMeasurable
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ballM) (x₀ := t)
      (s := Metric.ball t 1) (F := fun s z => radK z • φ (x - s • z))
      (F' := fun s z => radK z • -(fderiv ℝ φ (x - s • z) z)) (bound := fun _ => M * C)
      (Metric.ball_mem_nhds _ one_pos)
      (Eventually.of_forall fun s => hg s _ (hφ.continuous.comp (by fun_prop)))
      (by
        have := avg_integrable (μ := ballM) continuous_radK.measurable hM (measurable_shiftK t)
          (norm_smul_clip (b := t)) hφ.continuous x
        refine this.congr ?_
        filter_upwards [ballM_ae] with z hz
        rw [clipB_of_le hz])
      (hg t _ ((hc.comp (by fun_prop)).clm_apply continuous_id).neg)
      (by
        filter_upwards [ballM_ae] with z hz s hs
        have hs' : |s| ≤ |t| + 1 := by
          have h2 : |s - t| < 1 := by simpa [dist_eq_norm] using hs
          have h3 := abs_sub_abs_le_abs_sub s t
          linarith
        rw [norm_smul, norm_neg]
        refine mul_le_mul (hM z) ?_ (norm_nonneg _) hM0
        have h4 : ‖fderiv ℝ φ (x - s • z)‖ ≤ C := hC _ (by
          rw [mem_closedBall_iff_norm]
          have : x - s • z - x = -(s • z) := by abel
          rw [this, norm_neg, norm_smul, Real.norm_eq_abs]
          calc |s| * ‖z‖ ≤ (|t| + 1) * 1 := mul_le_mul hs' hz (norm_nonneg _) (by positivity)
            _ = _ := mul_one _)
        calc _ ≤ ‖fderiv ℝ φ (x - s • z)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * 1 := mul_le_mul h4 hz (norm_nonneg _) ((norm_nonneg _).trans h4)
          _ = C := mul_one _)
      (integrable_const _)
      (Eventually.of_forall fun z s _ => by
        have h2 : HasDerivAt (fun s : ℝ => x - s • z) (-z) s := by
          simpa using ((hasDerivAt_id s).smul_const z).const_sub x
        have h3 := ((hφ.differentiable (by simp) (x - s • z)).hasFDerivAt).comp_hasDerivAt s h2
        rw [map_neg] at h3
        exact h3.const_smul (radK z))
    have h2 := h1.2
    have h3 : ∫ z, radK z • -(fderiv ℝ φ (x - t • z) z) ∂ballM = -(t • ∫ z, radP z • lapG φ (x - t • z) ∂ballM) := by
      simp only [smul_neg]
      rw [integral_neg, integral_ballM fun z => radK_zero, radial_parts hφ,
        integral_ballM fun z => radP_zero]
    rw [h3] at h2
    exact h2
  -- the inner integral depends continuously on the scale
  have hcont : Continuous fun t : ℝ => -(t • ∫ z, radP z • lapG φ (x - t • z) ∂ballM) := by
    refine (continuous_id.smul ?_).neg
    refine continuous_parametric_integral_of_continuous ?_ (isCompact_closedBall (0 : E3) 1)
    exact (contDiff_radP.continuous.comp continuous_snd).smul (hL.continuous.comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun t _ => hder t) (hcont.intervalIntegrable 0 b)
  rw [avgK_zero] at hftc
  rw [← hftc, lapG_potP hb hφ, potP, intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc]
  obtain ⟨M', hM'⟩ := exists_wtP_bound hb
  have hint : Integrable (fun p : ℝ × E3 => (-(p.1 * radP p.2)) • lapG φ (x - p.1 • p.2))
      ((volume.restrict (Icc 0 b)).prod ballM) := by
    refine (avg_integrable (measurable_wtP b) hM' (measurable_shiftP b) (norm_smul_clip' hb) hL.continuous x).congr ?_
    filter_upwards [pot_ae b] with p hp
    rw [clipB_of_le hp.2, clipI_of_mem hp.1]
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_smul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [neg_smul, mul_smul]

end NoFeller.Pth
