-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DeRham
import Mathlib

@[expose] public section

/-!
# The interior bound for weakly harmonic functions
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology Convolution

/-! ### The inequality of Cauchy and Schwarz for integrals -/

section CS

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem norm_toLp_sqrt {F : Type*} [NormedAddCommGroup F] {f : α → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h1 : ‖hf.toLp f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    rw [Lp.enorm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have h2 : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  have h3 : ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h4 : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have h5 := congrArg ENNReal.toReal (h1.trans h3.symm)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity), ENNReal.toReal_pow, toReal_enorm] at h5
    exact h5
  rw [← h4, Real.sqrt_sq (norm_nonneg _)]

theorem cs_int {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h1 : ∫ x, f x * g x ∂μ = inner ℝ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h2 h3
    rw [h2, h3]
    simp
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_toLp_sqrt, norm_toLp_sqrt, mul_comm]
  simp only [Real.norm_eq_abs, sq_abs]

end CS

/-! ### The kernel at a scale -/

/-- The kernel at scale `b`. -/
noncomputable def radKb (b : ℝ) (w : E3) : ℝ := (b ^ 3)⁻¹ * radK (b⁻¹ • w)

theorem continuous_radKb (b : ℝ) : Continuous (radKb b) :=
  continuous_const.mul (continuous_radK.comp (continuous_const_smul _))

theorem compact_radKb {b : ℝ} (hb : 0 < b) : HasCompactSupport (radKb b) :=
  compact_of_zero_far (R := b) fun y hy => by
    rw [radKb, radK_zero, mul_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hb.le, inv_mul_eq_div, one_le_div hb]
    exact hy.le

theorem radK_neg (z : E3) : radK (-z) = radK z := by rw [radK, radK, norm_neg]

theorem radKb_neg (b : ℝ) (w : E3) : radKb b (-w) = radKb b w := by
  rw [radKb, radKb, smul_neg, radK_neg]

/-- The average as a convolution. -/
theorem avgK_conv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {b : ℝ} (hb : 0 < b) (φ : E3 → G) (x : E3) :
    avgK b φ x = ∫ y, radKb b (x - y) • φ y := by
  rw [avgK_whole]
  have h1 := Measure.integral_comp_smul (volume : Measure E3) (fun w => radK (b⁻¹ • w) • φ (x - w)) b
  have h2 : ∀ z : E3, b⁻¹ • b • z = z := fun z => inv_smul_smul₀ hb.ne' z
  simp only [h2] at h1
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  rw [h1, h3, abs_of_pos (by positivity), ← integral_sub_left_eq_self _ volume x, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel, radKb, smul_smul]

/-! ### The interior bound -/

/-- **The interior bound.** A square integrable function that is weakly harmonic in the ball of radius `1/4` is
bounded in the ball of radius `1/8` by its norm. -/
theorem harmonic_sup : ∃ C, 0 < C ∧ ∀ h : E3 → ℝ, MemLp h 2 (volume : Measure E3) →
    (∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) →
      ∫ x, h x * lapS φ x = 0) →
    ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 (1 / 8))), |h x| ≤ C * √(∫ x, h x ^ 2) := by
  set b : ℝ := 1 / 16 with hb
  have hb0 : 0 < b := by norm_num
  have hkc := continuous_radKb b
  have hks := compact_radKb hb0
  have hkL : MemLp (radKb b) 2 (volume : Measure E3) := hkc.memLp_of_hasCompactSupport hks
  refine ⟨√(∫ w, radKb b w ^ 2) + 1, by positivity, fun h hh hharm => ?_⟩
  have hloc : LocallyIntegrable h (volume : Measure E3) := hh.locallyIntegrable (by norm_num)
  set H : E3 → ℝ := radKb b ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h with hH
  have hHc : Continuous H := hks.continuous_convolution_left _ hkc hloc
  have hH1 : ∀ x, H x = ∫ y, radKb b (x - y) * h y := fun x => by
    rw [hH, convolution_eq_swap]
    rfl
  have hHb : ∀ x, |H x| ≤ √(∫ w, radKb b w ^ 2) * √(∫ x, h x ^ 2) := fun x => by
    rw [hH1]
    have h1 : MemLp (fun y => radKb b (x - y)) 2 (volume : Measure E3) :=
      (hkc.comp (by fun_prop)).memLp_of_hasCompactSupport (hks.comp_homeomorph (Homeomorph.subLeft x))
    refine (cs_int h1 hh).trans (le_of_eq ?_)
    rw [integral_sub_left_eq_self (fun w => radKb b w ^ 2) volume x]
  have key : ∀ᵐ x ∂(volume : Measure E3), x ∈ Metric.ball (0 : E3) (1 / 8) → h x - H x = 0 := by
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hloc.sub hHc.locallyIntegrable).locallyIntegrableOn _) fun η hη hηc hηs => ?_
    have hη0 : ∀ y, 1 / 8 < ‖y‖ → η y = 0 := fun y hy => by
      by_contra h0
      have := mem_ball_zero_iff.1 (hηs (subset_tsupport η h0))
      linarith
    have hψ : ∫ x, h x * lapS (potP b η) x = 0 := by
      refine hharm _ (contDiff_potP hb0.le hη) (compact_of_zero_far fun x hx => potP_far hη0 hx) ?_
      refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by norm_num : (3 / 16 : ℝ) < 1 / 4))
      rw [mem_closedBall_zero_iff]
      by_contra h1
      exact hx (potP_far hη0 (by rw [hb]; linarith))
    have e1 : ∀ x, h x * lapS (potP b η) x = h x * avgK b η x - h x * η x := fun x => by
      rw [← lapG_eq_lapS, ← avgK_sub hb0.le hη x]
      ring
    have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
    have i1 : Integrable fun x => h x * avgK b η x :=
      MemLp.integrable_mul (p := 2) (q := 2) hh ((contDiff_avgK b hη).continuous.memLp_of_hasCompactSupport
        (compact_of_zero_far fun x hx => avgK_far hη0 b hx))
    have i2 : Integrable fun x => h x * η x := MemLp.integrable_mul (p := 2) (q := 2) hh (hη.continuous.memLp_of_hasCompactSupport hηc)
    have i3 : Integrable fun x => η x * H x :=
      (hη.continuous.mul hHc).integrable_of_hasCompactSupport hηc.mul_right
    simp only [e1] at hψ
    rw [integral_sub i1 i2] at hψ
    -- the average moves to the other factor
    have e2 : ∫ x, h x * avgK b η x = ∫ x, η x * H x := by
      have e3 : ∀ x, h x * avgK b η x = ∫ y, h x * (radKb b (x - y) * η y) := fun x => by
        rw [avgK_conv hb0, ← integral_const_mul]
        rfl
      have e4 : ∀ y, η y * H y = ∫ x, h x * (radKb b (x - y) * η y) := fun y => by
        rw [hH1, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [← radKb_neg, neg_sub]
        ring
      simp only [e3, e4]
      refine integral_integral_swap ?_
      -- integrability on the product: replace `h` by its restriction to a ball
      set S : Set E3 := Metric.closedBall 0 (3 / 16) with hS
      have hhS : Integrable (S.indicator h) := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        exact hloc.integrableOn_isCompact (isCompact_closedBall _ _)
      obtain ⟨M, hM⟩ := hks.exists_bound_of_continuous hkc
      have h1 : Integrable (fun p : E3 × E3 => (S.indicator h p.1 * η p.2) * radKb b (p.1 - p.2))
          ((volume : Measure E3).prod volume) :=
        (hhS.mul_prod hηi).mul_bdd (c := M) (hkc.comp (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun p => hM _)
      refine h1.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry]
      by_cases hp : p.1 ∈ S
      · rw [indicator_of_mem hp]
        ring
      · have h2 : radKb b (p.1 - p.2) * η p.2 = 0 := by
          by_cases h3 : 1 / 8 < ‖p.2‖
          · rw [hη0 _ h3, mul_zero]
          · have h4 : b < ‖p.1 - p.2‖ := by
              rw [hS, mem_closedBall_zero_iff, not_le] at hp
              have := norm_sub_norm_le p.1 p.2
              rw [hb]
              push Not at h3
              linarith
            have h5 : radKb b (p.1 - p.2) = 0 := by
              rw [radKb, radK_zero, mul_zero]
              rw [norm_smul, norm_inv, Real.norm_of_nonneg hb0.le, inv_mul_eq_div, one_le_div hb0]
              exact h4.le
            rw [h5, zero_mul]
        rw [h2, mul_zero, mul_assoc, mul_comm (η p.2), h2, mul_zero]
    have e5 : ∀ x, η x • (h x - H x) = h x * η x - η x * H x := fun x => by
      rw [smul_eq_mul]
      ring
    simp only [e5]
    rw [integral_sub i2 i3, ← e2]
    linarith
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [key] with x hx hxb
  rw [sub_eq_zero.1 (hx hxb)]
  refine (hHb x).trans ?_
  have := Real.sqrt_nonneg (∫ x, h x ^ 2)
  nlinarith

end NoFeller.Pth
