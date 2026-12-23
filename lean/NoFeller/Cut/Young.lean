-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.LTwo
public import NoFeller.Cut.Potential

@[expose] public section

/-!
# Bounds for convolutions with kernels of compact support
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-- Convolution of functions of space with a kernel supported in the ball of radius `R`. -/
noncomputable def cvs (R : ℝ) (k F : E3 → ℝ) (x : E3) : ℝ := ∫ z in closedBall 0 R, k z * F (x - z)

theorem cv_eq (R : ℝ) (k : E3 → ℝ) (F : ℝ → E3 → ℝ) (t : ℝ) : cv R k F t = cvs R k (F t) := rfl

theorem int_cvs {R : ℝ} {k F : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) (hF : Continuous F)
    (x : E3) : IntegrableOn (fun z => k z * F (x - z)) (closedBall 0 R) :=
  hk.mul_continuousOn (hF.comp (by fun_prop)).continuousOn (isCompact_closedBall 0 R)

/-- Cauchy--Schwarz for a weight. -/
theorem lintegral_sq_mul_le {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {K G : X → ℝ≥0∞}
    (hK : AEMeasurable K μ) (hG : AEMeasurable G μ) :
    (∫⁻ x, K x * G x ∂μ) ^ 2 ≤ (∫⁻ x, K x ∂μ) * ∫⁻ x, K x * G x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by constructor <;> norm_num)
    (hK.pow_const (1 / 2 : ℝ)) ((hK.pow_const (1 / 2 : ℝ)).mul hG)
  have hh : ∀ y : ℝ≥0∞, y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := fun y => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h2 : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := fun y => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e1 : ∀ x, ((fun x => K x ^ (1 / 2 : ℝ)) * ((fun x => K x ^ (1 / 2 : ℝ)) * G)) x = K x * G x :=
    fun x => by simp only [Pi.mul_apply]; rw [← mul_assoc, hh]
  have e2 : ∀ x, ((fun x => K x ^ (1 / 2 : ℝ)) * G) x ^ (2 : ℝ) = K x * G x ^ 2 := fun x => by
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, h2]; norm_cast
  simp only [e1, e2, h2] at h
  calc (∫⁻ x, K x * G x ∂μ) ^ 2
      ≤ ((∫⁻ x, K x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, K x * G x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, pow_two, pow_two, hh, hh]

/-- Young's inequality `L¹ * L² → L²`. -/
theorem young {R : ℝ} {k F : E3 → ℝ} (hkm : Measurable k) (hk : IntegrableOn k (closedBall 0 R))
    (hF : Continuous F) {N A : ℝ} (hN : 0 ≤ N) (hA : ∫ z in closedBall 0 R, |k z| ≤ A)
    (h : eLpNorm F 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm (cvs R k F) 2 volume ≤ ENNReal.ofReal (A * N) := by
  have hA0 : 0 ≤ A := (integral_nonneg fun z => abs_nonneg _).trans hA
  have hm2 : Measurable (uncurry fun x z : E3 => k z * F (x - z)) :=
    (hkm.comp measurable_snd).mul (hF.measurable.comp (measurable_fst.sub measurable_snd))
  have hms : StronglyMeasurable (cvs R k F) :=
    StronglyMeasurable.integral_prod_right (f := fun x z : E3 => k z * F (x - z))
      hm2.stronglyMeasurable
  refine eLpNorm_of_lintegral hms.aestronglyMeasurable (by positivity) ?_
  set μ := (volume : Measure E3).restrict (closedBall 0 R)
  have hA' : ∫⁻ z, ‖k z‖ₑ ∂μ ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hk]
    exact ENNReal.ofReal_le_ofReal hA
  have pt : ∀ x, ‖cvs R k F x‖ₑ ^ 2 ≤ ENNReal.ofReal A * ∫⁻ z, ‖k z‖ₑ * ‖F (x - z)‖ₑ ^ 2 ∂μ := by
    intro x
    have h1 : ‖cvs R k F x‖ₑ ≤ ∫⁻ z, ‖k z‖ₑ * ‖F (x - z)‖ₑ ∂μ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp only [enorm_mul]; rfl
    refine (pow_le_pow_left' h1 2).trans ((lintegral_sq_mul_le hkm.enorm.aemeasurable
      (hF.measurable.comp (by fun_prop : Measurable fun z : E3 => x - z)).enorm.aemeasurable).trans ?_)
    exact mul_le_mul_left hA' _
  calc ∫⁻ x, ‖cvs R k F x‖ₑ ^ 2
      ≤ ∫⁻ x, ENNReal.ofReal A * ∫⁻ z, ‖k z‖ₑ * ‖F (x - z)‖ₑ ^ 2 ∂μ := lintegral_mono pt
    _ = ENNReal.ofReal A * ∫⁻ x, ∫⁻ z, ‖k z‖ₑ * ‖F (x - z)‖ₑ ^ 2 ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal A * ∫⁻ z, (∫⁻ x, ‖k z‖ₑ * ‖F (x - z)‖ₑ ^ 2) ∂μ := by
        rw [lintegral_lintegral_swap]
        exact ((hkm.comp measurable_snd).enorm.mul ((hF.measurable.comp
          (measurable_fst.sub measurable_snd)).enorm.pow_const 2)).aemeasurable
    _ = ENNReal.ofReal A * ∫⁻ z, ‖k z‖ₑ * (∫⁻ x, ‖F x‖ₑ ^ 2) ∂μ := by
        congr 1
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ enorm_ne_top,
          lintegral_sub_right_eq_self (fun x => ‖F x‖ₑ ^ 2) z]
    _ = ENNReal.ofReal A * ((∫⁻ z, ‖k z‖ₑ ∂μ) * ∫⁻ x, ‖F x‖ₑ ^ 2) := by
        rw [lintegral_mul_const _ hkm.enorm]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal A * ENNReal.ofReal (N ^ 2)) := by
        gcongr
        exact lintegral_sq_le hN h
    _ = ENNReal.ofReal ((A * N) ^ 2) := by
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hA0]
        congr 1; ring

/-! ### The size of the kernels -/

/-- The integral of `1/|z|²` over the unit ball. -/
noncomputable def cN2 : ℝ := ∫ z in closedBall (0 : E3) 1, (‖z‖⁻¹) ^ 2

theorem cN2_nonneg : 0 ≤ cN2 := integral_nonneg fun z => by positivity

theorem integral_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫ z in closedBall (0 : E3) r, (‖z‖⁻¹) ^ 2 = cN2 * r := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) (fun z : E3 => (‖z‖⁻¹) ^ 2)
    (closedBall 0 1) hr
  rw [smul_unitClosedBall_of_nonneg hr.le, finrank_euclideanSpace_fin, smul_eq_mul] at h
  simp only [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, mul_pow] at h
  rw [integral_const_mul] at h
  rw [cN2]
  field_simp at h ⊢
  linarith

/-- The kernels have `L¹` norms `K R` and `K`, and the shell part is at most `K R⁻³`. -/
theorem kernel_L1 : ∃ K, 0 < K ∧ ∀ R, 0 < R →
    (∀ i, ∫ z in closedBall 0 R, |dnk R i z| ≤ K * R) ∧
      (∫ z in closedBall 0 R, |kapI R z| ≤ K) ∧ ∀ z, |kapI R z| ≤ K * R⁻¹ ^ 3 := by
  obtain ⟨C1, hC1, h1⟩ := dnk_bound
  obtain ⟨C2, hC2, h2⟩ := kapI_bound
  have hN := cN2_nonneg
  have hv := vB_nonneg
  refine ⟨C1 * cN2 + C2 * vB + C2, by positivity, fun R hR => ⟨fun i => ?_, ?_, fun z => ?_⟩⟩
  · have h3 : ∫ z in closedBall 0 R, |dnk R i z| ≤ ∫ z in closedBall (0 : E3) R,
        C1 * (‖z‖⁻¹) ^ 2 :=
      integral_mono (intOn_dnk hR i).norm ((intOn_inv_sq R).const_mul C1) fun z => h1 R hR i z
    rw [integral_const_mul, integral_inv_sq hR] at h3
    have : 0 ≤ (C2 * vB + C2) * R := by positivity
    linarith
  · have h3 := ball_bound hR.le (f := fun z => |kapI R z|) (C := C2 * R⁻¹ ^ 3) fun z _ => by
      rw [abs_abs]; exact h2 R hR z
    refine ((le_abs_self _).trans h3).trans ?_
    have e : C2 * R⁻¹ ^ 3 * (R ^ 3 * vB) = C2 * vB := by field_simp
    have : 0 ≤ C1 * cN2 := by positivity
    linarith
  · refine (h2 R hR z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ C1 * cN2 + C2 * vB := by positivity
    linarith

/-- The integral over a ball of a translate, by the `L²` norm. -/
theorem ball_L2 {R : ℝ} (hR : 0 < R) {F : E3 → ℝ} (hF : Continuous F) {N : ℝ} (hN : 0 ≤ N)
    (h : eLpNorm F 2 volume ≤ ENNReal.ofReal N) (x : E3) :
    ∫ z in closedBall 0 R, |F (x - z)| ≤ N * √(R ^ 3 * vB) := by
  have hF' : Continuous fun z => F (x - z) := hF.comp (by fun_prop)
  refine (abs_ball hR.le hF').trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine Real.sqrt_le_iff.2 ⟨hN, ?_⟩
  have h1 := integral_sq_le hN h
  have h2 := integrable_sq_of (memLp_of_le h)
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  refine (setIntegral_le_integral (h2.comp_sub_left x)
    (Eventually.of_forall fun z => by positivity)).trans ?_
  rwa [integral_sub_left_eq_self (fun z => F z ^ 2) volume x]

theorem avg_sup_L2 {K R : ℝ} (hK : 0 < K) (hR : 0 < R) (hk : ∀ z, |kapI R z| ≤ K * R⁻¹ ^ 3)
    {F : E3 → ℝ} (hF : Continuous F) {N : ℝ} (hN : 0 ≤ N)
    (h : eLpNorm F 2 volume ≤ ENNReal.ofReal N) (x : E3) :
    |cvs R (kapI R) F x| ≤ K * R⁻¹ ^ 3 * (N * √(R ^ 3 * vB)) := by
  have i1 : IntegrableOn (fun z => |F (x - z)|) (closedBall 0 R) :=
    intOn_ball (hF.comp (by fun_prop)).abs
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
    (f := fun z => kapI R z * F (x - z)) (i1.const_mul (K * R⁻¹ ^ 3))
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hk z) (abs_nonneg _))
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (ball_L2 hR hF hN h x) (by positivity))

end NoFeller.Cut
