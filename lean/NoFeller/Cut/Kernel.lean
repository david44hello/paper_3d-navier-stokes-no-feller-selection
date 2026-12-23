-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Param

@[expose] public section

/-!
# The smoothed Newton kernel

`Wk 0 T` is `e^{hΔ} (-Δ)⁻¹ δ` for `h = T⁻²`, a smooth function on `ℝ³`. As `T → ∞` it increases to
`1/(4π|z|)`. The functions `Wk m T` give its derivatives: `∂_i Wk m = z_i Wk (m+1)`.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

/-- The constant `2 (4π)^{-3/2}`. -/
noncomputable def cW : ℝ := 2 * (4 * Real.pi) ^ (-(3 / 2) : ℝ)

theorem cW_pos : 0 < cW := by unfold cW; positivity

/-- The integrand of `Wk`. -/
noncomputable def hW (m : ℕ) (T : ℝ) (z : E3) (p : ℝ) : ℝ :=
  T * (-(T ^ 2 * p ^ 2) / 2) ^ m * Real.exp (-(T ^ 2 * p ^ 2 * ‖z‖ ^ 2) / 4)

/-- The radial functions behind the kernel. -/
noncomputable def Wk (m : ℕ) (T : ℝ) (z : E3) : ℝ := ∫ p in Icc (0 : ℝ) 1, cW * hW m T z p

theorem smooth_hW (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × ℝ => hW m p.1.1 p.1.2 p.2) ((univ ×ˢ univ) ×ˢ univ) := by
  refine ContDiff.contDiffOn ?_
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × E3) × ℝ => p.1.1 := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (ℝ × E3) × ℝ => ‖p.1.2‖ ^ 2 :=
    (contDiff_snd.comp contDiff_fst).norm_sq ℝ
  have h3 : ContDiff ℝ ∞ fun p : (ℝ × E3) × ℝ => p.2 := contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : (ℝ × E3) × ℝ => p.1.1 ^ 2 * p.2 ^ 2 := (h1.pow 2).mul (h3.pow 2)
  exact (h1.mul ((h4.neg.div_const 2).pow m)).mul ((h4.mul h2).neg.div_const 4).exp

theorem intOn_cW : IntegrableOn (fun _ : ℝ => cW) (Icc 0 1) :=
  integrableOn_const (by simp)

theorem js_Wk (m : ℕ) : JS univ (Wk m) :=
  JS.integral isOpen_univ isCompact_Icc intOn_cW (smooth_hW m)

theorem smooth_Wk (m : ℕ) (T : ℝ) : ContDiff ℝ ∞ (Wk m T) := (js_Wk m).slice (mem_univ T)

theorem dd_Wk (m : ℕ) (T : ℝ) (i : Fin 3) (z : E3) : dd i (Wk m T) z = z i * Wk (m + 1) T z := by
  have h := dd_integral isOpen_univ isCompact_Icc intOn_cW (smooth_hW m) (mem_univ T) i z
  have h' : dd i (Wk m T) z = _ := h
  rw [h', Wk, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) (2 • (innerSL ℝ z)) z := by
    simpa using (hasFDerivAt_id z).norm_sq
  have h2 := ((h1.const_mul (-(T ^ 2 * p ^ 2) / 4)).exp).const_mul
    (T * (-(T ^ 2 * p ^ 2) / 2) ^ m)
  have h4 : ∀ q : ℕ, (fun y => hW q T y p) = fun y =>
      T * (-(T ^ 2 * p ^ 2) / 2) ^ q * Real.exp (-(T ^ 2 * p ^ 2) / 4 * ‖y‖ ^ 2) := by
    intro q
    funext y
    rw [hW]; congr 2; ring
  have h3 := h2.fderiv
  rw [← h4 m] at h3
  have h5 := congrFun (h4 (m + 1)) z
  simp only [dd, h3, h5]
  simp [EuclideanSpace.inner_single_right]
  ring

/-- `Wk` as an integral up to `T`. -/
theorem Wk_eq (m : ℕ) (T : ℝ) (z : E3) :
    Wk m T z = ∫ v in (0 : ℝ)..T, cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2 * ‖z‖ ^ 2) / 4) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := T)
    (f := fun v => cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2 * ‖z‖ ^ 2) / 4))
  rw [mul_zero, mul_one] at h
  rw [← h, Wk, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  simp only [hW, mul_pow]
  ring

/-- The heat kernel at time `T⁻²`. -/
noncomputable def Gk (T : ℝ) (z : E3) : ℝ := cW / 2 * T ^ 3 * Real.exp (-(T ^ 2 * ‖z‖ ^ 2) / 4)

theorem continuous_integrand (m : ℕ) (r : ℝ) :
    Continuous fun v : ℝ => cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2 * r) / 4) := by fun_prop

theorem dt_Wk (T : ℝ) (z : E3) : dt (Wk 0) T z = cW * Real.exp (-(T ^ 2 * ‖z‖ ^ 2) / 4) := by
  have h : (fun r => Wk 0 r z) = fun r => ∫ v in (0 : ℝ)..r,
      cW * (-(v ^ 2) / 2) ^ 0 * Real.exp (-(v ^ 2 * ‖z‖ ^ 2) / 4) := funext fun r => Wk_eq 0 r z
  rw [dt, h, (continuous_integrand 0 (‖z‖ ^ 2)).deriv_integral]
  simp

theorem lap_Wk (T : ℝ) (z : E3) : lap (Wk 0 T) z = -Gk T z := by
  have h1 : lap (Wk 0 T) z = 3 * Wk 1 T z + ‖z‖ ^ 2 * Wk 2 T z := by
    have h2 : ∀ i, dd i (dd i (Wk 0 T)) z = Wk 1 T z + z i ^ 2 * Wk 2 T z := by
      intro i
      have h3 : dd i (Wk 0 T) = fun y => y i * Wk 1 T y := funext fun y => dd_Wk 0 T i y
      rw [h3, dd_mul (smooth_coord i) (smooth_Wk 1 T)]
      simp only [dd_coord, dd_Wk, ite_true]
      ring
    simp only [lap, h2, Finset.sum_add_distrib, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
    simp
  have h4 : ∀ v : ℝ, HasDerivAt
      (fun v => -(cW / 2) * v ^ 3 * Real.exp (-(v ^ 2 * ‖z‖ ^ 2) / 4))
      (3 * (cW * (-(v ^ 2) / 2) ^ 1 * Real.exp (-(v ^ 2 * ‖z‖ ^ 2) / 4))
        + ‖z‖ ^ 2 * (cW * (-(v ^ 2) / 2) ^ 2 * Real.exp (-(v ^ 2 * ‖z‖ ^ 2) / 4))) v := by
    intro v
    have h5 : HasDerivAt (fun v : ℝ => -(v ^ 2 * ‖z‖ ^ 2) / 4) (-(2 * v * ‖z‖ ^ 2) / 4) v := by
      simpa using (((hasDerivAt_pow 2 v).mul_const (‖z‖ ^ 2)).neg).div_const 4
    have h6 : HasDerivAt (fun v : ℝ => -(cW / 2) * v ^ 3) (-(cW / 2) * (3 * v ^ 2)) v := by
      simpa using (hasDerivAt_pow 3 v).const_mul (-(cW / 2))
    convert h6.mul h5.exp using 1
    ring
  rw [h1, Wk_eq, Wk_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt fun v _ => h4 v]
    · simp [Gk]
    · refine Continuous.intervalIntegrable ?_ _ _
      exact ((continuous_integrand 1 _).const_mul 3).add ((continuous_integrand 2 _).const_mul _)
  · exact ((continuous_integrand 1 _).const_mul 3).intervalIntegrable _ _
  · exact ((continuous_integrand 2 _).const_mul _).intervalIntegrable _ _

theorem Gk_nonneg {T : ℝ} (hT : 0 ≤ T) (z : E3) : 0 ≤ Gk T z := by
  have := cW_pos
  unfold Gk; positivity

theorem smooth_Gk (T : ℝ) : ContDiff ℝ ∞ (Gk T) := by
  unfold Gk
  exact contDiff_const.mul (((contDiff_const.mul (contDiff_norm_sq ℝ)).neg.div_const 4).exp)

theorem integrable_Gk {T : ℝ} (hT : 0 < T) : Integrable (Gk T) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E3)
    (b := ((T ^ 2 / 4 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
  refine (h.const_mul (cW / 2 * T ^ 3)).congr (Eventually.of_forall fun z => ?_)
  simp only [Gk, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 2
  have : (-((T ^ 2 / 4 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) = ((-(T ^ 2 / 4) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]; ring

theorem integral_Gk {T : ℝ} (hT : 0 < T) : ∫ z, Gk T z = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) (b := T ^ 2 / 4) (by positivity)
  have h1 : (fun z : E3 => Gk T z)
      = fun z => cW / 2 * T ^ 3 * Real.exp (-(T ^ 2 / 4) * ‖z‖ ^ 2) := by
    funext z; unfold Gk; congr 2; ring
  rw [h1, integral_const_mul, h, finrank_euclideanSpace_fin]
  have hpi := Real.pi_pos
  have e1 : Real.pi / (T ^ 2 / 4) = (4 * Real.pi) * (T⁻¹) ^ 2 := by field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity), cW, ← Real.rpow_natCast (T⁻¹) 2,
    ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity)]
  have e2 : ((2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
  have e3 : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  rw [e2, Real.rpow_natCast, e3]
  field_simp

/-! ### Bounds -/

/-- The profile of `Wk` along a ray. -/
noncomputable def wS (m : ℕ) (S : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..S, cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2) / 4)

theorem Wk_scale (m : ℕ) (T : ℝ) {z : E3} (hz : z ≠ 0) :
    Wk m T z = (‖z‖⁻¹) ^ (2 * m + 1) * wS m (T * ‖z‖) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := T)
    (f := fun v => cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2) / 4)) hr
  rw [zero_mul, smul_eq_mul] at h
  rw [wS, pow_succ, mul_assoc, ← h, Wk_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  have e : (-((v * ‖z‖) ^ 2) / 2) ^ m = (-(v ^ 2) / 2) ^ m * ‖z‖ ^ (2 * m) := by
    rw [pow_mul, ← mul_pow]; congr 1; ring
  simp only [e]
  rw [mul_pow v ‖z‖ 2, inv_pow]
  field_simp

theorem integrable_wS (m : ℕ) :
    IntegrableOn (fun v : ℝ => cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2) / 4)) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    (s := ((2 * m : ℕ) : ℝ)) (by have : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith))
  refine ((h.const_mul (cW * (-1 / 2) ^ m)).integrableOn (s := Ioi 0)).congr
    (Eventually.of_forall fun v => ?_)
  simp only [Real.rpow_natCast]
  have e : (-(v ^ 2) / 2) ^ m = (-1 / 2) ^ m * v ^ (2 * m) := by
    rw [pow_mul, ← mul_pow]; congr 1; ring
  rw [e]
  have e2 : -(1 / 4) * v ^ 2 = -(v ^ 2) / 4 := by ring
  rw [e2]; ring

/-- The limit of `Wk m T` as `T → ∞`. -/
noncomputable def Winf (m : ℕ) (z : E3) : ℝ := (‖z‖⁻¹) ^ (2 * m + 1)
  * ∫ v in Ioi (0 : ℝ), cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2) / 4)

theorem tendsto_Wk (m : ℕ) {z : E3} (hz : z ≠ 0) :
    Tendsto (fun T => Wk m T z) atTop (𝓝 (Winf m z)) := by
  simp only [Wk_scale m _ hz]
  refine Tendsto.const_mul _ ?_
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrable_wS m)
    (tendsto_id.atTop_mul_const (norm_pos_iff.2 hz))

theorem exists_wS_bound (m : ℕ) : ∃ C, 0 < C ∧ ∀ S, 0 ≤ S → |wS m S| ≤ C := by
  refine ⟨(∫ v in Ioi (0 : ℝ), ‖cW * (-(v ^ 2) / 2) ^ m * Real.exp (-(v ^ 2) / 4)‖) + 1,
    by positivity, fun S hS => ?_⟩
  rw [wS, intervalIntegral.integral_of_le hS, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_add_of_le_of_nonneg ?_ zero_le_one
  exact setIntegral_mono_set (integrable_wS m).norm (Eventually.of_forall fun v => norm_nonneg _)
    (Eventually.of_forall fun v hv => Ioc_subset_Ioi_self hv)

theorem Wk_le_pow (m : ℕ) {T : ℝ} (hT : 0 ≤ T) (z : E3) : |Wk m T z| ≤ cW * T ^ (2 * m + 1) := by
  have hc := cW_pos
  have h : ∀ p ∈ Icc (0 : ℝ) 1, ‖cW * hW m T z p‖ ≤ cW * T ^ (2 * m + 1) := by
    intro p hp
    rw [norm_mul, Real.norm_of_nonneg hc.le]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [hW, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hT, Real.norm_eq_abs (Real.exp _),
      Real.abs_exp]
    have h1 : ‖-(T ^ 2 * p ^ 2) / 2‖ ≤ T ^ 2 := by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ T ^ 2 * p ^ 2)]
      have : p ^ 2 ≤ 1 := pow_le_one₀ hp.1 hp.2
      have h2 : T ^ 2 * p ^ 2 ≤ T ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      norm_num
      nlinarith [sq_nonneg T]
    have h3 : Real.exp (-(T ^ 2 * p ^ 2 * ‖z‖ ^ 2) / 4) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ T ^ 2 * p ^ 2 * ‖z‖ ^ 2 := by positivity
      linarith
    calc T * ‖-(T ^ 2 * p ^ 2) / 2‖ ^ m * Real.exp (-(T ^ 2 * p ^ 2 * ‖z‖ ^ 2) / 4)
        ≤ T * (T ^ 2) ^ m * 1 := by gcongr
      _ = T ^ (2 * m + 1) := by ring
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1)
    (by simp) h
  simpa [Wk] using h4

/-- The weight `(T⁻² + |z|²)^{-1/2}`. -/
noncomputable def wt (T : ℝ) (z : E3) : ℝ := (√(T⁻¹ ^ 2 + ‖z‖ ^ 2))⁻¹

theorem wt_pos {T : ℝ} (hT : 0 < T) (z : E3) : 0 < wt T z := by
  unfold wt; positivity

theorem wt_le_inv {T : ℝ} {z : E3} (hz : z ≠ 0) : wt T z ≤ ‖z‖⁻¹ := by
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine inv_anti₀ this (Real.le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg T⁻¹]

theorem norm_mul_wt_le {T : ℝ} (z : E3) : ‖z‖ * wt T z ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have : 0 < ‖z‖ := norm_pos_iff.2 hz
    calc ‖z‖ * wt T z ≤ ‖z‖ * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left (wt_le_inv hz) this.le
      _ = 1 := mul_inv_cancel₀ this.ne'

theorem exists_Wk_bound (m : ℕ) : ∃ C, 0 < C ∧ ∀ T, 0 < T → ∀ z,
    |Wk m T z| ≤ C * wt T z ^ (2 * m + 1) := by
  obtain ⟨C, hC, hw⟩ := exists_wS_bound m
  refine ⟨2 ^ (2 * m + 1) * (C + cW), by have := cW_pos; positivity, fun T hT z => ?_⟩
  have hc := cW_pos
  have hsq : √(T⁻¹ ^ 2 + ‖z‖ ^ 2) ≤ T⁻¹ + ‖z‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : 0 ≤ T⁻¹ * ‖z‖ := by positivity
    nlinarith
  have hw0 := wt_pos hT z
  rcases le_total T⁻¹ ‖z‖ with h | h
  · have hz : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.2 hT) h
    have hz0 : z ≠ 0 := norm_pos_iff.1 hz
    have h1 : ‖z‖⁻¹ ≤ 2 * wt T z := by
      have h2 : √(T⁻¹ ^ 2 + ‖z‖ ^ 2) ≤ 2 * ‖z‖ := by linarith
      have h3 : (2 * ‖z‖)⁻¹ ≤ wt T z := inv_anti₀ (by positivity) h2
      rw [mul_inv] at h3
      linarith
    rw [Wk_scale m T hz0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖z‖⁻¹) ^ (2 * m + 1))]
    calc (‖z‖⁻¹) ^ (2 * m + 1) * |wS m (T * ‖z‖)| ≤ (2 * wt T z) ^ (2 * m + 1) * C := by
          gcongr; exact hw _ (by positivity)
      _ ≤ 2 ^ (2 * m + 1) * (C + cW) * wt T z ^ (2 * m + 1) := by
          rw [mul_pow]
          have : 0 ≤ 2 ^ (2 * m + 1) * wt T z ^ (2 * m + 1) * cW := by positivity
          nlinarith
  · have h1 : T ≤ 2 * wt T z := by
      have h2 : √(T⁻¹ ^ 2 + ‖z‖ ^ 2) ≤ 2 * T⁻¹ := by linarith
      have h3 : (2 * T⁻¹)⁻¹ ≤ wt T z := inv_anti₀ (by positivity) h2
      rw [mul_inv, inv_inv] at h3
      linarith
    refine (Wk_le_pow m hT.le z).trans ?_
    calc cW * T ^ (2 * m + 1) ≤ cW * (2 * wt T z) ^ (2 * m + 1) := by gcongr
      _ ≤ 2 ^ (2 * m + 1) * (C + cW) * wt T z ^ (2 * m + 1) := by
          rw [mul_pow]
          have : 0 ≤ 2 ^ (2 * m + 1) * wt T z ^ (2 * m + 1) * C := by positivity
          nlinarith

end NoFeller.Cut
