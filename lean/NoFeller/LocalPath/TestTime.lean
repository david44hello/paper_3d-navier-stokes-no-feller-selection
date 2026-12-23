-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.TestFlux
import Mathlib

@[expose] public section

/-!
# Time integrals of the right side of the equation, tested at the scale `r`
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The test `η` at the scale `r`. -/
noncomputable def dil (r : ℝ) (η : E3 → E3) (x : E3) : E3 := η (r⁻¹ • x)

/-- The radius and the bounds of a test. -/
structure TestB (η : E3 → E3) (m : ℕ) (L : ℝ) : Prop where
  test : IsSmoothCompactVec η
  L_nonneg : 0 ≤ L
  supp : ∀ y, (2 : ℝ) ^ m ≤ ‖y‖ → η y = 0
  grad : ∀ y v, ‖fderiv ℝ η y v‖ ≤ L * ‖v‖
  lap : ∀ y, ‖lap3 η y‖ ≤ L

theorem exists_testB {η : E3 → E3} (h : IsSmoothCompactVec η) : ∃ m L, TestB η m L := by
  obtain ⟨R, hR0, hR⟩ := zero_far_of_compact h.2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨L₁, hL₁⟩ := (h.2.fderiv ℝ).exists_bound_of_continuous (h.1.continuous_fderiv (by simp))
  have h2 : HasCompactSupport (lap3 η) := by
    refine compact_of_zero_far (R := R) fun y hy => ?_
    have h3 : η =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz using hR z hz
    rw [lap3_congr h3]
    simp [lap3]
  obtain ⟨L₂, hL₂⟩ := h2.exists_bound_of_continuous (contDiff_lapG h.1).continuous
  have h0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  refine ⟨m, max L₁ L₂, h, le_max_of_le_left h0, fun y hy => hR y (hm.trans_le hy), fun y v => ?_, fun y => (hL₂ y).trans (le_max_right _ _)⟩
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hL₁ y).trans (le_max_left _ _)) (norm_nonneg _))

theorem fderiv_dil {η : E3 → E3} (h : ContDiff ℝ ∞ η) (r : ℝ) (x v : E3) :
    fderiv ℝ (dil r η) x v = r⁻¹ • fderiv ℝ η (r⁻¹ • x) v := by
  have := ((h.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r⁻¹)).fderiv
  have h4 : fderiv ℝ (dil r η) x = _ := this
  rw [h4]
  simp

theorem lap3_dil {η : E3 → E3} (h : ContDiff ℝ ∞ η) (r : ℝ) (x : E3) : lap3 (dil r η) x = (r⁻¹ * r⁻¹) • lap3 η (r⁻¹ • x) := by
  rw [lap3, lap3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => fderiv ℝ (dil r η) z (EuclideanSpace.single i 1)) = fun z => r⁻¹ • dil r (fun z => fderiv ℝ η z (EuclideanSpace.single i 1)) z :=
    funext fun z => fderiv_dil h r z _
  have h2 : ContDiff ℝ ∞ fun z => fderiv ℝ η z (EuclideanSpace.single i 1) := contDiff_pd h _
  have h3 : ContDiff ℝ ∞ (dil r fun z => fderiv ℝ η z (EuclideanSpace.single i 1)) := h2.comp (contDiff_const_smul _)
  rw [h1, fderiv_fun_const_smul (h3.differentiable (by simp) x)]
  change r⁻¹ • fderiv ℝ (dil r fun z => fderiv ℝ η z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) = _
  rw [fderiv_dil h2, smul_smul]

theorem div3_dil {η : E3 → E3} (h : ContDiff ℝ ∞ η) (r : ℝ) (x : E3) : div3 (dil r η) x = r⁻¹ * div3 η (r⁻¹ • x) := by
  rw [div3, div3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_dil h]
  rfl

theorem dil_test {η : E3 → E3} (h : IsSmoothCompactVec η) {r : ℝ} (hr : 0 < r) : IsSmoothCompactVec (dil r η) :=
  ⟨h.1.comp (contDiff_const_smul _), h.2.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))⟩

/-- The scaled test has the scaled bounds. -/
theorem TestB.scaled {η : E3 → E3} {m : ℕ} {L : ℝ} (h : TestB η m L) (k : ℕ) :
    CTest (dil (rad (k + m)) η) ∧ ScTest (dil (rad (k + m)) η) (rad k) (L / rad (k + m)) (L / rad (k + m) ^ 2) := by
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  have hz : ∀ x, rad k ≤ ‖x‖ → dil r η x = 0 := fun x hx => by
    refine h.supp _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div, le_div_iff₀ hr0, hr, rad_add]
    exact hx
  refine ⟨⟨dil_test h.test hr0, ?_⟩, ?_⟩
  · refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (rad_le k) (by norm_num)))
    rw [mem_closedBall_zero_iff]
    by_contra h1
    exact hx (hz x (not_le.1 h1).le)
  · refine ⟨div_nonneg h.L_nonneg hr0.le, fun x hx => ?_, fun x v => ?_, fun x => ?_⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz' using hz z (le_of_lt hz')
    · rw [fderiv_dil h.test.1, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
      calc r⁻¹ * ‖fderiv ℝ η (r⁻¹ • x) v‖ ≤ r⁻¹ * (L * ‖v‖) := mul_le_mul_of_nonneg_left (h.grad _ _) (inv_nonneg.2 hr0.le)
        _ = _ := by ring
    · rw [lap3_dil h.test.1, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc r⁻¹ * r⁻¹ * ‖lap3 η (r⁻¹ • x)‖ ≤ r⁻¹ * r⁻¹ * L := mul_le_mul_of_nonneg_left (h.lap _) (by positivity)
        _ = _ := by field_simp

/-- A crude bound of the linear flux. -/
theorem y_crude {d d₁ κ C₁ : ℝ} (hd : 0 < d) (hd1 : d < 1) (hdd : d ≤ d₁) : ∃ CY : ℝ, 0 < CY ∧
    ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T),
      ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) ^ 2 ≤ ENNReal.ofReal (CY * T ^ d) := by
  obtain ⟨Cx, hCx, hX⟩ := X_bounds (d₁ := d₁) (κ := κ) (C₁ := C₁) hd hd1
  refine ⟨2 * (Cx / d) + 2 * |C₁| + 1, by positivity, fun V ε T P => ?_⟩
  have hT0 := P.T_pos
  have hC := P.C₁_pos
  rw [abs_of_pos hC]
  have hTd : 0 < T ^ d := Real.rpow_pos_of_pos hT0 _
  have h1 : ∫⁻ s in Ioo ε T, ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2 ≤ ENNReal.ofReal (Cx / d * T ^ d) := by
    calc _ ≤ ∫⁻ s in Ioo ε T, ENNReal.ofReal Cx * ENNReal.ofReal (s ^ (d - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          rw [← ENNReal.ofReal_mul hCx.le]
          exact (hX V ε T P s hs).1
      _ ≤ ∫⁻ s in Ioo 0 T, ENNReal.ofReal Cx * ENNReal.ofReal (s ^ (d - 1)) := lintegral_mono_set (Ioo_subset_Ioo_left P.ε_pos.le)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time_pow hd hT0.le, ← ENNReal.ofReal_mul hCx.le]
          congr 1
          ring
  have h2 : ∫⁻ s in Ioo ε T, ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2 ≤ ENNReal.ofReal (C₁ * T ^ d) :=
    P.D_bd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT0 P.T_le_one hdd) hC.le))
  have h4 : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc _ ≤ ∫⁻ s in Ioo ε T, (2 * (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2)
          + 2 * ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2) := lintegral_mono fun s => yS_sq_le _ _ _
    _ = 2 * (∫⁻ s in Ioo ε T, ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2)
          + 2 * ∫⁻ s in Ioo ε T, ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2 := by
        rw [lintegral_add_right _ (P.meas_D.const_mul 2), lintegral_const_mul _ (P.meas_X _), lintegral_const_mul _ P.meas_D]
    _ ≤ 2 * ENNReal.ofReal (Cx / d * T ^ d) + 2 * ENNReal.ofReal (C₁ * T ^ d) := by gcongr
    _ ≤ _ := by
        rw [h4, h4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem pow_scale {M r p : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) : (M * r) ^ p = M ^ p * r ^ p := Real.mul_rpow hM hr

theorem half_pow_aux {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal y := by
  rw [h, ENNReal.ofReal_pow hy, sqrt_sq']

/-- One of the estimates of `test_real`, with letters for the powers. -/
theorem test_real3 {L r s P u v t a b c e f δ : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 < s) (hP : 0 < P) (hu : 0 < u) (hv : 0 < v)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs1 : s ≤ 1)
    (h1 : s * s = r) (h2 : u * s = P) (h3 : v * P = r) (h4 : t * r ^ 3 = P * P) :
    L / r * ((a * (r * s)) ^ 2 * (c * (b * t) * (r ^ 2 * δ ^ 2) + e * P * (r * δ) + f * s))
      ≤ L * a ^ 2 * (c * b + e + f) * (r * s * P) * (u + δ + v) := by
  have e1 : L / r * ((a * (r * s)) ^ 2 * (c * (b * t) * (r ^ 2 * δ ^ 2) + e * P * (r * δ) + f * s))
      = L * a ^ 2 * (c * b * ((t * r ^ 3) * r * δ ^ 2) + e * (r ^ 3 * P * δ) + f * (r * r * s)) := by
    have h5 : (a * (r * s)) ^ 2 = a ^ 2 * (r ^ 2 * (s * s)) := by ring
    rw [h5, h1, div_mul_eq_mul_div, div_eq_iff hr.ne']
    ring
  have e2 : (t * r ^ 3) * r * δ ^ 2 ≤ r * s * P * u := by
    rw [h4]
    have h5 : r * s * P * u = P * P * r := by rw [← h2]; ring
    rw [h5]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ0 hδ1)
  have hr1 : r ≤ s := by rw [← h1]; exact mul_le_of_le_one_left hs.le hs1
  have hr1' : r ≤ 1 := hr1.trans hs1
  have e3 : r ^ 3 * P * δ ≤ r * s * P * δ := by
    have h5 : r ^ 3 ≤ r * s := by
      calc r ^ 3 = r * (r * r) := by ring
        _ ≤ r * (r * 1) := by gcongr
        _ = r * r := by ring
        _ ≤ r * s := by gcongr
    gcongr
  have e4 : r * r * s = r * s * P * v := by
    calc r * r * s = r * s * r := by ring
      _ = r * s * (v * P) := by rw [h3]
      _ = _ := by ring
  rw [e1, e4]
  set E : ℝ := r * s * P with hE
  have hE0 : 0 < E := by positivity
  have k1 : c * b * ((t * r ^ 3) * r * δ ^ 2) ≤ (c * b + e + f) * (E * u) := by
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have k2 : e * (r ^ 3 * P * δ) ≤ (c * b + e + f) * (E * δ) := by
    refine (mul_le_mul_of_nonneg_left e3 he).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ c * b := by positivity
    linarith
  have k3 : f * (E * v) ≤ (c * b + e + f) * (E * v) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ c * b := by positivity
    linarith
  calc L * a ^ 2 * (c * b * (t * r ^ 3 * r * δ ^ 2) + e * (r ^ 3 * P * δ) + f * (E * v))
      ≤ L * a ^ 2 * ((c * b + e + f) * (E * u) + (c * b + e + f) * (E * δ) + (c * b + e + f) * (E * v)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add k1 k2) k3) (by positivity)
    _ = _ := by ring

/-- The real inequality behind `test_time`. -/
theorem test_real {d C₁ CF Cf CY L M r δ : ℝ} (hC₁ : 0 < C₁) (hCF : 0 < CF) (hCf : 0 < Cf) (hL : 0 ≤ L) (hM0 : 0 < M)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    L / r ^ 2 * ((M * r) * √(M * r) * (√C₁ * (M * r) ^ d * (r ^ 2 * δ ^ 2)))
      + L / r * ((M * r) * √(M * r) * (√CY * r ^ d * (r * δ) + CF * √r * (M * r) ^ (2 * d))
      + ((M * r) * √(M * r)) ^ 2 * (Cf * (M * r) ^ (2 * d - 3) * (r ^ 2 * δ ^ 2) + √CY * r ^ d * (r * δ) + C₁ * √r)
      + C₁ * (M * r) ^ (2 * d) * (r ^ 2 * δ ^ 2))
      ≤ (L * (M * √M) * (√C₁ * M ^ d) + L * (M * √M) * (√CY + CF * M ^ (2 * d))
        + L * (M * √M) ^ 2 * (Cf * M ^ (2 * d - 3) + √CY + C₁) + L * (C₁ * M ^ (2 * d)))
        * (r ^ (3 / 2 + d) * (δ + r ^ (d - 1 / 2) + r ^ (1 - d))) := by
  have hδδ : δ ^ 2 ≤ δ := by nlinarith
  -- powers of `r`
  have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr0 _
  have hsr : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hsr0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hsr1 : √r ≤ 1 := Real.sqrt_le_one.2 hr1
  have p1 : r ^ (3 / 2 + d) = r * √r * r ^ d := by
    rw [Real.rpow_add hr0, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr0.le (by norm_num)]
    norm_num
  have p2 : r ^ (2 * d) = r ^ d * r ^ d := by rw [← Real.rpow_add hr0]; congr 1; ring
  have p3 : r ^ (d - 1 / 2) * √r = r ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr0]; congr 1; ring
  have p4 : r ^ (1 - d) * r ^ d = r := by
    rw [← Real.rpow_add hr0]
    have : 1 - d + d = 1 := by ring
    rw [this, Real.rpow_one]
  have p5 : r ^ (2 * d - 3) * r ^ 3 = r ^ (2 * d) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr0]; congr 1; push_cast; ring
  have q1 : 0 < r ^ (d - 1 / 2) := Real.rpow_pos_of_pos hr0 _
  have q2 : 0 < r ^ (1 - d) := Real.rpow_pos_of_pos hr0 _
  have hρ32 : (M * r) * √(M * r) = (M * √M) * (r * √r) := by rw [Real.sqrt_mul hM0.le]; ring
  set A1 : ℝ := L * (M * √M) * (√C₁ * M ^ d) with hA1
  set A2 : ℝ := L * (M * √M) * (√CY + CF * M ^ (2 * d)) with hA2
  set A3 : ℝ := L * (M * √M) ^ 2 * (Cf * M ^ (2 * d - 3) + √CY + C₁) with hA3
  set A4 : ℝ := L * (C₁ * M ^ (2 * d)) with hA4
  have a1 : 0 ≤ A1 := by positivity
  have a2 : 0 ≤ A2 := by positivity
  have a3 : 0 ≤ A3 := by positivity
  have a4 : 0 ≤ A4 := by positivity
  set E : ℝ := r * √r * r ^ d with hE
  have hE0 : 0 < E := by positivity
  -- the four contributions
  have b1 : L / r ^ 2 * ((M * r) * √(M * r) * (√C₁ * (M * r) ^ d * (r ^ 2 * δ ^ 2))) ≤ A1 * E * δ := by
    have e1 : L / r ^ 2 * ((M * r) * √(M * r) * (√C₁ * (M * r) ^ d * (r ^ 2 * δ ^ 2))) = A1 * E * δ ^ 2 := by
      rw [hρ32, pow_scale hM0.le hr0.le, hA1, hE]
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hδδ (by positivity)
  have b2 : L / r * ((M * r) * √(M * r) * (√CY * r ^ d * (r * δ) + CF * √r * (M * r) ^ (2 * d))) ≤ A2 * E * (δ + r ^ (d - 1 / 2)) := by
    have e1 : L / r * ((M * r) * √(M * r) * (√CY * r ^ d * (r * δ) + CF * √r * (M * r) ^ (2 * d)))
        = L * (M * √M) * (√CY * (E * δ) + CF * M ^ (2 * d) * (√r * √r * (r ^ d * r ^ d))) := by
      rw [hρ32, pow_scale hM0.le hr0.le, p2, hE]
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    have e2 : √r * √r * (r ^ d * r ^ d) = E * r ^ (d - 1 / 2) := by
      rw [hE]
      calc √r * √r * (r ^ d * r ^ d) = r * r ^ d * r ^ d := by rw [hsr]; ring
        _ = r * r ^ d * (r ^ (d - 1 / 2) * √r) := by rw [p3]
        _ = _ := by ring
    rw [e1, e2, hA2]
    have x1 : √CY * (E * δ) ≤ (√CY + CF * M ^ (2 * d)) * (E * δ) := by
      refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    have x2 : CF * M ^ (2 * d) * (E * r ^ (d - 1 / 2)) ≤ (√CY + CF * M ^ (2 * d)) * (E * r ^ (d - 1 / 2)) := by
      refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    calc L * (M * √M) * (√CY * (E * δ) + CF * M ^ (2 * d) * (E * r ^ (d - 1 / 2)))
        ≤ L * (M * √M) * ((√CY + CF * M ^ (2 * d)) * (E * δ) + (√CY + CF * M ^ (2 * d)) * (E * r ^ (d - 1 / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add x1 x2) (by positivity)
      _ = _ := by ring
  have b3 : L / r * (((M * r) * √(M * r)) ^ 2 * (Cf * (M * r) ^ (2 * d - 3) * (r ^ 2 * δ ^ 2) + √CY * r ^ d * (r * δ) + C₁ * √r))
      ≤ A3 * E * (r ^ (d - 1 / 2) + δ + r ^ (1 - d)) := by
    rw [hρ32, pow_scale hM0.le hr0.le]
    exact test_real3 hL hr0 hsr0 hrd q1 q2 (Real.rpow_nonneg hM0.le _) hCf.le (Real.sqrt_nonneg _) hC₁.le hδ0 hδ1 hsr1 hsr p3 p4
      (p5.trans p2)
  have b4 : L / r * (C₁ * (M * r) ^ (2 * d) * (r ^ 2 * δ ^ 2)) ≤ A4 * E * r ^ (d - 1 / 2) := by
    have e1 : L / r * (C₁ * (M * r) ^ (2 * d) * (r ^ 2 * δ ^ 2)) = A4 * (r * (r ^ d * r ^ d)) * δ ^ 2 := by
      rw [pow_scale hM0.le hr0.le, hA4, p2]
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    have e2 : r * (r ^ d * r ^ d) = E * r ^ (d - 1 / 2) := by
      rw [hE]
      calc r * (r ^ d * r ^ d) = r * r ^ d * (r ^ (d - 1 / 2) * √r) := by rw [p3]; ring
        _ = _ := by ring
    rw [e1, e2]
    calc A4 * (E * r ^ (d - 1 / 2)) * δ ^ 2 ≤ A4 * (E * r ^ (d - 1 / 2)) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hδ0 hδ1) (by positivity)
      _ = _ := by ring
  set X : ℝ := δ + r ^ (d - 1 / 2) + r ^ (1 - d) with hX
  have hX0 : 0 ≤ X := by positivity
  have c1 : A1 * E * δ ≤ A1 * E * X := mul_le_mul_of_nonneg_left (by rw [hX]; linarith) (by positivity)
  have c2 : A2 * E * (δ + r ^ (d - 1 / 2)) ≤ A2 * E * X := mul_le_mul_of_nonneg_left (by rw [hX]; linarith) (by positivity)
  have c3 : A3 * E * (r ^ (d - 1 / 2) + δ + r ^ (1 - d)) ≤ A3 * E * X := mul_le_mul_of_nonneg_left (by rw [hX]; linarith) (by positivity)
  have c4 : A4 * E * r ^ (d - 1 / 2) ≤ A4 * E * X := mul_le_mul_of_nonneg_left (by rw [hX]; linarith) (by positivity)
  rw [p1]
  have hsum : L / r ^ 2 * ((M * r) * √(M * r) * (√C₁ * (M * r) ^ d * (r ^ 2 * δ ^ 2))) + L / r * ((M * r) * √(M * r) * (√CY * r ^ d * (r * δ) + CF * √r * (M * r) ^ (2 * d))
      + ((M * r) * √(M * r)) ^ 2 * (Cf * (M * r) ^ (2 * d - 3) * (r ^ 2 * δ ^ 2) + √CY * r ^ d * (r * δ) + C₁ * √r) + C₁ * (M * r) ^ (2 * d) * (r ^ 2 * δ ^ 2))
      ≤ (A1 + A2 + A3 + A4) * (E * X) := by
    rw [mul_add, mul_add]
    linarith
  exact hsum

/-- **The time integral of the tested right side.** -/
theorem test_time {d d₁ κ C₁ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d ≤ d₁) (m : ℕ) (L : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (η : E3 → E3), TestB η m L → ∀ k : ℕ, √T ≤ rad (k + m) →
      ∀ t₁ t₂, ε ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        ∫⁻ s in Ioo t₁ t₂, ‖fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil (rad (k + m)) η)‖ₑ
          ≤ ENNReal.ofReal (C * rad (k + m) ^ (3 / 2 + d) * (√((t₂ - t₁) / rad (k + m) ^ 2) + rad (k + m) ^ (d - 1 / 2) + rad (k + m) ^ (1 - d))) := by
  obtain ⟨C, hC⟩ := Slice.test_le
  obtain ⟨CF, hCF, hF⟩ := four_time (d₁ := d₁) (κ := κ) (C₁ := C₁) (by linarith : 0 < d)
  obtain ⟨Cf, hCf, hf⟩ := far_time (d₁ := d₁) (κ := κ) (C₁ := C₁) (by linarith : 0 < d) hd1
  obtain ⟨CY, hCY, hY⟩ := y_crude (d₁ := d₁) (κ := κ) (C₁ := C₁) (by linarith : 0 < d) hd1 hdd
  set M : ℝ := 2 ^ m with hM
  have hM0 : 0 < M := by positivity
  set A1 : ℝ := |L| * (M * √M) * (√|C₁| * M ^ d) with hA1
  set A2 : ℝ := |L| * (M * √M) * (√CY + CF * M ^ (2 * d)) with hA2
  set A3 : ℝ := |L| * (M * √M) ^ 2 * (Cf * M ^ (2 * d - 3) + √CY + |C₁|) with hA3
  set A4 : ℝ := |L| * (|C₁| * M ^ (2 * d)) with hA4
  have a1 : 0 ≤ A1 := by positivity
  have a2 : 0 ≤ A2 := by positivity
  have a3 : 0 ≤ A3 := by positivity
  have a4 : 0 ≤ A4 := by positivity
  refine ⟨(C + 1) * (A1 + A2 + A3 + A4 + 1), by positivity, fun V ε T P η hη k hk t₁ t₂ h1 h12 h2 => ?_⟩
  have hC₁ := P.C₁_pos
  have hT0 := P.T_pos
  have hL := hη.L_nonneg
  have hLa : |L| = L := abs_of_nonneg hL
  have hCa : |C₁| = C₁ := abs_of_pos hC₁
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  have hr1 : r ≤ 1 := (rad_le _).trans (by norm_num)
  set ρ : ℝ := rad k with hρ
  have hρr : ρ = M * r := by rw [hM, hr, hρ, rad_add]
  have hρ0 : 0 < ρ := rad_pos _
  have hM1 : 1 ≤ M := one_le_pow₀ one_le_two
  have hrρ : r ≤ ρ := by rw [hρr]; exact le_mul_of_one_le_left hr0.le hM1
  have hTρ : √T ≤ ρ := hk.trans hrρ
  have hTr : T ≤ r ^ 2 := by
    calc T = √T ^ 2 := (Real.sq_sqrt hT0.le).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  have hsub : Ioo t₁ t₂ ⊆ Ioo ε T := fun s hs => ⟨h1.trans_lt hs.1, hs.2.trans_le h2⟩
  set h : ℝ := t₂ - t₁ with hh
  have hh0 : 0 ≤ h := by linarith
  have hhr : h ≤ r ^ 2 := by linarith [P.ε_pos]
  set δ : ℝ := √(h / r ^ 2) with hδ
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ2 : h = r ^ 2 * δ ^ 2 := by
    rw [hδ, Real.sq_sqrt (by positivity)]
    field_simp
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.2 (by rw [div_le_one (by positivity)]; exact hhr)
  have hδδ : δ ^ 2 ≤ δ := by nlinarith
  have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr0 _
  have hT14 : T ^ (1 / 4 : ℝ) ≤ √r := by
    calc T ^ (1 / 4 : ℝ) ≤ (r ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hT0.le hTr (by norm_num)
      _ = √r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, Real.sqrt_eq_rpow]
        norm_num
  have hTd : √(CY * T ^ d) ≤ √CY * r ^ d := by
    rw [Real.sqrt_mul hCY.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨hrd.le, ?_⟩
    calc T ^ d ≤ (r ^ 2) ^ d := Real.rpow_le_rpow hT0.le hTr (by linarith)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; push_cast; ring
  -- the time integrals
  have my := P.meas_yS
  have hmas : ∀ s ∈ Ioo t₁ t₂, mss ρ (P.w s) ≤ ENNReal.ofReal (C₁ * ρ ^ (2 * d)) := fun s hs =>
    P.mass s (Ioo_subset_Icc_self (hsub hs)) ρ ((P.sqrt_time (hsub hs).2.le).trans hTρ) ((rad_le k).trans (by norm_num))
  have hvol : volume (Ioo t₁ t₂) = ENNReal.ofReal h := Real.volume_Ioo
  have j1 : ∫⁻ s in Ioo t₁ t₂, mss ρ (P.w s) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√C₁ * ρ ^ d * h) := by
    calc _ ≤ ∫⁻ _s in Ioo t₁ t₂, ENNReal.ofReal (√C₁ * ρ ^ d) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => (ENNReal.rpow_le_rpow (hmas s hs) (by norm_num)).trans (le_of_eq ?_)
          refine half_pow_aux ?_ ?_
          · positivity
          · rw [mul_pow, Real.sq_sqrt hC₁.le, ← Real.rpow_natCast (ρ ^ d), ← Real.rpow_mul hρ0.le]
            congr 2
            push_cast
            ring
      _ = _ := by rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
  have j2 : ∫⁻ s in Ioo t₁ t₂, yS (V s) (P.w s) (P.Df s) ≤ ENNReal.ofReal (√CY * r ^ d * (r * δ)) := by
    have h5 := hold2' (μ := (volume : Measure ℝ).restrict (Ioo t₁ t₂)) (f := fun s => yS (V s) (P.w s) (P.Df s)) (g := fun _ => 1)
      my.aemeasurable aemeasurable_const (a := ENNReal.ofReal (√CY * r ^ d)) (b := ENNReal.ofReal (r * δ)) (by
        refine (ENNReal.rpow_le_rpow ((lintegral_mono_set hsub).trans (hY V ε T P)) (by norm_num)).trans ?_
        rw [ofReal_rpow' (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
        exact ENNReal.ofReal_le_ofReal hTd) (by
        simp only [one_pow, lintegral_one, Measure.restrict_apply_univ, hvol]
        refine le_of_eq (half_pow_aux (by positivity) ?_)
        rw [hδ2]
        ring)
    simp only [mul_one] at h5
    rwa [← ENNReal.ofReal_mul (by positivity)] at h5
  have j3 : ∫⁻ s in Ioo t₁ t₂, fourS ρ (P.w s) ≤ ENNReal.ofReal (CF * √r * ρ ^ (2 * d)) :=
    (lintegral_mono_set hsub).trans ((hF V ε T P k hTρ).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have j4 : ∫⁻ s in Ioo t₁ t₂, farS ρ (P.w s) ≤ ENNReal.ofReal (Cf * ρ ^ (2 * d - 3) * h) := by
    calc _ ≤ ∫⁻ _s in Ioo t₁ t₂, ENNReal.ofReal (Cf * ρ ^ (2 * d - 3)) :=
          setLIntegral_mono' measurableSet_Ioo fun s hs => hf V ε T P ρ hρ0 hTρ s (hsub hs)
      _ = _ := by rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
  have j5 : ∫⁻ s in Ioo t₁ t₂, topS (P.w s) (P.q s) ≤ ENNReal.ofReal (C₁ * √r) :=
    (lintegral_mono_set hsub).trans (P.top_bd.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have j6 : ∫⁻ s in Ioo t₁ t₂, mss ρ (P.w s) ≤ ENNReal.ofReal (C₁ * ρ ^ (2 * d) * h) := by
    calc _ ≤ ∫⁻ _s in Ioo t₁ t₂, ENNReal.ofReal (C₁ * ρ ^ (2 * d)) := setLIntegral_mono' measurableSet_Ioo hmas
      _ = _ := by rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
  -- one time
  have hsc := (hη.scaled k).2
  have h0 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo t₁ t₂)), ‖fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil r η)‖ₑ
      ≤ C * (ENNReal.ofReal (L / r ^ 2) * (ENNReal.ofReal (ρ * √ρ) * mss ρ (P.w s) ^ (1 / 2 : ℝ))
      + ENNReal.ofReal (L / r) * (ENNReal.ofReal (ρ * √ρ) * (yS (V s) (P.w s) (P.Df s) + fourS ρ (P.w s))
        + ENNReal.ofReal (ρ * √ρ) ^ 2 * (farS ρ (P.w s) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s)) + mss ρ (P.w s))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub P.slice] with s hs
    exact hC (V s) (P.w s) (P.Df s) (P.q s) _ ρ _ _ hρ0 ((rad_le k).trans (by norm_num)) hs.1 hsc
  refine (lintegral_mono_ae h0).trans ?_
  have m1 : Measurable fun s => mss ρ (P.w s) ^ (1 / 2 : ℝ) := (P.meas_mss_w ρ).pow_const _
  have m2 := P.meas_fourS ρ
  have m3 := P.meas_farS ρ
  have m4 := P.meas_topS
  have m5 := P.meas_mss_w ρ
  have m6 : Measurable fun s => ENNReal.ofReal (ρ * √ρ) * (yS (V s) (P.w s) (P.Df s) + fourS ρ (P.w s)) := (my.add m2).const_mul _
  have m7 : Measurable fun s => ENNReal.ofReal (ρ * √ρ) ^ 2 * (farS ρ (P.w s) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s)) :=
    ((m3.add my).add m4).const_mul _
  have m8 : Measurable fun s => ENNReal.ofReal (L / r ^ 2) * (ENNReal.ofReal (ρ * √ρ) * mss ρ (P.w s) ^ (1 / 2 : ℝ)) :=
    (m1.const_mul _).const_mul _
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left m8, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ m5,
    lintegral_add_left m6, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_right _ m2, lintegral_add_right _ m4, lintegral_add_right _ my]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right (mul_le_mul_right j1 _) _) (mul_le_mul_right
    (add_le_add (add_le_add (mul_le_mul_right (add_le_add j2 j3) _) (mul_le_mul_right (add_le_add (add_le_add j4 j2) j5) _)) j6) _)) _).trans ?_
  have n1 : 0 ≤ L / r ^ 2 := by positivity
  have n2 : 0 ≤ L / r := by positivity
  have n3 : 0 ≤ ρ * √ρ := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow n3, ← ENNReal.ofReal_mul n3, ← ENNReal.ofReal_mul n3,
    ← ENNReal.ofReal_mul (pow_nonneg n3 2), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul n2,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := test_real (d := d) (CY := CY) (CF := CF) (Cf := Cf) hC₁ hCF hCf hL hM0 hr0 hr1 hδ0 hδ1
  rw [← hρr, ← hδ2] at key
  have hXX : 0 ≤ r ^ (3 / 2 + d) * (δ + r ^ (d - 1 / 2) + r ^ (1 - d)) := by positivity
  rw [← hLa, ← hCa] at key
  have eA : |L| * (M * √M) * (√|C₁| * M ^ d) + |L| * (M * √M) * (√CY + CF * M ^ (2 * d))
      + |L| * (M * √M) ^ 2 * (Cf * M ^ (2 * d - 3) + √CY + |C₁|) + |L| * (|C₁| * M ^ (2 * d)) = A1 + A2 + A3 + A4 := rfl
  rw [eA] at key
  rw [← hLa, ← hCa]
  calc (C : ℝ) * _ ≤ C * ((A1 + A2 + A3 + A4) * (r ^ (3 / 2 + d) * (δ + r ^ (d - 1 / 2) + r ^ (1 - d)))) :=
        mul_le_mul_of_nonneg_left key (NNReal.coe_nonneg C)
    _ ≤ (C + 1) * ((A1 + A2 + A3 + A4 + 1) * (r ^ (3 / 2 + d) * (δ + r ^ (d - 1 / 2) + r ^ (1 - d)))) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hXX) (by positivity) (by positivity)
    _ = _ := by ring

end NoFeller.Pth
