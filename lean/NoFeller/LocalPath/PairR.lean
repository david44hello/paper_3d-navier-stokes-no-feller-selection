-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.TestTime
public import NoFeller.LocalPath.Resc
import Mathlib

@[expose] public section

/-!
# Pairings of the rescaled path with tests
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- **The time integral of the nonlinear term and of the tensor, for solenoidal tests.** -/
theorem rest_time {d d₁ κ C₁ : ℝ} (hd : 1 / 2 < d) (m : ℕ) (L : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (η : E3 → E3), TestB η m L → (∀ y, div3 η y = 0) → 0 ≤ d₁ →
      ∀ k : ℕ, √T ≤ rad (k + m) →
        ∫⁻ s in Ioo ε T, ‖fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil (rad (k + m)) η) - linD (P.w s) (V s) (dil (rad (k + m)) η)‖ₑ
          ≤ ENNReal.ofReal (C * rad (k + m) ^ (3 / 2 + d) * (rad (k + m) ^ (d - 1 / 2) + rad (k + m) ^ (d₁ - d))) := by
  set M : ℝ := 2 ^ m with hM
  have hM0 : 0 < M := by positivity
  set v : ℝ := v0.toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hvv : v0 = ENNReal.ofReal v := (ENNReal.ofReal_toReal v0_ne_top).symm
  set B1 : ℝ := |L| * (|C₁| * M ^ (2 * d)) with hB1
  set B2 : ℝ := |L| * (3 * (M * √M) * v * √|C₁|) with hB2
  have b1 : 0 ≤ B1 := by positivity
  have b2 : 0 ≤ B2 := by positivity
  refine ⟨B1 + B2 + 1, by positivity, fun V ε T P η hη hdiv hd₁ k hk => ?_⟩
  have hC₁ := P.C₁_pos
  have hT0 := P.T_pos
  have hL := hη.L_nonneg
  have hLa : |L| = L := abs_of_nonneg hL
  have hCa : |C₁| = C₁ := abs_of_pos hC₁
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  set ρ : ℝ := rad k with hρ
  have hρr : ρ = M * r := by rw [hM, hr, hρ, rad_add]
  have hρ0 : 0 < ρ := rad_pos _
  have hrρ : r ≤ ρ := by rw [hρr]; exact le_mul_of_one_le_left hr0.le (one_le_pow₀ one_le_two)
  have hTr : T ≤ r ^ 2 := by
    calc T = √T ^ 2 := (Real.sq_sqrt hT0.le).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  obtain ⟨hct, hsc⟩ := hη.scaled k
  have hdiv' : ∀ x, div3 (dil r η) x = 0 := fun x => by rw [div3_dil hη.test.1, hdiv, mul_zero]
  have h0 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo ε T)),
      ‖fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil r η) - linD (P.w s) (V s) (dil r η)‖ₑ
        ≤ ENNReal.ofReal (L / r) * (mss ρ (P.w s) + 3 * (ENNReal.ofReal (ρ * √ρ) * v0 * (∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2) ^ (1 / 2 : ℝ))) := by
    filter_upwards [P.slice] with s hs
    exact hs.1.test_rest hct.1 hdiv' hρ0 ((rad_le k).trans (by norm_num)) hsc
  refine (lintegral_mono_ae h0).trans ?_
  have mD : Measurable fun s => 3 * (ENNReal.ofReal (ρ * √ρ) * v0 * (∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) :=
    ((P.meas_D.pow_const _).const_mul _).const_mul _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ mD, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v0_ne_top)]
  have j1 : ∫⁻ s in Ioo ε T, mss ρ (P.w s) ≤ ENNReal.ofReal (C₁ * ρ ^ (2 * d) * r ^ 2) := by
    calc _ ≤ ∫⁻ _s in Ioo ε T, ENNReal.ofReal (C₁ * ρ ^ (2 * d)) := setLIntegral_mono' measurableSet_Ioo fun s hs =>
          P.mass s (Ioo_subset_Icc_self hs) ρ ((P.sqrt_time hs.2.le).trans (hk.trans hrρ)) ((rad_le k).trans (by norm_num))
      _ = ENNReal.ofReal (C₁ * ρ ^ (2 * d) * (T - ε)) := by rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [P.ε_pos]) (by positivity))
  have j2 : ∫⁻ s in Ioo ε T, (∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√C₁ * r ^ d₁ * r) := by
    have h5 := hold2' (μ := (volume : Measure ℝ).restrict (Ioo ε T)) (f := fun s => (∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2) ^ (1 / 2 : ℝ))
      (g := fun _ => 1) (P.meas_D.pow_const _).aemeasurable aemeasurable_const (a := ENNReal.ofReal (√C₁ * r ^ d₁)) (b := ENNReal.ofReal r) (by
        have hhalf : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        simp only [hhalf]
        refine (ENNReal.rpow_le_rpow (P.D_bd.trans (ENNReal.ofReal_le_ofReal (q := C₁ * (r ^ 2) ^ d₁)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT0.le hTr hd₁) hC₁.le))) (by norm_num)).trans (le_of_eq (half_pow_aux (by positivity) ?_))
        rw [mul_pow, Real.sq_sqrt hC₁.le, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 2
        push_cast
        ring) (by
        simp only [one_pow, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
        refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (q := r ^ 2) (by linarith [P.ε_pos])) (by norm_num)).trans
          (le_of_eq (half_pow_aux hr0.le rfl)))
    simp only [mul_one] at h5
    rwa [← ENNReal.ofReal_mul (by positivity)] at h5
  refine (mul_le_mul_right (add_le_add j1 (mul_le_mul_right (mul_le_mul_right j2 _) _)) _).trans ?_
  have h3 : ∀ x : ℝ, (3 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (3 * x) := fun x => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [hvv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr0 _
  have hsr : √r * √r = r := Real.mul_self_sqrt hr0.le
  have p1 : r ^ (3 / 2 + d) = r * √r * r ^ d := by
    rw [Real.rpow_add hr0, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr0.le (by norm_num)]
    norm_num
  have p2 : r ^ (2 * d) = r ^ d * r ^ d := by rw [← Real.rpow_add hr0]; congr 1; ring
  have p3 : r ^ (d - 1 / 2) * √r = r ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr0]; congr 1; ring
  have p6 : r ^ (d₁ - d) * r ^ d = r ^ d₁ := by rw [← Real.rpow_add hr0]; congr 1; ring
  have q1 : 0 < r ^ (d - 1 / 2) := Real.rpow_pos_of_pos hr0 _
  have q2 : 0 < r ^ (d₁ - d) := Real.rpow_pos_of_pos hr0 _
  have hρ32 : ρ * √ρ = (M * √M) * (r * √r) := by rw [hρr, Real.sqrt_mul hM0.le]; ring
  have e1 : L / r * (C₁ * ρ ^ (2 * d) * r ^ 2) = B1 * (r ^ (3 / 2 + d) * r ^ (d - 1 / 2)) := by
    have e2 : r ^ (3 / 2 + d) * r ^ (d - 1 / 2) = r * (r ^ d * r ^ d) := by
      rw [p1]
      calc _ = r * r ^ d * (r ^ (d - 1 / 2) * √r) := by ring
        _ = _ := by rw [p3]; ring
    rw [e2, hρr, pow_scale hM0.le hr0.le, p2, hB1, hLa, hCa, div_mul_eq_mul_div, div_eq_iff hr0.ne']
    ring
  have e3 : L / r * (3 * (ρ * √ρ * v * (√C₁ * r ^ d₁ * r))) = B2 * (r ^ (3 / 2 + d) * r ^ (d₁ - d)) := by
    rw [p1, hρ32, ← p6, hB2, hLa, hCa, div_mul_eq_mul_div, div_eq_iff hr0.ne']
    ring
  rw [mul_add, e1, e3]
  have hE : 0 < r ^ (3 / 2 + d) := Real.rpow_pos_of_pos hr0 _
  have x1 : B1 * (r ^ (3 / 2 + d) * r ^ (d - 1 / 2)) ≤ (B1 + B2 + 1) * (r ^ (3 / 2 + d) * r ^ (d - 1 / 2)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have x2 : B2 * (r ^ (3 / 2 + d) * r ^ (d₁ - d)) ≤ (B1 + B2 + 1) * (r ^ (3 / 2 + d) * r ^ (d₁ - d)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ (B1 + B2 + 1) * (r ^ (3 / 2 + d) * r ^ (d - 1 / 2)) + (B1 + B2 + 1) * (r ^ (3 / 2 + d) * r ^ (d₁ - d)) := add_le_add x1 x2
    _ = _ := by ring

namespace CPath

variable {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T)

/-- The localized test at the scale `r`. -/
noncomputable def _root_.NoFeller.Pth.locT (r : ℝ) (η : E3 → E3) (x : E3) : E3 := cutR (1 / 8) x • dil r η x

theorem _root_.NoFeller.Pth.locT_ctest {η : E3 → E3} (h : IsSmoothCompactVec η) {r : ℝ} (hr : 0 < r) : CTest (locT r η) :=
  ⟨test_smul (contDiff_cutR _) (dil_test h hr), (supp_smul _ _).trans ((tsupport_cutR (by norm_num)).trans
    (Metric.closedBall_subset_ball (by norm_num)))⟩

theorem _root_.NoFeller.Pth.locT_eq {η : E3 → E3} {m : ℕ} {L : ℝ} (h : TestB η m L) (k : ℕ) :
    locT (rad (k + m)) η = dil (rad (k + m)) η := by
  have hr0 : 0 < rad (k + m) := rad_pos _
  funext x
  by_cases hx : ‖x‖ ≤ 1 / 16
  · rw [locT, cutR_one (by norm_num) (by linarith), one_smul]
  · have h1 : dil (rad (k + m)) η x = 0 := by
      refine h.supp _ ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div, le_div_iff₀ hr0, rad_add]
      exact (rad_le k).trans (not_le.1 hx).le
    rw [locT, h1, smul_zero]

/-- The pairing of the rescaled path. -/
theorem zR_pair {r : ℝ} (hr : 0 < r) (s : ℝ) (η : E3 → E3) :
    ∫ y, inner ℝ (P.zR r s y) (η y) = r ^ (-(3 / 2 + d)) * ∫ x, inner ℝ (P.w (r ^ 2 * s) x) (locT r η x) := by
  have h6 := Recovery.integral_dilate (fun x => (inner ℝ (P.w (r ^ 2 * s) x) (locT r η x) : ℝ)) hr
  rw [smul_eq_mul] at h6
  have h5 : ∀ y : E3, r⁻¹ • r • y = y := fun y => inv_smul_smul₀ hr.ne' y
  have e1 : ∀ y, (inner ℝ (P.zR r s y) (η y) : ℝ) = r ^ (3 / 2 - d) * inner ℝ (P.w (r ^ 2 * s) (r • y)) (locT r η (r • y)) := fun y => by
    rw [zR, W, locT, dil, h5, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  simp only [e1]
  rw [integral_const_mul, h6, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

theorem zR_cont {r : ℝ} (hr : 0 < r) {η : E3 → E3} (hη : IsSmoothCompactVec η) :
    ContinuousOn (fun s => ∫ y, (inner ℝ (P.zR r s y) (η y) : ℝ)) (Icc (ε / r ^ 2) (T / r ^ 2)) := by
  have h1 := P.cont (locT r η) (locT_ctest hη hr)
  have h2 : ContinuousOn (fun s => ∫ x, (inner ℝ (P.w (r ^ 2 * s) x) (locT r η x) : ℝ)) (Icc (ε / r ^ 2) (T / r ^ 2)) :=
    ContinuousOn.comp (g := fun t => ∫ x, (inner ℝ (P.w t x) (locT r η x) : ℝ)) (f := fun s => r ^ 2 * s) h1 (by fun_prop)
      fun s hs => mem_scale hr hs
  refine (continuousOn_const.mul h2).congr fun s _ => P.zR_pair hr s η

/-- The tested right side is measurable in time. -/
theorem fluxT_meas (φ : E3 → E3) (hφ : IsSmoothCompactVec φ) : Measurable fun s => fluxT (V s) (P.w s) (P.Df s) (P.q s) φ := by
  have hDc : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have mapp : ∀ {f : ℝ × E3 → E3}, Measurable f → Measurable fun p : ℝ × E3 => fderiv ℝ φ p.2 (f p) := fun hf => by
    have h1 : Measurable fun p : ℝ × E3 => (fderiv ℝ φ p.2, _) := (hDc.measurable.comp measurable_snd).prodMk hf
    exact isBoundedBilinearMap_apply.continuous.measurable.comp h1
  have m1 : Measurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (lap3 φ p.2) : ℝ) :=
    P.w_meas.inner ((contDiff_lapG hφ.1).continuous.measurable.comp measurable_snd)
  have m2 : Measurable fun p : ℝ × E3 => (inner ℝ (V p.1 p.2) (fderiv ℝ φ p.2 (P.w p.1 p.2)) : ℝ) := P.V_meas.inner (mapp P.w_meas)
  have m3 : Measurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (fderiv ℝ φ p.2 (V p.1 p.2)) : ℝ) := P.w_meas.inner (mapp P.V_meas)
  have m4 : Measurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (fderiv ℝ φ p.2 (P.w p.1 p.2)) : ℝ) := P.w_meas.inner (mapp P.w_meas)
  have m5 : Measurable fun p : ℝ × E3 => ∑ j, (inner ℝ (P.Df p.1 j p.2) (fderiv ℝ φ p.2 (ej j)) : ℝ) :=
    Finset.measurable_fun_sum _ fun j _ => (P.D_meas j).inner (mapp measurable_const)
  have m6 : Measurable fun p : ℝ × E3 => P.q p.1 p.2 * div3 φ p.2 :=
    P.q_meas.mul ((contDiff_div3 hφ.1).continuous.measurable.comp measurable_snd)
  have m7 : StronglyMeasurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (lap3 φ p.2) + inner ℝ (V p.1 p.2) (fderiv ℝ φ p.2 (P.w p.1 p.2))
      + inner ℝ (P.w p.1 p.2) (fderiv ℝ φ p.2 (V p.1 p.2)) + inner ℝ (P.w p.1 p.2) (fderiv ℝ φ p.2 (P.w p.1 p.2))
      + ∑ j, inner ℝ (P.Df p.1 j p.2) (fderiv ℝ φ p.2 (ej j)) + P.q p.1 p.2 * div3 φ p.2 : ℝ) :=
    (((((m1.add m2).add m3).add m4).add m5).add m6).stronglyMeasurable
  exact (m7.integral_prod_right' (ν := (volume : Measure E3))).measurable

end CPath

end NoFeller.Pth
