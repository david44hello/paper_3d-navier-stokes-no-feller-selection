-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.FluxY
import Mathlib

@[expose] public section

/-!
# Time integrals of `‖w‖₄²` on balls and of the far part of the pressure
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem ofReal_rpow' {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) : ENNReal.ofReal x ^ p = ENNReal.ofReal (x ^ p) :=
  ENNReal.ofReal_rpow_of_nonneg hx hp

/-- The time integral of `‖w‖₄²` on balls. -/
theorem four_time {d d₁ κ C₁ : ℝ} (hd : 0 < d) : ∃ CF : ℝ, 0 < CF ∧
    ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (k : ℕ), √T ≤ rad k →
      ∫⁻ s in Ioo ε T, fourS (rad k) (P.w s) ≤ ENNReal.ofReal (CF * T ^ (1 / 4 : ℝ) * rad k ^ (2 * d)) := by
  obtain ⟨C, hC⟩ := l4_ball
  set c : ℝ := (C : ℝ) ^ (1 / 2 : ℝ) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg C.2 _
  refine ⟨|C₁| * 16 ^ (2 * d) + 2 * c * |C₁| * 4 ^ (2 * d) + 1, by positivity, fun V ε T P k hk => ?_⟩
  have hC₁ := P.C₁_pos
  have habs : |C₁| = C₁ := abs_of_pos hC₁
  rw [habs]
  have hT0 := P.T_pos
  have hT14 : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0.le _
  have h16 : (0 : ℝ) < 16 ^ (2 * d) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : (0 : ℝ) < 4 ^ (2 * d) := Real.rpow_pos_of_pos (by norm_num) _
  rcases k with _ | k
  · -- the largest radius
    have h1 : ∀ s, fourS (rad 0) (P.w s) ≤ topS (P.w s) (P.q s) := fun s => by
      refine le_trans (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)) le_add_self
    refine (lintegral_mono h1).trans (P.top_bd.trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 : rad 0 ^ (2 * d) = (16 ^ (2 * d))⁻¹ := by
      rw [← Real.inv_rpow (by norm_num)]
      congr 1
      unfold rad
      norm_num
    rw [h2]
    have h3 : C₁ ≤ (C₁ * 16 ^ (2 * d) + 2 * c * C₁ * 4 ^ (2 * d) + 1) * (16 ^ (2 * d))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h16]
      have : 0 ≤ 2 * c * C₁ * 4 ^ (2 * d) := by positivity
      linarith
    calc C₁ * T ^ (1 / 4 : ℝ) ≤ (C₁ * 16 ^ (2 * d) + 2 * c * C₁ * 4 ^ (2 * d) + 1) * (16 ^ (2 * d))⁻¹ * T ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hT14
      _ = _ := by ring
  · set r : ℝ := rad (k + 1) with hr
    have hr0 : 0 < r := rad_pos _
    set R : ℝ := 4 * r with hR
    have hR0 : 0 < R := by positivity
    have hR8 : R ≤ 1 / 8 := by
      have h1 := rad_succ k
      have h2 := rad_le k
      rw [hR, hr, h1]
      linarith
    have hTR : √T ≤ R := hk.trans (by rw [hR]; linarith)
    have hTR2 : T ≤ R ^ 2 := by
      calc T = √T ^ 2 := (Real.sq_sqrt hT0.le).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hTR 2
    set E : ℝ := C₁ * R ^ (2 * d) with hE
    have hE0 : 0 < E := mul_pos hC₁ (Real.rpow_pos_of_pos hR0 _)
    set Z : ℝ → ℝ≥0∞ := fun s => (∑ i, mss R (P.g s i)) + ENNReal.ofReal R⁻¹ ^ 2 * mss R (P.w s) with hZ
    have hZm : Measurable Z := (P.meas_mss_g R).add ((P.meas_mss_w R).const_mul _)
    have hm : ∀ s ∈ Ioo ε T, mss R (P.w s) ≤ ENNReal.ofReal E := fun s hs =>
      P.mass s (Ioo_subset_Icc_self hs) R ((P.sqrt_time hs.2.le).trans hTR) (hR8.trans (by norm_num))
    -- the integral of `Z`
    have hZi : ∫⁻ s in Ioo ε T, Z s ≤ ENNReal.ofReal (2 * E) := by
      rw [hZ, lintegral_add_left (P.meas_mss_g R), lintegral_const_mul _ (P.meas_mss_w R), two_mul,
        ENNReal.ofReal_add hE0.le hE0.le]
      refine add_le_add (P.dis R hTR (hR8.trans (by norm_num))) ?_
      calc ENNReal.ofReal R⁻¹ ^ 2 * ∫⁻ s in Ioo ε T, mss R (P.w s)
          ≤ ENNReal.ofReal R⁻¹ ^ 2 * ∫⁻ _s in Ioo ε T, ENNReal.ofReal E :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hm) _
        _ = ENNReal.ofReal (R⁻¹ ^ 2 * (E * (T - ε))) := by
            rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hE0.le,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : T - ε ≤ R ^ 2 := by linarith [P.ε_pos]
            calc R⁻¹ ^ 2 * (E * (T - ε)) ≤ R⁻¹ ^ 2 * (E * R ^ 2) := by gcongr
              _ = E := by field_simp
    -- one time
    have h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo ε T)), fourS r (P.w s)
        ≤ ENNReal.ofReal (c * E ^ (1 / 4 : ℝ)) * Z s ^ (3 / 4 : ℝ) := by
      filter_upwards [P.slice, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      have h2 := hC R (1 / 4) (P.w s) (P.g s) hR0 (by linarith) hs.2.2 hs.1.w_mem hs.2.1
      have h3 : R / 2 = 2 * r := by rw [hR]; ring
      rw [h3] at h2
      have h4 := ENNReal.rpow_le_rpow h2 (z := 1 / 2) (by norm_num)
      refine h4.trans ?_
      rw [sqrt_mul, sqrt_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have e1 : (1 / 2 * (1 / 2) : ℝ) = 1 / 4 := by norm_num
      have e2 : (3 / 2 * (1 / 2) : ℝ) = 3 / 4 := by norm_num
      rw [e1, e2, ENNReal.ofReal_mul hc0, ← ofReal_rpow' hE0.le (by norm_num)]
      have e3 : (C : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal c := by
        rw [hc, ← ofReal_rpow' (NNReal.coe_nonneg C) (by norm_num), ENNReal.ofReal_coe_nnreal]
      rw [e3]
      gcongr
      exact hm s hsI
    -- Hölder in time
    have h5 : ∫⁻ s in Ioo ε T, Z s ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal ((2 * E) ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by
      have h6 := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure ℝ).restrict (Ioo ε T)) (f := Z)
        (g := fun _ => 1) hZm.aemeasurable aemeasurable_const (p := 3 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      simp only [ENNReal.one_rpow, mul_one, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo] at h6
      refine h6.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ← ofReal_rpow' (by positivity) (by norm_num), ← ofReal_rpow' hT0.le (by norm_num)]
      gcongr
      linarith [P.ε_pos]
    calc ∫⁻ s in Ioo ε T, fourS r (P.w s)
        ≤ ∫⁻ s in Ioo ε T, ENNReal.ofReal (c * E ^ (1 / 4 : ℝ)) * Z s ^ (3 / 4 : ℝ) := lintegral_mono_ae h1
      _ = ENNReal.ofReal (c * E ^ (1 / 4 : ℝ)) * ∫⁻ s in Ioo ε T, Z s ^ (3 / 4 : ℝ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c * E ^ (1 / 4 : ℝ)) * ENNReal.ofReal ((2 * E) ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := mul_le_mul_right h5 _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : (2 * E) ^ (3 / 4 : ℝ) ≤ 2 * E ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hE0.le]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE0.le _)
            calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one _
          have e2 : E ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ) = E := by
            rw [← Real.rpow_add hE0]
            norm_num
          have e3 : E = C₁ * 4 ^ (2 * d) * r ^ (2 * d) := by
            rw [hE, hR, Real.mul_rpow (by norm_num) hr0.le]
            ring
          have hr2 : 0 < r ^ (2 * d) := Real.rpow_pos_of_pos hr0 _
          calc c * E ^ (1 / 4 : ℝ) * ((2 * E) ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ))
              ≤ c * E ^ (1 / 4 : ℝ) * ((2 * E ^ (3 / 4 : ℝ)) * T ^ (1 / 4 : ℝ)) := by gcongr
            _ = 2 * c * (E ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ)) * T ^ (1 / 4 : ℝ) := by ring
            _ = (2 * c * C₁ * 4 ^ (2 * d)) * T ^ (1 / 4 : ℝ) * r ^ (2 * d) := by rw [e2, e3]; ring
            _ ≤ _ := by
              gcongr
              have : 0 ≤ C₁ * 16 ^ (2 * d) := by positivity
              linarith

/-- The far part of the pressure at one time. -/
theorem far_time {d d₁ κ C₁ : ℝ} (hd : 0 < d) (hd1 : d < 1) : ∃ Cf : ℝ, 0 < Cf ∧
    ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (r : ℝ), 0 < r → √T ≤ r →
      ∀ s ∈ Ioo ε T, farS r (P.w s) ≤ ENNReal.ofReal (Cf * r ^ (2 * d - 3)) := by
  obtain ⟨C, hC, h1⟩ := tail_bound (m := 2 * d) (p := 3) (by positivity) (by linarith)
  refine ⟨C * |C₁| * 2 ^ (2 * d - 3) + 1, by positivity, fun V ε T P r hr hTr s hs => ?_⟩
  have hC₁ := P.C₁_pos
  have h2 := h1 (P.w s) (2 * r) (1 / 4) C₁ (by positivity) hC₁.le fun R hR hR4 =>
    P.mass s (Ioo_subset_Icc_self hs) R ((P.sqrt_time hs.2.le).trans (hTr.trans (by linarith))) hR4
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : 0 < r ^ (2 * d - 3) := Real.rpow_pos_of_pos hr _
  rw [abs_of_pos hC₁, Real.mul_rpow (by norm_num) hr.le]
  nlinarith

end NoFeller.Pth
