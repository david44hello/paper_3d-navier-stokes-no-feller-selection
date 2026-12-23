-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.CPath
import Mathlib

@[expose] public section

/-!
# The linear flux `V ⊗ w` is small in space-time `L²` when `w` is small on balls
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The integral of a power of time. -/
theorem time_pow {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (d - 1)) = ENNReal.ofReal (t ^ d / d) := by
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ (d - 1)) volume 0 t := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntegrableOn (fun s : ℝ => s ^ (d - 1)) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 h1).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using Real.rpow_nonneg hs.1.le _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, Real.zero_rpow hd.ne', sub_zero]

/-- The mass on small balls is small in the mean, for all paths of the class. -/
def SmallMass (d d₁ κ C₁ : ℝ) (Vs : Set (ℝ → E3 → E3)) : Prop :=
  ∀ η > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ V ∈ Vs, ∀ (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T), T ≤ T₀ → ∀ k, √T ≤ rad k →
    ∫⁻ s in Ioo ε T, mss (rad k) (P.w s) ≤ ENNReal.ofReal (η * rad k ^ (2 * d + 2))

theorem enorm_div_sq {v C₁ : ℝ} (hC : 0 < C₁) (hv : 0 ≤ v) : ENNReal.ofReal v ^ 2 = ENNReal.ofReal (C₁ ^ 2) * ENNReal.ofReal ((v / C₁) ^ 2) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hv]
  congr 1
  field_simp

/-- The potential terms at one time. -/
theorem X_bounds {d d₁ κ C₁ : ℝ} (hd : 0 < d) (hd1 : d < 1) : ∃ Cx : ℝ, 0 < Cx ∧
    ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T), ∀ s ∈ Ioo ε T,
      (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2 ≤ ENNReal.ofReal (Cx * s ^ (d - 1))) ∧
      (∀ R, √s ≤ R → R ≤ 1 / 4 → ∫⁻ x in Metric.ball (0 : E3) (1 / 4) \ Metric.ball 0 R, ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2
        ≤ ENNReal.ofReal (Cx * R ^ (2 * d - 2))) ∧
      (∀ R, R ≤ 1 / 4 → ∫⁻ x in Metric.ball (0 : E3) R, ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2
        ≤ ENNReal.ofReal (C₁ ^ 2 / s) * mss R (P.w s)) := by
  obtain ⟨C, hC, h1⟩ := hardy_bound (m := 2 * d) (by positivity) (by linarith)
  obtain ⟨C', hC', h2⟩ := tail_bound (m := 2 * d) (p := 2) (by positivity) (by linarith)
  refine ⟨|C₁| ^ 2 * (C + C') * |C₁| + 1, by positivity, fun V ε T P s hs => ?_⟩
  have hC₁ := P.C₁_pos
  have habs : |C₁| = C₁ := abs_of_pos hC₁
  have hs0 : 0 < s := (P.mem_time hs).1
  have hss : 0 < √s := Real.sqrt_pos.2 hs0
  have hsI : s ∈ Icc ε T := Ioo_subset_Icc_self hs
  have hV : ∀ x ∈ Metric.ball (0 : E3) (1 / 4), ‖V s x‖ / C₁ ≤ 1 / (√s + ‖x‖) := fun x hx => by
    have h3 := P.V_bd s (P.mem_time hs) x hx
    have h4 : 0 < √s + ‖x‖ := by positivity
    rw [div_le_iff₀ hC₁]
    refine h3.trans (le_of_eq ?_)
    ring
  have hm : ∀ R, √s ≤ R → R ≤ 1 / 4 → mss R (P.w s) ≤ ENNReal.ofReal (C₁ * R ^ (2 * d)) := P.mass s hsI
  have hT4 : √s ≤ 1 / 4 := (P.sqrt_time hs.2.le).trans (P.T_le.trans (by norm_num))
  have e1 : ∀ x, ‖V s x‖ₑ ^ 2 = ENNReal.ofReal (C₁ ^ 2) * ENNReal.ofReal ((‖V s x‖ / C₁) ^ 2) := fun x => by
    rw [← ofReal_norm, enorm_div_sq hC₁ (norm_nonneg _)]
  have e2 : ∀ S : Set E3, ∫⁻ x in S, ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2
      = ENNReal.ofReal (C₁ ^ 2) * ∫⁻ x in S, ENNReal.ofReal ((‖V s x‖ / C₁) ^ 2) * ‖P.w s x‖ₑ ^ 2 := fun S => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [e1, mul_assoc]
  refine ⟨?_, fun R hR hR4 => ?_, fun R hR4 => ?_⟩
  · rw [e2]
    have h3 := h1 (P.w s) s (1 / 4) C₁ (fun x => ‖V s x‖ / C₁) hs0 hT4 hC₁.le hm (fun x hx => by
      rw [abs_of_nonneg (by positivity)]
      exact hV x hx)
    refine (mul_le_mul_right h3 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : (2 * d / 2 - 1 : ℝ) = d - 1 := by ring
    rw [e3, habs]
    have h4 : 0 ≤ s ^ (d - 1) := Real.rpow_nonneg hs0.le _
    have h5 : C₁ ^ 2 * (C * C₁) ≤ C₁ ^ 2 * (C + C') * C₁ + 1 := by nlinarith [mul_pos (mul_pos (pow_pos hC₁ 2) hC') hC₁]
    calc C₁ ^ 2 * (C * C₁ * s ^ (d - 1)) = C₁ ^ 2 * (C * C₁) * s ^ (d - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 h4
  · rw [e2]
    have hR0 : 0 < R := hss.trans_le hR
    have h3 : ∫⁻ x in Metric.ball (0 : E3) (1 / 4) \ Metric.ball 0 R, ENNReal.ofReal ((‖V s x‖ / C₁) ^ 2) * ‖P.w s x‖ₑ ^ 2
        ≤ ENNReal.ofReal (C' * C₁ * R ^ (2 * d - 2)) := by
      refine le_trans (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_)
        (h2 (P.w s) R (1 / 4) C₁ hR0 hC₁.le fun R' h3 h4 => hm R' (hR.trans h3) h4)
      have hx1 : R ≤ ‖x‖ := by simpa using hx.2
      have hx0 : 0 < ‖x‖ := hR0.trans_le hx1
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h5 : ‖V s x‖ / C₁ ≤ 1 / ‖x‖ := (hV x hx.1).trans (one_div_le_one_div_of_le hx0 (by linarith))
      rw [Real.rpow_neg hx0.le]
      calc (‖V s x‖ / C₁) ^ 2 ≤ (1 / ‖x‖) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        _ = (‖x‖ ^ (2 : ℝ))⁻¹ := by rw [div_pow, one_pow, one_div, Real.rpow_two]
    refine (mul_le_mul_right h3 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [habs]
    have h4 : 0 ≤ R ^ (2 * d - 2) := Real.rpow_nonneg hR0.le _
    have h5 : C₁ ^ 2 * (C' * C₁) ≤ C₁ ^ 2 * (C + C') * C₁ + 1 := by nlinarith [mul_pos (mul_pos (pow_pos hC₁ 2) hC) hC₁]
    calc C₁ ^ 2 * (C' * C₁ * R ^ (2 * d - 2)) = C₁ ^ 2 * (C' * C₁) * R ^ (2 * d - 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 h4
  · rw [mss, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun x hx => mul_le_mul_left ?_ _
    have hx4 : x ∈ Metric.ball (0 : E3) (1 / 4) := Metric.ball_subset_ball hR4 hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ‖V s x‖ ≤ C₁ / √s := (P.V_bd s (P.mem_time hs) x hx4).trans
      (div_le_div_of_nonneg_left hC₁.le hss (by linarith [norm_nonneg x]))
    calc ‖V s x‖ ^ 2 ≤ (C₁ / √s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by rw [div_pow, Real.sq_sqrt hs0.le]

theorem yS_sq_le (V w : E3 → E3) (Df : Fin 3 → E3 → E3) : yS V w Df ^ 2
    ≤ 2 * (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) + 2 * ∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2 := by
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow
    ((∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) ^ (1 / 2 : ℝ))
    ((∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) (p := 2) (by norm_num)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  norm_num at h2
  rw [yS]
  norm_num
  refine h2.trans (le_of_eq ?_)
  ring

/-- `x ↦ x ^ p` tends to zero at zero, in the form that is used here. -/
theorem exists_small_pow {p A η : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hη : 0 < η) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ t → A * s ^ p ≤ η := by
  refine ⟨min 1 ((η / (A + 1)) ^ (1 / p)), lt_min one_pos (by positivity), min_le_left _ _, fun s hs hst => ?_⟩
  have h1 : s ^ p ≤ η / (A + 1) := by
    calc s ^ p ≤ ((η / (A + 1)) ^ (1 / p)) ^ p := Real.rpow_le_rpow hs (hst.trans (min_le_right _ _)) hp.le
      _ = _ := by rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  calc A * s ^ p ≤ A * (η / (A + 1)) := mul_le_mul_of_nonneg_left h1 hA
    _ = η * (A / (A + 1)) := by ring
    _ ≤ η * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = η := mul_one _

/-- **The linear flux is small.** -/
theorem smallY {d d₁ κ C₁ : ℝ} {Vs : Set (ℝ → E3 → E3)} (hd : 0 < d) (hd1 : d < 1) (hdd : d < d₁)
    (hB : SmallMass d d₁ κ C₁ Vs) : ∀ η > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ V ∈ Vs, ∀ (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T),
      T ≤ T₀ → ∀ k, √T ≤ rad k →
        ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) ^ 2 ≤ ENNReal.ofReal (η * rad k ^ (2 * d)) := by
  intro η hη
  obtain ⟨Cx, hCx, hX⟩ := X_bounds (d₁ := d₁) (κ := κ) (C₁ := C₁) hd hd1
  -- the parameters
  have hη16 : 0 < η / 16 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Cx * ((2 : ℝ) ^ m) ^ (2 * d - 2) ≤ η / 16 := by
    obtain ⟨t, ht0, ht1, ht⟩ := exists_small_pow (p := 2 - 2 * d) (by linarith) hCx.le hη16
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ht0 (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, ?_⟩
    have h1 := ht ((1 / 2) ^ m) (by positivity) hm.le
    have h2 : ((2 : ℝ) ^ m) ^ (2 * d - 2) = ((1 / 2 : ℝ) ^ m) ^ (2 - 2 * d) := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    rwa [h2]
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_small_pow (p := d) (A := Cx / d) hd (by positivity) hη16
  have hτ' := hτ τ hτ0.le le_rfl
  set A : ℝ := C₁ ^ 2 / τ * ((2 : ℝ) ^ m) ^ (2 * d + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨T₁, hT₁, hB1⟩ := hB (η / 16 / (A + 1)) (by positivity)
  obtain ⟨T₂, hT₂, _, hT2⟩ := exists_small_pow (p := d) (A := Cx / d) (η := η / 16 * rad m ^ (2 * d)) hd (by positivity)
    (by have := rad_pos m; positivity)
  obtain ⟨T₃, hT₃, _, hT3⟩ := exists_small_pow (p := d₁ - d) (A := |C₁|) (η := η / 16) (by linarith) (abs_nonneg _) hη16
  refine ⟨min T₁ (min T₂ T₃), lt_min hT₁ (lt_min hT₂ hT₃), fun V hV ε T P hT k hk => ?_⟩
  have hTT1 : T ≤ T₁ := hT.trans (min_le_left _ _)
  have hTT2 : T ≤ T₂ := hT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTT3 : T ≤ T₃ := hT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT0 := P.T_pos
  have hr := rad_pos k
  set r : ℝ := rad k with hrdef
  have hTr : T ≤ r ^ 2 := by
    calc T = √T ^ 2 := (Real.sq_sqrt hT0.le).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  have hTd : T ^ d ≤ r ^ (2 * d) := by
    calc T ^ d ≤ (r ^ 2) ^ d := Real.rpow_le_rpow hT0.le hTr hd.le
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hr2d : 0 < r ^ (2 * d) := Real.rpow_pos_of_pos hr _
  -- the tensor `D`
  have hD : ∫⁻ s in Ioo ε T, ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2 ≤ ENNReal.ofReal (η / 16 * r ^ (2 * d)) := by
    refine P.D_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hT3 T hT0.le hTT3
    rw [abs_of_pos P.C₁_pos] at h1
    calc C₁ * T ^ d₁ = (C₁ * T ^ (d₁ - d)) * T ^ d := by
          rw [mul_assoc, ← Real.rpow_add hT0]
          congr 2
          ring
      _ ≤ η / 16 * r ^ (2 * d) := mul_le_mul h1 hTd (Real.rpow_nonneg hT0.le _) hη16.le
  -- the potential term
  have hXt : ∫⁻ s in Ioo ε T, ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2
      ≤ ENNReal.ofReal (3 * (η / 16) * r ^ (2 * d)) := by
    have hint : ∀ t, 0 ≤ t → ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Cx * s ^ (d - 1)) = ENNReal.ofReal (Cx / d * t ^ d) := fun t ht => by
      simp only [fun s => ENNReal.ofReal_mul (q := s ^ (d - 1)) hCx.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time_pow hd ht, ← ENNReal.ofReal_mul hCx.le]
      congr 1
      ring
    rcases lt_or_ge k m with hkm | hkm
    · -- radii bounded away from zero
      have h1 : rad m ≤ r := by
        rw [hrdef]
        unfold rad
        have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm.le
        linarith
      calc _ ≤ ∫⁻ s in Ioo ε T, ENNReal.ofReal (Cx * s ^ (d - 1)) :=
            setLIntegral_mono' measurableSet_Ioo fun s hs => (hX V ε T P s hs).1
        _ ≤ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (Cx * s ^ (d - 1)) := lintegral_mono_set (Ioo_subset_Ioo_left P.ε_pos.le)
        _ = ENNReal.ofReal (Cx / d * T ^ d) := hint T hT0.le
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ((hT2 T hT0.le hTT2).trans ?_)
            have h2 : rad m ^ (2 * d) ≤ r ^ (2 * d) := Real.rpow_le_rpow (rad_pos m).le h1 (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left h2 hη16.le, mul_pos hη16 hr2d]
    · -- small radii
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + m := ⟨k - m, by omega⟩
      set R : ℝ := rad k' with hR
      have hRr : R = 2 ^ m * r := (rad_add k' m).symm
      have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      have hrR : r ≤ R := by rw [hRr]; exact le_mul_of_one_le_left hr.le h2m
      have hR0 : 0 < R := rad_pos k'
      have hR4 : R ≤ 1 / 4 := (rad_le k').trans (by norm_num)
      have hτr : 0 < τ * r ^ 2 := by positivity
      have h1 : ∀ s ∈ Ioo ε T, ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2
          ≤ (Ioo 0 (τ * r ^ 2)).indicator (fun s => ENNReal.ofReal (Cx * s ^ (d - 1))) s
            + (ENNReal.ofReal (C₁ ^ 2 / (τ * r ^ 2)) * mss R (P.w s) + ENNReal.ofReal (Cx * R ^ (2 * d - 2))) := by
        intro s hs
        have hs0 : 0 < s := (P.mem_time hs).1
        obtain ⟨x1, x2, x3⟩ := hX V ε T P s hs
        by_cases hsτ : s < τ * r ^ 2
        · rw [indicator_of_mem (show s ∈ Ioo 0 (τ * r ^ 2) from ⟨hs0, hsτ⟩)]
          exact x1.trans le_self_add
        · rw [indicator_of_notMem (fun h => hsτ h.2), zero_add]
          have hsR : √s ≤ R := (P.sqrt_time hs.2.le).trans (hk.trans hrR)
          have h2 : ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2
              ≤ (∫⁻ x in Metric.ball (0 : E3) R, ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2)
                + ∫⁻ x in Metric.ball (0 : E3) (1 / 4) \ Metric.ball 0 R, ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2 := by
            conv_lhs => rw [← union_diff_cancel (Metric.ball_subset_ball hR4 : Metric.ball (0 : E3) R ⊆ _)]
            exact lintegral_union_le _ _ _
          refine h2.trans (add_le_add ((x3 R hR4).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) (x2 R hsR hR4))
          exact div_le_div_of_nonneg_left (by positivity) hτr (not_lt.1 hsτ)
      have hmR := P.meas_mss_w R
      calc _ ≤ ∫⁻ s in Ioo ε T, ((Ioo 0 (τ * r ^ 2)).indicator (fun s => ENNReal.ofReal (Cx * s ^ (d - 1))) s
            + (ENNReal.ofReal (C₁ ^ 2 / (τ * r ^ 2)) * mss R (P.w s) + ENNReal.ofReal (Cx * R ^ (2 * d - 2)))) :=
            setLIntegral_mono' measurableSet_Ioo h1
        _ = (∫⁻ s in Ioo ε T, (Ioo 0 (τ * r ^ 2)).indicator (fun s => ENNReal.ofReal (Cx * s ^ (d - 1))) s)
            + (ENNReal.ofReal (C₁ ^ 2 / (τ * r ^ 2)) * (∫⁻ s in Ioo ε T, mss R (P.w s))
              + ENNReal.ofReal (Cx * R ^ (2 * d - 2)) * volume (Ioo ε T)) := by
            rw [lintegral_add_right _ ((hmR.const_mul _).add_const _), lintegral_add_right _ measurable_const,
              lintegral_const_mul _ hmR, setLIntegral_const]
        _ ≤ ENNReal.ofReal (η / 16 * r ^ (2 * d)) + (ENNReal.ofReal (η / 16 * r ^ (2 * d)) + ENNReal.ofReal (η / 16 * r ^ (2 * d))) := by
            refine add_le_add ?_ (add_le_add ?_ ?_)
            · calc _ ≤ ∫⁻ s, (Ioo 0 (τ * r ^ 2)).indicator (fun s => ENNReal.ofReal (Cx * s ^ (d - 1))) s := setLIntegral_le_lintegral _ _
                _ = ENNReal.ofReal (Cx / d * (τ * r ^ 2) ^ d) := by rw [lintegral_indicator measurableSet_Ioo, hint _ hτr.le]
                _ ≤ _ := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have e1 : (τ * r ^ 2) ^ d = τ ^ d * r ^ (2 * d) := by
                    rw [Real.mul_rpow hτ0.le (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
                    norm_num
                  rw [e1, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hτ' hr2d.le
            · refine (mul_le_mul_right (hB1 V hV ε T P hTT1 k' (hk.trans hrR)) _).trans ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have e1 : R ^ (2 * d + 2) = ((2 : ℝ) ^ m) ^ (2 * d + 2) * (r ^ (2 * d) * r ^ 2) := by
                rw [hRr, Real.mul_rpow (by positivity) hr.le, Real.rpow_add hr, Real.rpow_two]
              have e2 : C₁ ^ 2 / (τ * r ^ 2) * (η / 16 / (A + 1) * R ^ (2 * d + 2)) = η / 16 * (A / (A + 1)) * r ^ (2 * d) := by
                rw [e1, hA]
                field_simp
              change C₁ ^ 2 / (τ * r ^ 2) * (η / 16 / (A + 1) * R ^ (2 * d + 2)) ≤ _
              rw [e2]
              refine mul_le_mul_of_nonneg_right ?_ hr2d.le
              have : A / (A + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              nlinarith
            · rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have e1 : R ^ (2 * d - 2) = ((2 : ℝ) ^ m) ^ (2 * d - 2) * r ^ (2 * d - 2) := by
                rw [hRr, Real.mul_rpow (by positivity) hr.le]
              have e2 : r ^ (2 * d - 2) * r ^ 2 = r ^ (2 * d) := by
                rw [← Real.rpow_two, ← Real.rpow_add hr]
                congr 1
                ring
              calc Cx * R ^ (2 * d - 2) * (T - ε) ≤ Cx * R ^ (2 * d - 2) * r ^ 2 := by
                    refine mul_le_mul_of_nonneg_left (by linarith [P.ε_pos]) (by positivity)
                _ = Cx * ((2 : ℝ) ^ m) ^ (2 * d - 2) * r ^ (2 * d) := by rw [e1, ← e2]; ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hm hr2d.le
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  calc ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) ^ 2
      ≤ ∫⁻ s in Ioo ε T, (2 * (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2)
          + 2 * ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2) := lintegral_mono fun s => yS_sq_le _ _ _
    _ = 2 * (∫⁻ s in Ioo ε T, ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2)
          + 2 * ∫⁻ s in Ioo ε T, ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2 := by
        rw [lintegral_add_right _ (P.meas_D.const_mul 2), lintegral_const_mul _ (P.meas_X _), lintegral_const_mul _ P.meas_D]
    _ ≤ 2 * ENNReal.ofReal (3 * (η / 16) * r ^ (2 * d)) + 2 * ENNReal.ofReal (η / 16 * r ^ (2 * d)) := by gcongr
    _ = ENNReal.ofReal (η / 2 * r ^ (2 * d)) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hη hr2d])

end NoFeller.Pth
