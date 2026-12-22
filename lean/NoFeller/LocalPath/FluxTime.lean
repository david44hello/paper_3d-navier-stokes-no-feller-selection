-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.FluxFour
import Mathlib

@[expose] public section

/-!
# The flux terms are small when the mass on small balls is small in the mean
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- Powers of a radius `r ≥ √T` with negative exponent. -/
theorem rad_neg_pow {r T p : ℝ} (hT : 0 < T) (hr : √T ≤ r) (hp : p ≤ 0) : r ^ p ≤ T ^ (p / 2) := by
  have h0 : 0 < √T := Real.sqrt_pos.2 hT
  calc r ^ p ≤ (√T) ^ p := Real.rpow_le_rpow_of_nonpos h0 hr hp
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
      congr 1
      ring

theorem half_pow {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal y := by
  rw [h, ENNReal.ofReal_pow hy, sqrt_sq']

/-- The integral of the four terms of the slice bound, with all constants. -/
theorem flux_time_aux {d d₁ κ C₁ CF Cf e : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (hCF : 0 < CF) (hCf : 0 < Cf) (he : 0 ≤ e)
    (he1 : e ≤ 1) {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 16) (hTr : √T ≤ r)
    (h1 : ∫⁻ s in Ioo ε T, mss r (P.w s) ≤ ENNReal.ofReal (e ^ 2 * r ^ (2 * d + 2)))
    (h2 : ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) ^ 2 ≤ ENNReal.ofReal (e ^ 2 * r ^ (2 * d)))
    (h3 : ∫⁻ s in Ioo ε T, fourS r (P.w s) ≤ ENNReal.ofReal (CF * T ^ (1 / 4 : ℝ) * r ^ (2 * d)))
    (h4 : ∀ s ∈ Ioo ε T, farS r (P.w s) ≤ ENNReal.ofReal (Cf * r ^ (2 * d - 3))) :
    ∫⁻ s in Ioo ε T, (ENNReal.ofReal r⁻¹ ^ 2 * mss r (P.w s)
      + ENNReal.ofReal r⁻¹ * (mss r (P.w s) ^ (1 / 2 : ℝ) * fourS r (P.w s))
      + ENNReal.ofReal r⁻¹ * (mss r (P.w s) ^ (1 / 2 : ℝ) * yS (V s) (P.w s) (P.Df s))
      + ENNReal.ofReal (√r) * (mss r (P.w s) ^ (1 / 2 : ℝ) * (farS r (P.w s) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s)))
      + yS (V s) (P.w s) (P.Df s) * (∑ j, mss r (P.g s j)) ^ (1 / 2 : ℝ))
      ≤ ENNReal.ofReal ((3 * e * (1 + √C₁) + √C₁ * (CF + Cf) * T ^ (d / 2 - 1 / 4) + √C₁ * C₁ * T ^ ((1 - d) / 2)) * r ^ (2 * d)) := by
  have hC₁ := P.C₁_pos
  set c : ℝ := √C₁ with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : C₁ = c ^ 2 := (Real.sq_sqrt hC₁.le).symm
  have hT0 := P.T_pos
  have hT1 := P.T_le_one
  have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr _
  have hr2d : r ^ (2 * d) = r ^ d * r ^ d := by rw [← Real.rpow_add hr]; congr 1; ring
  have hr2d2 : r ^ (2 * d + 2) = (r ^ d * r) ^ 2 := by
    rw [Real.rpow_add hr, hr2d, Real.rpow_two]
    ring
  have mm := P.meas_mss_w r
  have my := P.meas_yS
  have mF := P.meas_fourS r
  have mf := P.meas_farS r
  have mt := P.meas_topS
  have mg := P.meas_mss_g r
  -- the mass at one time
  have hmass : ∀ s ∈ Ioo ε T, mss r (P.w s) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (c * r ^ d) := fun s hs => by
    refine (ENNReal.rpow_le_rpow (P.mass s (Ioo_subset_Icc_self hs) r ((P.sqrt_time hs.2.le).trans hTr)
      (hr1.trans (by norm_num))) (by norm_num)).trans (le_of_eq (half_pow (by positivity) ?_))
    rw [hr2d, hc2]
    ring
  -- square roots of the integrals
  have hm2 : (∫⁻ s in Ioo ε T, mss r (P.w s)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (e * (r ^ d * r)) :=
    (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq (half_pow (by positivity) (by rw [hr2d2]; ring)))
  have hy2 : (∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (e * r ^ d) :=
    (ENNReal.rpow_le_rpow h2 (by norm_num)).trans (le_of_eq (half_pow (by positivity) (by rw [hr2d]; ring)))
  have hg2 : (∫⁻ s in Ioo ε T, ∑ j, mss r (P.g s j)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (c * r ^ d) :=
    (ENNReal.rpow_le_rpow (P.dis r hTr (hr1.trans (by norm_num))) (by norm_num)).trans
      (le_of_eq (half_pow (by positivity) (by rw [hr2d, hc2]; ring)))
  have hhalf : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  -- the five integrals
  have t1 : ∫⁻ s in Ioo ε T, ENNReal.ofReal r⁻¹ ^ 2 * mss r (P.w s) ≤ ENNReal.ofReal (e * r ^ (2 * d)) := by
    rw [lintegral_const_mul _ mm]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : r⁻¹ ^ 2 * (e ^ 2 * r ^ (2 * d + 2)) = e ^ 2 * r ^ (2 * d) := by
      rw [hr2d2, hr2d]
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have t2 : ∫⁻ s in Ioo ε T, ENNReal.ofReal r⁻¹ * (mss r (P.w s) ^ (1 / 2 : ℝ) * fourS r (P.w s))
      ≤ ENNReal.ofReal (c * CF * T ^ (d / 2 - 1 / 4) * r ^ (2 * d)) := by
    calc _ ≤ ∫⁻ s in Ioo ε T, ENNReal.ofReal r⁻¹ * ENNReal.ofReal (c * r ^ d) * fourS r (P.w s) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (hmass s hs) _) _
      _ = ENNReal.ofReal r⁻¹ * ENNReal.ofReal (c * r ^ d) * ∫⁻ s in Ioo ε T, fourS r (P.w s) := lintegral_const_mul _ mF
      _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (c * r ^ d) * ENNReal.ofReal (CF * T ^ (1 / 4 : ℝ) * r ^ (2 * d)) :=
          mul_le_mul_right h3 _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : r⁻¹ * r ^ d ≤ T ^ ((d - 1) / 2) := by
            have : r⁻¹ * r ^ d = r ^ (d - 1) := by rw [Real.rpow_sub_one hr.ne']; field_simp
            rw [this]
            exact rad_neg_pow hT0 hTr (by linarith)
          have e2 : T ^ ((d - 1) / 2) * T ^ (1 / 4 : ℝ) = T ^ (d / 2 - 1 / 4) := by
            rw [← Real.rpow_add hT0]
            congr 1
            ring
          calc r⁻¹ * (c * r ^ d) * (CF * T ^ (1 / 4 : ℝ) * r ^ (2 * d))
              = c * CF * ((r⁻¹ * r ^ d) * T ^ (1 / 4 : ℝ)) * r ^ (2 * d) := by ring
            _ ≤ c * CF * (T ^ ((d - 1) / 2) * T ^ (1 / 4 : ℝ)) * r ^ (2 * d) := by gcongr
            _ = _ := by rw [e2]
  have t3 : ∫⁻ s in Ioo ε T, ENNReal.ofReal r⁻¹ * (mss r (P.w s) ^ (1 / 2 : ℝ) * yS (V s) (P.w s) (P.Df s))
      ≤ ENNReal.ofReal (e * r ^ (2 * d)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h5 : ∫⁻ s in Ioo ε T, mss r (P.w s) ^ (1 / 2 : ℝ) * yS (V s) (P.w s) (P.Df s)
        ≤ ENNReal.ofReal (e * (r ^ d * r)) * ENNReal.ofReal (e * r ^ d) := by
      refine hold2' (mm.pow_const _).aemeasurable my.aemeasurable ?_ hy2
      simp only [hhalf]
      exact hm2
    refine (mul_le_mul_right h5 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : r⁻¹ * (e * (r ^ d * r) * (e * r ^ d)) = e ^ 2 * r ^ (2 * d) := by
      rw [hr2d]
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hyi : ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) ≤ ENNReal.ofReal (e * r ^ d) := by
    have h5 := hold2' (μ := (volume : Measure ℝ).restrict (Ioo ε T)) (f := fun s => yS (V s) (P.w s) (P.Df s)) (g := fun _ => 1)
      my.aemeasurable aemeasurable_const hy2 (b := 1) (by
        simp only [one_pow, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
        calc ENNReal.ofReal (T - ε) ^ (1 / 2 : ℝ) ≤ 1 ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.2 (by linarith [P.ε_pos])) (by norm_num)
          _ = 1 := ENNReal.one_rpow _)
    simpa only [mul_one] using h5
  have t4 : ∫⁻ s in Ioo ε T, ENNReal.ofReal (√r) * (mss r (P.w s) ^ (1 / 2 : ℝ)
        * (farS r (P.w s) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s)))
      ≤ ENNReal.ofReal ((c * Cf * T ^ (d / 2 - 1 / 4) + c * e + c * C₁ * T ^ ((1 - d) / 2)) * r ^ (2 * d)) := by
    calc _ ≤ ∫⁻ s in Ioo ε T, ENNReal.ofReal (√r) * ENNReal.ofReal (c * r ^ d)
            * (ENNReal.ofReal (Cf * r ^ (2 * d - 3)) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          rw [mul_assoc]
          refine mul_le_mul_right (mul_le_mul' (hmass s hs) ?_) _
          exact add_le_add (add_le_add (h4 s hs) le_rfl) le_rfl
      _ = ENNReal.ofReal (√r) * ENNReal.ofReal (c * r ^ d) * (ENNReal.ofReal (Cf * r ^ (2 * d - 3)) * ENNReal.ofReal (T - ε)
            + (∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s)) + ∫⁻ s in Ioo ε T, topS (P.w s) (P.q s)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), lintegral_add_right _ mt, lintegral_add_right _ my,
            setLIntegral_const, Real.volume_Ioo]
      _ ≤ ENNReal.ofReal (√r) * ENNReal.ofReal (c * r ^ d) * (ENNReal.ofReal (Cf * r ^ (2 * d - 3)) * ENNReal.ofReal T
            + ENNReal.ofReal (e * r ^ d) + ENNReal.ofReal (C₁ * T ^ (1 / 4 : ℝ))) := by
          refine mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) hyi) P.top_bd) _
          linarith [P.ε_pos]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hs : √r = r ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r
          have e1 : √r * r ^ d * r ^ (2 * d - 3) * T ≤ T ^ (d / 2 - 1 / 4) * r ^ (2 * d) := by
            have e2 : √r * r ^ d * r ^ (2 * d - 3) = r ^ (d - 5 / 2) * r ^ (2 * d) := by
              rw [hs, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
              congr 1
              ring
            have e3 : r ^ (d - 5 / 2) ≤ T ^ ((d - 5 / 2) / 2) := rad_neg_pow hT0 hTr (by linarith)
            have e4 : T ^ ((d - 5 / 2) / 2) * T = T ^ (d / 2 - 1 / 4) := by
              rw [← Real.rpow_add_one hT0.ne']
              congr 1
              ring
            calc √r * r ^ d * r ^ (2 * d - 3) * T = (r ^ (d - 5 / 2) * T) * r ^ (2 * d) := by rw [e2]; ring
              _ ≤ (T ^ ((d - 5 / 2) / 2) * T) * r ^ (2 * d) := by gcongr
              _ = _ := by rw [e4]
          have e5 : √r * r ^ d * (e * r ^ d) ≤ e * r ^ (2 * d) := by
            have : √r ≤ 1 := Real.sqrt_le_one.2 (by linarith)
            calc √r * r ^ d * (e * r ^ d) ≤ 1 * r ^ d * (e * r ^ d) := by gcongr
              _ = _ := by rw [hr2d]; ring
          have e6 : √r * r ^ d * T ^ (1 / 4 : ℝ) ≤ T ^ ((1 - d) / 2) * r ^ (2 * d) := by
            have e2 : √r * r ^ d = r ^ (1 / 2 - d) * r ^ (2 * d) := by
              rw [hs, ← Real.rpow_add hr, ← Real.rpow_add hr]
              congr 1
              ring
            have e3 : r ^ (1 / 2 - d) ≤ T ^ ((1 / 2 - d) / 2) := rad_neg_pow hT0 hTr (by linarith)
            have e4 : T ^ ((1 / 2 - d) / 2) * T ^ (1 / 4 : ℝ) = T ^ ((1 - d) / 2) := by
              rw [← Real.rpow_add hT0]
              congr 1
              ring
            calc √r * r ^ d * T ^ (1 / 4 : ℝ) = (r ^ (1 / 2 - d) * T ^ (1 / 4 : ℝ)) * r ^ (2 * d) := by rw [e2]; ring
              _ ≤ (T ^ ((1 / 2 - d) / 2) * T ^ (1 / 4 : ℝ)) * r ^ (2 * d) := by gcongr
              _ = _ := by rw [e4]
          calc √r * (c * r ^ d) * (Cf * r ^ (2 * d - 3) * T + e * r ^ d + C₁ * T ^ (1 / 4 : ℝ))
              = c * Cf * (√r * r ^ d * r ^ (2 * d - 3) * T) + c * (√r * r ^ d * (e * r ^ d))
                + c * C₁ * (√r * r ^ d * T ^ (1 / 4 : ℝ)) := by ring
            _ ≤ c * Cf * (T ^ (d / 2 - 1 / 4) * r ^ (2 * d)) + c * (e * r ^ (2 * d))
                + c * C₁ * (T ^ ((1 - d) / 2) * r ^ (2 * d)) := by gcongr
            _ = _ := by ring
  have t5 : ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) * (∑ j, mss r (P.g s j)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (c * e * r ^ (2 * d)) := by
    have h5 : ∫⁻ s in Ioo ε T, yS (V s) (P.w s) (P.Df s) * (∑ j, mss r (P.g s j)) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (e * r ^ d) * ENNReal.ofReal (c * r ^ d) := by
      refine hold2' my.aemeasurable (mg.pow_const _).aemeasurable hy2 ?_
      simp only [hhalf]
      exact hg2
    refine h5.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), hr2d]
    congr 1
    ring
  -- the sum
  have m1 : Measurable fun s => ENNReal.ofReal r⁻¹ * (mss r (P.w s) ^ (1 / 2 : ℝ) * fourS r (P.w s)) :=
    ((mm.pow_const _).mul mF).const_mul _
  have m2 : Measurable fun s => ENNReal.ofReal r⁻¹ * (mss r (P.w s) ^ (1 / 2 : ℝ) * yS (V s) (P.w s) (P.Df s)) :=
    ((mm.pow_const _).mul my).const_mul _
  have m3 : Measurable fun s => ENNReal.ofReal (√r) * (mss r (P.w s) ^ (1 / 2 : ℝ)
        * (farS r (P.w s) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s))) :=
    ((mm.pow_const _).mul ((mf.add my).add mt)).const_mul _
  have m4 : Measurable fun s => yS (V s) (P.w s) (P.Df s) * (∑ j, mss r (P.g s j)) ^ (1 / 2 : ℝ) := my.mul (mg.pow_const _)
  rw [lintegral_add_right _ m4, lintegral_add_right _ m3, lintegral_add_right _ m2, lintegral_add_right _ m1]
  refine (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : 0 ≤ e * r ^ (2 * d) := by positivity
  have h7 : 0 ≤ c * (e * r ^ (2 * d)) := by positivity
  nlinarith

/-- **The flux terms are small.** -/
theorem flux_small {d d₁ κ C₁ : ℝ} {Vs : Set (ℝ → E3 → E3)} (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d < d₁)
    (hB : SmallMass d d₁ κ C₁ Vs) : ∀ η > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ V ∈ Vs, ∀ (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T),
      T ≤ T₀ → ∀ k, √T ≤ rad k →
        ∫⁻ s in Ioo ε T, ‖fluxA (cutR (rad k)) (V s) (P.w s) (P.g s) (P.Df s) (P.q s)‖ₑ
          ≤ ENNReal.ofReal (η * rad k ^ (2 * d)) := by
  intro η hη
  obtain ⟨C, hC⟩ := Slice.flux_le
  obtain ⟨CF, hCF, hF⟩ := four_time (d₁ := d₁) (κ := κ) (C₁ := C₁) (by linarith : 0 < d)
  obtain ⟨Cf, hCf, hf⟩ := far_time (d₁ := d₁) (κ := κ) (C₁ := C₁) (by linarith : 0 < d) hd1
  set c : ℝ := √C₁ with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set η' : ℝ := η / (3 * ((C : ℝ) + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  set e : ℝ := min 1 (η' / (3 * (1 + c))) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he2 : 3 * e * (1 + c) ≤ η' := by
    have h1 : e ≤ η' / (3 * (1 + c)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨T₁, hT₁, h1⟩ := hB (e ^ 2) (by positivity)
  obtain ⟨T₂, hT₂, h2⟩ := smallY (by linarith) hd1 hdd hB (e ^ 2) (by positivity)
  obtain ⟨T₃, hT₃, _, h3⟩ := exists_small_pow (p := d / 2 - 1 / 4) (A := c * (CF + Cf)) (by linarith) (by positivity) hη'0
  obtain ⟨T₄, hT₄, _, h4⟩ := exists_small_pow (p := (1 - d) / 2) (A := |c * C₁|) (by linarith) (abs_nonneg _) hη'0
  refine ⟨min (min T₁ T₂) (min T₃ T₄), lt_min (lt_min hT₁ hT₂) (lt_min hT₃ hT₄), fun V hV ε T P hT k hk => ?_⟩
  have g1 : T ≤ T₁ := hT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : T ≤ T₂ := hT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : T ≤ T₃ := hT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g4 : T ≤ T₄ := hT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr := rad_pos k
  have h5 := flux_time_aux hd hd1 hCF hCf he0.le (min_le_left _ _) P hr (rad_le k) hk (h1 V hV ε T P g1 k hk)
    (h2 V hV ε T P g2 k hk) (hF V ε T P k hk) (hf V ε T P (rad k) hr hk)
  calc _ ≤ ∫⁻ s in Ioo ε T, C * (ENNReal.ofReal (rad k)⁻¹ ^ 2 * mss (rad k) (P.w s)
      + ENNReal.ofReal (rad k)⁻¹ * (mss (rad k) (P.w s) ^ (1 / 2 : ℝ) * fourS (rad k) (P.w s))
      + ENNReal.ofReal (rad k)⁻¹ * (mss (rad k) (P.w s) ^ (1 / 2 : ℝ) * yS (V s) (P.w s) (P.Df s))
      + ENNReal.ofReal (√(rad k)) * (mss (rad k) (P.w s) ^ (1 / 2 : ℝ)
        * (farS (rad k) (P.w s) + yS (V s) (P.w s) (P.Df s) + topS (P.w s) (P.q s)))
      + yS (V s) (P.w s) (P.Df s) * (∑ j, mss (rad k) (P.g s j)) ^ (1 / 2 : ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [P.slice] with s hs
        exact hC (V s) (P.w s) (P.g s) (P.Df s) (P.q s) (rad k) hr ((rad_le k).trans (by norm_num)) hs.1 hs.2.1
    _ ≤ C * ENNReal.ofReal ((3 * e * (1 + √C₁) + √C₁ * (CF + Cf) * T ^ (d / 2 - 1 / 4) + √C₁ * C₁ * T ^ ((1 - d) / 2)) * rad k ^ (2 * d)) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact mul_le_mul_right h5 _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hT0 := P.T_pos
        have x3 := h3 T hT0.le g3
        have x4 := (mul_le_mul_of_nonneg_right (le_abs_self (c * C₁)) (Real.rpow_nonneg hT0.le _)).trans (h4 T hT0.le g4)
        have hr2 : 0 < rad k ^ (2 * d) := Real.rpow_pos_of_pos hr _
        have x5 : 3 * e * (1 + c) + c * (CF + Cf) * T ^ (d / 2 - 1 / 4) + c * C₁ * T ^ ((1 - d) / 2) ≤ 3 * η' := by linarith
        calc (C : ℝ) * ((3 * e * (1 + c) + c * (CF + Cf) * T ^ (d / 2 - 1 / 4) + c * C₁ * T ^ ((1 - d) / 2)) * rad k ^ (2 * d))
            ≤ C * ((3 * η') * rad k ^ (2 * d)) := by gcongr
          _ = η * ((C : ℝ) / ((C : ℝ) + 1)) * rad k ^ (2 * d) := by rw [hη']; field_simp
          _ ≤ η * 1 * rad k ^ (2 * d) := by
              gcongr
              rw [div_le_one (by positivity)]
              linarith
          _ = _ := by ring

end NoFeller.Pth
