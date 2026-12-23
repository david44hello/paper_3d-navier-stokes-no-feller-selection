-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.MakeBg
public import NavierStokesPrevalence.Analysis.Profile.Radial
import Mathlib

@[expose] public section

/-!
# The background and the mollified datum on small balls
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- `∫_{B_r} |x|⁻² = c r`. -/
theorem inv_sq_ball : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → mss r (fun x : E3 => ‖x‖⁻¹) ≤ ENNReal.ofReal (c * r) := by
  have h1 : mss 1 (fun x : E3 => ‖x‖⁻¹) < ⊤ := by
    have h2 := (ProfileAux.integrableOn_inv_norm_sq 1).2
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h2
    rw [← enorm_pow, inv_pow]
  refine ⟨(mss 1 (fun x : E3 => ‖x‖⁻¹)).toReal + 1, by positivity, fun r hr => ?_⟩
  have h2 := mss_scale hr 1 r (fun x : E3 => ‖x‖⁻¹)
  have h3 : (fun y : E3 => r • ‖r • y‖⁻¹) = fun y => ‖y‖⁻¹ := by
    funext y
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [h3, mul_one] at h2
  have h4 : mss r (fun x : E3 => ‖x‖⁻¹) = ENNReal.ofReal r * mss 1 (fun x : E3 => ‖x‖⁻¹) := by
    rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
    have h5 : r * (r ^ 2 * (r ^ 3)⁻¹) = 1 := by field_simp
    rw [h5, ENNReal.ofReal_one, one_mul]
  rw [h4, mul_comm _ r, ENNReal.ofReal_mul hr.le]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_toReal h1.ne]
  exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

/-- The background has little energy on small balls. -/
theorem V_ball (F : CutFamily Q D ρ) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → mss r (F.V b s) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨c, hc, h1⟩ := inv_sq_ball
  have hC := C_nonneg F
  refine ⟨F.C ^ 2 * c + 1, by positivity, fun b hb s hs r hr => ?_⟩
  have hss : 0 < √s := Real.sqrt_pos.2 hs.1
  calc mss r (F.V b s) ≤ ∫⁻ x in Metric.ball (0 : E3) r, ENNReal.ofReal (F.C ^ 2) * ‖‖x‖⁻¹‖ₑ ^ 2 := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        have h0 : ∀ᵐ x : E3, x ≠ 0 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : E3) : volume ({0} : Set E3) = 0)] with x hx using hx
        filter_upwards [h0] with x hx
        have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
        rw [← ofReal_norm, ← ofReal_norm (‖x‖⁻¹), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), ← div_eq_mul_inv]
        refine pow_le_pow_left₀ (norm_nonneg _) ((F.size b hb s hs x).trans ?_) 2
        exact div_le_div_of_nonneg_left hC hx0 (by linarith)
    _ = ENNReal.ofReal (F.C ^ 2) * mss r (fun x : E3 => ‖x‖⁻¹) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine (mul_le_mul_right (h1 r hr) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The mollified field on small balls. -/
theorem moll_ball (g : D.H) (hg : D.Centered g) : ∃ C : ℝ, 0 < C ∧ ∀ ε (hε : 0 < ε), ∀ R : ℝ, 0 < R → R ≤ 1 / 4 → ε ≤ 1 / 8 →
    ∫⁻ x in Metric.ball (0 : E3) R, ‖(D.mollH ε hε g).1 x‖ₑ ^ 2 ∂D.vol ≤ ENNReal.ofReal (C * (R + ε) ^ 3) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨|C| + 1, by positivity, fun ε hε R hR hR4 hε8 => ?_⟩
  set φ := kernelBump ε hε with hφ
  have hout : φ.rOut < 1 / 2 := by
    change ε / 2 < 1 / 2
    linarith
  set k : E3 → ℝ := φ.normed volume with hk
  have hk0 : ∀ y, 0 ≤ k y := fun y => φ.nonneg_normed y
  have hkc : Continuous k := φ.continuous_normed
  have hkint : ∫⁻ y, ENNReal.ofReal (k y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (Eventually.of_forall hk0), φ.integral_normed, ENNReal.ofReal_one]
  have hkz : ∀ y, ε ≤ ‖y‖ → k y = 0 := fun y hy => by
    have h1 : y ∉ Function.support k := by
      rw [hk, φ.support_normed_eq, mem_ball_zero_iff]
      change ¬‖y‖ < ε / 2
      linarith
    simpa using h1
  set f : E3 → E3 := D.ext g.1 with hf
  have hfm : Measurable f := (D.measurable_ext g.1).measurable
  -- the values of the mollified field
  have h1 : ∀ᵐ x ∂D.vol, (D.mollH ε hε g).1 x = ∫ y, k y • f (x - y) := D.moll_ae hout g.1
  have hj : ∀ x, ‖∫ y, k y • f (x - y)‖ₑ ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (k y) * ‖f (x - y)‖ₑ ^ 2 := fun x => by
    have mk : Measurable fun y => ENNReal.ofReal (k y) := hkc.measurable.ennreal_ofReal
    have mf : Measurable fun y => ‖f (x - y)‖ₑ := (hfm.comp (measurable_const.sub measurable_id)).enorm
    have e1 : ‖∫ y, k y • f (x - y)‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (k y) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (k y) ^ (1 / 2 : ℝ) * ‖f (x - y)‖ₑ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
      rw [enorm_smul, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← ofReal_norm (k y), Real.norm_of_nonneg (hk0 y)]
      norm_num
    have e0 : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have e2 := e1.trans (hold2 (mk.pow_const _).aemeasurable ((mk.pow_const _).mul mf).aemeasurable)
    simp only [mul_pow, e0, hkint, ENNReal.one_rpow, one_mul] at e2
    calc _ ≤ ((∫⁻ y, ENNReal.ofReal (k y) * ‖f (x - y)‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le e2 2
      _ = _ := e0 _
  have hr1 : R + ε < 1 / 2 := by linarith
  -- the datum on the larger ball
  have hball : ∫⁻ z in Metric.ball (0 : E3) (R + ε), ‖f z‖ₑ ^ 2 ≤ ENNReal.ofReal ((|C| + 1) * (R + ε) ^ 3) := by
    have hfin : ∫⁻ z in Metric.ball (0 : E3) (R + ε), ‖f z‖ₑ ^ 2 < ⊤ := by
      have h2 := D.loc_le g.1 0
      rw [Dom.loc] at h2
      simp only [zero_sub] at h2
      rw [lintegral_ball_neg (fun y => ‖f y‖ₑ ^ 2)] at h2
      exact ((lintegral_mono_set (Metric.ball_subset_ball hr1.le)).trans h2).trans_lt (ENNReal.pow_lt_top enorm_lt_top)
    have h3 : ∫⁻ z in Metric.ball (0 : E3) (R + ε), ‖f z‖ₑ ^ 2 = ENNReal.ofReal (∫ z in Metric.ball (0 : E3) (R + ε), ‖f z‖ ^ 2) := by
      have e1 : ∀ z, ‖f z‖ₑ ^ 2 = ENNReal.ofReal (‖f z‖ ^ 2) := fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hi : Integrable (fun z => ‖f z‖ ^ 2) (volume.restrict (Metric.ball (0 : E3) (R + ε))) := by
        refine ⟨(hfm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
        refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) hfin
        rw [enorm_pow, enorm_norm]
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by positivity)]
      exact lintegral_congr fun z => e1 z
    rw [h3]
    refine ENNReal.ofReal_le_ofReal ((hC (R + ε) (by positivity) (by linarith)).trans ?_)
    have : 0 < (R + ε) ^ 3 := by positivity
    nlinarith [le_abs_self C]
  calc ∫⁻ x in Metric.ball (0 : E3) R, ‖(D.mollH ε hε g).1 x‖ₑ ^ 2 ∂D.vol
      ≤ ∫⁻ x in Metric.ball (0 : E3) R, (∫⁻ y, ENNReal.ofReal (k y) * ‖f (x - y)‖ₑ ^ 2) ∂D.vol := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [h1] with x hx
        rw [hx]
        exact hj x
    _ = ∫⁻ x in Metric.ball (0 : E3) R, ∫⁻ y, ENNReal.ofReal (k y) * ‖f (x - y)‖ₑ ^ 2 := lintegral_ball_dom (by linarith) _
    _ = ∫⁻ y, ENNReal.ofReal (k y) * ∫⁻ x in Metric.ball (0 : E3) R, ‖f (x - y)‖ₑ ^ 2 := by
        have hm : Measurable fun q : E3 × E3 => ENNReal.ofReal (k q.2) * ‖f (q.1 - q.2)‖ₑ ^ 2 :=
          (hkc.measurable.comp measurable_snd).ennreal_ofReal.mul ((hfm.comp (measurable_fst.sub measurable_snd)).enorm.pow_const 2)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        exact lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ y, ENNReal.ofReal (k y) * ENNReal.ofReal ((|C| + 1) * (R + ε) ^ 3) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : ε ≤ ‖y‖
        · rw [hkz y hy]
          simp
        · refine mul_le_mul_right (le_trans ?_ hball) _
          have h5 : ∫⁻ x in Metric.ball (0 : E3) R, ‖f (x - y)‖ₑ ^ 2 ≤ ∫⁻ x, (Metric.ball (0 : E3) (R + ε)).indicator (fun z => ‖f z‖ₑ ^ 2) (x - y) := by
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Metric.ball (0 : E3) R
            · have h6 : x - y ∈ Metric.ball (0 : E3) (R + ε) := by
                rw [mem_ball_zero_iff] at hx ⊢
                exact (norm_sub_le _ _).trans_lt (by linarith [not_le.1 hy])
              rw [indicator_of_mem hx, indicator_of_mem h6]
            · rw [indicator_of_notMem hx]
              exact zero_le
          refine h5.trans (le_of_eq ?_)
          rw [lintegral_sub_right_eq_self (fun z => (Metric.ball (0 : E3) (R + ε)).indicator (fun z => ‖f z‖ₑ ^ 2) z) y, lintegral_indicator measurableSet_ball]
    _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hkint, one_mul]

end NoFeller.Pth
