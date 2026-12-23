-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Unif

@[expose] public section

/-!
# Limits of Itô integrals on the Loeb space
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Loeb
open scoped ENNReal NNReal Topology

/-! ### Square integrable families, along one path -/

theorem abs_sq_sub_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |x ^ 2 - y ^ 2| ≤ η * y ^ 2 + (1 + 1 / η) * (x - y) ^ 2 := by
  have h1 : 2 * |y * (x - y)| ≤ η * y ^ 2 + 1 / η * (x - y) ^ 2 := by
    have h2 : 0 ≤ (Real.sqrt η * |y| - Real.sqrt (1 / η) * |x - y|) ^ 2 := sq_nonneg _
    have h3 : Real.sqrt η * Real.sqrt (1 / η) = 1 := by
      rw [← Real.sqrt_mul hη.le, mul_one_div_cancel hη.ne', Real.sqrt_one]
    have h4 : (Real.sqrt η * |y| - Real.sqrt (1 / η) * |x - y|) ^ 2 = η * y ^ 2 + 1 / η * (x - y) ^ 2
        - 2 * (Real.sqrt η * Real.sqrt (1 / η)) * |y * (x - y)| := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt (by positivity), sq_abs, sq_abs, abs_mul]
      ring
    rw [h4, h3] at h2
    linarith
  have h2 : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * (y * (x - y)) := by ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (x - y)), abs_mul, abs_two]
  linarith

variable {ι : Type}

theorem ofReal_tsum_sq_le (g : ι → ℝ) : ENNReal.ofReal (∑' k, g k ^ 2) ≤ ∑' k, ‖g k‖ₑ ^ 2 := by
  by_cases hs : Summable fun k => g k ^ 2
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hs]
    refine le_of_eq (tsum_congr fun k => ?_)
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · rw [tsum_eq_zero_of_not_summable hs]; simp

theorem enorm_sq_real (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem summable_sq_of_lt {g : ι → ℝ} (h : ∑' k, ‖g k‖ₑ ^ 2 < ⊤) : Summable fun k => g k ^ 2 := by
  simp only [enorm_sq_real] at h
  have h1 := ENNReal.summable_toReal h.ne
  refine h1.congr fun k => ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The difference of the sums of squares. -/
theorem enorm_tsum_sq_sub_le {η : ℝ} (hη : 0 < η) {g g' : ι → ℝ} (hg : ∑' k, ‖g k‖ₑ ^ 2 < ⊤)
    (hg' : ∑' k, ‖g' k‖ₑ ^ 2 < ⊤) : ‖(∑' k, g k ^ 2) - ∑' k, g' k ^ 2‖ₑ
      ≤ ENNReal.ofReal η * (∑' k, ‖g' k‖ₑ ^ 2) + ENNReal.ofReal (1 + 1 / η) * ∑' k, ‖g k - g' k‖ₑ ^ 2 := by
  rw [← (summable_sq_of_lt hg).tsum_sub (summable_sq_of_lt hg'), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k => ?_)
  rw [enorm_sq_real, enorm_sq_real, ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (abs_sq_sub_le hη _ _)

/-- Measurable families in time. -/
theorem meas_sum_sq [Countable ι] {g : ι → ℝ≥0 → ℝ} (hg : ∀ k, Measurable (g k)) :
    Measurable fun r => ∑' k, ‖g k r‖ₑ ^ 2 :=
  Measurable.ennreal_tsum fun k => (hg k).enorm.pow_const 2

theorem meas_sum_real [Countable ι] {α : Type*} {mα : MeasurableSpace α} {g : ι → α → ℝ}
    (hg : ∀ k, Measurable (g k)) : Measurable fun r => ∑' k, g k r ^ 2 := by
  have h : (fun r => ∑' k, g k r ^ 2) = fun r => (∑' k, ENNReal.ofReal (g k r ^ 2)).toReal := by
    funext r
    rw [ENNReal.tsum_toReal_eq fun k => ENNReal.ofReal_ne_top]
    exact tsum_congr fun k => (ENNReal.toReal_ofReal (sq_nonneg _)).symm
  rw [h]
  exact (Measurable.ennreal_tsum fun k => ((hg k).pow_const 2).ennreal_ofReal).ennreal_toReal

theorem abs_timeInt_sub_le {g g' : ℝ≥0 → ℝ} (hg : Measurable g) (hg' : Measurable g') {t : ℝ≥0}
    (h : timeLInt t (fun r => ‖g r‖ₑ) < ⊤) (h' : timeLInt t (fun r => ‖g' r‖ₑ) < ⊤) :
    ENNReal.ofReal |timeInt t g - timeInt t g'| ≤ timeLInt t fun r => ‖g r - g' r‖ₑ := by
  rw [timeInt, timeInt, ← integral_sub (integrableOn_of_timeLInt hg h) (integrableOn_of_timeLInt hg' h'),
    ← Real.norm_eq_abs, ofReal_norm_eq_enorm]
  exact enorm_integral_le_lintegral_enorm _

theorem tendsto_of_ofReal_abs {U : Filter ℕ} {x : ℕ → ℝ} {a : ℝ} {b : ℕ → ℝ≥0∞}
    (h : ∀ᶠ n in U, ENNReal.ofReal |x n - a| ≤ b n) (hb : Tendsto b U (𝓝 0)) : Tendsto x U (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun n => ENNReal.ofReal |x n - a|) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb (Eventually.of_forall fun _ => zero_le') h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine h2.congr fun n => ?_
  simp only [Function.comp, ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq]

/-- Convergence of the brackets. -/
theorem bracket_tendsto [Countable ι] {U : Filter ℕ} {gn : ℕ → ι → ℝ≥0 → ℝ} {g : ι → ℝ≥0 → ℝ}
    (hgn : ∀ n k, Measurable (gn n k)) (hg : ∀ k, Measurable (g k)) {t : ℝ≥0}
    (hfn : ∀ᶠ n in U, timeLInt t (fun r => ∑' k, ‖gn n k r‖ₑ ^ 2) < ⊤)
    (hf : timeLInt t (fun r => ∑' k, ‖g k r‖ₑ ^ 2) < ⊤)
    (h : Tendsto (fun n => timeLInt t fun r => ∑' k, ‖gn n k r - g k r‖ₑ ^ 2) U (𝓝 0)) :
    Tendsto (fun n => timeInt t fun r => ∑' k, gn n k r ^ 2) U (𝓝 (timeInt t fun r => ∑' k, g k r ^ 2)) := by
  set Φ := timeLInt t fun r => ∑' k, ‖g k r‖ₑ ^ 2 with hΦ
  set b : ℕ → ℝ≥0∞ := fun n => timeLInt t fun r => ‖(∑' k, gn n k r ^ 2) - ∑' k, g k r ^ 2‖ₑ with hb
  have hfin : ∀ {g : ι → ℝ≥0 → ℝ}, (∀ k, Measurable (g k)) → timeLInt t (fun r => ∑' k, ‖g k r‖ₑ ^ 2) < ⊤ →
      timeLInt t (fun r => ‖∑' k, g k r ^ 2‖ₑ) < ⊤ := fun {g} _ h => by
    refine (timeLInt_mono_fun fun r _ => ?_).trans_lt h
    rw [enorm_eq_ofReal (tsum_nonneg fun k => sq_nonneg _)]
    exact ofReal_tsum_sq_le _
  have hae : ∀ {g : ι → ℝ≥0 → ℝ}, (∀ k, Measurable (g k)) → timeLInt t (fun r => ∑' k, ‖g k r‖ₑ ^ 2) < ⊤ →
      ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) t)), ∑' k, ‖g k r.toNNReal‖ₑ ^ 2 < ⊤ := fun {g} hm h =>
    ae_lt_top ((meas_sum_sq hm).comp measurable_real_toNNReal) h.ne
  have hle : ∀ η : ℝ, 0 < η → ∀ᶠ n in U, b n ≤ ENNReal.ofReal η * Φ
      + ENNReal.ofReal (1 + 1 / η) * timeLInt t fun r => ∑' k, ‖gn n k r - g k r‖ₑ ^ 2 := fun η hη => by
    filter_upwards [hfn] with n hn
    rw [hΦ, timeLInt, timeLInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left]
    · refine lintegral_mono_ae ?_
      filter_upwards [hae (hgn n) hn, hae hg hf] with r h1 h2
      exact enorm_tsum_sq_sub_le hη h1 h2
    · exact ((meas_sum_sq hg).comp measurable_real_toNNReal).const_mul _
  have hb0 : Tendsto b U (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * Φ ≤ ε / 2 := by
      refine ⟨(ε / 2 / (Φ + 1)).toReal, ENNReal.toReal_pos ?_ ?_, ?_⟩
      · exact (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by finiteness)).ne'
      · exact ENNReal.div_ne_top (ENNReal.div_ne_top hεt (by norm_num)) (by simp)
      · rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.div_ne_top hεt (by norm_num)) (by simp))]
        calc ε / 2 / (Φ + 1) * Φ ≤ ε / 2 / (Φ + 1) * (Φ + 1) := by gcongr; exact le_self_add
          _ ≤ ε / 2 := (ENNReal.div_mul_cancel (by simp) (by simp [hf.ne])).le
    have h1 := ENNReal.Tendsto.const_mul h (a := ENNReal.ofReal (1 + 1 / η)) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero, ENNReal.tendsto_nhds_zero] at h1
    filter_upwards [hle η hη, h1 (ε / 2) (ENNReal.half_pos hε.ne')] with n h2 h3
    exact h2.trans ((add_le_add hη' h3).trans_eq (ENNReal.add_halves ε))
  refine tendsto_of_ofReal_abs (hfn.mono fun n hn => ?_) hb0
  exact abs_timeInt_sub_le (meas_sum_real fun k => hgn n k) (meas_sum_real hg) (hfin (hgn n) hn) (hfin hg hf)

theorem enorm_le_one_add_sq (x : ℝ) : ‖x‖ₑ ≤ 1 + ‖x‖ₑ ^ 2 := by
  rcases le_total ‖x‖ₑ 1 with h | h
  · exact h.trans le_self_add
  · exact (le_self_pow₀ h two_ne_zero).trans le_add_self

theorem term_le (g : ι → ℝ≥0 → ℝ) (k : ι) (t : ℝ≥0) :
    timeLInt t (fun r => ‖g k r‖ₑ ^ 2) ≤ timeLInt t fun r => ∑' k, ‖g k r‖ₑ ^ 2 :=
  timeLInt_mono_fun fun r _ => ENNReal.le_tsum (f := fun k => ‖g k r‖ₑ ^ 2) k

theorem term_lt {g : ι → ℝ≥0 → ℝ} {k : ι} {t : ℝ≥0} (h : timeLInt t (fun r => ∑' k, ‖g k r‖ₑ ^ 2) < ⊤) :
    timeLInt t (fun r => ‖g k r‖ₑ) < ⊤ := by
  refine (timeLInt_mono_fun fun r _ => enorm_le_one_add_sq (g k r)).trans_lt ?_
  rw [timeLInt, lintegral_add_left measurable_const]
  refine ENNReal.add_lt_top.2 ⟨by simp, (term_le g k t).trans_lt h⟩

/-- Convergence of the single integrals. -/
theorem term_tendsto {U : Filter ℕ} {gn : ℕ → ι → ℝ≥0 → ℝ} {g : ι → ℝ≥0 → ℝ}
    (hgn : ∀ n k, Measurable (gn n k)) (hg : ∀ k, Measurable (g k)) {t : ℝ≥0}
    (hfn : ∀ᶠ n in U, timeLInt t (fun r => ∑' k, ‖gn n k r‖ₑ ^ 2) < ⊤)
    (hf : timeLInt t (fun r => ∑' k, ‖g k r‖ₑ ^ 2) < ⊤)
    (h : Tendsto (fun n => timeLInt t fun r => ∑' k, ‖gn n k r - g k r‖ₑ ^ 2) U (𝓝 0)) (k : ι) :
    Tendsto (fun n => timeInt t fun r => gn n k r) U (𝓝 (timeInt t fun r => g k r)) := by
  have h1 : Tendsto (fun n => ((t : ℝ≥0∞) * timeLInt t fun r => ∑' k, ‖gn n k r - g k r‖ₑ ^ 2) ^ (1 / 2 : ℝ))
      U (𝓝 0) := by
    have h2 := (ENNReal.Tendsto.const_mul h (a := (t : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)).ennrpow_const
      (1 / 2 : ℝ)
    simpa using h2
  refine tendsto_of_ofReal_abs (hfn.mono fun n hn => ?_) h1
  refine (abs_timeInt_sub_le (hgn n k) (hg k) (term_lt hn) (term_lt hf)).trans ?_
  have h3 := timeLInt_sq_le t (g := fun r => ‖gn n k r - g k r‖ₑ) ((hgn n k).sub (hg k)).enorm
  have h4 : (timeLInt t fun r => ‖gn n k r - g k r‖ₑ) ^ 2
      ≤ (t : ℝ≥0∞) * timeLInt t fun r => ∑' k, ‖gn n k r - g k r‖ₑ ^ 2 := by
    refine h3.trans ?_
    gcongr
    exact term_le (fun k r => gn n k r - g k r) k t
  have h5 := ENNReal.rpow_le_rpow h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h5

end NoFeller.Lim
