-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.SqMart

@[expose] public section

/-!
# More on integrals over time
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

theorem toNN_le {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) : r.toNNReal ≤ T :=
  Real.toNNReal_le_iff_le_coe.2 hr.2

theorem two_mul_ofReal (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

variable {T : ℝ≥0} {a b : ℝ≥0 → ℝ≥0∞}

theorem timeLInt_add_fun (ha : Measurable a) :
    timeLInt T (fun r => a r + b r) = timeLInt T a + timeLInt T b :=
  lintegral_add_left (ha.comp measurable_real_toNNReal) _

theorem timeLInt_add_fun' (hb : Measurable b) :
    timeLInt T (fun r => a r + b r) = timeLInt T a + timeLInt T b :=
  lintegral_add_right _ (hb.comp measurable_real_toNNReal)

theorem timeLInt_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) : timeLInt T (fun r => c * a r) = c * timeLInt T a :=
  lintegral_const_mul' _ _ hc

theorem timeLInt_mul_const {c : ℝ≥0∞} (hc : c ≠ ⊤) : timeLInt T (fun r => a r * c) = timeLInt T a * c :=
  lintegral_mul_const' _ _ hc

/-- Monotonicity from almost everywhere inequalities. -/
theorem timeLInt_mono_ae (h : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), a r.toNNReal ≤ b r.toNNReal) :
    timeLInt T a ≤ timeLInt T b := by
  unfold timeLInt
  rw [setLIntegral_congr (Ioc_ae_eq_Icc (α := ℝ) (μ := volume) (a := 0) (b := T)).symm,
    setLIntegral_congr (Ioc_ae_eq_Icc (α := ℝ) (μ := volume) (a := 0) (b := T)).symm]
  exact lintegral_mono_ae (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) h)

/-- A bound for almost all positive times holds for almost all times in `[0, T]`. -/
theorem ae_Icc_of_ae {p : ℝ≥0 → Prop} (h : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), p r.toNNReal) :
    ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) T)), p r.toNNReal := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume) (a := 0) (b := T))]
  exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) h

theorem timeLInt_cs {a b : ℝ≥0 → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    timeLInt T (fun r => a r * b r) ^ 2 ≤ timeLInt T (fun r => a r ^ 2) * timeLInt T fun r => b r ^ 2 :=
  cs_sq _ (ha.comp measurable_real_toNNReal).aemeasurable (hb.comp measurable_real_toNNReal).aemeasurable

/-- A limit criterion with a small coefficient. -/
theorem tendsto_zero_of_small {l : Filter ℕ} {x : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ η : ℝ≥0, 0 < η → ∃ y : ℕ → ℝ≥0∞, Tendsto y l (𝓝 0) ∧ ∀ᶠ n in l, x n ≤ η * B + y n) :
    Tendsto x l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have h1 : ε / 2 / (B + 1) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hεt (by norm_num)) (by simp)
  have h2 : 0 < (ε / 2 / (B + 1)).toNNReal :=
    ENNReal.toNNReal_pos (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by finiteness)).ne' h1
  obtain ⟨y, hy, hxy⟩ := h _ h2
  rw [ENNReal.coe_toNNReal h1] at hxy
  have h3 : ε / 2 / (B + 1) * B ≤ ε / 2 := by
    calc ε / 2 / (B + 1) * B ≤ ε / 2 / (B + 1) * (B + 1) := by gcongr; exact le_self_add
      _ = ε / 2 := ENNReal.div_mul_cancel (by simp) (by simp [hB])
  filter_upwards [hxy, (ENNReal.tendsto_nhds_zero.1 hy) (ε / 2) (ENNReal.half_pos hε.ne')] with n h4 h5
  exact h4.trans ((add_le_add h3 h5).trans_eq (ENNReal.add_halves ε))

theorem tendsto_const_mul_zero {l : Filter ℕ} {x : ℕ → ℝ≥0∞} (h : Tendsto x l (𝓝 0)) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Tendsto (fun n => c * x n) l (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (a := c) (Or.inr hc)

theorem tendsto_add_zero {l : Filter ℕ} {x y : ℕ → ℝ≥0∞} (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun n => x n + y n) l (𝓝 0) := by
  simpa using hx.add hy

theorem tendsto_zero_of_le {l : Filter ℕ} {x y : ℕ → ℝ≥0∞} (hy : Tendsto y l (𝓝 0))
    (h : ∀ᶠ n in l, x n ≤ y n) : Tendsto x l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy (Eventually.of_forall fun _ => zero_le') h

/-- Square roots of quantities that tend to zero. -/
theorem tendsto_sqrt_zero {l : Filter ℕ} {x : ℕ → ℝ≥0∞} (h : Tendsto x l (𝓝 0)) :
    Tendsto (fun n => x n ^ (1 / 2 : ℝ)) l (𝓝 0) := by
  have := h.ennrpow_const (1 / 2 : ℝ)
  simpa using this

theorem le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ y ^ (1 / 2 : ℝ) := by
  have h5 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h5

end NoFeller.Lim
