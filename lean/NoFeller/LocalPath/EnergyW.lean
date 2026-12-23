-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.EnergyTools
import Mathlib

@[expose] public section

/-!
# The local energy inequality of the deviation `w = u - V`
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem Wt.bound {χ : E3 → ℝ} (h : Wt χ) : ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |χ x| ≤ M) ∧ (∀ j x, |dw χ j x| ≤ M) ∧ ∀ x, |lapS χ x| ≤ M := by
  obtain ⟨M1, h1⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  have h2 := fun j => (h.dcont j).bounded_above_of_compact_support (h.dcompact j)
  choose M2 h2 using h2
  have hl := isTest_lapS (D := Dom.space) (φ := χ) ⟨h.smooth, fun _ => h.compact, fun h => absurd rfl h⟩
  obtain ⟨M3, h3⟩ := hl.smooth.continuous.bounded_above_of_compact_support (hl.support rfl)
  refine ⟨|M1| + ∑ j, |M2 j| + |M3|, by positivity, fun x => ?_, fun j x => ?_, fun x => ?_⟩
  · have := (h1 x).trans (le_abs_self M1)
    have h4 : 0 ≤ ∑ j, |M2 j| := by positivity
    rw [Real.norm_eq_abs] at this
    linarith [abs_nonneg M3]
  · have := (h2 j x).trans (le_abs_self (M2 j))
    have h4 : |M2 j| ≤ ∑ j, |M2 j| := Finset.single_le_sum (f := fun j => |M2 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    rw [Real.norm_eq_abs] at this
    linarith [abs_nonneg M3, abs_nonneg M1]
  · have := (h3 x).trans (le_abs_self M3)
    have h4 : 0 ≤ ∑ j, |M2 j| := by positivity
    rw [Real.norm_eq_abs] at this
    linarith [abs_nonneg M1]

theorem weight_enorm {χ : E3 → ℝ} {M : ℝ} (hM : ∀ x, |χ x| ≤ M) (g : Fin 3 → E3) (x : E3) :
    ‖χ x * ∑ j, ‖g j‖ ^ 2‖ₑ ≤ ENNReal.ofReal M * ∑ j, ‖g j‖ₑ ^ 2 := by
  have h1 : ∑ j, ‖g j‖ₑ ^ 2 = ENNReal.ofReal (∑ j, ‖g j‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have h2 : 0 ≤ ∑ j, ‖g j‖ ^ 2 := by positivity
  rw [h1, ← ENNReal.ofReal_mul hM0, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h2]
  exact mul_le_mul_of_nonneg_right (hM x) h2

namespace SolP

variable {a b : ℝ} {u m : ℝ → E3 → E3} {gu : ℝ → Fin 3 → E3 → E3} {p : ℝ → E3 → ℝ} (S : SolP a b u m gu p)
include S

/-- The localized dissipation of `u` is integrable in time. -/
theorem disU_int (hab : a ≤ b) {χ : E3 → ℝ} (hχ : Wt χ) : IntervalIntegrable (fun s => ∫ x, χ x * ∑ j, ‖gu s j x‖ ^ 2) volume a b := by
  obtain ⟨M, hM0, hM, -, -⟩ := hχ.bound
  have mc : Measurable fun q : ℝ × E3 => χ q.2 * ∑ j, ‖gu q.1 j q.2‖ ^ 2 :=
    (hχ.smooth.continuous.measurable.comp measurable_snd).mul (Finset.measurable_sum _ fun j _ => (S.g_meas j).norm.pow_const 2)
  refine time_int hab mc.aestronglyMeasurable (β := fun s => ENNReal.ofReal M * ∑ j, ∫⁻ x, ‖gu s j x‖ₑ ^ 2) (Eventually.of_forall fun s => ?_) ?_
  · have hm : ∀ j, Measurable fun x => ‖gu s j x‖ₑ ^ 2 := fun j => ((S.g_meas j).comp measurable_prodMk_left).enorm.pow_const 2
    calc ∫⁻ y, ‖χ y * ∑ j, ‖gu s j y‖ ^ 2‖ₑ ≤ ∫⁻ y, ENNReal.ofReal M * ∑ j, ‖gu s j y‖ₑ ^ 2 := lintegral_mono fun y => weight_enorm hM _ y
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => hm j]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.g_fin

/-- The flux terms of `u` are integrable in time. -/
theorem fluxU_int (hab : a ≤ b) {χ : E3 → ℝ} (hχ : Wt χ) : IntervalIntegrable
    (fun s => ∫ x, (‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * ∑ j, dw χ j x * u s x j)) volume a b := by
  obtain ⟨M, hM0, -, hM1, hM2⟩ := hχ.bound
  obtain ⟨B, hB⟩ := S.u_bd
  have hl := isTest_lapS (D := Dom.space) (φ := χ) ⟨hχ.smooth, fun _ => hχ.compact, fun h => absurd rfl h⟩
  have mu2 : Measurable fun q : ℝ × E3 => ‖u q.1 q.2‖ ^ 2 / 2 := (S.u_meas.norm.pow_const 2).div_const 2
  have mc : Measurable fun q : ℝ × E3 => ‖u q.1 q.2‖ ^ 2 / 2 * lapS χ q.2 + (‖u q.1 q.2‖ ^ 2 / 2 + p q.1 q.2) * ∑ j, dw χ j q.2 * u q.1 q.2 j :=
    (mu2.mul (hl.smooth.continuous.measurable.comp measurable_snd)).add ((mu2.add S.p_meas).mul
      (Finset.measurable_sum _ fun j _ => ((hχ.dcont j).measurable.comp measurable_snd).mul (coord_meas S.u_meas j)))
  set c3 : ℝ≥0∞ := ENNReal.ofReal (3 * M) with hc3
  refine time_int hab mc.aestronglyMeasurable (β := fun s => ENNReal.ofReal M * ENNReal.ofReal B
    + c3 * (((∫⁻ x, ‖u s x‖ₑ ^ 4) ^ (1 / 2 : ℝ) + (∫⁻ x, ‖p s x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) * ENNReal.ofReal B ^ (1 / 2 : ℝ))) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hus : Measurable (u s) := S.u_meas.of_uncurry_left
    have hps : Measurable (p s) := S.p_meas.of_uncurry_left
    have hpt : ∀ x, ‖‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * ∑ j, dw χ j x * u s x j‖ₑ
        ≤ ENNReal.ofReal M * ‖u s x‖ₑ ^ 2 + c3 * (‖u s x‖ₑ ^ 2 * ‖u s x‖ₑ + ‖p s x‖ₑ * ‖u s x‖ₑ) := fun x => by
      have h1 : |∑ j, dw χ j x * u s x j| ≤ 3 * M * ‖u s x‖ := by
        calc |∑ j, dw χ j x * u s x j| ≤ ∑ j : Fin 3, |dw χ j x * u s x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, M * ‖u s x‖ := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul (hM1 j x) (PiLp.norm_apply_le (u s x) j) (abs_nonneg _) hM0
          _ = _ := by rw [Fin.sum_const, nsmul_eq_mul]; push_cast; ring
      have h2 : |‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * ∑ j, dw χ j x * u s x j|
          ≤ M * ‖u s x‖ ^ 2 + 3 * M * (‖u s x‖ ^ 2 * ‖u s x‖ + |p s x| * ‖u s x‖) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          have := mul_le_mul_of_nonneg_left (hM2 x) (show 0 ≤ ‖u s x‖ ^ 2 / 2 by positivity)
          nlinarith [sq_nonneg ‖u s x‖]
        · rw [abs_mul]
          have h3 : |‖u s x‖ ^ 2 / 2 + p s x| ≤ ‖u s x‖ ^ 2 + |p s x| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [abs_of_nonneg (by positivity)]
            linarith [sq_nonneg ‖u s x‖]
          refine (mul_le_mul h3 h1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
          ring
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      have q1 : ENNReal.ofReal |p s x| = ‖p s x‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hM0, ENNReal.ofReal_mul (p := 3 * M) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := ‖u s x‖ ^ 2) (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, q1]
    have hBs := ENNReal.rpow_le_rpow (hB s hs) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have k1 : ∫⁻ x, ‖u s x‖ₑ ^ 2 * ‖u s x‖ₑ ≤ (∫⁻ x, ‖u s x‖ₑ ^ 4) ^ (1 / 2 : ℝ) * ENNReal.ofReal B ^ (1 / 2 : ℝ) :=
      hold2' (hus.enorm.pow_const 2).aemeasurable hus.enorm.aemeasurable (le_of_eq (by simp only [← pow_mul])) hBs
    have k2 : ∫⁻ x, ‖p s x‖ₑ * ‖u s x‖ₑ ≤ (∫⁻ x, ‖p s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal B ^ (1 / 2 : ℝ) :=
      hold2' hps.enorm.aemeasurable hus.enorm.aemeasurable le_rfl hBs
    have m3 : Measurable fun x => ‖u s x‖ₑ ^ 2 * ‖u s x‖ₑ := (hus.enorm.pow_const 2).mul hus.enorm
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left ((hus.enorm.pow_const 2).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m3, add_mul]
    exact add_le_add (mul_le_mul_right (hB s hs) _) (mul_le_mul_right (add_le_add k1 k2) _)
  · have mf : Measurable fun s => (∫⁻ x, ‖u s x‖ₑ ^ 4) ^ (1 / 2 : ℝ) :=
      (Measurable.lintegral_prod_right' (ν := (volume : Measure E3)) (S.u_meas.enorm.pow_const 4)).pow_const _
    have hBt : ENNReal.ofReal B ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ hBt,
      lintegral_add_left mf]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) measure_Icc_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨S.four_fin, S.p_fin⟩) hBt.lt_top)⟩

end SolP

/-- The derivatives of the background on the time cylinder. -/
theorem BgP.pdv_meas {V : ℝ → E3 → E3} {pV : ℝ → E3 → ℝ} {D : ℝ → Fin 3 → E3 → E3} (H : BgP V pV D) {a b : ℝ} (hI : Icc a b ⊆ Ioo 0 1) (j : Fin 3) :
    AEStronglyMeasurable (fun q : ℝ × E3 => pdv (V q.1) j q.2) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure E3)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∫⁻ x, ‖pdv (V s) j x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  have hJ := H.jt.dir (0, ej j)
  have e1 : ∀ s ∈ Icc a b, ∀ x, pdv (V s) j x = fderiv ℝ (Function.uncurry V) (s, x) (0, ej j) := fun s hs x => H.jt.fderiv_slice (hI hs) x (ej j)
  have hms : MeasurableSet (Icc a b ×ˢ (univ : Set E3)) := measurableSet_Icc.prod MeasurableSet.univ
  have hpr : ((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure E3) = ((volume : Measure ℝ).prod (volume : Measure E3)).restrict (Icc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  constructor
  · rw [hpr]
    have h1 := (hJ.smooth.continuousOn.mono (prod_mono hI le_rfl)).aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure E3)) hms
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hms] with q hq using (e1 q.1 hq.1 q.2).symm
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod hJ.compact).exists_bound_of_continuousOn
      (hJ.smooth.continuousOn.mono (prod_mono hI (subset_univ (Metric.closedBall (0 : E3) (1 / 8)))))
    refine ⟨M ^ 2 * (volume (Metric.closedBall (0 : E3) (1 / 8))).toReal, by positivity, fun s hs => ?_⟩
    calc ∫⁻ x, ‖pdv (V s) j x‖ₑ ^ 2 ≤ ∫⁻ x, (Metric.closedBall (0 : E3) (1 / 8)).indicator (fun _ => ENNReal.ofReal (M ^ 2)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : E3) (1 / 8)
          · rw [indicator_of_mem hx, e1 s hs, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM (s, x) ⟨hs, hx⟩) 2)
          · rw [indicator_of_notMem hx, e1 s hs, hJ.zero s (hI hs) x hx]
            simp
      _ = _ := by
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

namespace SolP

variable {a b : ℝ} {u m : ℝ → E3 → E3} {gu : ℝ → Fin 3 → E3 → E3} {p : ℝ → E3 → ℝ} (S : SolP a b u m gu p)
include S

/-- The localized dissipation of the deviation is integrable in time. -/
theorem disW_int (hab : a ≤ b) {χ : E3 → ℝ} (hχ : Wt χ) {V : ℝ → E3 → E3} {pV : ℝ → E3 → ℝ} {D : ℝ → Fin 3 → E3 → E3} (H : BgP V pV D)
    (hI : Icc a b ⊆ Ioo 0 1) : IntervalIntegrable (fun s => ∫ x, χ x * ∑ j, ‖gu s j x - pdv (V s) j x‖ ^ 2) volume a b := by
  obtain ⟨M, hM0, hM, -, -⟩ := hχ.bound
  have hV := fun j => H.pdv_meas hI j
  choose mV C hC0 hC using hV
  have mc : AEStronglyMeasurable (fun q : ℝ × E3 => χ q.2 * ∑ j, ‖gu q.1 j q.2 - pdv (V q.1) j q.2‖ ^ 2)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure E3)) :=
    (hχ.smooth.continuous.comp continuous_snd).aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((S.g_meas j).aestronglyMeasurable.sub (mV j)).norm.pow 2)
  refine time_int hab mc (β := fun s => ENNReal.ofReal M * ∑ j, (2 * (∫⁻ x, ‖gu s j x‖ₑ ^ 2) + 2 * ENNReal.ofReal (C j))) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hm : ∀ j, Measurable fun x => ‖gu s j x‖ₑ ^ 2 := fun j => ((S.g_meas j).comp measurable_prodMk_left).enorm.pow_const 2
    have hm' : ∀ j, Measurable fun x => ‖pdv (V s) j x‖ₑ ^ 2 := fun j =>
      ((contDiff_pd (H.bgf s (hI hs)).smooth (ej j)).continuous.measurable).enorm.pow_const 2
    calc ∫⁻ y, ‖χ y * ∑ j, ‖gu s j y - pdv (V s) j y‖ ^ 2‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal M * ∑ j, (2 * ‖gu s j y‖ₑ ^ 2 + 2 * ‖pdv (V s) j y‖ₑ ^ 2) := lintegral_mono fun y =>
          (weight_enorm hM _ y).trans (mul_le_mul_right (Finset.sum_le_sum fun j _ => by
            have := enorm_add_sq_le' (gu s j y) (-pdv (V s) j y)
            rwa [enorm_neg, ← sub_eq_add_neg] at this) _)
      _ = ENNReal.ofReal M * ∑ j, (2 * (∫⁻ x, ‖gu s j x‖ₑ ^ 2) + 2 * ∫⁻ x, ‖pdv (V s) j x‖ₑ ^ 2) := by
          have m4 : ∀ j, Measurable fun y => 2 * ‖gu s j y‖ₑ ^ 2 + 2 * ‖pdv (V s) j y‖ₑ ^ 2 := fun j => ((hm j).const_mul 2).add ((hm' j).const_mul 2)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => m4 j]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_add_left ((hm j).const_mul 2), lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ _ := by
          refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
          exact add_le_add le_rfl (mul_le_mul_right (hC j s hs) _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hms : ∀ j, Measurable fun s => ∫⁻ x, ‖gu s j x‖ₑ ^ 2 := fun j =>
      Measurable.lintegral_prod_right' (ν := (volume : Measure E3)) ((S.g_meas j).enorm.pow_const 2)
    have h1 := S.g_fin
    rw [lintegral_finsetSum _ fun j _ => hms j] at h1
    have m5 : ∀ j, Measurable fun s => 2 * (∫⁻ x, ‖gu s j x‖ₑ ^ 2) + 2 * ENNReal.ofReal (C j) := fun j => ((hms j).const_mul 2).add measurable_const
    rw [lintegral_finsetSum _ fun j _ => m5 j]
    refine ENNReal.sum_lt_top.2 fun j _ => ?_
    rw [lintegral_add_left ((hms j).const_mul 2), lintegral_const_mul' _ _ (by norm_num), setLIntegral_const]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (ENNReal.sum_lt_top.1 h1 j (Finset.mem_univ j)),
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) measure_Icc_lt_top⟩

end SolP

end NoFeller.Pth
