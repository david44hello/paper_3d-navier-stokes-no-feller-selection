-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.NearBd
public import NoFeller.Stopped.KeyBoundEnd
public import NoFeller.Stopped.StopEnergyVb
import Mathlib

@[expose] public section

/-!
# Bounds in time for the background and the tensor
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ}

open Classical in
/-- The background in `H`, zero for the times outside `(0, 1]`. -/
noncomputable def VH' (b s : ℝ) : D.H := if s ∈ Ioc (0 : ℝ) 1 then F.VH b s else 0

theorem VH'_eq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : VH' F b s = F.VH b s := ite_eq_left hs

theorem VH'_meas (hb : b ∈ Icc (0 : ℝ) 1) : Measurable (VH' F b) := by
  have h1 := continuousOn_VH F hb
  classical
  have h2 : VH' F b = (Ioc (0 : ℝ) 1).piecewise (F.VH b) fun _ => 0 := by
    funext s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ hs, VH'_eq F hs]
    · rw [piecewise_eq_of_notMem _ _ _ hs]
      exact ite_eq_right hs
  rw [h2]
  exact h1.measurable_piecewise continuousOn_const measurableSet_Ioc

theorem VH_Vc {s : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) : (F.VH b s).1 =ᵐ[D.vol] Vc F b s := by
  rw [Vc_eq F b hs]
  exact F.VH_eq b hb s hs

/-- The gradient of the background at one time. -/
theorem pdv_lint (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∑ j, ∫⁻ x, ‖pdv (F.V b s) j x‖ₑ ^ 2 ≤ ENNReal.ofReal (3 * F.C ^ 2 * s ^ ((1 / 2 : ℝ) - 1)) := by
  have h1 := F.gradient b hb s hs
  have hC := C_nonneg F
  have hc : Continuous (fderiv ℝ (F.V b s)) := (V_contDiff F hb hs).continuous_fderiv (by simp)
  have h2 : ∫⁻ x, ‖fderiv ℝ (F.V b s) x‖ₑ ^ 2 ≤ ENNReal.ofReal (F.C ^ 2 * s ^ ((1 / 2 : ℝ) - 1)) := by
    rw [← lint_sq hc.aestronglyMeasurable]
    refine (pow_le_pow_left₀ zero_le h1 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (mul_nonneg hC (Real.rpow_nonneg hs.1.le _)), mul_pow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs.1.le]
    norm_num
  have h3 : ∀ j : Fin 3, ∫⁻ x, ‖pdv (F.V b s) j x‖ₑ ^ 2 ≤ ∫⁻ x, ‖fderiv ℝ (F.V b s) x‖ₑ ^ 2 := fun j => by
    refine lintegral_mono fun x => pow_le_pow_left₀ zero_le ?_ 2
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [ej_norm, mul_one]
  calc ∑ j, ∫⁻ x, ‖pdv (F.V b s) j x‖ₑ ^ 2 ≤ ∑ _j : Fin 3, ENNReal.ofReal (F.C ^ 2 * s ^ ((1 / 2 : ℝ) - 1)) := Finset.sum_le_sum fun j _ => (h3 j).trans h2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num

theorem dissip_VH (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    D.dissip (F.VH b s) ≤ ENNReal.ofReal (3 * F.C ^ 2 * s ^ ((1 / 2 : ℝ) - 1)) := by
  rw [dissip_eq (weakGrad_VH (F := F) hρ' hb hs)]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (pdv_lint F hb hs)
  rw [enorm_sq_L2]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_mono' (vol_le D) le_rfl)
  filter_upwards [tL_ae (isTest_fderiv (vb_solTest F hρ' hb hs).1 (ej j)), ae_mem_cell D] with x hx hc
  rw [hx, vb, fderiv_ext (V_tsupport F hρ' hb hs) hc]
  rfl

theorem half_time {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (C : ℝ) (hC : 0 ≤ C) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (C * s ^ ((1 / 2 : ℝ) - 1)) ≤ ENNReal.ofReal (2 * C) := by
  have h1 : ∀ s : ℝ, ENNReal.ofReal (C * s ^ ((1 / 2 : ℝ) - 1)) = ENNReal.ofReal C * ENNReal.ofReal (s ^ ((1 / 2 : ℝ) - 1)) := fun s => ENNReal.ofReal_mul hC
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time_pow (by norm_num) ht, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht ht1 (by norm_num)
  nlinarith

/-- The dissipation of a difference. -/
theorem dissip_sub_le (u v : D.H) : D.dissip (u - v) ≤ 2 * D.dissip u + 2 * D.dissip v := by
  by_cases hu : D.dissip u < ⊤
  · by_cases hv : D.dissip v < ⊤
    · obtain ⟨G, hG, e1⟩ := exists_weakGrad hu
      obtain ⟨H, hH, e2⟩ := exists_weakGrad hv
      have h1 : D.IsWeakGrad (u - v).1 fun j => G j - H j := weakGrad_sub hG hH
      rw [dissip_eq h1, e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := enorm_add_sq_le' (G j) (-H j)
      rwa [enorm_neg, ← sub_eq_add_neg] at this
    · rw [not_lt, top_le_iff] at hv
      rw [hv]
      simp
  · rw [not_lt, top_le_iff] at hu
    rw [hu]
    simp

/-- The time integral of the tensor. -/
theorem defect_time (h0 : 0 < lam) (h8 : lam < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1) :
    ∫⁻ s in Ioo ε t, ∑ j, ‖F.defect b s j‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * F.C * t ^ (1 / 2 + 4 * lam)) := by
  have ht0 : 0 < t := hε.trans_le hεt
  have hC := C_nonneg F
  have hsub : Ioo ε t ⊆ Ioc 0 t := fun s hs => ⟨hε.trans hs.1, hs.2.le⟩
  refine le_trans (lintegral_mono_set hsub) ((F.defect_bound b hb t ⟨ht0, ht1⟩).trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : t ≤ t ^ (1 / 2 + 4 * lam) := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
  nlinarith

theorem defect_time1 (h0 : 0 < lam) (h8 : lam < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1) :
    ∫⁻ s in Ioo ε t, ∑ j, ‖F.defect b s j‖ₑ ≤ ENNReal.ofReal (√(6 * F.C) * t ^ (1 / 4 : ℝ)) := by
  have ht0 : 0 < t := hε.trans_le hεt
  have hC := C_nonneg F
  have hsub : Ioo ε t ⊆ Ioc 0 1 := fun s hs => ⟨hε.trans hs.1, hs.2.le.trans ht1⟩
  have hm : ∀ j, AEMeasurable (fun s => ‖F.defect b s j‖ₑ) ((volume : Measure ℝ).restrict (Ioo ε t)) := fun j =>
    ((F.defect_meas b hb j).mono_measure (Measure.restrict_mono hsub le_rfl)).enorm
  have h2 := defect_time F h0 h8 hb hε hεt ht1
  have h3 : ∫⁻ s in Ioo ε t, (∑ j, ‖F.defect b s j‖ₑ) ^ 2 ≤ ENNReal.ofReal (√(6 * F.C) ^ 2) := by
    refine (lintegral_mono fun s => sum_sq_le3 _).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_right h2 _).trans ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : t ^ (1 / 2 + 4 * lam) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
    nlinarith
  have h4 := hold2' (μ := (volume : Measure ℝ).restrict (Ioo ε t)) (f := fun s => ∑ j, ‖F.defect b s j‖ₑ) (g := fun _ => 1)
    (Finset.aemeasurable_fun_sum _ fun j _ => hm j) aemeasurable_const (a := ENNReal.ofReal √(6 * F.C)) (b := ENNReal.ofReal (t ^ (1 / 4 : ℝ)))
    ((ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq (half_pow_aux (Real.sqrt_nonneg _) rfl))) (by
      simp only [one_pow, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [ofReal_rpow' (by linarith) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (t - ε) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num))
  simp only [mul_one] at h4
  rwa [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end NoFeller.Pth
