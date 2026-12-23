-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Heat
public import NoFeller.Defs.Chart
import Mathlib

@[expose] public section

/-!
# Gaussian averages of `1/ρ`

`1/ρ ≤ |z₀|^{-1/2} |z₁|^{-1/2}`, so a Gaussian average of `1/ρ` is at most a product of three integrals on the
line, each bounded uniformly in the center.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem integrable_gauss_line {a : ℝ} (ha : 0 < a) (x : ℝ) : Integrable fun u : ℝ => Real.exp (-a * (x - u) ^ 2) := by
  have h := (integrable_exp_neg_mul_sq ha).comp_sub_right x
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only; congr 2; ring

theorem integral_gauss_line (a x : ℝ) : ∫ u : ℝ, Real.exp (-a * (x - u) ^ 2) = √(Real.pi / a) := by
  rw [← integral_gaussian a, ← integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) x]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only; congr 2; ring

/-- The weight near zero. -/
noncomputable def wz (u : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator (fun u => |u| ^ (-(1 / 2) : ℝ)) u

theorem integrable_wz : Integrable wz := by
  have h1 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    simp only [abs_of_pos hu.1]
  have h2 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2) : ℝ)) volume (-1) 0 := by
    have := ((IntervalIntegrable.iff_comp_neg (by simp)).1 h1).symm
    simpa using this
  have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (h2.trans h1)
  exact h3.integrable_indicator measurableSet_Icc

theorem wz_nonneg (u : ℝ) : 0 ≤ wz u := indicator_nonneg (fun u _ => Real.rpow_nonneg (abs_nonneg u) _) u

theorem weight_le {a : ℝ} (ha : 0 < a) (x u : ℝ) :
    Real.exp (-a * (x - u) ^ 2) * |u| ^ (-(1 / 2) : ℝ) ≤ wz u + Real.exp (-a * (x - u) ^ 2) := by
  have h1 : Real.exp (-a * (x - u) ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - u)])
  have h2 : 0 ≤ |u| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg u) _
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [wz, indicator_of_mem hu]
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith [Real.exp_pos (-a * (x - u) ^ 2)]
  · have h3 : 1 ≤ |u| := by
      by_contra hcon
      exact hu ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    have h4 : |u| ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h3 (by norm_num)
    have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-a * (x - u) ^ 2)).le
    linarith [wz_nonneg u]

/-- The factors of the majorant. -/
noncomputable def lf (a : ℝ) (x : E3) (i : Fin 3) (u : ℝ) : ℝ := (if i = 2 then 0 else wz u) + Real.exp (-a * (x i - u) ^ 2)

theorem lf_nonneg (a : ℝ) (x : E3) (i : Fin 3) (u : ℝ) : 0 ≤ lf a x i u := by
  unfold lf; split
  · positivity
  · exact add_nonneg (wz_nonneg u) (Real.exp_pos _).le

theorem lf_int {a : ℝ} (ha : 0 < a) (x : E3) (i : Fin 3) :
    Integrable (lf a x i) ∧ ∫ u, lf a x i u ≤ (∫ u, wz u) + √(Real.pi / a) := by
  have h1 := integrable_gauss_line ha (x i)
  have h0 : 0 ≤ ∫ u, wz u := integral_nonneg wz_nonneg
  by_cases hi : i = 2
  · have e : lf a x i = fun u => Real.exp (-a * (x i - u) ^ 2) := by funext u; simp [lf, hi]
    rw [e]
    exact ⟨h1, by rw [integral_gauss_line]; linarith⟩
  · have e : lf a x i = fun u => wz u + Real.exp (-a * (x i - u) ^ 2) := by funext u; simp [lf, hi]
    rw [e]
    exact ⟨integrable_wz.add h1, by rw [integral_add integrable_wz h1, integral_gauss_line]⟩

/-- **Gaussian averages of `1/ρ` are bounded uniformly in the center.** -/
theorem exists_weight {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E3,
    Integrable (fun z : E3 => Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹) ∧
      ∫ z : E3, Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹ ≤ K := by
  set K1 := (∫ u, wz u) + √(Real.pi / a) with hK1
  have hK : 0 ≤ K1 := add_nonneg (integral_nonneg wz_nonneg) (Real.sqrt_nonneg _)
  refine ⟨K1 ^ 3, by positivity, fun x => ?_⟩
  have mp := PiLp.volume_preserving_ofLp (Fin 3)
  let G : (Fin 3 → ℝ) → ℝ := fun z => ∏ i, lf a x i (z i)
  have iG : Integrable G := Integrable.fintype_prod fun i => (lf_int ha x i).1
  have iG' : Integrable fun z : E3 => G (WithLp.ofLp z) := mp.integrable_comp_of_integrable iG
  have vG : ∫ z : E3, G (WithLp.ofLp z) ≤ K1 ^ 3 := by
    have e1 : ∫ z : E3, G (WithLp.ofLp z) = ∫ z, G z :=
      mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding G
    rw [e1, integral_fintype_prod_volume_eq_prod (fun i u => lf a x i u)]
    have nn : ∀ i, 0 ≤ ∫ u, lf a x i u := fun i => integral_nonneg fun u => lf_nonneg a x i u
    have uu : ∀ i, ∫ u, lf a x i u ≤ K1 := fun i => (lf_int ha x i).2
    rw [Fin.prod_univ_three]
    calc _ ≤ K1 * K1 * K1 := mul_le_mul (mul_le_mul (uu 0) (uu 1) (nn 1) hK) (uu 2) (nn 2) (by positivity)
      _ = _ := by ring
  have ae0 : ∀ i : Fin 3, ∀ᵐ z : E3, z i ≠ 0 := fun i => by
    have h1 : ∀ᵐ z : Fin 3 → ℝ, z i ≠ 0 := Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) i 0
    exact mp.quasiMeasurePreserving.ae h1
  have le : ∀ᵐ z : E3, Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹ ≤ G (WithLp.ofLp z) := by
    filter_upwards [ae0 0, ae0 1] with z h0 h1
    have a0 : 0 < |z 0| := abs_pos.2 h0
    have a1 : 0 < |z 1| := abs_pos.2 h1
    have r1 : (cylRad z)⁻¹ ≤ |z 0| ^ (-(1 / 2) : ℝ) * |z 1| ^ (-(1 / 2) : ℝ) := by
      rw [← Real.mul_rpow a0.le a1.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
      rw [← sq_abs (z 0), ← sq_abs (z 1)]
      nlinarith [sq_nonneg (|z 0| - |z 1|), mul_pos a0 a1]
    have r2 : Real.exp (-a * ‖x - z‖ ^ 2) = ∏ i : Fin 3, Real.exp (-a * (x i - z i) ^ 2) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by simp
    simp only [G, Fin.prod_univ_three] at r2 ⊢
    rw [r2]
    have w0 := weight_le ha (x 0) (z 0)
    have w1 := weight_le ha (x 1) (z 1)
    have l0 : lf a x 0 (z 0) = wz (z 0) + Real.exp (-a * (x 0 - z 0) ^ 2) := by simp [lf]
    have l1 : lf a x 1 (z 1) = wz (z 1) + Real.exp (-a * (x 1 - z 1) ^ 2) := by simp [lf]
    have l2 : lf a x 2 (z 2) = Real.exp (-a * (x 2 - z 2) ^ 2) := by simp [lf]
    rw [← l0] at w0
    rw [← l1] at w1
    change _ ≤ lf a x 0 (z 0) * lf a x 1 (z 1) * lf a x 2 (z 2)
    rw [l2]
    have q0 := Real.rpow_nonneg a0.le (-(1 / 2) : ℝ)
    have q1 := Real.rpow_nonneg a1.le (-(1 / 2) : ℝ)
    calc _ ≤ Real.exp (-a * (x 0 - z 0) ^ 2) * Real.exp (-a * (x 1 - z 1) ^ 2) * Real.exp (-a * (x 2 - z 2) ^ 2)
          * (|z 0| ^ (-(1 / 2) : ℝ) * |z 1| ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = (Real.exp (-a * (x 0 - z 0) ^ 2) * |z 0| ^ (-(1 / 2) : ℝ)) * (Real.exp (-a * (x 1 - z 1) ^ 2) * |z 1| ^ (-(1 / 2) : ℝ))
          * Real.exp (-a * (x 2 - z 2) ^ 2) := by ring
      _ ≤ _ := by
          have := lf_nonneg a x 0 (z 0)
          gcongr
  have mc : Measurable (cylRad : E3 → ℝ) := by unfold cylRad; fun_prop
  have pos : ∀ z : E3, 0 ≤ Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹ := fun z =>
    mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Real.sqrt_nonneg _))
  have ii : Integrable fun z : E3 => Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹ := by
    refine iG'.mono' (Measurable.aestronglyMeasurable ((by fun_prop : Measurable fun z : E3 => Real.exp (-a * ‖x - z‖ ^ 2)).mul mc.inv)) ?_
    filter_upwards [le] with z hz
    rw [Real.norm_of_nonneg (pos z)]; exact hz
  exact ⟨ii, (integral_mono_ae ii iG' le).trans vG⟩

end NoFeller.Ray
