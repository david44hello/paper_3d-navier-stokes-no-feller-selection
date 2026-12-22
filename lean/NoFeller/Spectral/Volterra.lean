-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib

@[expose] public section

/-!
# Volterra equations with the kernel singularity `h^{-1/2}`: weights and Gronwall's inequality
-/

namespace NoFeller.Spectral

open MeasureTheory Set Filter
open scoped Topology

/-! ### The singular weight -/

/-- The exponential rate that turns the kernel `C h^{-1/2}` into a contraction. -/
noncomputable def vRate (C : ℝ) : ℝ := 4 * Real.pi * C ^ 2

theorem vRate_pos {C : ℝ} (hC : 0 < C) : 0 < vRate C := by unfold vRate; positivity

theorem integrableOn_weight {C : ℝ} (hC : 0 < C) :
    IntegrableOn (fun h : ℝ => C * (Real.exp (-(vRate C * h)) * h ^ (-(1 / 2) : ℝ))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := vRate C) (by norm_num) one_pos (vRate_pos hC)
  refine Integrable.const_mul (h.congr_fun (fun x _ => ?_) measurableSet_Ioi) C
  simp only [Real.rpow_one]
  rw [mul_comm, neg_mul]

theorem integral_weight {C : ℝ} (hC : 0 < C) :
    ∫ h in Ioi (0 : ℝ), C * (Real.exp (-(vRate C * h)) * h ^ (-(1 / 2) : ℝ)) = 1 / 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := vRate C) (by norm_num) (vRate_pos hC)
  have e : ∫ h in Ioi (0 : ℝ), C * (Real.exp (-(vRate C * h)) * h ^ (-(1 / 2) : ℝ)) =
      C * ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(vRate C * t)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, mul_comm (Real.exp _)]
  rw [e, h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, vRate]
  have h1 : Real.sqrt (1 / (4 * Real.pi * C ^ 2)) = 1 / (2 * C * Real.sqrt Real.pi) := by
    rw [show 4 * Real.pi * C ^ 2 = (2 * C) ^ 2 * Real.pi by ring, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h1]
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp

theorem weight_nonneg {C : ℝ} (hC : 0 < C) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ C * (Real.exp (-(vRate C * h)) * h ^ (-(1 / 2) : ℝ)) := by
  have := Real.rpow_nonneg hh (-(1 / 2)); positivity

theorem setIntegral_weight_le {C : ℝ} (hC : 0 < C) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ∫ h in s, C * (Real.exp (-(vRate C * h)) * h ^ (-(1 / 2) : ℝ)) ≤ 1 / 2 := by
  refine le_trans ?_ (integral_weight hC).le
  refine setIntegral_mono_set (integrableOn_weight hC) ?_ hs.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  exact weight_nonneg hC (le_of_lt hh)

/-- Reflection of the time interval. -/
theorem setIntegral_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a t : ℝ} (hat : a ≤ t) (f : ℝ → E) :
    ∫ s in Ioo a t, f s = ∫ h in Ioo 0 (t - a), f (t - h) := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t - a) f t
  rw [sub_sub_cancel, sub_zero, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h1
  exact h1.symm

theorem integrableOn_reflect {E : Type*} [NormedAddCommGroup E] {a t : ℝ} {f : ℝ → E} :
    IntegrableOn f (Ioo a t) ↔ IntegrableOn (fun h => f (t - h)) (Ioo 0 (t - a)) := by
  have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).integrableOn_comp_preimage
    (Homeomorph.subLeft t).measurableEmbedding (f := f) (s := Ioo a t)
  rw [← h1]
  have e : (fun x => t - x) ⁻¹' Ioo a t = Ioo 0 (t - a) := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e]; rfl

theorem integrableOn_sing {a t : ℝ} (hat : a ≤ t) (C : ℝ) :
    IntegrableOn (fun s : ℝ => C * (t - s) ^ (-(1 / 2) : ℝ)) (Ioo a t) := by
  rw [integrableOn_reflect]
  simp only [sub_sub_cancel]
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at h1
  exact Integrable.const_mul h1 C

/-! ### The singular Gronwall inequality -/

theorem singular_gronwall {a b C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (h : ∀ t ∈ Icc a b, φ t ≤ M + ∫ s in Ioo a t, C * (t - s) ^ (-(1 / 2) : ℝ) * φ s) :
    ∀ t ∈ Icc a b, φ t ≤ 2 * M * Real.exp (vRate C * (t - a)) := by
  intro t₁ ht₁
  have hab : a ≤ b := ht₁.1.trans ht₁.2
  set ψ : ℝ → ℝ := fun t => Real.exp (-(vRate C * (t - a))) * φ t with hψ
  have hψc : ContinuousOn ψ (Icc a b) := (by fun_prop : Continuous fun t : ℝ => Real.exp (-(vRate C * (t - a)))).continuousOn.mul hφ
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hψc
  have hψ0 : ∀ t ∈ Icc a b, 0 ≤ ψ t := fun t ht => mul_nonneg (Real.exp_pos _).le (h0 t ht)
  have hle : ∀ s ∈ Icc a b, φ s ≤ Real.exp (vRate C * (s - a)) * ψ t₀ := fun s hs => by
    have h1 : ψ s ≤ ψ t₀ := hmax hs
    have h2 : φ s = Real.exp (vRate C * (s - a)) * ψ s := by
      rw [hψ]; simp only; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hsub : ∀ s ∈ Ioo a t₀, s ∈ Icc a b := fun s hs => ⟨hs.1.le, hs.2.le.trans ht₀.2⟩
  have hint2 : IntegrableOn (fun s => ψ t₀ * (Real.exp (vRate C * (t₀ - a)) *
      (C * (Real.exp (-(vRate C * (t₀ - s))) * (t₀ - s) ^ (-(1 / 2) : ℝ))))) (Ioo a t₀) := by
    refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    change IntegrableOn _ _ volume
    rw [integrableOn_reflect]
    simp only [sub_sub_cancel]
    exact (integrableOn_weight hC).mono_set fun h hh => hh.1
  have h1 : ∫ s in Ioo a t₀, C * (t₀ - s) ^ (-(1 / 2) : ℝ) * φ s ≤ ∫ s in Ioo a t₀, ψ t₀ * (Real.exp (vRate C * (t₀ - a)) *
      (C * (Real.exp (-(vRate C * (t₀ - s))) * (t₀ - s) ^ (-(1 / 2) : ℝ)))) := by
    refine integral_mono_of_nonneg ?_ hint2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have := Real.rpow_nonneg (show 0 ≤ t₀ - s by linarith [hs.2]) (-(1 / 2))
      have := h0 s (hsub s hs)
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h3 := Real.rpow_nonneg (show 0 ≤ t₀ - s by linarith [hs.2]) (-(1 / 2))
      calc C * (t₀ - s) ^ (-(1 / 2) : ℝ) * φ s ≤ C * (t₀ - s) ^ (-(1 / 2) : ℝ) * (Real.exp (vRate C * (s - a)) * ψ t₀) :=
            mul_le_mul_of_nonneg_left (hle s (hsub s hs)) (by positivity)
        _ = _ := by
            rw [show vRate C * (s - a) = vRate C * (t₀ - a) + -(vRate C * (t₀ - s)) by ring, Real.exp_add]; ring
  rw [integral_const_mul, integral_const_mul, setIntegral_reflect ht₀.1 (fun s => C * (Real.exp (-(vRate C * (t₀ - s))) *
    (t₀ - s) ^ (-(1 / 2) : ℝ)))] at h1
  simp only [sub_sub_cancel] at h1
  have h4 := setIntegral_weight_le hC (s := Ioo 0 (t₀ - a)) fun h hh => hh.1
  have h5 := h t₀ ht₀
  have h6 : ψ t₀ ≤ M + ψ t₀ * (1 / 2) := by
    have e1 : ψ t₀ = Real.exp (-(vRate C * (t₀ - a))) * φ t₀ := rfl
    have e2 : Real.exp (-(vRate C * (t₀ - a))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (vRate_pos hC).le (by linarith [ht₀.1])))
    have e3 : Real.exp (-(vRate C * (t₀ - a))) * Real.exp (vRate C * (t₀ - a)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ψ t₀ = Real.exp (-(vRate C * (t₀ - a))) * φ t₀ := e1
      _ ≤ Real.exp (-(vRate C * (t₀ - a))) * (M + ψ t₀ * (Real.exp (vRate C * (t₀ - a)) * (1 / 2))) := by
          refine mul_le_mul_of_nonneg_left (h5.trans (add_le_add le_rfl (h1.trans ?_))) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) (hψ0 t₀ ht₀)
      _ = Real.exp (-(vRate C * (t₀ - a))) * M +
          ψ t₀ * (Real.exp (-(vRate C * (t₀ - a))) * Real.exp (vRate C * (t₀ - a))) * (1 / 2) := by ring
      _ ≤ M + ψ t₀ * (1 / 2) := by
          rw [e3, mul_one]; exact add_le_add (mul_le_of_le_one_left hM e2) le_rfl
  have h7 : ψ t₀ ≤ 2 * M := by linarith
  calc φ t₁ ≤ Real.exp (vRate C * (t₁ - a)) * ψ t₀ := hle t₁ ht₁
    _ ≤ Real.exp (vRate C * (t₁ - a)) * (2 * M) := mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = _ := by ring

/-! ### Integrals with values in a closed subspace -/

theorem integral_mem_of_isClosed {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : Submodule ℝ E} (hp : IsClosed (p : Set E)) {f : α → E}
    (hf : ∀ x, f x ∈ p) : ∫ x, f x ∂μ ∈ p := by
  by_cases hi : Integrable f μ
  · have : CompleteSpace p := hp.completeSpace_coe
    set g : α → p := fun x => ⟨f x, hf x⟩ with hg
    have hgi : Integrable g μ := by
      refine ⟨(Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).1 hi.1, ?_⟩
      exact hi.2
    have h1 := p.subtypeL.integral_comp_comm hgi
    have h2 : ∫ x, f x ∂μ = p.subtypeL (∫ x, g x ∂μ) := h1
    rw [h2]; exact (∫ x, g x ∂μ).2
  · rw [integral_undef hi]; exact p.zero_mem

end NoFeller.Spectral
