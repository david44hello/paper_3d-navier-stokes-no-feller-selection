-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.ApproxTests
public import NavierStokesPrevalence.Analysis.Recovery
public import NavierStokesPrevalence.Analysis.ForcedHeat.Tests
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

/-!
# Section 6: a solenoidal field with `w = Δw` tested on solenoidal fields is zero

On `ℝ³` through the uniqueness for the heat equation, on the torus through Fourier series.
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ## The whole space -/

theorem inner_L2_test {ζ : ℝ × E3 → E3} (hζ : ForcedHeat.IsTest ζ) (w : L2Field) (s : ℝ) :
    inner ℝ w (ForcedHeat.slice ζ s) = ∫ y, inner ℝ (w y) (ζ (s, y)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ForcedHeat.slice_ae hζ s] with y hy
  rw [hy]

theorem integrable_inner_space (w : L2Field) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    Integrable (fun y => (inner ℝ (w y) (φ y) : ℝ)) (volume : Measure E3) :=
  integrable_inner_test (D := .space) w (isTest_space_vec.2 hφ)

/-- `e^s w` solves the heat equation when `w = Δw`. -/
theorem heat_exp (w : L2Field)
    (h : ∀ φ : E3 → E3, IsSmoothCompactSolenoidal φ →
      ∫ y, (inner ℝ (w y) (lap3 φ y) : ℝ) = ∫ y, (inner ℝ (w y) (φ y) : ℝ))
    {η : ℝ × E3 → E3} (hη : ForcedHeat.IsTest η)
    (hs : tsupport η ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3))
    (hd : ∀ s : ℝ, ∀ y : E3, divVec (fun x => η (s, x)) y = 0) :
    ∫ s in Ioo (0 : ℝ) 1, ∫ y : E3, (inner ℝ (Real.exp s • w y)
      (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) : ℝ) = 0 := by
  have h1 : ∀ s, ∫ y : E3, (inner ℝ (Real.exp s • w y)
      (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) : ℝ)
      = Real.exp s * inner ℝ w (ForcedHeat.slice η s)
        + Real.exp s * inner ℝ w (ForcedHeat.slice (ForcedHeat.dt η) s) := by
    intro s
    have hv := hη.isSmoothCompactVec s
    have hl : IsSmoothCompactVec (lap3 fun x => η (s, x)) :=
      isTest_space_vec.1 (isTest_lap3 (isTest_space_vec.2 hv))
    rw [inner_L2_test hη, inner_L2_test hη.dt, ← h _ ⟨hv, hd s⟩, ← mul_add,
      ← integral_add (integrable_inner_space w hl)
        (integrable_inner_space w (hη.dt.isSmoothCompactVec s)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [ForcedHeat.timeDerivVec_eq hη, laplacianVec_eq_lap3 hv.1, real_inner_smul_left,
      inner_add_right, add_comm (inner ℝ (w y) (ForcedHeat.dt η (s, y)))]
  have h2 : ∀ s : ℝ, HasDerivAt (fun s => Real.exp s * inner ℝ w (ForcedHeat.slice η s))
      (Real.exp s * inner ℝ w (ForcedHeat.slice η s)
        + Real.exp s * inner ℝ w (ForcedHeat.slice (ForcedHeat.dt η) s)) s := fun s =>
    (Real.hasDerivAt_exp s).mul
      ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s (ForcedHeat.hasDerivAt_slice hη s))
  have hc : Continuous fun s => Real.exp s * inner ℝ w (ForcedHeat.slice η s)
        + Real.exp s * inner ℝ w (ForcedHeat.slice (ForcedHeat.dt η) s) :=
    (Real.continuous_exp.mul (continuous_const.inner (ForcedHeat.continuous_slice hη))).add
      (Real.continuous_exp.mul (continuous_const.inner (ForcedHeat.continuous_slice hη.dt)))
  have h0 : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → ForcedHeat.slice η s = 0 := fun s hs' =>
    ForcedHeat.slice_eq_zero hη fun x => by
      by_contra hx
      exact hs' (hs (subset_tsupport _ hx)).1
  simp only [h1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s) (hc.intervalIntegrable _ _),
    h0 0 (by simp), h0 1 (by simp)]
  simp

/-- A solenoidal field on `ℝ³` with `w = Δw` is zero. -/
theorem helmholtz_space (w : L2Field) (hw : IsWeaklyDivFree w)
    (h : ∀ φ : E3 → E3, IsSmoothCompactSolenoidal φ →
      ∫ y, (inner ℝ (w y) (lap3 φ y) : ℝ) = ∫ y, (inner ℝ (w y) (φ y) : ℝ)) : w = 0 := by
  obtain ⟨C, -, hC⟩ := exists_forced_heat_liouville
  have hint : Integrable (fun y => ‖w y‖ ^ 2) (volume : Measure E3) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hnorm : ∫ y, ‖w y‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  obtain ⟨zH, gradZ, -, -, h1, -, -, h2⟩ := hC 0 1 (1 / 2) (Real.exp 1 * ‖w‖) (fun _ _ _ _ => 0)
    (fun s y => Real.exp s • w y) ⟨w, hw⟩ le_rfl one_pos le_rfl (by norm_num) (by norm_num)
    (by positivity) (fun _ _ => MemLp.zero')
    ⟨fun s _ R _ => ((Lp.memLp w).const_smul (Real.exp s)).restrict _,
      fun s _ φ hφ => by
        simp only [real_inner_smul_left]
        rw [integral_const_mul, hw φ hφ, mul_zero],
      fun η hη hηc hηs hηd => by
        have h3 := heat_exp w h ⟨hη, hηc⟩ hηs hηd
        simp only [zero_mul, Finset.sum_const_zero, sub_zero, integral_neg]
        rw [h3, neg_zero]⟩
    (fun s hs R hR => by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
      rw [integral_const_mul]
      have h3 : ∫ y in Metric.ball (0 : E3) R, ‖w y‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← hnorm]
        exact setIntegral_le_integral hint (Eventually.of_forall fun y => by positivity)
      have h4 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.2 hs.2
      have h5 : 1 ≤ (1 + R ^ (1 / 2 : ℝ)) ^ 2 :=
        one_le_pow₀ (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))
      calc Real.exp s ^ 2 * ∫ y in Metric.ball (0 : E3) R, ‖w y‖ ^ 2
          ≤ Real.exp 1 ^ 2 * ‖w‖ ^ 2 := by gcongr
        _ ≤ Real.exp 1 ^ 2 * ‖w‖ ^ 2 * (1 + R ^ (1 / 2 : ℝ)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) h5)
    (fun η _ => by
      simp only [real_inner_smul_left, integral_const_mul, Real.exp_zero, one_mul, and_true]
      exact (Real.continuous_exp.mul continuous_const).continuousOn)
  have h3 := h2 1 ⟨zero_le_one, le_rfl⟩
  have h4 : (zH 1).1 = Real.exp 1 • w := by
    refine Lp.ext ?_
    filter_upwards [h1 1 ⟨zero_le_one, le_rfl⟩, Lp.coeFn_smul (Real.exp 1) w] with y h5 h6
    rw [h5, h6, Pi.smul_apply]
  have h5 : ‖zH 1‖ = Real.exp 1 * ‖w‖ := by
    rw [← Submodule.norm_coe, h4, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
  have h6 : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, ∫ y : E3, gradNormSq gradZ r y :=
    integral_nonneg fun r => integral_nonneg fun y => by
      unfold gradNormSq
      positivity
  have h7 : ∫ r in Ioo (0 : ℝ) 1, ∫ y : E3, tensorNormSq (fun _ _ => (0 : ℝ)) = 0 := by
    simp [tensorNormSq]
  have h8 : ‖(⟨w, hw⟩ : EnergySpace)‖ = ‖w‖ := rfl
  rw [h7, h5, h8, mul_zero, add_zero] at h3
  have h9 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10 : ‖w‖ ^ 2 ≤ 0 := by
    have h11 : (2 * ‖w‖) ^ 2 ≤ (Real.exp 1 * ‖w‖) ^ 2 := by gcongr
    nlinarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h10 (sq_nonneg _)))

end NoFeller.Stp
