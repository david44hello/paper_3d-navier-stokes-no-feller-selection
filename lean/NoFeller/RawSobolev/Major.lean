-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Chart

@[expose] public section

/-!
# A majorant in `L^p`

The product of the functions `(1 + |y_i|)⁻¹` is in `L^p(ℝ³)` for `p = 11/4`, and the axis is a null set.
-/

namespace NoFeller.RawSob

open MeasureTheory Set Filter
open scoped ENNReal

/-- The majorant. -/
noncomputable def maj (y : E3) : ℝ := ∏ i, (1 + ‖y i‖) ^ (-1 : ℝ)

theorem maj_nonneg (y : E3) : 0 ≤ maj y := Finset.prod_nonneg fun _ _ => by positivity

theorem continuous_maj : Continuous maj := by
  unfold maj
  refine continuous_finsetProd _ fun i _ => ?_
  refine Continuous.rpow_const (by fun_prop) fun y => Or.inl ?_
  positivity

theorem pX_toReal : pX.toReal = 11 / 4 := ENNReal.toReal_ofReal (by norm_num)
theorem pX_ne_zero : pX ≠ 0 := by simp [pX]
theorem pX_ne_top : pX ≠ ∞ := ENNReal.ofReal_ne_top

theorem memLp_maj : MemLp maj pX volume := by
  rw [← integrable_norm_rpow_iff continuous_maj.aestronglyMeasurable pX_ne_zero pX_ne_top]
  have h1 : Integrable fun t : ℝ => (1 + ‖t‖) ^ (-(11 / 4) : ℝ) :=
    integrable_one_add_norm (by simp; norm_num)
  have h2 : Integrable fun z : Fin 3 → ℝ => ∏ i, (1 + ‖z i‖) ^ (-(11 / 4) : ℝ) :=
    Integrable.fintype_prod (f := fun _ t => (1 + ‖t‖) ^ (-(11 / 4) : ℝ)) fun _ => h1
  have h3 := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable h2
  refine h3.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp]
  rw [Real.norm_of_nonneg (maj_nonneg y), pX_toReal, maj,
    ← Real.finsetProd_rpow _ _ fun i _ => by positivity]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (by positivity)]
  norm_num

theorem ae_coord_ne (i : Fin 3) : ∀ᵐ y : E3, y i ≠ 0 := by
  have h : volume ((LinearMap.ker (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).toLinearMap : Set E3)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have : EuclideanSpace.single i (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).toLinearMap := by rw [htop]; trivial
    simp at this
  rw [ae_iff]
  convert h using 2
  ext y; simp

theorem cylRad_ne_of_coord {y : E3} (h : y 0 ≠ 0 ∨ y 1 ≠ 0) : cylRad y ≠ 0 := by
  refine (Real.sqrt_pos.2 ?_).ne'
  rcases h with h | h <;> positivity

theorem ae_off_axis : ∀ᵐ y : E3, cylRad y ≠ 0 := by
  filter_upwards [ae_coord_ne 0] with y hy using cylRad_ne_of_coord (Or.inl hy)

/-- A field below a multiple of the majorant off the axis has a norm bounded by that multiple. -/
theorem eLpNorm_le_of_maj {f : E3 → E3} {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ y, cylRad y ≠ 0 → ‖f y‖ ≤ C * maj y) :
    eLpNorm f pX volume ≤ ENNReal.ofReal (C * (eLpNorm maj pX volume).toReal) := by
  have h1 : ∀ᵐ y : E3, ‖f y‖ ≤ |C| * ‖maj y‖ := by
    filter_upwards [ae_off_axis] with y hy
    rw [Real.norm_of_nonneg (maj_nonneg y)]
    exact (h y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (maj_nonneg y))
  have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h1 pX
  by_cases hC : 0 ≤ C
  · rw [abs_of_nonneg hC] at h2
    rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal memLp_maj.ne]
  · have hz : ∀ᵐ y : E3, f y = 0 := by
      filter_upwards [ae_off_axis] with y hy
      have := (h y hy).trans (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hC).le (maj_nonneg y))
      exact norm_le_zero_iff.1 this
    have : eLpNorm f pX volume = 0 := by
      rw [eLpNorm_congr_ae (g := fun _ => (0 : E3)) hz]; simp
    rw [this]; exact bot_le

end NoFeller.RawSob
