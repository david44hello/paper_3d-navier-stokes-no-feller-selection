-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockScale
public import NoFeller.Stopped.BBound
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the isometry from `L²(D)` to `L²(ℝ³)` that enlarges by `1/√T`
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- `y ↦ T^{3/4} w(√T y)` for `√T y` in the cell, and `0` elsewhere. -/
noncomputable def zf (D : Dom) (T : ℝ) (w : E3 → E3) (y : E3) : E3 :=
  T ^ (3 / 4 : ℝ) • (cell D).indicator w (√T • y)

theorem lb_sqrt_cube {T : ℝ} (hT : 0 < T) : √T ^ 3 = T ^ (3 / 4 : ℝ) * T ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
  norm_num

theorem zf_lint {T : ℝ} (hT : 0 < T) (w : E3 → E3) :
    ∫⁻ y, ‖zf D T w y‖ₑ ^ 2 = ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol := by
  rw [lb_lintegral_cell (Real.sqrt_pos.2 hT), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [zf, enorm_smul, mul_pow, Real.enorm_of_nonneg (by positivity), sq (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (by positivity), ← lb_sqrt_cube hT]
  congr 1
  by_cases h : √T • y ∈ cell D
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

theorem lb_quasi_smul {k : ℝ} (hk : k ≠ 0) :
    Measure.QuasiMeasurePreserving (fun y : E3 => k • y) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure E3) hk]
  exact Measure.smul_absolutelyContinuous

theorem zf_ae {T : ℝ} (hT : 0 < T) {w w' : E3 → E3} (h : w =ᵐ[D.vol] w') :
    zf D T w =ᵐ[volume] zf D T w' := by
  have h1 : (cell D).indicator w =ᵐ[volume] (cell D).indicator w' := by
    rw [vol_eq] at h
    exact (ae_restrict_iff' (measurableSet_cell D)).1 h |>.mono fun x hx => by
      by_cases h : x ∈ cell D
      · rw [indicator_of_mem h, indicator_of_mem h, hx h]
      · rw [indicator_of_notMem h, indicator_of_notMem h]
  have h2 : ∀ᵐ y : E3, (cell D).indicator w (√T • y) = (cell D).indicator w' (√T • y) :=
    Measure.QuasiMeasurePreserving.ae (lb_quasi_smul (Real.sqrt_pos.2 hT).ne') h1
  filter_upwards [h2] with y hy
  rw [zf, zf, hy]

theorem zf_meas {T : ℝ} (hT : 0 < T) {w : E3 → E3} (h : AEStronglyMeasurable w D.vol) :
    AEStronglyMeasurable (zf D T w) volume := by
  rw [vol_eq] at h
  have h1 : AEStronglyMeasurable (fun y : E3 => (cell D).indicator w (√T • y)) volume :=
    ((aestronglyMeasurable_indicator_iff (measurableSet_cell D)).2 h).comp_quasiMeasurePreserving
      (lb_quasi_smul (Real.sqrt_pos.2 hT).ne')
  exact AEStronglyMeasurable.const_smul h1 (T ^ (3 / 4 : ℝ))

theorem zf_memLp {T : ℝ} (hT : 0 < T) (w : D.L2) : MemLp (zf D T w) 2 volume := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (zf_meas hT (Lp.aestronglyMeasurable w))]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [zf_lint hT, ← enorm_sq_L2]
  exact ENNReal.pow_lt_top enorm_lt_top

/-- The isometry `w ↦ T^{3/4} w(√T ·)`. -/
noncomputable def zL (D : Dom) {T : ℝ} (hT : 0 < T) : D.L2 →ₗᵢ[ℝ] L2Field where
  toFun w := (zf_memLp hT w).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(zf_memLp hT (u + v)).coeFn_toLp, (zf_memLp hT u).coeFn_toLp,
      (zf_memLp hT v).coeFn_toLp, Lp.coeFn_add ((zf_memLp hT u).toLp _) ((zf_memLp hT v).toLp _),
      zf_ae hT (Lp.coeFn_add u v)] with y h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5]
    simp only [zf, indicator_add', Pi.add_apply, smul_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [(zf_memLp hT (c • u)).coeFn_toLp, (zf_memLp hT u).coeFn_toLp,
      Lp.coeFn_smul c ((zf_memLp hT u).toLp _), zf_ae hT (Lp.coeFn_smul c u)] with y h1 h2 h4 h5
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h5]
    simp only [zf, indicator_const_smul_apply, Pi.smul_def, smul_comm c]
  norm_map' w := by
    have h : ‖(zf_memLp hT w).toLp _‖ₑ ^ 2 = ‖w‖ₑ ^ 2 := by
      have h1 : ‖(zf_memLp hT w).toLp _‖ₑ ^ 2
          = ∫⁻ y, ‖((zf_memLp hT w).toLp _ : L2Field) y‖ₑ ^ 2 := enorm_sq_L2 (D := Dom.space) _
      rw [h1, enorm_sq_L2, ← zf_lint hT]
      refine lintegral_congr_ae ?_
      filter_upwards [(zf_memLp hT w).coeFn_toLp] with y hy
      rw [hy]
    have h2 := (ENNReal.pow_right_strictMono two_ne_zero).injective h
    change ‖(zf_memLp hT w).toLp _‖ = ‖w‖
    rw [← toReal_enorm, h2, toReal_enorm]

theorem zL_ae {T : ℝ} (hT : 0 < T) (w : D.L2) : zL D hT w =ᵐ[volume] zf D T w :=
  (zf_memLp hT w).coeFn_toLp

/-- An integral over the domain in enlarged variables. -/
theorem lb_integral_zoom {T : ℝ} (hT : 0 < T) (g : E3 → ℝ) :
    ∫ x, g x ∂D.vol = ∫ y, (cell D).indicator (fun x => √T ^ 3 * g x) (√T • y) := by
  rw [lb_integral_cell (Real.sqrt_pos.2 hT), smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change _ * (cell D).indicator g (√T • y) = (cell D).indicator (fun x => √T ^ 3 * g x) (√T • y)
  by_cases h : √T • y ∈ cell D
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem lb_quarter_mul {T : ℝ} (hT : 0 < T) : T ^ (-(3 / 4) : ℝ) * √T ^ 3 = T ^ (3 / 4 : ℝ) := by
  rw [lb_sqrt_cube hT, ← mul_assoc, ← Real.rpow_add hT]
  norm_num

theorem lb_inv_smul_smul' {T : ℝ} (hT : 0 < T) (y : E3) : (√T)⁻¹ • √T • y = y := by
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hT).ne', one_smul]

/-- The isometry against a function is the field against the reduced function. -/
theorem zL_inner {T : ℝ} (hT : 0 < T) (w : D.L2) (φ : E3 → E3) :
    ∫ y, inner ℝ (zL D hT w y) (φ y)
      = ∫ x, inner ℝ (w x) (csc (T ^ (-(3 / 4) : ℝ)) (√T)⁻¹ φ x) ∂D.vol := by
  rw [lb_integral_zoom hT]
  refine integral_congr_ae ?_
  filter_upwards [zL_ae hT w] with y hy
  rw [hy, zf]
  by_cases h : √T • y ∈ cell D
  · rw [indicator_of_mem h, indicator_of_mem h, csc, lb_inv_smul_smul' hT, inner_smul_left, inner_smul_right,
      ← lb_quarter_mul hT]
    simp only [conj_trivial]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero, inner_zero_left]

end NoFeller.Stp
