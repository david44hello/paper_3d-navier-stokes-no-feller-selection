-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Ints
public import NoFeller.Defs.Profile

@[expose] public section

/-!
# The heat evolution of a datum of size `1/|x|`
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

/-- A datum of size `C₀/|x|` with gradient of size `C₁/|x|²`. -/
structure Hom1 (a : E3 → E3) (C₀ C₁ : ℝ) : Prop where
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  smooth : ContDiffOn ℝ 1 a {0}ᶜ
  size : ∀ x, x ≠ 0 → ‖a x‖ ≤ C₀ * ‖x‖⁻¹
  grad : ∀ x, x ≠ 0 → ‖fderiv ℝ a x‖ ≤ C₁ * ‖x‖⁻¹ ^ 2

variable {a : E3 → E3} {C₀ C₁ : ℝ}

theorem Hom1.meas (h : Hom1 a C₀ C₁) : AEStronglyMeasurable a volume := by
  have h1 : AEStronglyMeasurable a (volume.restrict {(0 : E3)}ᶜ) :=
    h.smooth.continuousOn.aestronglyMeasurable (measurableSet_singleton 0).compl
  rwa [restrict_compl_singleton] at h1

/-- The increments of the datum. -/
theorem Hom1.incr (h : Hom1 a C₀ C₁) {y z : E3} (hy : y ≠ 0) (hz : z ≠ 0) :
    ‖a z - a y‖ ≤ 4 * (C₀ + C₁) * (‖z - y‖ * ‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹)) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h0 := h.C₀_nonneg
  have h1 := h.C₁_nonneg
  rcases lt_or_ge ‖z - y‖ (‖y‖ / 2) with hs | hs
  · have hsub : ball y (‖y‖ / 2) ⊆ {(0 : E3)}ᶜ := fun w hw h0 => by
      rw [mem_singleton_iff.1 h0, mem_ball, dist_zero_left] at hw; linarith
    have hd : ∀ w ∈ ball y (‖y‖ / 2), DifferentiableAt ℝ a w := fun w hw =>
      ((h.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hsub hw))).differentiableAt (by simp))
    have hb : ∀ w ∈ ball y (‖y‖ / 2), ‖fderiv ℝ a w‖ ≤ C₁ * (4 * ‖y‖⁻¹ ^ 2) := fun w hw => by
      have hw1 : ‖y‖ / 2 ≤ ‖w‖ := by
        have h2 : ‖y‖ ≤ ‖w‖ + ‖w - y‖ := by
          have := norm_sub_le w (w - y); rwa [sub_sub_cancel] at this
        rw [mem_ball, dist_eq_norm] at hw; linarith
      refine (h.grad w (hsub hw)).trans (mul_le_mul_of_nonneg_left ?_ h1)
      have h3 : ‖w‖⁻¹ ≤ 2 * ‖y‖⁻¹ := by
        have := inv_anti₀ (by positivity) hw1
        rwa [inv_div, div_eq_mul_inv] at this
      calc ‖w‖⁻¹ ^ 2 ≤ (2 * ‖y‖⁻¹) ^ 2 := by gcongr
        _ = 4 * ‖y‖⁻¹ ^ 2 := by ring
    have h4 := (convex_ball y (‖y‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hd hb
      (mem_ball_self (by positivity)) (mem_ball_iff_norm.2 hs)
    refine h4.trans ?_
    have e1 : 0 ≤ C₀ * (‖z - y‖ * ‖y‖⁻¹ ^ 2) := by positivity
    have e2 : 0 ≤ (C₀ + C₁) * (‖z - y‖ * ‖y‖⁻¹ * ‖z‖⁻¹) := by positivity
    nlinarith
  · have h2 : ‖a z - a y‖ ≤ C₀ * (‖y‖⁻¹ + ‖z‖⁻¹) := by
      refine (norm_sub_le _ _).trans ?_
      have := h.size z hz; have := h.size y hy
      linarith
    have h3 : 1 ≤ 2 * (‖z - y‖ * ‖y‖⁻¹) := by
      rw [← mul_assoc, ← div_eq_mul_inv, one_le_div hy']; linarith
    refine h2.trans ?_
    have e1 : 0 ≤ C₀ * (‖y‖⁻¹ + ‖z‖⁻¹) := by positivity
    have e2 : 0 ≤ C₁ * (‖z - y‖ * ‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹)) := by positivity
    have e3 : 0 ≤ C₀ * (‖z - y‖ * ‖y‖⁻¹ * (‖y‖⁻¹ + ‖z‖⁻¹)) := by positivity
    calc C₀ * (‖y‖⁻¹ + ‖z‖⁻¹) = C₀ * (‖y‖⁻¹ + ‖z‖⁻¹) * 1 := (mul_one _).symm
      _ ≤ C₀ * (‖y‖⁻¹ + ‖z‖⁻¹) * (2 * (‖z - y‖ * ‖y‖⁻¹)) := mul_le_mul_of_nonneg_left h3 e1
      _ ≤ _ := by linarith

/-! ### The majorant of the heat kernel -/

/-- `(1 + |w|²)^{-2}`. -/
noncomputable def Pm (w : E3) : ℝ := (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)

theorem Pm_eq (w : E3) : Pm w = ((1 + ‖w‖ ^ 2) ^ 2)⁻¹ := by
  rw [Pm, Real.rpow_neg (by positivity)]; norm_cast

theorem Pm_pos (w : E3) : 0 < Pm w := by unfold Pm; positivity

theorem continuous_Pm : Continuous Pm :=
  (by fun_prop : Continuous fun w : E3 => 1 + ‖w‖ ^ 2).rpow_const fun w => Or.inl (by positivity)

theorem integrable_Pm : Integrable Pm := integrable_one_weight (by norm_num)

theorem Pm_le_one (w : E3) : Pm w ≤ 1 := by
  rw [Pm_eq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖w‖]))

/-- The heat kernel with a polynomial weight. -/
theorem exists_Gk_Pm : ∃ C, 0 < C ∧ ∀ w : E3, (1 + ‖w‖) ^ 2 * Gk 1 w ≤ C * Pm w := by
  have hc := cW_pos
  -- `(1+r)^2 (1+r^2)^2 e^{-r²/4}` is bounded
  have hb : ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ 2 * (1 + r ^ 2) ^ 2 * Real.exp (-r ^ 2 / 4) ≤ M := by
    have h1 : ∀ x : ℝ, 0 ≤ x → x ^ 3 * Real.exp (-x) ≤ 6 := fun x hx => by
      have := Real.pow_div_factorial_le_exp x hx 3
      have h2 : x ^ 3 ≤ 6 * Real.exp x := by
        rw [div_le_iff₀ (by positivity)] at this
        norm_num [Nat.factorial] at this; linarith
      rw [Real.exp_neg]
      calc x ^ 3 * (Real.exp x)⁻¹ ≤ 6 * Real.exp x * (Real.exp x)⁻¹ := by gcongr
        _ = 6 := by field_simp
    refine ⟨2 * 4 ^ 3 * 6 * Real.exp (1 / 4), fun r hr => ?_⟩
    have h2 := h1 ((1 + r ^ 2) / 4) (by positivity)
    have h3 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (1 - r)]
    have h4 : Real.exp (-r ^ 2 / 4) = Real.exp (1 / 4) * Real.exp (-((1 + r ^ 2) / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + r) ^ 2 * (1 + r ^ 2) ^ 2 * Real.exp (-r ^ 2 / 4)
        ≤ 2 * (1 + r ^ 2) * (1 + r ^ 2) ^ 2 * Real.exp (-r ^ 2 / 4) := by gcongr
      _ = 2 * 4 ^ 3 * (((1 + r ^ 2) / 4) ^ 3 * Real.exp (-((1 + r ^ 2) / 4)))
          * Real.exp (1 / 4) := by rw [h4]; ring
      _ ≤ 2 * 4 ^ 3 * 6 * Real.exp (1 / 4) := by gcongr
  obtain ⟨M, hM⟩ := hb
  refine ⟨cW / 2 * (|M| + 1), by positivity, fun w => ?_⟩
  have h := (hM ‖w‖ (norm_nonneg w)).trans ((le_abs_self M).trans (by linarith : |M| ≤ |M| + 1))
  rw [Pm_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + ‖w‖) ^ 2 * Gk 1 w * (1 + ‖w‖ ^ 2) ^ 2
      = cW / 2 * ((1 + ‖w‖) ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-‖w‖ ^ 2 / 4)) := by
        rw [Gk, show -(1 ^ 2 * ‖w‖ ^ 2) / 4 = -‖w‖ ^ 2 / 4 by ring]; ring
    _ ≤ cW / 2 * (|M| + 1) := by gcongr

theorem intOn_inv_norm (r : ℝ) : IntegrableOn (fun z : E3 => ‖z‖⁻¹) (closedBall 0 r) := by
  refine ((intOn_inv_sq r).add (integrableOn_const (C := (1 : ℝ))
    (isCompact_closedBall (0 : E3) r).measure_lt_top.ne)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  nlinarith [sq_nonneg (‖z‖⁻¹ - 1), norm_nonneg z, inv_nonneg.2 (norm_nonneg z)]

/-- The integral of `1/|z|` over the unit ball. -/
noncomputable def cN : ℝ := ∫ z in closedBall (0 : E3) 1, ‖z‖⁻¹

theorem cN_nonneg : 0 ≤ cN := integral_nonneg fun z => by positivity

theorem integral_inv_norm {r : ℝ} (hr : 0 < r) :
    ∫ z in closedBall (0 : E3) r, ‖z‖⁻¹ = cN * r ^ 2 := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) (fun z : E3 => ‖z‖⁻¹)
    (closedBall 0 1) hr
  rw [smul_unitClosedBall_of_nonneg hr.le, finrank_euclideanSpace_fin, smul_eq_mul] at h
  simp only [norm_smul, Real.norm_of_nonneg hr.le, mul_inv] at h
  rw [integral_const_mul] at h
  rw [cN]
  field_simp at h ⊢
  linarith

/-- The majorant applied to `1/|z|`. -/
theorem exists_Pm_inv : ∃ C, 0 < C ∧ ∀ y : E3,
    Integrable (fun z => Pm (y - z) * ‖z‖⁻¹) ∧
      ∫ z, Pm (y - z) * ‖z‖⁻¹ ≤ C * (1 + ‖y‖)⁻¹ := by
  have hP : 0 ≤ ∫ w, Pm w := integral_nonneg fun w => (Pm_pos w).le
  have hN := cN_nonneg
  refine ⟨4 * (∫ w, Pm w) + 64 * cN + 1, by positivity, fun y => ?_⟩
  set r := (1 + ‖y‖) / 4 with hr
  have hy := norm_nonneg y
  have hr0 : 0 < r := by positivity
  have iP : Integrable fun z => Pm (y - z) := integrable_Pm.comp_sub_left y
  have near : ∀ z ∈ closedBall (0 : E3) r, Pm (y - z) ≤ 64 * ((1 + ‖y‖) ^ 3)⁻¹ := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rcases le_total ‖y‖ 1 with h1 | h1
    · refine (Pm_le_one _).trans ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      calc (1 + ‖y‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
        _ ≤ 64 := by norm_num
    · have h2 : r ≤ ‖y - z‖ := by
        have := norm_sub_norm_le y z
        rw [hr] at hz ⊢; linarith
      have h3 : r ^ 3 ≤ (1 + ‖y - z‖ ^ 2) ^ 2 := by
        have h4 : r ^ 3 ≤ ‖y - z‖ ^ 3 := by gcongr
        nlinarith [norm_nonneg (y - z), sq_nonneg (‖y - z‖ ^ 2 - ‖y - z‖), sq_nonneg ‖y - z‖,
          sq_nonneg (‖y - z‖ - 1), mul_nonneg (norm_nonneg (y - z)) (sq_nonneg (‖y - z‖ - 1))]
      rw [Pm_eq]
      calc ((1 + ‖y - z‖ ^ 2) ^ 2)⁻¹ ≤ (r ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
        _ = 64 * ((1 + ‖y‖) ^ 3)⁻¹ := by rw [hr, div_pow, inv_div]; norm_num [div_eq_mul_inv]
  set F : E3 → ℝ := fun z => r⁻¹ * Pm (y - z)
    + (closedBall (0 : E3) r).indicator (fun z => 64 * ((1 + ‖y‖) ^ 3)⁻¹ * ‖z‖⁻¹) z with hF
  have hle : ∀ z, Pm (y - z) * ‖z‖⁻¹ ≤ F z := by
    intro z
    have hp := (Pm_pos (y - z)).le
    by_cases hz : z ∈ closedBall (0 : E3) r
    · simp only [hF, indicator_of_mem hz]
      have := mul_le_mul_of_nonneg_right (near z hz) (inv_nonneg.2 (norm_nonneg z))
      have : 0 ≤ r⁻¹ * Pm (y - z) := by positivity
      linarith
    · simp only [hF, indicator_of_notMem hz, add_zero]
      rw [mem_closedBall_zero_iff, not_le] at hz
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr0 hz.le) hp
  have i1 : IntegrableOn (fun z : E3 => 64 * ((1 + ‖y‖) ^ 3)⁻¹ * ‖z‖⁻¹) (closedBall 0 r) :=
    (intOn_inv_norm r).const_mul _
  have i2 : Integrable F := (iP.const_mul _).add
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2 i1)
  have hm : AEStronglyMeasurable (fun z => Pm (y - z) * ‖z‖⁻¹) volume :=
    ((continuous_Pm.comp (by fun_prop)).measurable.mul (by fun_prop)).aestronglyMeasurable
  have h0 : ∀ z, 0 ≤ Pm (y - z) * ‖z‖⁻¹ := fun z =>
    mul_nonneg (Pm_pos _).le (inv_nonneg.2 (norm_nonneg z))
  refine ⟨i2.mono' hm (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (h0 z)]; exact hle z), ?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall h0) i2 (Eventually.of_forall hle)).trans ?_
  rw [hF, integral_add (iP.const_mul _)
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2 i1), integral_const_mul,
    integral_indicator isClosed_closedBall.measurableSet, integral_const_mul, integral_inv_norm hr0,
    integral_sub_left_eq_self (fun z => Pm z) volume y]
  have h5 : 0 < 1 + ‖y‖ := by positivity
  have e1 : r⁻¹ = 4 * (1 + ‖y‖)⁻¹ := by rw [hr, inv_div, div_eq_mul_inv]
  have e2 : 64 * ((1 + ‖y‖) ^ 3)⁻¹ * (cN * r ^ 2) = 4 * cN * (1 + ‖y‖)⁻¹ := by
    rw [hr]; field_simp; ring
  rw [e1, e2]
  have h6 : 0 < (1 + ‖y‖)⁻¹ := inv_pos.2 h5
  nlinarith [mul_nonneg hN h6.le]

end NoFeller.Cut
