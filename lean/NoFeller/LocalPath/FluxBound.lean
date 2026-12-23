-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.FluxSlice
import Mathlib

@[expose] public section

/-!
# The bound of the flux terms at one time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {V w : E3 → E3} {Df : Fin 3 → E3 → E3} {q : E3 → ℝ}

theorem ae_ne_sphere {r : ℝ} (hr : 0 < r) : ∀ᵐ x : E3, ‖x‖ ≠ r := by
  have h : (volume : Measure E3) (Metric.sphere 0 r) = 0 := Measure.addHaar_sphere_of_ne_zero _ _ hr.ne'
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx h1
  exact hx (mem_sphere_zero_iff_norm.2 h1)

/-- The integrand of the flux terms at one point. -/
theorem flux_point {r K : ℝ} (hr : 0 < r) (hK : ∀ x : E3,
    (∀ v, |fderiv ℝ (cutR r) x v| ≤ K / r * ‖v‖) ∧ |lapS (cutR r) x| ≤ K / r ^ 2) (V w : E3 → E3) (g Df : Fin 3 → E3 → E3)
    (q : E3 → ℝ) (x : E3) :
    ‖‖w x‖ ^ 2 / 2 * lapS (cutR r) x + (‖w x‖ ^ 2 / 2 + q x) * fderiv ℝ (cutR r) x (w x)
        + ∑ j, inner ℝ (w x j • V x + V x j • w x + Df j x) (cutR r x • g j x + fderiv ℝ (cutR r) x (ej j) • w x)‖ₑ
      ≤ ENNReal.ofReal (K / r ^ 2) * ‖w x‖ₑ ^ 2 + ENNReal.ofReal (K / r) * (‖w x‖ₑ * ‖w x‖ₑ ^ 2 + ‖q x‖ₑ * ‖w x‖ₑ)
        + ∑ j, (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖Df j x‖ₑ) * (‖g j x‖ₑ + ENNReal.ofReal (K / r) * ‖w x‖ₑ) := by
  have h1 : ∀ v : E3, ‖fderiv ℝ (cutR r) x v‖ₑ ≤ ENNReal.ofReal (K / r) * ‖v‖ₑ := fun v => by
    have h0 : 0 ≤ K / r := by
      have h2 := (abs_nonneg _).trans ((hK x).1 (ej 0))
      have h3 : ‖(ej 0 : E3)‖ = 1 := by simp
      rwa [h3, mul_one] at h2
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul h0]
    exact ENNReal.ofReal_le_ofReal ((hK x).1 v)
  have h2 : ‖lapS (cutR r) x‖ₑ ≤ ENNReal.ofReal (K / r ^ 2) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hK x).2
  have h3 : ‖‖w x‖ ^ 2 / 2‖ₑ ≤ ‖w x‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖w x‖])
  have h4 : ‖cutR r x‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_of_nonneg (cutR_nonneg _ _)]
    exact ENNReal.ofReal_le_one.2 (cutR_le_one _ _)
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [enorm_mul, mul_comm]
    exact mul_le_mul' h2 h3
  · rw [enorm_mul]
    calc ‖‖w x‖ ^ 2 / 2 + q x‖ₑ * ‖fderiv ℝ (cutR r) x (w x)‖ₑ
        ≤ (‖w x‖ₑ ^ 2 + ‖q x‖ₑ) * (ENNReal.ofReal (K / r) * ‖w x‖ₑ) :=
          mul_le_mul' ((enorm_add_le _ _).trans (add_le_add h3 le_rfl)) (h1 _)
      _ = _ := by ring
  · refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (enorm_inner_le_enorm _ _).trans (mul_le_mul' ?_ ?_)
    · refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans ?_) le_rfl)
      rw [enorm_smul, enorm_smul, two_mul]
      refine add_le_add ?_ (mul_le_mul' (coord_enorm_le _ _) le_rfl)
      rw [mul_comm]
      exact mul_le_mul' le_rfl (coord_enorm_le _ _)
    · refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [enorm_smul]
        exact mul_le_of_le_one_left' h4
      · rw [enorm_smul]
        refine mul_le_mul_left ((h1 _).trans (le_of_eq ?_)) _
        have h5 : ‖(ej j : E3)‖ₑ = 1 := by
          rw [← ofReal_norm]
          simp
        rw [h5, mul_one]

theorem flux_point_zero {r : ℝ} (hr : 0 < r) (V w : E3 → E3) (g Df : Fin 3 → E3 → E3) (q : E3 → ℝ) {x : E3} (hx : r < ‖x‖) :
    ‖w x‖ ^ 2 / 2 * lapS (cutR r) x + (‖w x‖ ^ 2 / 2 + q x) * fderiv ℝ (cutR r) x (w x)
        + ∑ j, inner ℝ (w x j • V x + V x j • w x + Df j x) (cutR r x • g j x + fderiv ℝ (cutR r) x (ej j) • w x) = 0 := by
  rw [lapS_cutR_zero hr hx, fderiv_cutR_zero hr hx, cutR_zero hr hx.le]
  simp

theorem hold2' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {a b : ℝ≥0∞} (ha : (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ a)
    (hb : (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ b) : ∫⁻ x, f x * g x ∂μ ≤ a * b :=
  (hold2 hf hg).trans (mul_le_mul' ha hb)

/-- The triangle inequality in `L²`, for lower integrals. -/
theorem mink2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) : (∫⁻ x, (f x + g x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_Lp_add_le (p := 2) hf hg (by norm_num)
  simpa using h

theorem const2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, (c * f x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = c * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simp only [mul_pow]
  rw [lintegral_const_mul'' _ (hf.pow_const 2), sqrt_mul, sqrt_sq']

/-- **The bound of the flux terms at one time.** -/
theorem Slice.flux_le : ∃ C : ℝ≥0, ∀ (V w : E3 → E3) (g Df : Fin 3 → E3 → E3) (q : E3 → ℝ) (r : ℝ), 0 < r → r ≤ 1 / 8 →
    Slice V w Df q → (∀ i, MemLp (g i) 2 (volume : Measure E3)) →
    ‖fluxA (cutR r) V w g Df q‖ₑ ≤ C * (ENNReal.ofReal r⁻¹ ^ 2 * mss r w
      + ENNReal.ofReal r⁻¹ * (mss r w ^ (1 / 2 : ℝ) * fourS r w) + ENNReal.ofReal r⁻¹ * (mss r w ^ (1 / 2 : ℝ) * yS V w Df)
      + ENNReal.ofReal (√r) * (mss r w ^ (1 / 2 : ℝ) * (farS r w + yS V w Df + topS w q))
      + yS V w Df * (∑ j, mss r (g j)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK1, hK⟩ := exists_cutR_bound
  obtain ⟨C, hC⟩ := Slice.press
  have hK0 : 0 ≤ K := by linarith
  set v : ℝ≥0∞ := (volume (Metric.ball (0 : E3) 1)) ^ (1 / 2 : ℝ) with hv
  have hvt : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  set k : ℝ≥0 := Real.toNNReal K with hk
  refine ⟨k + k * (1 + C) + k * C * v.toNNReal + 9 * (1 + k), fun V w g Df q r hr hr' S hg => ?_⟩
  obtain ⟨q₁, Q, hq₁, hn₁, hQ, hqb⟩ := hC V w Df q r hr hr' S
  set B : Set E3 := Metric.ball 0 r with hB
  set μ : Measure E3 := (volume : Measure E3).restrict B with hμ
  set m : ℝ≥0∞ := mss r w with hm
  set κ : ℝ≥0∞ := ENNReal.ofReal (K / r) with hκ
  have hκ' : κ = k * ENNReal.ofReal r⁻¹ := by
    rw [hκ, div_eq_mul_inv, ENNReal.ofReal_mul hK0]
    rfl
  have hκ2 : ENNReal.ofReal (K / r ^ 2) = k * ENNReal.ofReal r⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hK0, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.2 hr.le)]
    rfl
  have hB4 : B ⊆ Metric.ball 0 (1 / 4) := Metric.ball_subset_ball (by linarith)
  -- measurability
  have aw : AEMeasurable (fun x => ‖w x‖ₑ) μ := S.w_mem.aestronglyMeasurable.restrict.enorm
  have aV : AEMeasurable (fun x => ‖V x‖ₑ) μ := (S.V_meas.mono_set hB4).enorm
  have aD : ∀ j, AEMeasurable (fun x => ‖Df j x‖ₑ) μ := fun j => (S.D_mem j).aestronglyMeasurable.restrict.enorm
  have ag : ∀ j, AEMeasurable (fun x => ‖g j x‖ₑ) μ := fun j => (hg j).aestronglyMeasurable.restrict.enorm
  have aq : AEMeasurable (fun x => ‖q₁ x‖ₑ) μ := hq₁.restrict.enorm
  -- the reduction to the ball
  have h1 : ‖fluxA (cutR r) V w g Df q‖ₑ ≤ ∫⁻ x, (ENNReal.ofReal (K / r ^ 2) * ‖w x‖ₑ ^ 2
      + κ * (‖w x‖ₑ * ‖w x‖ₑ ^ 2 + (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ)
      + ∑ j, (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖Df j x‖ₑ) * (‖g j x‖ₑ + κ * ‖w x‖ₑ)) ∂μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [hμ, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hqb, ae_ne_sphere hr] with x h2 h3
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      refine (flux_point hr (hK r hr) V w g Df q x).trans ?_
      gcongr
      exact h2 hx
    · have h4 : r < ‖x‖ := lt_of_le_of_ne (by simpa [hB] using hx) (Ne.symm h3)
      rw [flux_point_zero hr V w g Df q h4, enorm_zero]
      exact zero_le
  refine h1.trans ?_
  have a1 : AEMeasurable (fun x => ENNReal.ofReal (K / r ^ 2) * ‖w x‖ₑ ^ 2) μ := (aw.pow_const 2).const_mul _
  have a2 : AEMeasurable (fun x => ‖w x‖ₑ * ‖w x‖ₑ ^ 2) μ := aw.mul (aw.pow_const 2)
  have a3 : AEMeasurable (fun x => κ * (‖w x‖ₑ * ‖w x‖ₑ ^ 2 + (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ)) μ :=
    (a2.add ((aq.add_const Q).mul aw)).const_mul _
  have a6 : AEMeasurable (fun x => (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ) μ := (aq.add_const Q).mul aw
  have a7 : AEMeasurable (fun x => ‖w x‖ₑ * ‖w x‖ₑ ^ 2 + (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ) μ := a2.add a6
  have a13 : AEMeasurable (fun x => ENNReal.ofReal (K / r ^ 2) * ‖w x‖ₑ ^ 2
      + κ * (‖w x‖ₑ * ‖w x‖ₑ ^ 2 + (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ)) μ := a1.add a3
  have a4 : ∀ j, AEMeasurable (fun x => 2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖Df j x‖ₑ) μ := fun j =>
    ((aV.mul aw).const_mul 2).add (aD j)
  have a5 : ∀ j, AEMeasurable (fun x => ‖g j x‖ₑ + κ * ‖w x‖ₑ) μ := fun j => (ag j).add (aw.const_mul κ)
  have a8 : ∀ j, AEMeasurable (fun x => (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖Df j x‖ₑ) * (‖g j x‖ₑ + κ * ‖w x‖ₑ)) μ :=
    fun j => (a4 j).mul (a5 j)
  rw [lintegral_add_left' a13, lintegral_add_left' a1, lintegral_const_mul'' _ (aw.pow_const 2),
    lintegral_const_mul'' _ a7, lintegral_add_left' a2,
    lintegral_finsetSum' _ fun j _ => a8 j]
  -- the single terms
  have hmw : (∫⁻ x, ‖w x‖ₑ ^ 2 ∂μ) = m := rfl
  have h4w : (∫⁻ x, (‖w x‖ₑ ^ 2) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ fourS r w := by
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have e1 : ∀ x, (‖w x‖ₑ ^ 2) ^ 2 = ‖w x‖ₑ ^ 4 := fun x => by rw [← pow_mul]
    simp only [e1]
    exact lintegral_mono_set (Metric.ball_subset_ball (by linarith))
  have t2 : ∫⁻ x, ‖w x‖ₑ * ‖w x‖ₑ ^ 2 ∂μ ≤ m ^ (1 / 2 : ℝ) * fourS r w := hold2' aw (aw.pow_const 2) le_rfl h4w
  have hvolr : (volume B) ^ (1 / 2 : ℝ) = ENNReal.ofReal (r * √r) * v := by
    rw [hB, Measure.addHaar_ball _ _ hr.le, sqrt_mul]
    congr 1
    have e1 : (r ^ Module.finrank ℝ E3 : ℝ) = (r * √r) ^ 2 := by
      have : Module.finrank ℝ E3 = 3 := by simp
      rw [this, mul_pow, Real.sq_sqrt hr.le]
      ring
    rw [e1, ENNReal.ofReal_pow (by positivity), sqrt_sq']
  have t3 : ∫⁻ x, (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ ∂μ ≤ (C * (yS V w Df + fourS r w) + Q * (ENNReal.ofReal (r * √r) * v)) * m ^ (1 / 2 : ℝ) := by
    refine hold2' (aq.add_const Q) aw ((mink2 aq aemeasurable_const).trans (add_le_add ?_ ?_)) le_rfl
    · refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) hn₁
      exact setLIntegral_le_lintegral _ _
    · rw [lintegral_const, sqrt_mul, sqrt_sq', hμ, Measure.restrict_apply_univ, hvolr]
  have hY1 : (∫⁻ x, (‖V x‖ₑ * ‖w x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ yS V w Df := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_self_add
    simp only [mul_pow]
    exact lintegral_mono_set hB4
  have hY2 : ∀ j, (∫⁻ x, ‖Df j x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ yS V w Df := fun j => by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_add_self
    exact (setLIntegral_le_lintegral _ _).trans
      (Finset.single_le_sum (f := fun j => ∫⁻ x, ‖Df j x‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Gg : ℝ≥0∞ := (∑ j, mss r (g j)) ^ (1 / 2 : ℝ) with hGg
  have t4 : ∀ j, ∫⁻ x, (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖Df j x‖ₑ) * (‖g j x‖ₑ + κ * ‖w x‖ₑ) ∂μ
      ≤ (3 * yS V w Df) * (Gg + κ * m ^ (1 / 2 : ℝ)) := fun j => by
    refine hold2' (a4 j) (a5 j) ?_ ?_
    · refine (mink2 ((aV.mul aw).const_mul 2) (aD j)).trans ?_
      rw [const2 2 (aV.mul aw)]
      calc _ ≤ 2 * yS V w Df + yS V w Df := add_le_add (mul_le_mul_right hY1 _) (hY2 j)
        _ = _ := by ring
    · refine (mink2 (ag j) (aw.const_mul κ)).trans ?_
      rw [const2 κ aw]
      refine add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
      exact Finset.single_le_sum (f := fun j => mss r (g j)) (fun _ _ => zero_le) (Finset.mem_univ j)
  rw [hmw]
  have e5 : κ * (Q * (ENNReal.ofReal (r * √r) * v)) = k * v * ENNReal.ofReal (√r) * Q := by
    have : ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * √r) = ENNReal.ofReal (√r) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [hκ']
    calc _ = k * v * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * √r)) * Q := by ring
      _ = _ := by rw [this]
  set y : ℝ≥0∞ := yS V w Df with hy
  set F : ℝ≥0∞ := fourS r w with hF
  set s : ℝ≥0∞ := m ^ (1 / 2 : ℝ) with hs
  set R1 : ℝ≥0∞ := ENNReal.ofReal r⁻¹ with hR1
  set Rh : ℝ≥0∞ := ENNReal.ofReal (√r) with hRh
  set T : ℝ≥0∞ := farS r w + y + topS w q with hT
  have hvv : ((v.toNNReal : ℝ≥0) : ℝ≥0∞) = v := ENNReal.coe_toNNReal hvt
  calc ENNReal.ofReal (K / r ^ 2) * m + κ * ((∫⁻ x, ‖w x‖ₑ * ‖w x‖ₑ ^ 2 ∂μ) + ∫⁻ x, (‖q₁ x‖ₑ + Q) * ‖w x‖ₑ ∂μ)
        + ∑ j, ∫⁻ x, (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖Df j x‖ₑ) * (‖g j x‖ₑ + κ * ‖w x‖ₑ) ∂μ
      ≤ ENNReal.ofReal (K / r ^ 2) * m + κ * (s * F + (C * (y + F) + Q * (ENNReal.ofReal (r * √r) * v)) * s)
        + ∑ _j : Fin 3, (3 * y) * (Gg + κ * s) := by
          gcongr with j
          · exact t4 j
    _ = k * R1 ^ 2 * m + κ * (s * F + C * (y + F) * s) + κ * (Q * (ENNReal.ofReal (r * √r) * v)) * s
        + 9 * (y * Gg + κ * (s * y)) := by
          rw [hκ2]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
    _ ≤ k * R1 ^ 2 * m + κ * (s * F + C * (y + F) * s) + k * v * Rh * (C * T) * s
        + 9 * (y * Gg + κ * (s * y)) := by
          rw [e5]
          gcongr
    _ = k * (R1 ^ 2 * m) + k * (1 + C) * (R1 * (s * F)) + (k * C + 9 * k) * (R1 * (s * y)) + k * C * v * (Rh * (s * T))
        + 9 * (y * Gg) := by
          rw [hκ']
          ring
    _ ≤ (k + k * (1 + C) + k * C * v + 9 * (1 + k)) * (R1 ^ 2 * m) + (k + k * (1 + C) + k * C * v + 9 * (1 + k)) * (R1 * (s * F))
        + (k + k * (1 + C) + k * C * v + 9 * (1 + k)) * (R1 * (s * y)) + (k + k * (1 + C) + k * C * v + 9 * (1 + k)) * (Rh * (s * T))
        + (k + k * (1 + C) + k * C * v + 9 * (1 + k)) * (y * Gg) := by
          have b0 : ∀ a b c d : ℝ≥0∞, a ≤ a + b + c + d := fun a b c d => by
            rw [add_assoc, add_assoc]
            exact le_self_add
          have b1 : ∀ a b c d : ℝ≥0∞, b ≤ a + b + c + d := fun a b c d => by
            calc b ≤ a + b := le_add_self
              _ ≤ _ := by rw [add_assoc]; exact le_self_add
          have b2 : ∀ a b c d : ℝ≥0∞, c ≤ a + b + c + d := fun a b c d => le_add_self.trans le_self_add
          have b3 : ∀ a b c d : ℝ≥0∞, d ≤ a + b + c + d := fun a b c d => le_add_self
          have b4 : (k * C + 9 * k : ℝ≥0∞) ≤ k + k * (1 + C) + k * C * v + 9 * (1 + k) := by
            calc (k * C + 9 * k : ℝ≥0∞) ≤ k * (1 + C) + 9 * (1 + k) := by
                  gcongr <;> exact le_add_self
              _ ≤ k * (1 + C) + (k * C * v + 9 * (1 + k)) := by gcongr; exact le_add_self
              _ ≤ k + (k * (1 + C) + (k * C * v + 9 * (1 + k))) := le_add_self
              _ = _ := by ring
          have b5 : (9 : ℝ≥0∞) ≤ k + k * (1 + C) + k * C * v + 9 * (1 + k) := by
            refine le_trans ?_ (b3 _ _ _ _)
            exact le_mul_of_one_le_right' le_self_add
          gcongr
          · exact b0 _ _ _ _
          · exact b1 _ _ _ _
          · exact b2 _ _ _ _
    _ = _ := by
          push_cast
          rw [hvv]
          ring

end NoFeller.Pth
