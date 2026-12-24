-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Back
import Mathlib

@[expose] public section

/-!
# The heat evolution of the datum minus the cut off datum is a continuous curve in `L²`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### The Gaussian measure -/

/-- The density of the heat kernel at time one. -/
noncomputable def gG (z : E3) : ℝ := (4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-‖z‖ ^ 2 / 4)

theorem gG_pos (z : E3) : 0 < gG z := by unfold gG; positivity

theorem continuous_gG : Continuous gG := by unfold gG; fun_prop

theorem integral_gG : ∫ z, gG z = 1 := by
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) (b := 1 / 4) (by norm_num)
  unfold gG
  rw [integral_const_mul]
  have e : (fun z : E3 => Real.exp (-‖z‖ ^ 2 / 4)) = fun z => Real.exp (-(1 / 4) * ‖z‖ ^ 2) := by funext z; congr 1; ring
  rw [e, h1]
  have h2 : Real.pi / (1 / 4) = 4 * Real.pi := by ring
  have h3 : (Module.finrank ℝ E3 : ℝ) / 2 = 3 / 2 := by simp
  rw [h2, h3, ← Real.rpow_add (by positivity)]; norm_num

theorem integrable_gG_mul (n : ℕ) : Integrable fun z : E3 => gG z * (1 + ‖z‖) ^ n := by
  have h0 : Integrable fun z : E3 => Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
    by_contra hcon
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) (b := 1 / 8) (by norm_num)
    rw [integral_undef hcon] at h1
    have : (0 : ℝ) < (Real.pi / (1 / 8)) ^ ((Module.finrank ℝ E3 : ℝ) / 2) := by positivity
    linarith
  -- polynomial times half of the Gaussian is bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ s : ℝ, 0 ≤ s → (1 + s) ^ n * Real.exp (-(1 / 8) * s ^ 2) ≤ B := by
    refine ⟨n.factorial * Real.exp 3, fun s hs => ?_⟩
    have h2 : (1 + s) ^ n ≤ n.factorial * Real.exp (1 + s) := by
      have := Real.pow_div_factorial_le_exp (1 + s) (by linarith) n
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    calc (1 + s) ^ n * Real.exp (-(1 / 8) * s ^ 2) ≤ n.factorial * Real.exp (1 + s) * Real.exp (-(1 / 8) * s ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = n.factorial * Real.exp (1 + s + -(1 / 8) * s ^ 2) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg (s - 4)]
  refine (h0.const_mul ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * B)).mono' (by unfold gG; fun_prop) (Eventually.of_forall fun z => ?_)
  have h1 := gG_pos z
  rw [Real.norm_of_nonneg (by positivity), gG]
  have h2 := hB ‖z‖ (norm_nonneg z)
  have h3 : Real.exp (-‖z‖ ^ 2 / 4) = Real.exp (-(1 / 8) * ‖z‖ ^ 2) * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  calc _ = (4 * Real.pi) ^ (-(3 / 2) : ℝ) * ((1 + ‖z‖) ^ n * Real.exp (-(1 / 8) * ‖z‖ ^ 2)) * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- The Gaussian measure. -/
noncomputable def gam : Measure E3 := volume.withDensity fun z => ENNReal.ofReal (gG z)

instance : IsProbabilityMeasure gam := ⟨by
  have hi : Integrable gG := by simpa using integrable_gG_mul 0
  rw [gam, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => (gG_pos z).le),
    integral_gG, ENNReal.ofReal_one]⟩

theorem integral_gam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E3 → E) : ∫ z, f z ∂gam = ∫ z, gG z • f z := by
  rw [gam, integral_withDensity_eq_integral_toReal_smul (by unfold gG; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ENNReal.toReal_ofReal (gG_pos z).le])

theorem lintegral_gam_lt (C : ℝ) (n : ℕ) : ∫⁻ z, ENNReal.ofReal (C * (1 + ‖z‖) ^ n) ∂gam < ⊤ := by
  have hi : Integrable (fun z : E3 => C * (1 + ‖z‖) ^ n) gam := by
    rw [gam, integrable_withDensity_iff_integrable_smul' (by unfold gG; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine ((integrable_gG_mul n).const_mul C).congr (Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (gG_pos z).le, smul_eq_mul]; ring
  exact hi.lintegral_lt_top

theorem heatOne_eq (f : E3 → E3) (y : E3) : heatOne f y = ∫ z, f (y - z) ∂gam := by
  rw [integral_gam, heatOne, ← integral_sub_left_eq_self _ volume y]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [gG, sub_sub_cancel]

/-- Jensen's and Tonelli's theorems for averages with respect to a probability measure. -/
theorem lintegral_sq_average_le {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ] {γ : Measure Z}
    [IsProbabilityMeasure γ] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Y × Z → E} (hp : AEStronglyMeasurable p (μ.prod γ)) :
    ∫⁻ y, ‖∫ z, p (y, z) ∂γ‖ₑ ^ 2 ∂μ ≤ ∫⁻ z, ∫⁻ y, ‖p (y, z)‖ₑ ^ 2 ∂μ ∂γ := by
  have hm : AEMeasurable (fun q : Y × Z => ‖p q‖ₑ ^ 2) (μ.prod γ) := hp.enorm.pow_const 2
  rw [← lintegral_prod_symm _ hm, lintegral_prod _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [hp.prodMk_left] with y hy
  have h1 : ‖∫ z, p (y, z) ∂γ‖ₑ ≤ eLpNorm (fun z => p (y, z)) 1 γ := by
    rw [eLpNorm_one_eq_lintegral_enorm hy]; exact enorm_integral_le_lintegral_enorm _
  have h2 : eLpNorm (fun z => p (y, z)) 1 γ ≤ eLpNorm (fun z => p (y, z)) 2 γ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h3 : eLpNorm (fun z => p (y, z)) 2 γ ^ 2 = ∫⁻ z, ‖p (y, z)‖ₑ ^ 2 ∂γ := by
    have h4 := eLpNorm_nnreal_pow_eq_lintegral (μ := γ) (f := fun z => p (y, z)) (p := 2) two_ne_zero hy
    simpa using h4
  rw [← h3]
  exact pow_le_pow_left₀ zero_le (h1.trans h2) 2

/-! ### The two parts of the datum -/

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

theorem Back.measurable_A (h : Back P U A) : Measurable A := measurable_of_continuousOn_compl_singleton 0 h.A_smooth.continuousOn

theorem Back.measurable_nearA (h : Back P U A) : Measurable (nearA A) := bumpA.continuous.measurable.smul h.measurable_A

theorem Back.memLp_nearA (h : Back P U A) : MemLp (nearA A) 2 volume := by
  obtain ⟨C, hC⟩ := h.A_bound 0
  have hm := h.measurable_nearA.aestronglyMeasurable (μ := volume)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 : Integrable fun x : E3 => (Ioc (0 : ℝ) 2).indicator (fun r => C ^ 2 * (r ^ 2)⁻¹) ‖x‖ := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3) (f := (Ioc (0 : ℝ) 2).indicator fun r => C ^ 2 * (r ^ 2)⁻¹)]
    have h2 : IntegrableOn (fun _ : ℝ => C ^ 2) (Ioc (0 : ℝ) 2) := by simp
    have h3 : (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • (Ioc (0 : ℝ) 2).indicator (fun r => C ^ 2 * (r ^ 2)⁻¹) y) = (Ioc (0 : ℝ) 2).indicator fun _ => C ^ 2 := by
      funext y
      by_cases hy : y ∈ Ioc (0 : ℝ) 2
      · have hy0 : y ≠ 0 := hy.1.ne'
        rw [indicator_of_mem hy, indicator_of_mem hy]; simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]; field_simp; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [h3]
    exact ((integrable_indicator_iff measurableSet_Ioc).2 h2).integrableOn
  refine h1.mono' (hm.norm.pow 2) ?_
  filter_upwards [Measure.ae_ne volume (0 : E3)] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hx2 : ‖x‖ ≤ 2
  · rw [indicator_of_mem (show ‖x‖ ∈ Ioc (0 : ℝ) 2 from ⟨hx0, hx2⟩)]
    have h2 := hC x hx
    rw [norm_iteratedFDeriv_zero] at h2
    have h3 : ‖x‖ ^ (-(1 + ((0 : ℕ) : ℝ))) = ‖x‖⁻¹ := by rw [show -(1 + ((0 : ℕ) : ℝ)) = (-1 : ℝ) by simp, Real.rpow_neg_one]
    rw [h3] at h2
    have h4 : ‖nearA A x‖ ≤ C * ‖x‖⁻¹ := by
      rw [nearA, norm_smul, Real.norm_of_nonneg bumpA.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) bumpA.le_one).trans h2
    calc ‖nearA A x‖ ^ 2 ≤ (C * ‖x‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := by rw [mul_pow, inv_pow]
  · have h2 : nearA A x = 0 := by
      have : bumpA x = 0 := bumpA.zero_of_le_dist (by simpa [bumpA] using (not_le.1 hx2).le)
      rw [nearA, this, zero_smul]
    rw [h2, norm_zero, indicator_of_notMem fun h3 => hx2 h3.2]; simp

/-- Translates of the cut off datum differ from it by square integrable fields. -/
theorem Back.cutA_shift (h : Back P U A) : ∃ K, 0 ≤ K ∧ ∀ e x : E3, ‖cutA A (x + e) - cutA A x‖ ≤ K * (1 + ‖e‖) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹ := by
  have hs := h.contDiff_cutA
  -- a bound of the derivative
  choose C hC0 hC using fun i k => h.cutA_decay i [k]
  choose B hB0 hB using fun i => h.cutA_decay i []
  set K₁ := ∑ i, ∑ k, C i k with hK₁
  set K₀ := ∑ i, B i with hK₀
  have hK₁0 : 0 ≤ K₁ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hC0 i k
  have hK₀0 : 0 ≤ K₀ := Finset.sum_nonneg fun i _ => hB0 i
  have hsum : ∀ v : E3, ‖v‖ ≤ ∑ i, |v i| := fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]
  have hb0 : ∀ x, ‖cutA A x‖ ≤ K₀ := fun x => by
    refine (hsum _).trans (Finset.sum_le_sum fun i _ => (hB i x).trans ?_)
    refine mul_le_of_le_one_right (hB0 i) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x])))
  have hb1 : ∀ x, ‖fderiv ℝ (cutA A) x‖ ≤ K₁ * ((1 + ‖x‖) ^ 2)⁻¹ := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ k, v k • basis3 k := by
      ext i; simp [basis3, Fin.sum_univ_three]; fin_cases i <;> simp
    refine (hsum _).trans ?_
    have h1 : ∀ i, |fderiv ℝ (cutA A) x v i| ≤ ∑ k, C i k * ((1 + ‖x‖) ^ 2)⁻¹ * ‖v‖ := fun i => by
      have h2 : fderiv ℝ (cutA A) x v i = ∑ k, v k * partialDerivScalar k (fun y => cutA A y i) x := by
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [← dk_apply (hs.differentiable (by simp))]; rfl
      rw [h2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, mul_comm]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (mul_nonneg (hC0 i k) (by positivity))
      · have := hC i k x; simpa [pdw] using this
      · rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v k
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [hK₁, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul, Finset.sum_mul]
  refine ⟨8 * K₀ + 4 * K₁, by positivity, fun e x => ?_⟩
  have hx1 : 0 < 1 + ‖x‖ := by positivity
  rcases le_total (2 * ‖e‖) ‖x‖ with hx | hx
  · -- far away: the mean value inequality
    have h1 : ∀ y ∈ segment ℝ x (x + e), ‖fderiv ℝ (cutA A) y‖ ≤ K₁ * (4 * ((1 + ‖x‖) ^ 2)⁻¹) := by
      intro y hy
      refine (hb1 y).trans (mul_le_mul_of_nonneg_left ?_ hK₁0)
      have h2 : ‖y - x‖ ≤ ‖e‖ := by
        have := norm_sub_le_of_mem_segment hy
        simpa using this
      have h3 : ‖x‖ / 2 ≤ ‖y‖ := by have := norm_sub_norm_le x y; rw [norm_sub_rev] at this; linarith
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      have h4 : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by linarith
      calc (1 + ‖x‖) ^ 2 ≤ (2 * (1 + ‖y‖)) ^ 2 := pow_le_pow_left₀ hx1.le h4 2
        _ = _ := by ring
    have h2 := (convex_segment x (x + e)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => hs.differentiable (by simp) y) h1
      (left_mem_segment ℝ x (x + e)) (right_mem_segment ℝ x (x + e))
    rw [add_sub_cancel_left] at h2
    refine h2.trans ?_
    have h5 : ‖e‖ ≤ (1 + ‖e‖) ^ 2 := by nlinarith [norm_nonneg e]
    have h6 : 0 ≤ ((1 + ‖x‖) ^ 2)⁻¹ := by positivity
    calc K₁ * (4 * ((1 + ‖x‖) ^ 2)⁻¹) * ‖e‖ ≤ K₁ * (4 * ((1 + ‖x‖) ^ 2)⁻¹) * (1 + ‖e‖) ^ 2 := by gcongr
      _ ≤ (8 * K₀ + 4 * K₁) * (1 + ‖e‖) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹ := by
        have : 0 ≤ 8 * K₀ * (1 + ‖e‖) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹ := by positivity
        linarith
  · -- near the origin: boundedness
    have h1 : ‖cutA A (x + e) - cutA A x‖ ≤ 2 * K₀ := (norm_sub_le _ _).trans (by linarith [hb0 (x + e), hb0 x])
    have h2 : (1 : ℝ) ≤ 4 * ((1 + ‖e‖) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹) := by
      rw [← mul_assoc, ← div_eq_mul_inv, one_le_div (by positivity)]
      have : 1 + ‖x‖ ≤ 2 * (1 + ‖e‖) := by linarith
      calc (1 + ‖x‖) ^ 2 ≤ (2 * (1 + ‖e‖)) ^ 2 := pow_le_pow_left₀ hx1.le this 2
        _ = _ := by ring
    calc _ ≤ 2 * K₀ * 1 := by rw [mul_one]; exact h1
      _ ≤ 2 * K₀ * (4 * ((1 + ‖e‖) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by
        have : 0 ≤ 4 * K₁ * (1 + ‖e‖) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹ := by positivity
        linarith

end NoFeller.Spectral
