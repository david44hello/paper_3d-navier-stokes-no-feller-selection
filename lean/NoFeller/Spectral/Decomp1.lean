-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.HeatCurve
import Mathlib

@[expose] public section

/-!
# The weak equation of the background minus the cut off datum
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (lerayE lerayL inner_lerayL lerayL_eq_self lerayE_coe)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

/-! ### Calculus with a compactly supported field -/

theorem integrable_pair_smooth {F φ : E3 → E3} (hF : Continuous F) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable fun y => inner ℝ (F y) (φ y) := by
  refine (hF.inner hφ).integrable_of_hasCompactSupport (hc.mono fun x hx h0 => hx ?_)
  have h1 : φ x = 0 := h0
  simp only [h1, inner_zero_right]

theorem integral_dk {F φ : E3 → E3} (hF : ContDiff ℝ ∞ F) (hφ : IsSmoothCompactVec φ) (k : Fin 3) :
    ∫ y, inner ℝ (dk k F y) (φ y) = -∫ y, inner ℝ (F y) (dk k φ y) := by
  have h1 := (contDiff_dk hF k).continuous
  have h2 := test_dk hφ k
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure E3)) (f := F) (g := φ) (v := basis3 k) (B := innerSL ℝ)
    (integrable_pair_smooth h1 hφ.1.continuous hφ.2) (integrable_pair_smooth hF.continuous h2.1.continuous h2.2)
    (integrable_pair_smooth hF.continuous hφ.1.continuous hφ.2) (fun x _ => hF.differentiable (by simp) x) (fun x _ => hφ.1.differentiable (by simp) x)
  change ∫ y, inner ℝ (F y) (dk k φ y) = -∫ y, inner ℝ (dk k F y) (φ y) at h
  rw [h, neg_neg]

theorem integral_lap3 {F φ : E3 → E3} (hF : ContDiff ℝ ∞ F) (hφ : IsSmoothCompactVec φ) :
    ∫ y, inner ℝ (lap3 F y) (φ y) = -∑ k, ∫ y, inner ℝ (dk k F y) (dk k φ y) := by
  simp_rw [lap3_eq, sum_inner]
  rw [integral_finsetSum _ fun k _ => integrable_pair_smooth (contDiff_dk (contDiff_dk hF k) k).continuous hφ.1.continuous hφ.2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => integral_dk (contDiff_dk hF k) hφ k

theorem integral_lap3' {F φ : E3 → E3} (hF : ContDiff ℝ ∞ F) (hφ : IsSmoothCompactVec φ) :
    ∫ y, inner ℝ (F y) (lap3 φ y) = -∑ k, ∫ y, inner ℝ (dk k F y) (dk k φ y) := by
  simp_rw [lap3_eq, inner_sum]
  rw [integral_finsetSum _ fun k _ => integrable_pair_smooth hF.continuous (test_dk (test_dk hφ k) k).1.continuous (test_dk (test_dk hφ k) k).2,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_dk hF (test_dk hφ k) k, neg_neg]

theorem fderiv_eq_sum (F : E3 → E3) (y v : E3) : fderiv ℝ F y v = ∑ k, v k • dk k F y := by
  have hv : v = ∑ k, v k • basis3 k := by
    ext i; simp [basis3, Fin.sum_univ_three]; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

theorem scaling_aux {a : E3 → ℝ} {b d : Fin 3 → E3 → ℝ} (ia : Integrable a) (ib : ∀ k, Integrable (b k)) (id : ∀ k, Integrable (d k))
    (h1 : ∀ k, ∫ y, b k y = -∫ y, (a y + d k y)) :
    ∫ y, 2⁻¹ * ((∑ k, b k y) + a y) = ∫ y, (-a y - 2⁻¹ * ∑ k, d k y) := by
  have e1 : ∫ y, 2⁻¹ * ((∑ k, b k y) + a y) = 2⁻¹ * ((∑ k, ∫ y, b k y) + ∫ y, a y) := by
    rw [integral_const_mul, integral_add (integrable_finsetSum _ fun k _ => ib k) ia, integral_finsetSum _ fun k _ => ib k]
  have e2 : ∫ y, (-a y - 2⁻¹ * ∑ k, d k y) = -(∫ y, a y) - 2⁻¹ * ∑ k, ∫ y, d k y := by
    have ia' : Integrable fun y => -a y := ia.neg
    rw [integral_sub ia' ((integrable_finsetSum _ fun k _ => id k).const_mul _), integral_const_mul, integral_finsetSum _ fun k _ => id k, integral_neg]
  have e3 : ∀ k, ∫ y, (a y + d k y) = (∫ y, a y) + ∫ y, d k y := fun k => integral_add ia (id k)
  rw [e1, e2, Fin.sum_univ_three, Fin.sum_univ_three, h1, h1, h1, e3, e3, e3]; ring

theorem test_coord {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (k : Fin 3) : IsSmoothCompactVec fun y : E3 => y k • φ y := by
  have hc : ContDiff ℝ ∞ fun y : E3 => y k := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff
  refine ⟨hc.smul hφ.1, hφ.2.mono fun x hx h0 => hx ?_⟩
  have h1 : φ x = 0 := h0
  simp only [h1, smul_zero]

theorem dk_coord {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (k : Fin 3) (y : E3) : dk k (fun y : E3 => y k • φ y) y = φ y + y k • dk k φ y := by
  have h4 := ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).smul (hφ.1.differentiable (by simp) y).hasFDerivAt
  have h5 : fderiv ℝ (fun y : E3 => y k • φ y) y = _ := h4.fderiv
  unfold dk
  rw [h5]
  simp [basis3, add_comm]

/-- The adjoint of `(y·∇ + 1)/2` is `-φ - y·∇φ/2`. -/
theorem integral_scaling {F φ : E3 → E3} (hF : ContDiff ℝ ∞ F) (hφ : IsSmoothCompactVec φ) :
    ∫ y, inner ℝ ((2⁻¹ : ℝ) • (fderiv ℝ F y y + F y)) (φ y) = ∫ y, inner ℝ (F y) (Bf φ y) := by
  have h1 : ∀ k : Fin 3, ∫ y, y k * inner ℝ (dk k F y) (φ y) = -∫ y, (inner ℝ (F y) (φ y) + y k * inner ℝ (F y) (dk k φ y)) := by
    intro k
    have h2 := integral_dk hF (test_coord hφ k) k
    simp_rw [dk_coord hφ, inner_add_right, real_inner_smul_right] at h2
    exact h2
  have i0 := integrable_pair_smooth hF.continuous hφ.1.continuous hφ.2
  have i1 : ∀ k : Fin 3, Integrable fun y : E3 => y k * inner ℝ (dk k F y) (φ y) := fun k => by
    have := integrable_pair_smooth (contDiff_dk hF k).continuous (test_coord hφ k).1.continuous (test_coord hφ k).2
    simpa only [real_inner_smul_right] using this
  have i2 : ∀ k : Fin 3, Integrable fun y : E3 => y k * inner ℝ (F y) (dk k φ y) := fun k => by
    have := integrable_pair_smooth hF.continuous (test_coord (test_dk hφ k) k).1.continuous (test_coord (test_dk hφ k) k).2
    simpa only [real_inner_smul_right] using this
  have e1 : ∀ y, inner ℝ ((2⁻¹ : ℝ) • (fderiv ℝ F y y + F y)) (φ y) = 2⁻¹ * ((∑ k, y k * inner ℝ (dk k F y) (φ y)) + inner ℝ (F y) (φ y)) := fun y => by
    rw [real_inner_smul_left, inner_add_left, fderiv_eq_sum, sum_inner]; simp_rw [real_inner_smul_left]
  have e2 : ∀ y, inner ℝ (F y) (Bf φ y) = -inner ℝ (F y) (φ y) - 2⁻¹ * ∑ k, y k * inner ℝ (F y) (dk k φ y) := fun y => by
    unfold Bf; rw [inner_sub_right, inner_neg_right, real_inner_smul_right, fderiv_eq_sum, inner_sum]; simp_rw [real_inner_smul_right]
  rw [integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2)]
  exact scaling_aux (a := fun y => inner ℝ (F y) (φ y)) (b := fun k y => y k * inner ℝ (dk k F y) (φ y))
    (d := fun k y => y k * inner ℝ (F y) (dk k φ y)) i0 i1 i2 h1

theorem hasDerivAt_uncurry {V : ℝ → E3 → E3} (hV : ContDiff ℝ ∞ (Function.uncurry V)) (r : ℝ) (y : E3) :
    HasDerivAt (fun r => V r y) (fderiv ℝ (Function.uncurry V) (r, y) (1, 0)) r := by
  have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E3)) r := (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
  have h1 : HasFDerivAt (Function.uncurry V) (fderiv ℝ (Function.uncurry V) (r, y)) (r, y) := (hV.differentiable (by simp) (r, y)).hasFDerivAt
  exact h1.comp_hasDerivAt r hp

/-- The time derivative of the pairing of a smooth field with a test. -/
theorem hasDerivAt_pair_smooth {V : ℝ → E3 → E3} (hV : ContDiff ℝ ∞ (Function.uncurry V)) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (τ : ℝ) :
    HasDerivAt (fun τ => ∫ y, inner ℝ (V τ y) (φ y)) (∫ y, inner ℝ (deriv (fun r => V r y) τ) (φ y)) τ := by
  have hsl : ∀ τ, Continuous (V τ) := fun τ => hV.continuous.comp (by fun_prop : Continuous fun y : E3 => (τ, y))
  have hdt : ∀ r y, HasDerivAt (fun r => V r y) (fderiv ℝ (Function.uncurry V) (r, y) (1, 0)) r := hasDerivAt_uncurry hV
  have hdc : Continuous fun q : ℝ × E3 => fderiv ℝ (Function.uncurry V) q (1, 0) := (hV.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := τ - 1) (b := τ + 1)).prod hφ.2.isCompact).exists_bound_of_continuousOn hdc.continuousOn
  have hφ0 : ∀ y ∉ tsupport φ, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E3)) (𝕜 := ℝ) (F := fun r y => inner ℝ (V r y) (φ y))
    (F' := fun r y => inner ℝ (fderiv ℝ (Function.uncurry V) (r, y) (1, 0)) (φ y)) (x₀ := τ) (s := Ioo (τ - 1) (τ + 1)) (bound := fun y => M * ‖φ y‖)
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun r => ((hsl r).inner hφ.1.continuous).aestronglyMeasurable)
    (integrable_pair_smooth (hsl τ) hφ.1.continuous hφ.2)
    (((hdc.comp (by fun_prop : Continuous fun y : E3 => (τ, y))).inner hφ.1.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun y r hr => ?_) ?_ (Eventually.of_forall fun y r _ => (hdt r y).inner ℝ (hasDerivAt_const r (φ y)) |>.congr_deriv (by simp))
  · refine h1.2.congr_deriv (integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp only [(hdt τ y).deriv]
  · by_cases hy : y ∈ tsupport φ
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM (r, y) ⟨Ioo_subset_Icc_self hr, hy⟩) (norm_nonneg _))
    · simp [hφ0 y hy]
  · exact ((hφ.1.continuous.norm.integrable_of_hasCompactSupport hφ.2.norm)).const_mul M

/-! ### The cut off datum in similarity variables -/

theorem Back.contDiff_zoom (h : Back P U A) : ContDiff ℝ ∞ (Function.uncurry fun τ => zoom (cutA A) τ) := by
  have h1 := h.contDiff_cutA
  have h2 : ContDiff ℝ ∞ fun q : ℝ × E3 => Real.exp (q.1 / 2) := by fun_prop
  exact h2.smul (h1.comp (h2.smul contDiff_snd))

theorem Back.contDiff_zoom_slice (h : Back P U A) (τ : ℝ) : ContDiff ℝ ∞ (zoom (cutA A) τ) :=
  h.contDiff_zoom.comp (contDiff_const.prodMk contDiff_id)

theorem Back.deriv_zoom (h : Back P U A) (τ : ℝ) (y : E3) :
    HasDerivAt (fun r => zoom (cutA A) r y) ((2⁻¹ : ℝ) • (fderiv ℝ (zoom (cutA A) τ) y y + zoom (cutA A) τ y)) τ := by
  have hs := h.contDiff_cutA
  have h1 : HasDerivAt (fun r : ℝ => Real.exp (r / 2)) (Real.exp (τ / 2) * (1 / 2)) τ := ((hasDerivAt_id τ).div_const 2).exp
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (r / 2) • y) ((Real.exp (τ / 2) * (1 / 2)) • y) τ := h1.smul_const y
  have h3 := (hs.differentiable (by simp) (Real.exp (τ / 2) • y)).hasFDerivAt.comp_hasDerivAt τ h2
  have h4 := h1.smul h3
  have h5 : fderiv ℝ (zoom (cutA A) τ) y y = Real.exp (τ / 2) • fderiv ℝ (cutA A) (Real.exp (τ / 2) • y) (Real.exp (τ / 2) • y) := by
    have a1 : HasFDerivAt (fun x : E3 => Real.exp (τ / 2) • x) (Real.exp (τ / 2) • ContinuousLinearMap.id ℝ E3) y := (Real.exp (τ / 2) • ContinuousLinearMap.id ℝ E3).hasFDerivAt
    have a2 := ((hs.differentiable (by simp) (Real.exp (τ / 2) • y)).hasFDerivAt.comp y a1).const_smul (Real.exp (τ / 2))
    have a3 : fderiv ℝ (zoom (cutA A) τ) y = _ := a2.fderiv
    rw [a3]; rfl
  refine h4.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [h5, zoom, map_smul, map_smul]
  module

/-- The derivative of the pairings of the background minus the cut off datum. -/
theorem Back.hasDerivAt_pair (h : Back P U A) {φ : E3 → E3} (hφ : IsSmoothCompactSolenoidal φ) (τ : ℝ) :
    HasDerivAt (fun τ => ∫ y, inner ℝ (U τ y - zoom (cutA A) τ y) (φ y))
      ((∫ y, inner ℝ (U τ y - zoom (cutA A) τ y) (Ladj φ y)) +
        ((∫ y, inner ℝ (U τ y) (fderiv ℝ φ y (U τ y))) - ∑ k, ∫ y, inner ℝ (dk k (zoom (cutA A) τ) y) (dk k φ y))) τ := by
  have hU := h.smooth_slice τ
  have hZ := h.contDiff_zoom_slice τ
  have hV : ContDiff ℝ ∞ fun y => U τ y - zoom (cutA A) τ y := hU.sub hZ
  have hφc := hφ.1.1.continuous
  refine (hasDerivAt_pair_smooth (V := fun τ y => U τ y - zoom (cutA A) τ y) (h.smooth.sub h.contDiff_zoom) hφ.1 τ).congr_deriv ?_
  have hdt : ∀ y, HasDerivAt (fun r => U r y) (deriv (fun r => U r y) τ) τ := fun y => by
    have h1 : ContDiff ℝ ∞ fun r : ℝ => U r y := h.smooth.comp (contDiff_id.prodMk contDiff_const)
    exact (h1.differentiable (by simp) τ).hasDerivAt
  have hdc : Continuous fun y => deriv (fun r => U r y) τ := by
    have h1 : (fun y => deriv (fun r => U r y) τ) = fun y => fderiv ℝ (Function.uncurry U) (τ, y) (1, 0) := funext fun y =>
      (hasDerivAt_uncurry h.smooth τ y).deriv
    rw [h1]
    exact ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop)
  have hsol : Dom.space.IsSolTest φ := by
    refine ⟨⟨hφ.1.1, fun _ => hφ.1.2, fun h0 => absurd rfl h0⟩, fun x => ?_⟩
    rw [← hφ.2 x]
    unfold div3 divVec
    exact Finset.sum_congr rfl fun i _ => dk_apply (hφ.1.1.differentiable (by simp)) i i x
  have heq := h.equation τ φ hsol
  -- continuity of all terms
  have cL : Continuous (lap3 (U τ)) := by
    have : lap3 (U τ) = fun x => ∑ k, dk k (dk k (U τ)) x := funext fun x => lap3_eq _ x
    rw [this]; exact continuous_finsetSum _ fun k _ => (contDiff_dk (contDiff_dk hU k) k).continuous
  have cS : ∀ {F : E3 → E3}, ContDiff ℝ ∞ F → Continuous fun y => (2⁻¹ : ℝ) • (fderiv ℝ F y y + F y) := fun hF =>
    (((hF.continuous_fderiv (by simp)).clm_apply continuous_id).add hF.continuous).const_smul (2⁻¹ : ℝ)
  have ip : ∀ {F : E3 → E3}, Continuous F → Integrable fun y => inner ℝ (F y) (φ y) := fun hF => integrable_pair_smooth hF hφc hφ.1.2
  have e1 : ∀ y, deriv (fun r => U r y - zoom (cutA A) r y) τ = deriv (fun r => U r y) τ - (2⁻¹ : ℝ) • (fderiv ℝ (zoom (cutA A) τ) y y + zoom (cutA A) τ y) :=
    fun y => ((hdt y).sub (h.deriv_zoom τ y)).deriv
  simp_rw [e1, inner_sub_left]
  rw [integral_sub (ip hdc) (ip (cS hZ)), integral_scaling hZ hφ.1]
  simp_rw [inner_sub_left] at heq
  have i12 : Integrable fun y => inner ℝ (deriv (fun r => U r y) τ) (φ y) - inner ℝ (lap3 (U τ) y) (φ y) := (ip hdc).sub (ip cL)
  rw [integral_sub i12 (ip (cS hU)), integral_sub (ip hdc) (ip cL), integral_scaling hU hφ.1, integral_lap3 hU hφ.1, ← integral_lap3' hU hφ.1] at heq
  have hB := test_Bf hφ.1
  have hLp := test_lap3 hφ.1
  have ip2 : ∀ {F ψ : E3 → E3}, ContDiff ℝ ∞ F → IsSmoothCompactVec ψ → Integrable fun y => inner ℝ (F y) (ψ y) := fun hF hψ =>
    integrable_pair_smooth hF.continuous hψ.1.continuous hψ.2
  have e2 : ∀ {F : E3 → E3}, ContDiff ℝ ∞ F → ∫ y, inner ℝ (F y) (Ladj φ y) = (∫ y, inner ℝ (F y) (lap3 φ y)) + ∫ y, inner ℝ (F y) (Bf φ y) := fun hF => by
    simp_rw [Ladj_eq, inner_add_right]; exact integral_add (ip2 hF hLp) (ip2 hF hB)
  rw [integral_sub (ip2 hU (test_Ladj hφ.1)) (ip2 hZ (test_Ladj hφ.1)), e2 hU, e2 hZ, integral_lap3' hZ hφ.1]
  linarith

end NoFeller.Spectral
