-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.WeightT
public import NoFeller.Spectral.Select
import Mathlib

@[expose] public section

/-!
# Large lifting radius: the linear evolution decays in a weighted norm
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

/-- The constant in front of `1/R`. -/
noncomputable def kapW (N C₁ : ℝ) : ℝ := 3 * ((N ^ 2 + 4 * N) * Real.exp N) + 75 * (N * Real.exp N) * C₁

/-- The weight exponent for the ring parameter `L`. -/
noncomputable def expN (C₁ L : ℝ) : ℝ := 2 * C₁ * L ^ 2 * (1 + L ^ 2) ^ 2

/-- The pointwise inequality: the gain of the weight on the rings pays for the gradient of the background. -/
theorem pointwise_gain {C₁ L N s G : ℝ} (hC : 0 ≤ C₁) (hL : 1 ≤ L) (hN : N = expN C₁ L) (hs : 0 ≤ s) (hGC : G ≤ C₁)
    (h : (1 / L ^ 2 ≤ s ∧ s ≤ L ^ 2) ∨ G ≤ 1 / 16) : 2 * phW N s * G ≤ phW' N s * s + 1 / 8 * phW N s := by
  have h0 : 0 < phW N s := Real.exp_pos _
  have hN0 : 0 ≤ N := by rw [hN]; unfold expN; positivity
  have h1 := phW'_mul_nonneg hN0 hs
  rcases h with ⟨h2, h3⟩ | h2
  · have hL2 : 0 < L ^ 2 := by positivity
    have key : 2 * C₁ ≤ N * ((1 + s) ^ 2)⁻¹ * s := by
      have a1 : (1 + s) ^ 2 ≤ (1 + L ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have a2 : ((1 + L ^ 2) ^ 2)⁻¹ ≤ ((1 + s) ^ 2)⁻¹ := inv_anti₀ (by positivity) a1
      calc 2 * C₁ = N * ((1 + L ^ 2) ^ 2)⁻¹ * (1 / L ^ 2) := by rw [hN]; unfold expN; field_simp
        _ ≤ N * ((1 + s) ^ 2)⁻¹ * s := by gcongr
    have h4 : phW' N s * s = phW N s * (N * ((1 + s) ^ 2)⁻¹ * s) := by unfold phW'; ring
    rw [h4]
    calc 2 * phW N s * G ≤ phW N s * (2 * C₁) := by nlinarith
      _ ≤ phW N s * (N * ((1 + s) ^ 2)⁻¹ * s) := mul_le_mul_of_nonneg_left key h0.le
      _ ≤ _ := by linarith
  · nlinarith

/-- Bounds of the background in the uniform norm of `W^{1,∞}` and on the rings. -/
structure RingBd (U : ℝ → E3 → E3) (C₁ L R : ℝ) : Prop where
  C_nonneg : 0 ≤ C₁
  L_ge : 1 ≤ L
  R_pos : 0 < R
  bdd : ∀ τ y, ‖U τ y‖ ≤ C₁
  grad : ∀ τ y, ‖fderiv ℝ (U τ) y‖ ≤ C₁
  ring : ∀ τ y, cylRad y < R / L ∨ L * R < cylRad y → ‖fderiv ℝ (U τ) y‖ ≤ 1 / 16

theorem RingBd.dichotomy {C₁ L R : ℝ} (h : RingBd U C₁ L R) (τ : ℝ) (y : E3) :
    (1 / L ^ 2 ≤ qq ((1 / R) • y) ∧ qq ((1 / R) • y) ≤ L ^ 2) ∨ ‖fderiv ℝ (U τ) y‖ ≤ 1 / 16 := by
  by_cases hy : cylRad y < R / L ∨ L * R < cylRad y
  · exact Or.inr (h.ring τ y hy)
  · left
    push Not at hy
    have hR := h.R_pos
    have hL : 0 < L := by linarith [h.L_ge]
    rw [qq_smul, ← cylRad_sq, div_pow, one_pow]
    have h1 : 0 ≤ cylRad y := (div_pos hR hL).le.trans hy.1
    constructor
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h2 : R ≤ cylRad y * L := (div_le_iff₀ hL).1 hy.1
      calc R ^ 2 ≤ (cylRad y * L) ^ 2 := pow_le_pow_left₀ hR.le h2 2
        _ = _ := by ring
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      calc cylRad y ^ 2 ≤ (L * R) ^ 2 := pow_le_pow_left₀ h1 hy.2 2
        _ = _ := by ring

theorem fderiv_uPh (h : Back P U A) (t : ℝ) (x v : E3) :
    fderiv ℝ (uPh U t) x v = (ce (Real.log t) * ce (Real.log t)) • fderiv ℝ (U (Real.log t)) (ce (Real.log t) • x) v := by
  set c := ce (Real.log t)
  have a1 : HasFDerivAt (fun x : E3 => c • x) (c • ContinuousLinearMap.id ℝ E3) x := (c • ContinuousLinearMap.id ℝ E3).hasFDerivAt
  have a2 := (((h.smooth_slice (Real.log t)).differentiable (by simp) (c • x)).hasFDerivAt.comp x a1).const_smul c
  have a3 : fderiv ℝ (uPh U t) x = _ := a2.fderiv
  rw [a3]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul]

/-- The statics at a fixed time. -/
theorem stat_ineq {C₁ L R N : ℝ} (h : Back P U A) (hr : RingBd U C₁ L R) (hN : N = expN C₁ L) (hR1 : 1 ≤ R) (hRk : 8 * kapW N C₁ ≤ R)
    {t : ℝ} (ht : 0 < t) {z : L2Field} {z₁ z₂ : Fin 3 → Fin 3 → L2Scalar} (d₁ : ∀ i l, IsDS l (compL2 i z) (z₁ i l)) (d₂ : ∀ i l, IsDS l (z₁ i l) (z₂ i l))
    (hdiv : ∑ k, z₁ k k = 0) :
    ∑ i, inner ℝ (mulB (MT' N R t) (compL2 i z)) (compL2 i z) + 2 * ∑ i, inner ℝ (mulB (MT N R t) (compL2 i z))
        (∑ l, z₂ i l - ∑ j, ∑ k, mult (leraySym i j) (gkS (fun i x => uPh U t x i) (fun i => compL2 i z) z₁ j k)) ≤
      4⁻¹ * t⁻¹ * ∑ i, inner ℝ (mulB (MT N R t) (compL2 i z)) (compL2 i z) := by
  have hN0 : 0 ≤ N := by have := hr.C_nonneg; rw [hN]; unfold expN; positivity
  have hR := hr.R_pos
  have hC := hr.C_nonneg
  set c := ce (Real.log t) with hc
  have hc0 : 0 < c := ce_pos _
  have hc2 : c * c = t⁻¹ := by rw [← sq]; exact ce_log_sq ht
  have hus := h.contDiff_uPh t
  have hpdu : ∀ i k x, partialDerivScalar k (fun x => uPh U t x i) x = fderiv ℝ (uPh U t) x (basis3 k) i := fun i k x => by
    rw [← dk_apply (hus.differentiable (by simp))]; rfl
  have hst : StatData (MT N R t) (fun i x => uPh U t x i) (fun i => compL2 i z) z₁ z₂ (Real.exp N) (lamT R t * (N * Real.exp N))
      (lamT R t ^ 2 * ((N ^ 2 + 4 * N) * Real.exp N)) (c * C₁) (c * c * C₁) := by
    refine ⟨contDiff_MT t, fun x => zero_le_one.trans (MT_ge hN0 t x), MT_bdd hN0 t, MT₁_bdd hN0 hR t, MT₂_bdd hN0 t, fun i => contDiff_comp_i hus i,
      fun i => ⟨(contDiff_comp_i hus i).continuous.measurable, fun x => ?_⟩, fun i k => ⟨(contDiff_pdS (contDiff_comp_i hus i) k).continuous.measurable, fun x => ?_⟩,
      fun x => ?_, d₁, d₂, hdiv⟩
    · rw [← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le (uPh U t x) i).trans ?_
      rw [uPh, norm_smul, Real.norm_of_nonneg hc0.le]; exact mul_le_mul_of_nonneg_left (hr.bdd _ _) hc0.le
    · rw [hpdu, ← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ i).trans ?_
      rw [fderiv_uPh h, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := (fderiv ℝ (U (Real.log t)) (ce (Real.log t) • x)).le_of_opNorm_le (hr.grad _ _) (basis3 k)
      rwa [norm_basis3, mul_one] at this
    · rw [← div3_eq hus]; exact h.div_uPh t x
  have hen := hst.energy
  set zz : Fin 3 → L2Scalar := fun i => compL2 i z with hzz
  -- the error term
  have herr : 3 * (lamT R t ^ 2 * ((N ^ 2 + 4 * N) * Real.exp N)) + 75 * (lamT R t * (N * Real.exp N)) * (c * C₁) ≤ 8⁻¹ * t⁻¹ := by
    have e1 : lamT R t ^ 2 = t⁻¹ * (R⁻¹ * R⁻¹) := by rw [lamT_sq ht, mul_inv, sq, mul_inv]
    have e2 : lamT R t * c = t⁻¹ * R⁻¹ := by rw [lamT, ← hc2]; field_simp; exact hc.symm
    have hR' : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hR'' : 0 < R⁻¹ := inv_pos.2 hR
    have ht' : 0 < t⁻¹ := inv_pos.2 ht
    have hE := Real.exp_pos N
    have h1 : R⁻¹ * R⁻¹ ≤ R⁻¹ := mul_le_of_le_one_right hR''.le hR'
    have h2 : R⁻¹ * kapW N C₁ ≤ 8⁻¹ := by rw [inv_mul_le_iff₀ hR]; linarith
    calc _ = t⁻¹ * (R⁻¹ * R⁻¹ * (3 * ((N ^ 2 + 4 * N) * Real.exp N)) + R⁻¹ * (75 * (N * Real.exp N) * C₁)) := by
          linear_combination (3 * ((N ^ 2 + 4 * N) * Real.exp N)) * e1 + (75 * (N * Real.exp N) * C₁) * e2
      _ ≤ t⁻¹ * (R⁻¹ * (3 * ((N ^ 2 + 4 * N) * Real.exp N)) + R⁻¹ * (75 * (N * Real.exp N) * C₁)) := by gcongr
      _ = t⁻¹ * (R⁻¹ * kapW N C₁) := by unfold kapW; ring
      _ ≤ t⁻¹ * 8⁻¹ := mul_le_mul_of_nonneg_left h2 ht'.le
      _ = _ := by ring
  have hnorm : ∑ i, ‖zz i‖ ^ 2 ≤ ∑ i, inner ℝ (mulB (MT N R t) (zz i)) (zz i) := norm_sq_le_PhiT (R := R) hN0 (fun _ => z) t
  have hnn : 0 ≤ ∑ i, ‖zz i‖ ^ 2 := by positivity
  -- the gain of the weight
  have hgain : ∑ i, inner ℝ (mulB (MT' N R t) (zz i)) (zz i) - 2 * ∑ i, ∑ k, inner ℝ (mulB (MT N R t) (zz i)) (mulB (partialDerivScalar k fun x => uPh U t x i) (zz k)) ≤
      8⁻¹ * t⁻¹ * ∑ i, inner ℝ (mulB (MT N R t) (zz i)) (zz i) := by
    have i1 : ∀ i, Integrable fun x => mulB (MT' N R t) (zz i) x * zz i x := fun i => (Lp.memLp _).integrable_mul (Lp.memLp _)
    have i2 : ∀ i k, Integrable fun x => mulB (MT N R t) (zz i) x * mulB (partialDerivScalar k fun x => uPh U t x i) (zz k) x := fun i k => (Lp.memLp _).integrable_mul (Lp.memLp _)
    have i3 : ∀ i, Integrable fun x => mulB (MT N R t) (zz i) x * zz i x := fun i => (Lp.memLp _).integrable_mul (Lp.memLp _)
    simp_rw [L2.inner_def, inner_real_mul]
    rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i3 i]
    simp_rw [← integral_finsetSum Finset.univ fun k _ => i2 _ k]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (integrable_finsetSum _ fun i _ => i1 i) ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k).const_mul 2)]
    refine integral_mono_ae ((integrable_finsetSum _ fun i _ => i1 i).sub ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k).const_mul 2))
      ((integrable_finsetSum _ fun i _ => i3 i).const_mul _) ?_
    filter_upwards [eventually_all.2 fun i => mulB_ae (MT'_bdd (R := R) hN0 ht) (zz i), eventually_all.2 fun i => mulB_ae (MT_bdd (R := R) hN0 t) (zz i),
      eventually_all.2 fun i => eventually_all.2 fun k => mulB_ae (hst.u₁_bdd i k) (zz k)] with x a1 a2 a3
    simp_rw [a1, a2, a3, hpdu]
    set v : E3 := WithLp.toLp 2 fun i => zz i x with hv
    set D := fderiv ℝ (uPh U t) x with hD
    set G := ‖fderiv ℝ (U (Real.log t)) (c • x)‖ with hG
    set s := qq (lamT R t • x) with hs
    have hs0 : 0 ≤ s := qq_nonneg _
    have hvi : ∀ i, zz i x = v i := fun i => rfl
    simp_rw [hvi]
    have hDv : ∀ i, ∑ k, D (basis3 k) i * v k = D v i := fun i => by
      have h2 : D v = ∑ k, v k • dk k (uPh U t) x := fderiv_eq_sum _ _ _
      rw [h2]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hin : -(∑ i, v i * D v i) ≤ c * c * G * ‖v‖ ^ 2 := by
      have h2 : ∑ i, v i * D v i = inner ℝ v (D v) := by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => (inner_real_mul _ _).symm
      have h3 : ‖D v‖ ≤ c * c * G * ‖v‖ := by
        have hcc : 0 ≤ ce (Real.log t) * ce (Real.log t) := (mul_pos (ce_pos _) (ce_pos _)).le
        rw [hD, fderiv_uPh h, norm_smul, Real.norm_of_nonneg hcc]
        exact (mul_le_mul_of_nonneg_left ((fderiv ℝ (U (Real.log t)) (ce (Real.log t) • x)).le_opNorm v) hcc).trans (le_of_eq (mul_assoc _ _ _).symm)
      rw [h2]
      calc -inner ℝ v (D v) ≤ ‖v‖ * ‖D v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖v‖ * (c * c * G * ‖v‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = _ := by ring
    have hv2 : ∑ i, v i * v i = ‖v‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have hpw := pointwise_gain (N := N) (s := s) (G := G) hC hr.L_ge hN hs0 (hr.grad _ _) (by
      have h2 := hr.dichotomy (Real.log t) (c • x)
      have h3 : (1 / R) • c • x = lamT R t • x := by rw [smul_smul, lamT]; congr 1; rw [one_div, div_eq_inv_mul]
      rwa [h3] at h2)
    have hM : MT N R t x = phW N s := rfl
    have hM' : MT' N R t x = -(t⁻¹ * (phW' N s * s)) := rfl
    have hM0 : 0 < phW N s := Real.exp_pos _
    have ht' : 0 < t⁻¹ := inv_pos.2 ht
    have e1 : ∑ i, MT' N R t x * v i * v i = MT' N R t x * ‖v‖ ^ 2 := by rw [← hv2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, MT N R t x * v i * v i = MT N R t x * ‖v‖ ^ 2 := by rw [← hv2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ k, MT N R t x * v i * (D (basis3 k) i * v k) = MT N R t x * ∑ i, v i * D v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hDv]; ring
    rw [e1, e2, e3, hM, hM']
    have h5 := mul_le_mul_of_nonneg_left hin hM0.le
    rw [hc2] at h5
    have h6 := mul_le_mul_of_nonneg_left hpw (mul_nonneg ht'.le (sq_nonneg ‖v‖))
    nlinarith
  have h7 := mul_le_mul_of_nonneg_right herr hnn
  have h8 := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 8⁻¹ * t⁻¹ by positivity)
  linarith

end NoFeller.Spectral
