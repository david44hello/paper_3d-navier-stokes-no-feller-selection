-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Eigen
public import NoFeller.Defs.Suitable
public import NoFeller.Romito.SpecGrad
public import NoFeller.Romito.SpecGap
public import NoFeller.Romito.SpecForm

@[expose] public section

/-!
# Fields on the mean-zero torus in a basis of eigenfunctions of the Laplacian

The structure `Basis`, the function `flux` and the theorems `Basis.dissip_eq` and `Basis.drift_eq` are in `SpecGrad`.
-/

namespace NoFeller.Rom

open MeasureTheory Set Filter NoFeller.Evt NoFeller.Stp
open scoped ENNReal NNReal Topology ContDiff

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}

/-- The flux as a value of the form. -/
theorem flux_eq {u : Dom.torusZero.H} {gu : Fin 3 → Dom.torusZero.L2} (hu : Dom.torusZero.IsWeakGrad u.1 gu) {φ : E3 → E3}
    (h : Dom.torusZero.IsTest φ) : flux u φ = inner ℝ (mG (to4 hu) (to4 hu)) (gradT h) := by
  rw [gradT, inner_mG _ _ _ (to4_ae hu) (to4_ae hu) fun j => tL_ae (isTest_fderiv h (ej j)), flux]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [clm_eq_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _

theorem sum_flux {u : Dom.torusZero.H} {gu : Fin 3 → Dom.torusZero.L2} (hu : Dom.torusZero.IsWeakGrad u.1 gu) (c : J → ℝ)
    (F : Finset J) : ∑ i ∈ F, c i * flux u (τ i).1
      = inner ℝ (mG (to4 hu) (to4 hu)) (∑ i ∈ F, c i • gradT (τ i).2.1) := by
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, flux_eq hu]

/-- The partial sums of the flux are bounded by the `L⁴` inequality. -/
theorem Basis.flux_bound (b : Basis e τ μ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u z : Dom.torusZero.H, Dom.torusZero.dissip u < ⊤ →
    Dom.torusZero.dissip z < ⊤ → ∀ F : Finset J, |∑ i ∈ F, inner ℝ (e i) z * flux u (τ i).1|
      ≤ C * (‖u‖ ^ (1 / 2 : ℝ) * (Dom.torusZero.dissip u).toReal ^ (3 / 4 : ℝ))
        * (Dom.torusZero.dissip z).toReal ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := l4_real Dom.torusZero
  refine ⟨√3 * (C * 2 ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ), by positivity, fun u z hu hz F => ?_⟩
  obtain ⟨gu, hu, -⟩ := exists_weakGrad hu
  obtain ⟨gz, hz, -⟩ := exists_weakGrad hz
  rw [dissip_toReal hu, dissip_toReal hz, sum_flux hu]
  have hP := b.poincare hu
  have h1 : ‖∑ i ∈ F, (inner ℝ (e i) z : ℝ) • gradT (τ i).2.1‖ ≤ ‖gvec gz‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [b.norm_partial]
    exact b.bessel hz F
  have h2 : ‖to4 hu‖ ^ 4 ≤ (C * 2 ^ (3 / 2 : ℝ)) * (‖u‖ * (‖gvec gu‖ ^ 2) ^ (3 / 2 : ℝ)) := by
    refine (hC _ _ hu).trans ?_
    have h3 : (‖gvec gu‖ ^ 2 + ‖u.1‖ ^ 2) ^ (3 / 2 : ℝ) ≤ (2 * ‖gvec gu‖ ^ 2) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : ‖u.1‖ = ‖u‖ := rfl
      rw [h4]
      linarith
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
    change C * ‖u‖ * _ = _
    ring
  have h5 : ‖to4 hu‖ * ‖to4 hu‖ ≤ (C * 2 ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ)
      * (‖u‖ ^ (1 / 2 : ℝ) * (‖gvec gu‖ ^ 2) ^ (3 / 4 : ℝ)) := by
    have h6 := Real.rpow_le_rpow (by positivity) h2 (z := 1 / 2) (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (norm_nonneg _) (by positivity),
      ← Real.rpow_mul (sq_nonneg _)] at h6
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
    · rw [show ‖to4 hu‖ ^ 4 = (‖to4 hu‖ * ‖to4 hu‖) ^ 2 by ring, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    · norm_num
  have h7 : (‖gvec gz‖ ^ 2) ^ (1 / 2 : ℝ) = ‖gvec gz‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [h7]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_mG_le _ _).trans ?_) h1 (norm_nonneg _) (by positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)

/-- The flux against a field with finite dissipation is the limit of the partial sums. -/
theorem Basis.flux_tendsto (b : Basis e τ μ) {u z : Dom.torusZero.H} (hu : Dom.torusZero.dissip u < ⊤)
    (hz : Dom.torusZero.dissip z < ⊤) : Tendsto (fun F : Finset J => ∑ i ∈ F, inner ℝ (e i) z * flux u (τ i).1) atTop
      (𝓝 (Dom.torusZero.work u u z)) := by
  obtain ⟨gu, hu, -⟩ := exists_weakGrad hu
  obtain ⟨gz, hz, -⟩ := exists_weakGrad hz
  simp only [sum_flux hu]
  rw [work_eq hu hu hz]
  exact tendsto_const_nhds.inner (b.hasSum_grad hz)

/-- The transport term is antisymmetric. -/
theorem work_cancel {u z : Dom.torusZero.H} (hu : Dom.torusZero.dissip u < ⊤) (hz : Dom.torusZero.dissip z < ⊤) :
    Dom.torusZero.work z u (u - z) = -Dom.torusZero.work u u z := by
  obtain ⟨gu, hu, -⟩ := exists_weakGrad hu
  obtain ⟨gz, hz, -⟩ := exists_weakGrad hz
  have h1 : Dom.torusZero.IsWeakGrad (u - z).1 fun j => gu j - gz j := weakGrad_sub hu hz
  rw [work_eq hz hu h1, work_eq hu hu hz, ← gvec_sub, inner_sub_right]
  have h2 := cancel hu hz hu
  have h3 := cancel hu hz hz
  linarith

end NoFeller.Rom
