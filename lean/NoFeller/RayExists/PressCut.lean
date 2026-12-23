-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.WeakSum
public import NoFeller.Flat.Cutoff

@[expose] public section

/-!
# A gradient that is smooth off the axis is orthogonal to solenoidal tests
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A cutoff that vanishes for `ρ ≤ d` and is one for `ρ² ≥ 2 d²`. -/
noncomputable def axc (d : ℝ) (q : ℝ × E3) : ℝ := Real.smoothTransition ((q.2 0 ^ 2 + q.2 1 ^ 2) / d ^ 2 - 1)

theorem axc_smooth (d : ℝ) : ContDiff ℝ ∞ (axc d) := by
  have c : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 i := fun i => (contDiff_coord3 i).comp contDiff_snd
  exact Real.smoothTransition.contDiff.comp (((((c 0).pow 2).add ((c 1).pow 2)).div_const _).sub contDiff_const)

theorem exists_deriv_st : ∃ K, 0 ≤ K ∧ ∀ u, |deriv Real.smoothTransition u| ≤ K := by
  obtain ⟨A, _, hA⟩ := smoothTransition_bounded 1
  refine ⟨max A 0, le_max_right _ _, fun u => ?_⟩
  have := hA 1 le_rfl u
  rw [iteratedDeriv_one] at this
  exact this.trans (le_max_left _ _)

section
variable {d : ℝ} {q : ℝ × E3}

theorem axc_zero (hd : 0 < d) (h : cylRad q.2 ≤ d) : axc d q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [← cylRad_sq, sub_nonpos, div_le_one (by positivity)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

theorem axc_one (hd : 0 < d) (h : 2 * d ^ 2 ≤ cylRad q.2 ^ 2) : axc d q = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [← cylRad_sq, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

theorem axc_mem (d : ℝ) (q : ℝ × E3) : |axc d q| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ axc d q from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem dX_axc_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u, |deriv Real.smoothTransition u| ≤ K) (hd : 0 < d) (k : Fin 3) :
    |dX k (axc d) q| ≤ K * (2 * cylRad q.2 / d ^ 2) := by
  have h1 : HasFDerivAt (fun q : ℝ × E3 => (q.2 0 ^ 2 + q.2 1 ^ 2) / d ^ 2 - 1)
      ((d ^ 2)⁻¹ • ((2 * q.2 0) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ E3))
        + (2 * q.2 1) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ E3)))) q := by
    have a : ∀ i : Fin 3, HasFDerivAt (fun q : ℝ × E3 => q.2 i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ E3)) q := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ E3)).hasFDerivAt
    have b := ((((a 0).pow 2).add ((a 1).pow 2)).mul_const (d ^ 2)⁻¹).sub_const 1
    refine (b.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    · ext v <;> simp
    · simp [div_eq_mul_inv]
  have h2 : HasFDerivAt (axc d) _ q :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q h1
  rw [dX, h2.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul]
  refine mul_le_mul (hK _) ?_ (by positivity) hK0
  have hc : ∀ i : Fin 2, |q.2 (hz i)| ≤ cylRad q.2 := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    fin_cases i
    · change q.2 0 ^ 2 ≤ _
      nlinarith [sq_nonneg (q.2 1)]
    · change q.2 1 ^ 2 ≤ _
      nlinarith [sq_nonneg (q.2 0)]
  have h0 : |q.2 0| ≤ cylRad q.2 := hc 0
  have h1' : |q.2 1| ≤ cylRad q.2 := hc 1
  have hr : 0 ≤ cylRad q.2 := Real.sqrt_nonneg _
  rw [abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < d ^ 2)), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  fin_cases k
  · simp [ue, abs_mul]; linarith
  · simp [ue, abs_mul]; linarith
  · simp [ue]; linarith

end

/-- **The pressure term.** -/
theorem pres_zero {per : ℝ} (hP : 0 < per) {Ph : ℝ × E3 → ℝ} {Pg : Fin 3 → ℝ × E3 → ℝ} {C0 C1 : ℝ} (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1) (sP : ∀ q ∈ OffAx, ContDiffAt ℝ ∞ Ph q) (pP : ∀ q : ℝ × E3, Ph (q.1 + per, q.2) = Ph q)
    (b0 : ∀ q ∈ OffAx, |Ph q| ≤ C0 * cylRad q.2 ^ 2) (b1 : ∀ k, ∀ q ∈ OffAx, |dX k Ph q| ≤ C1)
    (hg : ∀ k, ∀ q ∈ OffAx, Pg k q = dX k Ph q)
    {et : Fin 3 → ℝ × E3 → ℝ} (he : ∀ i, PT per (et i)) (hd : ∀ p, ∑ i, dX i (et i) p = 0) :
    ∫ q, ∑ i, Pg i q * et i q ∂perMeas per = 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_st
  set dn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have dpos : ∀ n, 0 < dn n := fun n => by positivity
  have sQ : ∀ n, SP1 per fun q => axc (dn n) q * Ph q := by
    intro n
    refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, fun q => by rw [pP]; rfl⟩
    by_cases hq : q ∈ OffAx
    · exact (axc_smooth _).contDiffAt.mul (sP q hq)
    · have h0 : cylRad q.2 < dn n := by
        have : cylRad q.2 = 0 := not_not.1 hq
        rw [this]; exact dpos n
      have e : (fun q => axc (dn n) q * Ph q) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt (continuous_cylRad.comp continuous_snd) continuous_const).mem_nhds h0] with z hz
        rw [axc_zero (dpos n) (le_of_lt hz), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq e
  -- the identity with the cutoff
  have key : ∀ n, ∫ q, ∑ i, dX i (fun q => axc (dn n) q * Ph q) q * et i q ∂perMeas per = 0 := by
    intro n
    have a1 : ∀ i, Integrable (fun q => dX i (fun q => axc (dn n) q * Ph q) q * et i q) (perMeas per) := fun i =>
      ((he i).smul_sp ((sQ n).dX i)).integrable hP
    have a2 : ∀ i, Integrable (fun q => (axc (dn n) q * Ph q) * dX i (et i) q) (perMeas per) := fun i =>
      (((he i).dX i).smul_sp (sQ n)).integrable hP
    have w := fun i => (sQ n).wd hP i (et i) (he i)
    rw [integral_finset_sum _ fun i _ => a1 i]
    have w' : ∀ i, ∫ q, dX i (fun q => axc (dn n) q * Ph q) q * et i q ∂perMeas per
        = -∫ q, (axc (dn n) q * Ph q) * dX i (et i) q ∂perMeas per := fun i => by
      rw [integral_prod _ (a1 i), integral_prod _ (a2 i)]; exact w i
    simp only [w', Finset.sum_neg_distrib]
    rw [← integral_finset_sum _ fun i _ => a2 i]
    simp only [← Finset.mul_sum, hd, mul_zero, integral_zero, neg_zero]
  -- pointwise bound and limit
  have hbd : ∀ n i, ∀ q ∈ OffAx, |dX i (fun q => axc (dn n) q * Ph q) q| ≤ C1 + 8 * K * C0 := by
    intro n i q hq
    have hr := cylRad_pos hq
    have e := dX_mulA (axc_smooth (dn n)).contDiffAt (sP q hq) i
    rw [e]
    have t1 : |axc (dn n) q * dX i Ph q| ≤ C1 := by
      rw [abs_mul]
      calc |axc (dn n) q| * |dX i Ph q| ≤ 1 * C1 := mul_le_mul (axc_mem _ _) (b1 i q hq) (abs_nonneg _) zero_le_one
        _ = C1 := one_mul _
    have t2 : |dX i (axc (dn n)) q * Ph q| ≤ 8 * K * C0 := by
      by_cases hc : 2 * dn n ^ 2 < cylRad q.2 ^ 2
      · have : axc (dn n) =ᶠ[𝓝 q] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_const ((continuous_cylRad.comp continuous_snd).pow 2)).mem_nhds hc] with z hz
          exact axc_one (dpos n) (le_of_lt hz)
        have h0 : dX i (axc (dn n)) q = 0 := by rw [dX, this.fderiv_eq]; simp
        rw [h0, zero_mul, abs_zero]; positivity
      · push Not at hc
        have h1 := dX_axc_le (q := q) hK0 hK (dpos n) i
        have h2 := b0 q hq
        have h3 : dn n ≤ 1 := by
          simp only [dn]; rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have h4 : cylRad q.2 ≤ 2 := by nlinarith [dpos n]
        rw [abs_mul]
        calc |dX i (axc (dn n)) q| * |Ph q| ≤ (K * (2 * cylRad q.2 / dn n ^ 2)) * (C0 * cylRad q.2 ^ 2) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (2 * K * C0 * cylRad q.2) * (cylRad q.2 ^ 2 / dn n ^ 2) := by ring
          _ ≤ (2 * K * C0 * 2) * 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_ (by positivity) (by positivity)
              rw [div_le_iff₀ (by have := dpos n; positivity)]; exact hc
          _ = 8 * K * C0 := by ring
    calc |dX i (axc (dn n)) q * Ph q + axc (dn n) q * dX i Ph q| ≤ _ := abs_add_le _ _
      _ ≤ C1 + 8 * K * C0 := by linarith
  have hlim : ∀ i, ∀ q ∈ OffAx, Tendsto (fun n => dX i (fun q => axc (dn n) q * Ph q) q) atTop (𝓝 (Pg i q)) := by
    intro i q hq
    have hr := cylRad_pos hq
    have hdn : Tendsto (fun n => 2 * dn n ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto dn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (h1.pow 2).const_mul 2
      rwa [zero_pow (by norm_num), mul_zero] at h2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdn.eventually_lt_const (show 0 < cylRad q.2 ^ 2 by positivity)] with n hn
    have : (fun q => axc (dn n) q * Ph q) =ᶠ[𝓝 q] Ph := by
      filter_upwards [(isOpen_lt continuous_const ((continuous_cylRad.comp continuous_snd).pow 2)).mem_nhds hn] with z hz
      rw [axc_one (dpos n) (le_of_lt hz), one_mul]
    rw [hg i q hq, dX, dX, this.fderiv_eq]
  have L : Tendsto (fun n => ∫ q, ∑ i, dX i (fun q => axc (dn n) q * Ph q) q * et i q ∂perMeas per) atTop
      (𝓝 (∫ q, ∑ i, Pg i q * et i q ∂perMeas per)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ∑ i, (C1 + 8 * K * C0) * ‖et i q‖) (fun n => ?_) ?_
      (fun n => ?_) ?_
    · exact (integrable_finsetSum _ fun i _ => ((he i).smul_sp ((sQ n).dX i)).integrable hP).aestronglyMeasurable
    · exact integrable_finsetSum _ fun i _ => ((he i).integrable hP).norm.const_mul _
    · filter_upwards [ae_offAx per] with q hq
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd n i q hq) (norm_nonneg _)
    · filter_upwards [ae_offAx per] with q hq
      exact tendsto_finsetSum _ fun i _ => (hlim i q hq).mul_const _
  simp only [key] at L
  exact tendsto_nhds_unique L tendsto_const_nhds

end NoFeller.Ray
