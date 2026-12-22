-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundRes

@[expose] public section

/-!
# Section 6: a field without divergence is orthogonal to gradients, without compact support
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- Smooth cutoffs with bounded gradients. -/
theorem exists_cutoffs : ∃ (χ : ℕ → E3 → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ n, ContDiff ℝ ∞ (χ n)) ∧
    (∀ n, HasCompactSupport (χ n)) ∧ (∀ n x, ‖χ n x‖ ≤ 1) ∧
    (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ K / (n + 1)) ∧ ∀ x, ∀ᶠ n in atTop, χ n x = 1 := by
  let β : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨K, hK⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hβ.continuous_fderiv (by simp))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℝ)⁻¹ := fun n => by positivity
  refine ⟨fun n x => β ((n + 1 : ℝ)⁻¹ • x), K, hK0, fun n => hβ.comp (contDiff_const_smul _),
    fun n => ?_, fun n x => ?_, fun n x => ?_, fun x => ?_⟩
  · exact β.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (hpos n).ne')
  · rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]
    exact β.le_one
  · have h1 : HasFDerivAt (fun x : E3 => (n + 1 : ℝ)⁻¹ • x)
        ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
      ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E3).hasFDerivAt
    have h2 := ((hβ.differentiable (by simp) ((n + 1 : ℝ)⁻¹ • x)).hasFDerivAt.comp x h1).fderiv
    change ‖fderiv ℝ (β ∘ fun x : E3 => (n + 1 : ℝ)⁻¹ • x) x‖ ≤ _
    rw [h2, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hpos n), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (hpos n).le
  · filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n),
      inv_mul_le_iff₀ (by positivity)]
    have h1 : ‖x‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    change ‖x‖ ≤ (n + 1) * 1
    linarith

/-- `∫ Y · ∇p = 0` for a field `Y` without divergence, when `p`, `∇p` and `Y` are square
integrable. -/
theorem integral_flow_zero {p : E3 → ℝ} {Y : E3 → E3} (hp : Per D p) (hY : Per D Y)
    (hd : ∀ x, div3 Y x = 0) (hp2 : MemLp p 2 D.vol) (hdp : MemLp (fderiv ℝ p) 2 D.vol)
    (hY2 : MemLp Y 2 D.vol) : ∫ x, fderiv ℝ p x (Y x) ∂D.vol = 0 := by
  by_cases hD : D ≠ .space
  · exact integral_div_zero (hp.isTest hD) hY hd
  rw [not_not] at hD
  obtain ⟨χ, K, hK, hs, hc, hb, hdb, h1⟩ := exists_cutoffs
  have ht : ∀ n, D.IsTest fun x => χ n x * p x := fun n =>
    ⟨(hs n).mul hp.smooth, fun _ => (hc n).mul_right, fun h => absurd hD h⟩
  have h0 : ∀ n, ∫ x, fderiv ℝ (fun x => χ n x * p x) x (Y x) ∂D.vol = 0 := fun n =>
    integral_div_zero (ht n) hY hd
  have hder : ∀ n x, fderiv ℝ (fun x => χ n x * p x) x (Y x)
      = χ n x * fderiv ℝ p x (Y x) + p x * fderiv ℝ (χ n) x (Y x) := fun n x => by
    rw [fderiv_fun_mul ((hs n).differentiable (by simp) x) (hp.smooth.differentiable (by simp) x)]
    rfl
  have hI1 : Integrable (fun x => ‖fderiv ℝ p x‖ * ‖Y x‖) D.vol :=
    hdp.norm.integrable_mul hY2.norm
  have hI2 : Integrable (fun x => ‖p x‖ * ‖Y x‖) D.vol := hp2.norm.integrable_mul hY2.norm
  have hdn : ∀ (n : ℕ) x, ‖p x * fderiv ℝ (χ n) x (Y x)‖ ≤ (K / (n + 1)) * (‖p x‖ * ‖Y x‖) := by
    intro n x
    rw [norm_mul]
    calc ‖p x‖ * ‖fderiv ℝ (χ n) x (Y x)‖ ≤ ‖p x‖ * (K / (n + 1) * ‖Y x‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hdb n x)
      _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K |>.comp (tendsto_add_atTop_nat 1) |>.congr
      fun n => by simp
  have key : Tendsto (fun n => ∫ x, fderiv ℝ (fun x => χ n x * p x) x (Y x) ∂D.vol) atTop
      (𝓝 (∫ x, fderiv ℝ p x (Y x) ∂D.vol)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖fderiv ℝ p x‖ * ‖Y x‖ + K * (‖p x‖ * ‖Y x‖)) (fun n => ?_)
      (hI1.add (hI2.const_mul K)) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact ((((hs n).mul hp.smooth).continuous_fderiv (by simp)).clm_apply
        hY.smooth.continuous).aestronglyMeasurable
    · rw [hder]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hdn n x).trans ?_))
      · rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hb n x)).trans ?_
        exact ContinuousLinearMap.le_opNorm _ _
      · refine mul_le_mul_of_nonneg_right (div_le_self hK ?_) (by positivity)
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · simp only [hder]
      have h2 : Tendsto (fun n => χ n x * fderiv ℝ p x (Y x)) atTop (𝓝 (fderiv ℝ p x (Y x))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1 x] with n hn
        rw [hn, one_mul]
      have h3 : Tendsto (fun n => p x * fderiv ℝ (χ n) x (Y x)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (hdn · x) ?_
        simpa using hlim.mul_const (‖p x‖ * ‖Y x‖)
      simpa using h2.add h3
  simp only [h0] at key
  exact (tendsto_nhds_unique key tendsto_const_nhds)

end NoFeller.Stp
