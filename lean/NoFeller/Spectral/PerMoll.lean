-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib

@[expose] public section

/-!
# Mollification in time and periodic tests
-/

namespace NoFeller.Spectral

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff

/-- The periodic extension of a function with support near zero. -/
noncomputable def perExt (P : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ρ (x - P * round (x / P))

theorem abs_sub_round_mul {P : ℝ} (hP : 0 < P) (x : ℝ) : |x - P * round (x / P)| ≤ P / 2 := by
  have h := abs_sub_round (x / P)
  have e : x - P * round (x / P) = P * (x / P - round (x / P)) := by field_simp
  rw [e, abs_mul, abs_of_pos hP]; nlinarith

theorem perExt_eventuallyEq {P : ℝ} (hP : 0 < P) (x₀ : ℝ) : ∀ᶠ x in 𝓝 x₀, ∀ ρ : ℝ → ℝ, (∀ x, P / 4 ≤ |x| → ρ x = 0) →
    perExt P ρ x = ρ (x - P * round (x₀ / P)) := by
  filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < P / 8 by positivity)] with x hx ρ h0
  rw [Metric.mem_ball, Real.dist_eq] at hx
  unfold perExt
  rcases eq_or_ne (round (x / P)) (round (x₀ / P)) with h | h
  · rw [h]
  · have h1 := abs_sub_round_mul hP x
    have h2 := abs_sub_round_mul hP x₀
    have h3 : P ≤ |P * (round (x / P) : ℝ) - P * (round (x₀ / P) : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hP]
      have : (1 : ℝ) ≤ |(round (x / P) : ℝ) - (round (x₀ / P) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
      nlinarith
    have h4 : P ≤ |x - P * round (x / P)| + |x - P * round (x₀ / P)| := by
      refine h3.trans ?_
      rw [show P * (round (x / P) : ℝ) - P * (round (x₀ / P) : ℝ) = (x - P * round (x₀ / P)) - (x - P * round (x / P)) by ring, add_comm]
      exact abs_sub _ _
    have h5 : |x - P * round (x₀ / P)| ≤ |x - x₀| + |x₀ - P * round (x₀ / P)| := by
      rw [show x - P * round (x₀ / P) = (x - x₀) + (x₀ - P * round (x₀ / P)) by ring]; exact abs_add_le _ _
    rw [h0 _ (by linarith), h0 _ (by linarith)]

theorem contDiff_perExt {P : ℝ} (hP : 0 < P) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, P / 4 ≤ |x| → ρ x = 0) :
    ContDiff ℝ ∞ (perExt P ρ) := contDiff_iff_contDiffAt.2 fun x₀ => by
  refine ContDiffAt.congr_of_eventuallyEq (f := fun x => ρ (x - P * round (x₀ / P))) ?_ ?_
  · exact (hρ.comp (contDiff_id.sub contDiff_const)).contDiffAt
  · filter_upwards [perExt_eventuallyEq hP x₀] with x hx using hx ρ h0

theorem hasDerivAt_perExt {P : ℝ} (hP : 0 < P) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, P / 4 ≤ |x| → ρ x = 0)
    (h0' : ∀ x, P / 4 ≤ |x| → deriv ρ x = 0) (x₀ : ℝ) : HasDerivAt (perExt P ρ) (perExt P (deriv ρ) x₀) x₀ := by
  have h1 := (perExt_eventuallyEq hP x₀).self_of_nhds (deriv ρ) h0'
  rw [h1]
  have h2 : HasDerivAt (fun x => ρ (x - P * round (x₀ / P))) (deriv ρ (x₀ - P * round (x₀ / P))) x₀ := by
    have h3 := (hρ.differentiable (by simp) (x₀ - P * round (x₀ / P))).hasDerivAt
    have h4 := HasDerivAt.comp x₀ h3 ((hasDerivAt_id x₀).sub_const (P * round (x₀ / P)))
    rw [mul_one] at h4; exact h4
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [perExt_eventuallyEq hP x₀] with x hx using hx ρ h0

theorem perExt_periodic {P : ℝ} (hP : 0 < P) (ρ : ℝ → ℝ) (x : ℝ) : perExt P ρ (x + P) = perExt P ρ x := by
  unfold perExt
  rw [add_div, div_self hP.ne', round_add_one]
  congr 1; push_cast; ring

theorem perExt_eq {P : ℝ} (hP : 0 < P) (ρ : ℝ → ℝ) {x : ℝ} (hx : |x| < P / 2) : perExt P ρ x = ρ x := by
  have h : round (x / P) = 0 := by
    have h1 := abs_sub_round (x / P)
    have h2 : |x / P| < 1 / 2 := by rw [abs_div, abs_of_pos hP, div_lt_iff₀ hP]; linarith
    have h3 : |(round (x / P) : ℝ)| < 1 := by
      have h4 : |(round (x / P) : ℝ)| ≤ |x / P| + |x / P - round (x / P)| := by
        have := abs_sub (x / P) (x / P - round (x / P)); rwa [sub_sub_cancel] at this
      linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  unfold perExt; rw [h]; simp

section Conv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mollified curve. -/
noncomputable def moll (ρ : ℝ → ℝ) (g : ℝ → E) (t : ℝ) : E := ∫ s, ρ s • g (t - s)

theorem moll_eq_conv (ρ : ℝ → ℝ) (g : ℝ → E) : moll ρ g = (ρ ⋆[lsmul ℝ ℝ, volume] g) := rfl

/-- Mollification of a periodic curve is integration over one period against a periodic function. -/
theorem moll_eq {P : ℝ} (hP : 0 < P) {ρ : ℝ → ℝ} (h0 : ∀ x, P / 4 ≤ |x| → ρ x = 0) {g : ℝ → E} (hg : ∀ t, g (t + P) = g t) (t : ℝ) :
    moll ρ g t = ∫ r in (0 : ℝ)..P, perExt P ρ (t - r) • g r := by
  have h1 : moll ρ g t = ∫ r, ρ (t - r) • g r := by
    unfold moll
    rw [← integral_sub_left_eq_self (fun r => ρ (t - r) • g r) volume t]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [sub_sub_cancel])
  have h2 : ∫ r, ρ (t - r) • g r = ∫ r in Ioo (t - P / 2) (t - P / 2 + P), perExt P ρ (t - r) • g r := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (t - P / 2) (t - P / 2 + P))]
    · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have : |t - r| < P / 2 := abs_lt.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simp only [perExt_eq hP ρ this]
    · intro r hr
      rw [h0, zero_smul]
      by_contra hcon
      rw [not_le, abs_lt] at hcon
      exact hr ⟨by linarith [hcon.2], by linarith [hcon.1]⟩
  have hper : Function.Periodic (fun r => perExt P ρ (t - r) • g r) P := fun r => by
    simp only
    rw [hg, ← perExt_periodic hP ρ (t - (r + P))]; congr 2; ring
  have h3 := hper.intervalIntegral_add_eq (t - P / 2) 0
  rw [zero_add] at h3
  rw [h1, h2, ← h3, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

variable {ρ : ℝ → ℝ} {g : ℝ → E}

theorem integrable_moll (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hg : LocallyIntegrable g) (t : ℝ) :
    Integrable fun s => ρ s • g (t - s) :=
  hc.convolutionExists_left (L := lsmul ℝ ℝ) hρ hg t

theorem continuous_moll (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hg : LocallyIntegrable g) : Continuous (moll ρ g) :=
  hc.continuous_convolution_left (L := lsmul ℝ ℝ) hρ hg

theorem clm_moll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hg : LocallyIntegrable g) (t : ℝ) :
    L (moll ρ g t) = moll ρ (fun r => L (g r)) t := by
  unfold moll
  rw [← L.integral_comp_comm (integrable_moll hρ hc hg t)]
  exact integral_congr_ae (Eventually.of_forall fun s => map_smul L _ _)

theorem hasDerivAt_moll {g : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hg : LocallyIntegrable g) (t : ℝ) :
    HasDerivAt (moll ρ g) (moll (deriv ρ) g t) t :=
  hc.hasDerivAt_convolution_left (L := lsmul ℝ ℝ) (hρ.of_le (by simp)) hg t

/-- The `L¹` norm of a mollified nonnegative function on an interval. -/
theorem integral_moll_le {g : ℝ → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) {d : ℝ} (h0 : ∀ x, d ≤ |x| → ρ x = 0)
    (hg : LocallyIntegrable g) (hg0 : ∀ x, 0 ≤ g x) (a b : ℝ) :
    ∫ t in Ioo a b, moll ρ g t ≤ ∫ t in Icc (a - d) (b + d), g t := by
  have hc : HasCompactSupport ρ := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) d) fun x hx => h0 x (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hx; exact hx.le)
  set q : ℝ → ℝ := (Icc (a - d) (b + d)).indicator g with hq
  have hqi : Integrable q := (integrable_indicator_iff measurableSet_Icc).2 (hg.integrableOn_isCompact isCompact_Icc)
  have hq0 : ∀ x, 0 ≤ q x := fun x => indicator_nonneg (fun x _ => hg0 x) x
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hc
  have hci : Integrable (moll ρ q) := hρi.integrable_convolution (lsmul ℝ ℝ) hqi
  have h1 : ∫ t, moll ρ q t = ∫ t in Icc (a - d) (b + d), g t := by
    rw [moll_eq_conv, integral_convolution (lsmul ℝ ℝ) hρi hqi, hρ1, hq, integral_indicator measurableSet_Icc]
    exact one_mul _
  rw [← h1]
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_)) (setIntegral_le_integral hci
    (Eventually.of_forall fun t => integral_nonneg fun s => mul_nonneg (hρ0 _) (hq0 _)))
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  by_cases hs : d ≤ |s|
  · rw [h0 s hs, zero_smul, zero_smul]
  · rw [not_le, abs_lt] at hs
    rw [hq, indicator_of_mem (show t - s ∈ Icc (a - d) (b + d) from ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩)]

end Conv

end NoFeller.Spectral
