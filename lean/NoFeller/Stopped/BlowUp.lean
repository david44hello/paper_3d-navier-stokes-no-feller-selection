-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowTests
public import NoFeller.Stopped.BlowStrong
public import NoFeller.Stopped.BlowEst
import Mathlib

@[expose] public section

/-!
# Section 6: compactness of the rescaled paths on `ℝ³`
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- Extraction of a limit. -/
theorem Blow.exists_limit {U : ℝ → E3 → E3} {κ : ℝ} (hκ : 0 < κ) (W : Blow U κ)
    (hU : Continuous (Function.uncurry U)) {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) {per : ℝ}
    (hper : 0 < per) (hUp : ∀ τ, U (τ + per) = U τ) :
    ∃ (sub : ℕ → ℕ) (θ0 σ0 h0 : ℝ) (z0 : L2Field) (z : ℝ → L2Field), StrictMono sub ∧
      Tendsto (fun j => W.σ (sub j)) atTop (𝓝 σ0) ∧ Tendsto (fun j => W.h (sub j)) atTop (𝓝 h0) ∧
      (∀ e : L2Field, Tendsto (fun j => (inner ℝ (W.z0 (sub j)) e : ℝ)) atTop (𝓝 (inner ℝ z0 e))) ∧
      AEStronglyMeasurable z volume ∧ (∀ s, s ∉ Ioo σ0 h0 → z s = 0) ∧
      ∫⁻ s, ‖z s‖ₑ ^ 2 ≤ W.M ∧
      LimSol U θ0 σ0 h0 z0 z ∧
      (∀ R : ℝ, ∀ η > 0, ∀ᶠ j in atTop, ∀ s ∈ Icc κ 1, ∀ y, ‖y‖ ≤ R →
        ‖W.V (sub j) s y - ust U θ0 s y‖ ≤ η) ∧
      ∀ R : ℝ, Tendsto (fun j => ∫⁻ s, ∫⁻ y in Metric.ball (0 : E3) R,
        ‖W.z (sub j) s y - z s y‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨sub, θ0, σ0, h0, z0, Z, H⟩ := W.exists_ext hκ hU hper hUp
  exact ⟨sub, θ0, σ0, h0, z0, limZ σ0 h0 Z, H.mono, H.σ_lim, H.h_lim, H.z0_lim, H.limZ_meas,
    fun s hs => by rw [limZ, indicator_of_notMem hs], H.limZ_sq, H.limSol hκ hU hUb, H.V_lim,
    H.strong_lint hκ hU hUb⟩

/-- No sequence of rescaled paths keeps a definite amount of `‖V z‖²` on `(1/e, 1)` when the interval
of logarithmic time is long. -/
theorem no_blow {lam : ℝ} (Q : Profile lam) {a : ℝ} (ha : lam < a) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : Blow Q.U (Real.exp (-N)),
      (∀ j, ‖W.z0 j‖ ^ 2 ≤ 2 * W.σ j ^ (1 / 2 + 2 * a)) →
      (∀ j, Real.exp (1 - N) < W.σ j → W.z0 j = 0) →
      ¬ ∀ j, ENNReal.ofReal (c / (N + 1)) ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1,
        ENNReal.ofReal (s ^ (-(1 / 2 + 2 * a))) * ∫⁻ y, ‖W.V j s y‖ₑ ^ 2 * ‖W.z j s y‖ₑ ^ 2 := by
  obtain ⟨C, hC, hG⟩ := LimSol.growth Q (β := (lam + a) / 2) (by linarith)
  obtain ⟨CU, hCU⟩ := Q.U_bounded 0
  have hUb : ∀ τ y, ‖Q.U τ y‖ ≤ CU := fun τ y => by
    have := hCU τ y
    rwa [norm_iteratedFDeriv_zero] at this
  have hUc : Continuous (Function.uncurry Q.U) := Q.U_smooth.continuous
  have hCU0 : 0 ≤ CU := (norm_nonneg _).trans (hUb 0 0)
  set BU : ℝ := (√(Real.exp (-1)))⁻¹ * CU with hBU
  have hBU0 : 0 ≤ BU := by positivity
  set D : ℝ := 2 * C ^ 2 * Real.exp |1 / 2 + (lam + a)| with hD
  have hD0 : 0 ≤ D := by positivity
  set S : ℝ := Real.exp |1 / 2 + 2 * a| with hS
  have hS0 : 0 < S := Real.exp_pos _
  obtain ⟨N₀, hN1, hN₀⟩ := exists_large (γ := a - lam) (by linarith) hc (S * ((BU + 1) ^ 2 * 2 * D))
  refine ⟨N₀, fun N hN W hz hz0 hlow => ?_⟩
  obtain ⟨sub, θ0, σ0, h0, z0, z, hsub, hσ, hh, hzw, -, hoff, -, hL, hV, hst⟩ :=
    W.exists_limit (Real.exp_pos _) hUc hUb Q.per_pos Q.U_periodic
  set T : ℝ := D * Real.exp ((1 - N) * (a - lam)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hsmall := limit_small ha hG (σ := fun j => W.σ (sub j)) (zs := fun j => W.z0 (sub j))
    (fun j => W.σ_ge _) (fun j => hz _) (fun j => hz0 _) hσ hzw (le_of_tendsto' hh fun j => W.h_le _) hoff hL
  obtain ⟨B, -, hB⟩ := W.V_bdd
  obtain ⟨CV, hCV⟩ := W.V_tail
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1.trans hN
  have hI : ∀ s ∈ Ioo (Real.exp (-1)) 1, s ∈ Icc (Real.exp (-N)) 1 := fun s hs =>
    ⟨(Real.exp_le_exp.2 (by linarith)).trans hs.1.le, hs.2.le⟩
  have key : ∀ η : ℝ, 0 < η → ENNReal.ofReal (c / (N + 1)) ≤
      ENNReal.ofReal S * (ENNReal.ofReal (BU + 1) ^ 2 * 2 * ENNReal.ofReal T + ENNReal.ofReal η ^ 2 * W.M) := by
    intro η hη
    set R : ℝ := 2 * |CV| / η with hR
    have t1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B ^ 2 * 2) (hst R) (Or.inr (by finiteness))
    rw [mul_zero] at t1
    have t2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal S) ((t1.add_const
      (ENNReal.ofReal (BU + 1) ^ 2 * 2 * ENNReal.ofReal T)).add_const (ENNReal.ofReal η ^ 2 * W.M))
      (Or.inr ENNReal.ofReal_ne_top)
    rw [zero_add] at t2
    refine ge_of_tendsto t2 ?_
    filter_upwards [hsub.tendsto_atTop.eventually hB, hsub.tendsto_atTop.eventually (hCV (η / 2) (by positivity)),
      hV R 1 one_pos] with j h2 h3 h4
    refine (hlow (sub j)).trans (blow_left_le (fun s hs => h2 s (hI s hs)) (fun s hs y hy => ?_)
      (fun s hs y hy => ?_) hsmall (W.z_meas _) (W.z_sq _))
    · have h5 := h4 s (hI s hs) y hy
      have h6 := norm_ust_le hUb (Real.exp_pos (-1)) θ0 hs.1.le y
      have h7 := norm_le_norm_add_norm_sub' (W.V (sub j) s y) (ust Q.U θ0 s y)
      linarith
    · have h5 := h3 s (hI s hs) y
      have h6 : 0 < 1 + ‖y‖ := by positivity
      have h7 : CV / (1 + ‖y‖) ≤ η / 2 := by
        rw [div_le_iff₀ h6]
        rw [hR, div_le_iff₀ hη] at hy
        nlinarith [le_abs_self CV]
      linarith
  have t3 : Tendsto (fun n : ℕ => ENNReal.ofReal S * (ENNReal.ofReal (BU + 1) ^ 2 * 2 * ENNReal.ofReal T
      + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 * W.M)) atTop
      (𝓝 (ENNReal.ofReal S * (ENNReal.ofReal (BU + 1) ^ 2 * 2 * ENNReal.ofReal T))) := by
    have h1 := ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero, zero_pow two_ne_zero] at h1
    have h2 := ENNReal.Tendsto.mul_const (b := (W.M : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rw [zero_mul] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal S)
      (h2.const_add (ENNReal.ofReal (BU + 1) ^ 2 * 2 * ENNReal.ofReal T)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [add_zero] at h3
  have h8 := ge_of_tendsto' t3 fun n => key (1 / ((n : ℝ) + 1)) (by positivity)
  have h9 : ENNReal.ofReal S * (ENNReal.ofReal (BU + 1) ^ 2 * 2 * ENNReal.ofReal T) =
      ENNReal.ofReal (S * ((BU + 1) ^ 2 * 2 * T)) := by
    rw [ENNReal.ofReal_mul (p := S) hS0.le, ENNReal.ofReal_mul (p := (BU + 1) ^ 2 * 2) (by positivity),
      ENNReal.ofReal_mul (p := (BU + 1) ^ 2) (by positivity), ENNReal.ofReal_pow (p := BU + 1) (by positivity),
      ENNReal.ofReal_ofNat]
  rw [h9, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
  have h10 := hN₀ N hN
  have h11 : S * ((BU + 1) ^ 2 * 2 * D) * Real.exp ((1 - N) * (a - lam)) = S * ((BU + 1) ^ 2 * 2 * T) := by
    rw [hT]
    ring
  linarith

end NoFeller.Stp
