-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowExt
public import NavierStokesPrevalence.Analysis.AubinLions.SpaceTime
import Mathlib

@[expose] public section

/-!
# Section 6: the pairings of the rescaled paths with the tests converge in `L²` of time
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### Tools -/

theorem enorm_add_sq_le {F : Type*} [NormedAddCommGroup F] (a b : F) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) := by
    have h1 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have := norm_add_le a b
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
    exact_mod_cast h1
  have h2 : ((‖a + b‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ ((2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h
  simpa [enorm_eq_nnnorm] using h2

theorem tendsto_zero_of_sq {ι : Type*} {l : Filter ι} {x : ι → ℝ≥0∞} (h : Tendsto (fun j => x j ^ 2) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  have h1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  refine h1.congr fun j => ?_
  rw [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

section Lint

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]

theorem enorm_sub_sq_Lp (f g : Lp F 2 μ) : ‖f - g‖ₑ ^ 2 = ∫⁻ s, ‖f s - g s‖ₑ ^ 2 ∂μ := by
  rw [enorm_sq_Lp]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with s hs
  rw [hs, Pi.sub_apply]

theorem tendsto_of_lint {f : ℕ → Lp F 2 μ} {g : Lp F 2 μ}
    (h : Tendsto (fun j => ∫⁻ s, ‖f j s - g s‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) : Tendsto f atTop (𝓝 g) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp only [edist_eq_enorm_sub]
  refine tendsto_zero_of_sq ?_
  simpa only [enorm_sub_sq_Lp] using h

end Lint

theorem linD_zero (V φ : E3 → E3) : linD (0 : L2Field) V φ = 0 := by
  rw [linD_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E3 2 (volume : Measure E3)] with y hy
  rw [hy, Pi.zero_apply, inner_zero_left, Pi.zero_apply]

theorem continuous_Iic_integral {κ : ℝ} {f : ℝ → ℝ} (hf : Integrable f (tim κ)) :
    Continuous fun s => ∫ r in Iic s, f r ∂(tim κ) := by
  have h : ∀ s, ∫ r in Iic s, f r ∂(tim κ) = (∫ r in Iic 0, f r ∂(tim κ)) + ∫ r in (0 : ℝ)..s, f r ∂(tim κ) := by
    intro s
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    ring
  rw [funext h]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0)

/-- The integral of the drift as an integral of pairings in `L²`. -/
theorem drift_eq {κ : ℝ} {z : ℝ → L2Field} {Z K : Lp L2Field 2 (tim κ)} (hz : Z =ᵐ[tim κ] z)
    {V : ℝ → E3 → E3} {φ : E3 → E3} (hK : ∀ᵐ s ∂(tim κ), (K s : L2Field) =ᵐ[volume] linK (V s) φ)
    {σ s : ℝ} (hσ : κ ≤ σ) (hs : σ ≤ s) (hs1 : s ≤ 1) (h0 : ∀ r ≤ σ, z r = 0) :
    ∫ r in σ..s, linD (z r) (V r) φ = ∫ r in Iic s, (inner ℝ (Z r) (K r) : ℝ) ∂(tim κ) := by
  have h1 : ∫ r in Iic s, (inner ℝ (Z r) (K r) : ℝ) ∂(tim κ) = ∫ r in Iic s, linD (z r) (V r) φ ∂(tim κ) := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hz, hK] with r h2 h3
    rw [h2, linD_eq_inner' _ _ h3]
  rw [h1, Measure.restrict_restrict measurableSet_Iic, intervalIntegral.integral_of_le hs]
  refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Iic.inter measurableSet_Icc)
    (fun r hr => ⟨hr.2, hσ.trans hr.1.le, hr.2.trans hs1⟩) fun r hr => ?_).symm
  have : r ≤ σ := by
    by_contra hlt
    exact hr.2 ⟨not_le.1 hlt, hr.1.1⟩
  rw [h0 r this, linD_zero]

/-! ### The limit of the pairings -/

section Pairings

variable {U : ℝ → E3 → E3} {κ : ℝ} {W : Blow U κ} {sub : ℕ → ℕ} {θ0 σ0 h0 : ℝ} {z0 : L2Field}
  {Z : Lp L2Field 2 (tim κ)}

/-- The coefficients of the drift converge in `L²`. -/
theorem Blow.Ext.exists_K (H : W.Ext sub θ0 σ0 h0 z0 Z) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ)
    {K0 : Lp L2Field 2 (tim κ)} (hK0 : ∀ᵐ s ∂(tim κ), (K0 s : L2Field) =ᵐ[volume] linK (ust U θ0 s) φ) :
    ∃ K : ℕ → Lp L2Field 2 (tim κ),
      (∀ᶠ j in atTop, ∀ᵐ s ∂(tim κ), (K j s : L2Field) =ᵐ[volume] linK (W.V (sub j) s) φ) ∧
      Tendsto K atTop (𝓝 K0) := by
  obtain ⟨B, -, hB⟩ := W.V_bdd
  have h1 : ∀ j, ∃ K : Lp L2Field 2 (tim κ), (∀ s ∈ Icc κ 1, ∀ y, ‖W.V (sub j) s y‖ ≤ B) →
      ∀ᵐ s ∂(tim κ), (K s : L2Field) =ᵐ[volume] linK (W.V (sub j) s) φ := by
    intro j
    by_cases h : ∀ s ∈ Icc κ 1, ∀ y, ‖W.V (sub j) s y‖ ≤ B
    · obtain ⟨K, hK⟩ := exists_linK_curve (W.V_meas (sub j)) h hφ
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose K hK using h1
  have hB' := H.mono.tendsto_atTop.eventually hB
  refine ⟨K, hB'.mono fun j hj => hK j hj, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : E3)
  set S : ℝ := ∑ i, ‖tLp (test_deriv hφ i)‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set m : ℝ := (measureUnivNNReal (tim κ) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ with hm
  have hm0 : 0 ≤ m := by positivity
  set η : ℝ := ε / (2 * m * S + 1) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hB', H.V_lim R η hη0] with j h2 h3
  rw [dist_eq_norm]
  have h4 : ‖K j - K0‖ ≤ m * (2 * η * S) := by
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [hK j h2, hK0, Lp.coeFn_sub (K j) K0, ae_restrict_mem measurableSet_Icc] with s h5 h6 h7 h8
    rw [h7, Pi.sub_apply]
    exact norm_linK_Lp_sub_le hφ hη0.le (fun y hy => h3 s h8 y (by simpa using hR hy)) h5 h6
  refine h4.trans_lt ?_
  have h5 : m * (2 * η * S) = ε * (2 * m * S) / (2 * m * S + 1) := by rw [hη]; ring
  rw [h5, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The limit of the pairings with a test. -/
noncomputable def limC (σ0 h0 : ℝ) (z0 : L2Field) {κ : ℝ} (Z K0 : Lp L2Field 2 (tim κ)) (f : L2Field) : ℝ → ℝ :=
  (Ioo σ0 h0).indicator fun s => (inner ℝ z0 f : ℝ) + ∫ r in Iic s, (inner ℝ (Z r) (K0 r) : ℝ) ∂(tim κ)

theorem measurable_limC (σ0 h0 : ℝ) (z0 : L2Field) (Z K0 : Lp L2Field 2 (tim κ)) (f : L2Field) :
    Measurable (limC σ0 h0 z0 Z K0 f) :=
  (continuous_const.add (continuous_Iic_integral (L2.integrable_inner Z K0))).measurable.indicator measurableSet_Ioo

theorem abs_limC_le {a b : ℝ} {z0 : L2Field} {Z K0 : Lp L2Field 2 (tim κ)} {f : L2Field} {M m k : ℝ}
    (h1 : ‖z0‖ ≤ M) (h2 : ‖Z‖ ≤ m) (h3 : ‖K0‖ ≤ k) (s : ℝ) :
    ‖limC a b z0 Z K0 f s‖ ≤ M * ‖f‖ + m * k := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  have hm : 0 ≤ m := (norm_nonneg _).trans h2
  have hk : 0 ≤ k := (norm_nonneg _).trans h3
  refine (norm_indicator_le_norm_self _ _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · exact (abs_setIntegral_inner_le measurableSet_Iic).trans (mul_le_mul h2 h3 (norm_nonneg _) hm)

/-- The approximate limits converge almost everywhere. -/
theorem Blow.Ext.tendsto_limC (H : W.Ext sub θ0 σ0 h0 z0 Z) {K : ℕ → Lp L2Field 2 (tim κ)}
    {K0 : Lp L2Field 2 (tim κ)} (hK : Tendsto K atTop (𝓝 K0)) (f : L2Field) {s : ℝ} (h1 : s ≠ σ0) (h2 : s ≠ h0) :
    Tendsto (fun j => limC (W.σ (sub j)) (W.h (sub j)) (W.z0 (sub j)) (W.ZL (sub j)) (K j) f s) atTop
      (𝓝 (limC σ0 h0 z0 Z K0 f s)) := by
  have h3 := AubinLions.tendsto_indicator_Ioo H.σ_lim H.h_lim h1 h2
  by_cases hs : s ∈ Ioo σ0 h0
  · have h4 := (H.z0_lim f).add (H.Z_lim.setIntegral (fun j => W.norm_ZL_le _) hK (measurableSet_Iic (a := s)))
    rw [limC, indicator_of_mem hs]
    refine h4.congr' (h3.mono fun j hj => ?_)
    beta_reduce
    rw [limC, indicator_of_mem (hj.2 hs)]
  · rw [limC, indicator_of_notMem hs]
    refine tendsto_const_nhds.congr' (h3.mono fun j hj => ?_)
    beta_reduce
    rw [limC, indicator_of_notMem fun h => hs (hj.1 h)]

/-- The pairing of a path with a test is the approximate limit plus the error. -/
theorem Blow.pair_eq (W : Blow U κ) (n j : ℕ) {K : Lp L2Field 2 (tim κ)}
    (hK : ∀ᵐ s ∂(tim κ), (K s : L2Field) =ᵐ[volume] linK (W.V j s) (testSeq n))
    (he : ∀ᵐ s, s ∈ Ioo (W.σ j) (W.h j) →
      ∫ y, inner ℝ (W.z j s y) (testSeq n y) = (∫ y, inner ℝ (W.z0 j y) (testSeq n y))
        + (∫ r in W.σ j..s, linD (W.z j r) (W.V j r) (testSeq n)) + W.e j n s) :
    ∀ᵐ s ∂(tim κ), pairL (tim κ) (tLp (testSeq_sol n).1) (W.ZL j) s =
      limC (W.σ j) (W.h j) (W.z0 j) (W.ZL j) K (tLp (testSeq_sol n).1) s
        + (Ioo (W.σ j) (W.h j)).indicator (W.e j n) s := by
  filter_upwards [pairL_ae (tLp (testSeq_sol n).1) (W.ZL j), W.ZL_ae j, ae_restrict_of_ae he] with s h1 h2 h3
  rw [h1, h2]
  by_cases hs : s ∈ Ioo (W.σ j) (W.h j)
  · rw [limC, indicator_of_mem hs, indicator_of_mem hs, inner_tLp, inner_tLp, h3 hs]
    rw [drift_eq (W.ZL_ae j) hK (W.σ_ge j) hs.1.le (hs.2.le.trans (W.h_le j))
      fun r hr => W.z_off j r fun h => absurd h.1 (not_lt.2 hr)]
  · rw [limC, indicator_of_notMem hs, indicator_of_notMem hs, W.z_off j s hs, inner_zero_left, add_zero]

/-- The errors tend to zero. -/
theorem Blow.Ext.error_tendsto (H : W.Ext sub θ0 σ0 h0 z0 Z) (n : ℕ) :
    Tendsto (fun j => ∫⁻ s, ‖(Ioo (W.σ (sub j)) (W.h (sub j))).indicator (W.e (sub j) n) s‖ₑ ^ 2 ∂(tim κ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((W.e_zero n).comp H.mono.tendsto_atTop) (fun _ => bot_le) fun j => ?_
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (le_of_eq ?_)
  rw [Function.comp_apply, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo (W.σ (sub j)) (W.h (sub j))
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]
    simp

/-- The pairings with a test of the family converge in `L²` of time, and the limit is known. -/
theorem Blow.Ext.pair_test (H : W.Ext sub θ0 σ0 h0 z0 Z) (n : ℕ) {K0 : Lp L2Field 2 (tim κ)}
    (hK0 : ∀ᵐ s ∂(tim κ), (K0 s : L2Field) =ᵐ[volume] linK (ust U θ0 s) (testSeq n)) :
    Tendsto (fun j => pairL (tim κ) (tLp (testSeq_sol n).1) (W.ZL (sub j))) atTop
        (𝓝 (pairL (tim κ) (tLp (testSeq_sol n).1) Z)) ∧
      ∀ᵐ s ∂(tim κ), (inner ℝ (Z s) (tLp (testSeq_sol n).1) : ℝ) =
        limC σ0 h0 z0 Z K0 (tLp (testSeq_sol n).1) s := by
  obtain ⟨K, hK, hKl⟩ := H.exists_K (testSeq_sol n).1 hK0
  set f := tLp (testSeq_sol n).1 with hf
  set Q : ℝ := W.M * ‖f‖ + √W.M * (‖K0‖ + 1) with hQ
  set q : ℕ → ℝ → ℝ := fun j => limC (W.σ (sub j)) (W.h (sub j)) (W.z0 (sub j)) (W.ZL (sub j)) (K j) f with hq
  set c : ℝ → ℝ := limC σ0 h0 z0 Z K0 f with hc
  have hcm : Measurable c := measurable_limC _ _ _ _ _ _
  have hqm : ∀ j, Measurable (q j) := fun j => measurable_limC _ _ _ _ _ _
  have hcb : ∀ s, ‖c s‖ ≤ Q := abs_limC_le H.norm_z0_le H.norm_Z_le (by linarith)
  have hKb : ∀ᶠ j in atTop, ‖K j‖ ≤ ‖K0‖ + 1 :=
    (hKl.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hqb : ∀ᶠ j in atTop, ∀ s, ‖q j s‖ ≤ Q := hKb.mono fun j hj =>
    abs_limC_le (W.z0_le _) (W.norm_ZL_le _) hj
  have hcL : MemLp c 2 (tim κ) := MemLp.of_bound hcm.aestronglyMeasurable Q (Eventually.of_forall hcb)
  have t1 : Tendsto (fun j => ∫⁻ s, ‖q j s - c s‖ₑ ^ 2 ∂(tim κ)) atTop (𝓝 0) := by
    have : Tendsto (fun j => ∫⁻ s, ‖q j s - c s‖ₑ ^ 2 ∂(tim κ)) atTop (𝓝 (∫⁻ _, 0 ∂(tim κ))) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (Q + Q) ^ 2)
        (Eventually.of_forall fun j => (((hqm j).sub hcm).enorm).pow_const 2) ?_ ?_ ?_
      · filter_upwards [hqb] with j hj
        refine Eventually.of_forall fun s => ?_
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (hj s) (hcb s)))
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
      · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume σ0), ae_restrict_of_ae (Measure.ae_ne volume h0)]
          with s h1 h2
        have h3 := ((H.tendsto_limC hKl f h1 h2).sub_const (c s)).enorm
        rw [sub_self, enorm_zero] at h3
        simpa using ENNReal.Tendsto.pow (n := 2) h3
    simpa using this
  have t2 := (t1.add (H.error_tendsto n))
  have t3 := ENNReal.Tendsto.const_mul (a := 2) t2 (Or.inr (by simp))
  rw [add_zero, mul_zero] at t3
  have t4 : Tendsto (fun j => pairL (tim κ) f (W.ZL (sub j))) atTop (𝓝 (hcL.toLp c)) := by
    refine tendsto_of_lint (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t3
      (Eventually.of_forall fun _ => bot_le) ?_)
    filter_upwards [hK, H.mono.tendsto_atTop.eventually (W.equation n)] with j h1 h2
    have hm1 : Measurable fun s => ‖q j s - c s‖ₑ ^ 2 := ((hqm j).sub hcm).enorm.pow_const 2
    rw [← lintegral_add_left hm1,
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [W.pair_eq n (sub j) h1 h2, hcL.coeFn_toLp] with s h3 h4
    rw [h3, h4, add_sub_right_comm]
    exact enorm_add_sq_le _ _
  have t5 := H.Z_lim.pairL_eq t4
  refine ⟨by rw [t5]; exact t4, ?_⟩
  filter_upwards [pairL_ae f Z, hcL.coeFn_toLp] with s h1 h2
  rw [← h1, t5, h2]

end Pairings

end NoFeller.Stp
