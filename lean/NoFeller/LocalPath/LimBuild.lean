-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.LimTools
import Mathlib

@[expose] public section

/-!
# The limit of the rescaled paths solves the linearized equation
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The pairing with a localized test. -/
theorem cs_cut {f : E3 → E3} {R K : ℝ} (hR : 0 < R) (hf : MemLp f 2 (volume : Measure E3)) (hK : 0 ≤ K) (h : mss R f ≤ ENNReal.ofReal (K ^ 2))
    {η : E3 → E3} (hη : IsSmoothCompactVec η) (h0 : ∀ y, R ≤ ‖y‖ → η y = 0) :
    |∫ y, inner ℝ (f y) (η y)| ≤ K * √(∫ y, ‖η y‖ ^ 2) := by
  have hηm : MemLp η 2 (volume : Measure E3) := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have h1 : ‖∫ y, (inner ℝ (f y) (η y) : ℝ)‖ₑ ≤ ENNReal.ofReal (K * √(∫ y, ‖η y‖ ^ 2)) := by
    calc ‖∫ y, (inner ℝ (f y) (η y) : ℝ)‖ₑ ≤ ∫⁻ y, ‖(inner ℝ (f y) (η y) : ℝ)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y in Metric.ball (0 : E3) R, ‖f y‖ₑ * ‖η y‖ₑ := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Metric.ball (0 : E3) R
          · rw [indicator_of_mem hy]
            exact enorm_inner_le_enorm _ _
          · rw [h0 y (by simpa using hy)]
            simp
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (√(∫ y, ‖η y‖ ^ 2)) := by
          refine hold2' hf.aestronglyMeasurable.restrict.enorm hηm.aestronglyMeasurable.restrict.enorm ?_ ?_
          · refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq (half_pow_aux hK rfl))
          · refine (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)).trans (le_of_eq ?_)
            rw [← lint_sq hηm.aestronglyMeasurable, sqrt_sq', ← norm_toLp_sqrt hηm, ofReal_norm, Lp.enorm_toLp]
      _ = _ := by rw [← ENNReal.ofReal_mul hK]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1

theorem gradScalar_test {φ : E3 → ℝ} (hφ : IsSmoothCompactScalar φ) : IsSmoothCompactVec (gradScalar φ) :=
  ⟨RieszPressure.contDiff_gradScalar hφ.1, hasCompactSupport_gradScalar hφ⟩

theorem inner_gradScalar (φ : E3 → ℝ) (x v : E3) : (inner ℝ v (gradScalar φ x) : ℝ) = fderiv ℝ φ x v := by
  rw [gradScalar_eq, real_inner_comm, inner_gradient_left]

namespace Ext

variable {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} {X : PSeq d d₁ κ C₁ Vv} {σ0 S0 : ℝ} {z : ℝ → E3 → E3} (E : Ext X σ0 S0 z)
include E

theorem σ0_nonneg : 0 ≤ σ0 := ge_of_tendsto' E.σ_lim fun n => (X.times n).1

theorem S0_le : S0 ≤ 1 := le_of_tendsto' E.S_lim fun n => (X.times n).2.2

theorem conv_at {s : ℝ} (hs : s ∈ Ioo σ0 S0) {η : E3 → E3} (hη : IsSmoothCompactVec η) :
    Tendsto (fun j => ∫ y, inner ℝ (X.z j s y) (η y)) atTop (𝓝 (∫ y, inner ℝ (z s y) (η y))) := by
  set t : ℕ → ℝ := fun n => max (X.σ n) (min (X.S n) s) with ht
  have hc : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
  have h1 := E.σ_lim.max (E.S_lim.min hc)
  rw [min_eq_right hs.2.le, max_eq_right hs.1.le] at h1
  have h2 := E.conv η hη t s (fun n => ⟨le_max_left _ _, max_le (X.times n).2.1 (min_le_left _ _)⟩) h1
  refine h2.congr' ?_
  filter_upwards [E.σ_lim.eventually_lt_const hs.1, E.S_lim.eventually_const_lt hs.2] with n h3 h4
  have h5 : t n = s := by simp only [ht]; rw [min_eq_right h4.le, max_eq_right h3.le]
  rw [h5]

/-- The limit has no divergence. -/
theorem div_zero {s : ℝ} (hs : s ∈ Icc σ0 S0) {φ : E3 → ℝ} (hφ : IsSmoothCompactScalar φ) : ∫ y, inner ℝ (z s y) (gradScalar φ y) = 0 := by
  obtain ⟨t, ht, hts⟩ := exists_times (fun n => (X.times n).2.1) E.σ_lim E.S_lim hs
  have hη := gradScalar_test hφ
  have h1 := E.conv _ hη t s ht hts
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  obtain ⟨m, L, hB⟩ := exists_testB hη
  obtain ⟨R, hR0, hR⟩ := zero_far_of_compact hφ.2
  have hr := X.r_lim
  filter_upwards [X.k_lim.eventually_ge_atTop m, hr.eventually_lt_const (show (0 : ℝ) < 1 / (8 * R) by positivity)] with n hn hrn
  obtain ⟨k', hk'⟩ : ∃ k', X.k n = k' + m := ⟨X.k n - m, by omega⟩
  have hr0 := X.r_pos n
  have hrk : X.r n = rad (k' + m) := by rw [PSeq.r, hk']
  have htm := CPath.mem_scale hr0 (ht n)
  symm
  change ∫ y, inner ℝ ((X.P n).zR (X.r n) (t n) y) (gradScalar φ y) = 0
  rw [(X.P n).zR_pair hr0, hrk, locT_eq hB k', ← hrk]
  -- the test in the original variables
  set ψ : E3 → ℝ := fun x => φ ((X.r n)⁻¹ • x) with hψ
  have h2 : ContDiff ℝ ∞ ψ := hφ.1.comp (contDiff_const_smul _)
  have h3 : HasCompactSupport ψ := hφ.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hr0.ne'))
  have h4 : tsupport ψ ⊆ Metric.ball 0 (1 / 4) := by
    refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by norm_num : (1 / 8 : ℝ) < 1 / 4))
    rw [mem_closedBall_zero_iff]
    by_contra h5
    refine hx (hR _ ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div, lt_div_iff₀ hr0]
    rw [lt_div_iff₀ (by positivity)] at hrn
    push Not at h5
    nlinarith
  have h5 := (X.P n).div _ htm ψ h2 h3 h4
  have h6 : ∀ x v, fderiv ℝ ψ x v = (X.r n)⁻¹ * fderiv ℝ φ ((X.r n)⁻¹ • x) v := fun x v => by
    have := ((hφ.1.differentiable (by simp) ((X.r n)⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (X.r n)⁻¹)).fderiv
    have h7 : fderiv ℝ ψ x = _ := this
    rw [h7]
    simp
  simp only [h6] at h5
  rw [integral_const_mul] at h5
  have h7 := (mul_eq_zero.1 h5).resolve_left (inv_ne_zero hr0.ne')
  have h8 : ∫ x, inner ℝ ((X.P n).w (X.r n ^ 2 * t n) x) (dil (X.r n) (gradScalar φ) x) = 0 := by
    rw [← h7]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dil, inner_gradScalar]
  rw [h8, mul_zero]

/-- The growth of the limit. -/
theorem growth (hd : 0 ≤ d) {s : ℝ} (hs : s ∈ Icc σ0 S0) {R : ℝ} (hR : 0 < R) (hsR : √s ≤ R) :
    mss R (z s) ≤ ENNReal.ofReal (C₁ * 2 ^ (2 * d) * R ^ (2 * d)) := by
  have hC := (X.P 0).C₁_pos
  obtain ⟨t, ht, hts⟩ := exists_times (fun n => (X.times n).2.1) E.σ_lim E.S_lim hs
  have h2R : 0 < 2 * R := by linarith
  set K : ℝ := √(C₁ * (2 * R) ^ (2 * d)) with hK
  have hK2 : K ^ 2 = C₁ * (2 * R) ^ (2 * d) := Real.sq_sqrt (by positivity)
  have h1 : C₁ * 2 ^ (2 * d) * R ^ (2 * d) = K ^ 2 := by rw [hK2, Real.mul_rpow (by norm_num) hR.le]; ring
  rw [h1]
  refine dual_ball hR (Real.sqrt_nonneg _) (E.slice s hs) fun η hη => ?_
  have hη' : IsSmoothCompactVec fun y => cutR (2 * R) y • η y := test_smul (contDiff_cutR _) hη
  have h2 := (E.conv _ hη' t s ht hts).abs
  refine le_of_tendsto h2 ?_
  have h3 : Tendsto (fun n => √(t n)) atTop (𝓝 (√s)) := (Real.continuous_sqrt.tendsto s).comp hts
  filter_upwards [h3.eventually_lt_const (show √s < 2 * R by linarith)] with n hn
  have h4 : mss (2 * R) (X.z n (t n)) ≤ ENNReal.ofReal (K ^ 2) := by
    have := (X.P n).zR_mass (X.r_pos n) hd (ht n) h2R.le
    rwa [max_eq_left hn.le, ← hK2] at this
  have h5 := cs_cut h2R ((X.P n).zR_mem (X.r_pos n) (ht n)) (Real.sqrt_nonneg _) h4 hη' fun y hy => by rw [cutR_zero h2R hy, zero_smul]
  refine h5.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have hηm : MemLp η 2 (volume : Measure E3) := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) (hηm.integrable_norm_pow two_ne_zero) (Eventually.of_forall fun y => ?_)
  simp only
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_smul, Real.norm_of_nonneg (cutR_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutR_le_one _ _)

/-- The limit starts at zero. -/
theorem init_zero (hd1 : d < 1) (hlt : σ0 ≤ S0) {η : E3 → E3} (hη : IsSmoothCompactVec η) : ∫ y, inner ℝ (z σ0 y) (η y) = 0 := by
  have hC := (X.P 0).C₁_pos
  have h1 := E.conv η hη X.σ σ0 (fun n => left_mem_Icc.2 (X.times n).2.1) E.σ_lim
  refine tendsto_nhds_unique h1 ?_
  obtain ⟨m, L, hB⟩ := exists_testB hη
  set M : ℝ := 2 ^ m with hM
  have hM0 : 0 < M := by positivity
  set N : ℝ := √(∫ y, ‖η y‖ ^ 2) with hN
  have hr := X.r_lim
  have l1 : Tendsto (fun n => √(C₁ * (M + 1) ^ 3 * X.r n ^ (3 - 2 * d)) * N) atTop (𝓝 0) := by
    have h2 := hr.rpow_const (p := 3 - 2 * d) (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith)] at h2
    have h3 := ((Real.continuous_sqrt.tendsto _).comp (h2.const_mul (C₁ * (M + 1) ^ 3))).mul_const N
    rwa [mul_zero, Real.sqrt_zero, zero_mul] at h3
  refine squeeze_zero_norm' ?_ l1
  filter_upwards [hr.eventually_lt_const (show (0 : ℝ) < 1 / (4 * M) by positivity)] with n hn
  have hr0 := X.r_pos n
  have hr1 : X.r n ≤ 1 := (rad_le _).trans (by norm_num)
  have hrM : X.r n * M ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hn
    linarith
  have hεr : X.ε n ≤ X.r n := by
    have h2 := X.T_sq n
    have h3 := (X.P n).ε_lt
    nlinarith
  have hσr : X.r n ^ 2 * X.σ n = X.ε n := by rw [PSeq.σ]; field_simp
  have h2 : mss M (X.z n (X.σ n)) ≤ ENNReal.ofReal (√(C₁ * (M + 1) ^ 3 * X.r n ^ (3 - 2 * d)) ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    change mss M ((X.P n).zR (X.r n) (X.σ n)) ≤ _
    rw [(X.P n).zR_mss hr0, hσr]
    refine (mul_le_mul_right (((X.P n).W_le _ _).trans ((X.P n).init _ (by positivity) hrM)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : X.r n * M + X.ε n ≤ X.r n * (M + 1) := by linarith
    have h5 : 0 ≤ X.r n * M + X.ε n := by
      have := (X.P n).ε_pos
      positivity
    calc X.r n ^ (-(2 * d)) * (C₁ * (X.r n * M + X.ε n) ^ 3) ≤ X.r n ^ (-(2 * d)) * (C₁ * (X.r n * (M + 1)) ^ 3) := by gcongr
      _ = C₁ * (M + 1) ^ 3 * (X.r n ^ (-(2 * d)) * X.r n ^ 3) := by ring
      _ = _ := by
          rw [← Real.rpow_natCast (X.r n) 3, ← Real.rpow_add hr0]
          congr 2
          push_cast
          ring
  exact cs_cut hM0 ((X.P n).zR_mem hr0 (left_mem_Icc.2 (X.times n).2.1)) (Real.sqrt_nonneg _) h2 hη hB.supp

end Ext

/-- The rescaled backgrounds converge to `V`, locally uniformly. -/
def BConv {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} (X : PSeq d d₁ κ C₁ Vv) (V : ℝ → E3 → E3) : Prop :=
  ∀ R : ℝ, ∀ κ₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc κ₀ 1, ∀ y : E3, ‖y‖ ≤ R → ‖VR (X.V n) (X.r n) s y - V s y‖ ≤ δ

/-- The size of the limit of the backgrounds. -/
theorem BConv.size {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} {X : PSeq d d₁ κ C₁ Vv} {V : ℝ → E3 → E3} (H : BConv X V)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y : E3) : ‖V s y‖ ≤ C₁ / (√s + ‖y‖) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hr := X.r_lim
  obtain ⟨n, h1, h2⟩ := ((H ‖y‖ s hs.1 δ hδ).and
    (hr.eventually_lt_const (show (0 : ℝ) < 1 / (4 * (‖y‖ + 1)) by positivity))).exists
  have h3 := h1 s ⟨le_rfl, hs.2⟩ y le_rfl
  have hr0 := X.r_pos n
  have hr1 : X.r n ≤ 1 := (rad_le _).trans (by norm_num)
  have h4 : ‖VR (X.V n) (X.r n) s y‖ ≤ C₁ / (√s + ‖y‖) := by
    refine VR_size (X.P n) hr0 hs.1 ?_ ?_
    · have := pow_le_one₀ hr0.le hr1 (n := 2)
      nlinarith [hs.2, hs.1]
    · rw [lt_div_iff₀ (by positivity)] at h2
      nlinarith [norm_nonneg y]
  have h5 := norm_sub_norm_le (V s y) (VR (X.V n) (X.r n) s y)
  rw [norm_sub_rev] at h5
  linarith

end NoFeller.Pth
