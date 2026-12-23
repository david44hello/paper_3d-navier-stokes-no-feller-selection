-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowPair
public import NavierStokesPrevalence.Analysis.Interpolation.JointVersion
public import NavierStokesPrevalence.Analysis.Separation
import Mathlib

@[expose] public section

/-!
# Section 6: the weak limit of the rescaled paths solves the limit equation
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### Density of the tests -/

theorem testSeq_dense_norm {ψ : E3 → E3} (hψ : IsSmoothCompactSolenoidal ψ) {δ : ℝ} (hδ : 0 < δ) : ∃ n,
    ‖tLp (testSeq_sol n).1 - tLp hψ.1‖ < δ ∧
    (∀ i, ‖tLp (test_deriv (testSeq_sol n).1 i) - tLp (test_deriv hψ.1 i)‖ < δ) ∧
    ‖tLp (test_lap (testSeq_sol n).1) - tLp (test_lap hψ.1)‖ < δ := by
  obtain ⟨n, h1, h2, h3⟩ := testSeq_dense hψ (ENNReal.ofReal_pos.2 hδ)
  refine ⟨n, ?_, fun i => ?_, ?_⟩
  · rw [← edist_tLp (testSeq_sol n).1 hψ.1, edist_lt_ofReal, dist_eq_norm] at h1
    exact h1
  · have h4 := h2 i
    rw [← edist_tLp (test_deriv (testSeq_sol n).1 i) (test_deriv hψ.1 i), edist_lt_ofReal, dist_eq_norm] at h4
    exact h4
  · rw [← edist_tLp (test_lap (testSeq_sol n).1) (test_lap hψ.1), edist_lt_ofReal, dist_eq_norm] at h3
    exact h3

theorem inner_zero_of_dense {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} {J : T → E}
    {t : ℕ → T} (ht : ∀ s, ∀ δ : ℝ≥0∞, 0 < δ → ∃ n, edist (J (t n)) (J s) < δ)
    (h : ∀ n, (inner ℝ v (J (t n)) : ℝ) = 0) (s : T) : (inner ℝ v (J s) : ℝ) = 0 := by
  have hc : IsClosed {e : E | (inner ℝ v e : ℝ) = 0} := isClosed_eq (by fun_prop) continuous_const
  have h1 : J s ∈ closure (range fun n => J (t n)) := by
    refine EMetric.mem_closure_iff.2 fun δ hδ => ?_
    obtain ⟨n, hn⟩ := ht s δ hδ
    exact ⟨_, ⟨n, rfl⟩, by rwa [edist_comm]⟩
  refine hc.closure_subset_iff.2 ?_ h1
  rintro _ ⟨n, rfl⟩
  exact h n

/-- A gradient as an element of `L²`. -/
noncomputable def gLp {χ : E3 → ℝ} (hχ : IsSmoothCompactScalar χ) : L2Field := Interp.gradLp ⟨χ, hχ⟩

theorem inner_gLp (u : L2Field) {χ : E3 → ℝ} (hχ : IsSmoothCompactScalar χ) :
    (inner ℝ u (gLp hχ) : ℝ) = ∫ y, inner ℝ (u y) (gradScalar χ y) :=
  Interp.inner_gradLp ⟨χ, hχ⟩ u

theorem inner_tests_zero {v : L2Field} (h : ∀ n, (inner ℝ v (tLp (testSeq_sol n).1) : ℝ) = 0) {ψ : E3 → E3}
    (hψ : IsSmoothCompactSolenoidal ψ) : (inner ℝ v (tLp hψ.1) : ℝ) = 0 := by
  have hc : IsClosed {e : L2Field | (inner ℝ v e : ℝ) = 0} := isClosed_eq (by fun_prop) continuous_const
  have h1 : tLp hψ.1 ∈ closure (range fun n => tLp (testSeq_sol n).1) := by
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    obtain ⟨n, hn, -⟩ := testSeq_dense_norm hψ hδ
    exact ⟨_, ⟨n, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩
  refine hc.closure_subset_iff.2 ?_ h1
  rintro _ ⟨n, rfl⟩
  exact h n

/-- The gradients and the solenoidal tests are total in `L²`. -/
theorem total_tests {v : L2Field} (h1 : ∀ n, (inner ℝ v (tLp (testSeq_sol n).1) : ℝ) = 0)
    (h2 : ∀ (χ : E3 → ℝ) (hχ : IsSmoothCompactScalar χ), (inner ℝ v (gLp hχ) : ℝ) = 0) : v = 0 := by
  have hd : IsWeaklyDivFree v := fun χ hχ => (inner_gLp v hχ).symm.trans (h2 χ hχ)
  have h3 := solenoidal_tests_separate_proved ⟨v, hd⟩ fun η hη =>
    (inner_tLp v hη.1).symm.trans (inner_tests_zero h1 hη)
  exact congrArg Subtype.val h3

theorem exists_dense_grads : ∃ χ : ℕ → {χ : E3 → ℝ // IsSmoothCompactScalar χ},
    ∀ v : L2Field, (∀ n, (inner ℝ v (gLp (χ n).2) : ℝ) = 0) → IsWeaklyDivFree v := by
  have := secondCountable_L2Field
  have : Nonempty {χ : E3 → ℝ // IsSmoothCompactScalar χ} := ⟨⟨0, contDiff_const, HasCompactSupport.zero⟩⟩
  obtain ⟨t, ht⟩ := exists_dense_seq fun χ : {χ : E3 → ℝ // IsSmoothCompactScalar χ} => gLp χ.2
  refine ⟨t, fun v hv χ hχ => ?_⟩
  rw [← inner_gLp v hχ]
  exact inner_zero_of_dense (J := fun χ : {χ : E3 → ℝ // IsSmoothCompactScalar χ} => gLp χ.2) ht hv ⟨χ, hχ⟩

section Limit

variable {U : ℝ → E3 → E3} {κ : ℝ} {W : Blow U κ} {sub : ℕ → ℕ} {θ0 σ0 h0 : ℝ} {z0 : L2Field}
  {Z : Lp L2Field 2 (tim κ)}

/-! ### Divergence -/

theorem Blow.Ext.grad_pair (H : W.Ext sub θ0 σ0 h0 z0 Z) {χ : E3 → ℝ} (hχ : IsSmoothCompactScalar χ) :
    Tendsto (fun j => pairL (tim κ) (gLp hχ) (W.ZL (sub j))) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hχ.2.isCompact.isBounded.subset_ball (0 : E3)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H.mono.tendsto_atTop.eventually (W.div R)] with j hj
  refine (Lp.ext ?_).symm
  filter_upwards [pairL_ae (gLp hχ) (W.ZL (sub j)), W.ZL_ae (sub j), ae_restrict_of_ae hj,
    Lp.coeFn_zero ℝ 2 (tim κ)] with s h1 h2 h3 h4
  rw [h1, h2, h4, Pi.zero_apply]
  by_cases hs : s ∈ Ioo (W.σ (sub j)) (W.h (sub j))
  · rw [inner_gLp]
    exact h3 hs χ hχ hR
  · rw [W.z_off _ s hs, inner_zero_left]

theorem Blow.Ext.div_z0 (H : W.Ext sub θ0 σ0 h0 z0 Z) : IsWeaklyDivFree z0 := by
  intro χ hχ
  obtain ⟨R, hR⟩ := hχ.2.isCompact.isBounded.subset_ball (0 : E3)
  rw [← inner_gLp z0 hχ]
  refine tendsto_nhds_unique (H.z0_lim (gLp hχ)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [H.mono.tendsto_atTop.eventually (W.div0 R)] with j hj
  rw [inner_gLp]
  exact (hj χ hχ hR).symm

theorem Blow.Ext.div_Z (H : W.Ext sub θ0 σ0 h0 z0 Z) : ∀ᵐ s ∂(tim κ), IsWeaklyDivFree (Z s) := by
  obtain ⟨χ, hχ⟩ := exists_dense_grads
  have h1 : ∀ n, ∀ᵐ s ∂(tim κ), (inner ℝ (Z s) (gLp (χ n).2) : ℝ) = 0 := by
    intro n
    have h2 := H.Z_lim.pairL_eq (H.grad_pair (χ n).2)
    filter_upwards [pairL_ae (gLp (χ n).2) Z, Lp.coeFn_zero ℝ 2 (tim κ)] with s h3 h4
    rw [← h3, h2, h4, Pi.zero_apply]
  filter_upwards [ae_all_iff.2 h1] with s hs
  exact hχ _ hs

/-! ### The limit vanishes off its interval, and all pairings converge -/

theorem Blow.Ext.exists_K0 (hκ : 0 < κ) (hU : Continuous (Function.uncurry U)) {CU : ℝ}
    (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) (θ : ℝ) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    ∃ K0 : Lp L2Field 2 (tim κ), ∀ᵐ s ∂(tim κ), (K0 s : L2Field) =ᵐ[volume] linK (ust U θ s) φ :=
  exists_linK_curve (measurable_ust hU θ) (fun _ hs y => norm_ust_le hUb hκ θ hs.1 y) hφ

theorem Blow.Ext.Z_off (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) : ∀ᵐ s ∂(tim κ), s ∉ Ioo σ0 h0 → Z s = 0 := by
  choose K0 hK0 using fun n => Blow.Ext.exists_K0 hκ hU hUb θ0 (testSeq_sol n).1
  filter_upwards [ae_all_iff.2 fun n => (H.pair_test n (hK0 n)).2, H.div_Z] with s h1 h2 hs
  refine total_tests (fun n => ?_) fun χ hχ => (inner_gLp _ hχ).trans (h2 χ hχ)
  rw [h1 n, limC, indicator_of_notMem hs]

/-- The pairings with every field converge in `L²` of time. -/
theorem Blow.Ext.pair_all (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) (e : L2Field) :
    Tendsto (fun j => pairL (tim κ) e (W.ZL (sub j) - Z)) atTop (𝓝 0) := by
  refine pairL_tendsto_of_total (C := √W.M + √W.M)
    (T := {e | (∃ n, e = tLp (testSeq_sol n).1) ∨ ∃ (χ : E3 → ℝ) (hχ : IsSmoothCompactScalar χ), e = gLp hχ})
    (fun j => (norm_sub_le _ _).trans (add_le_add (W.norm_ZL_le _) H.norm_Z_le))
    (fun v hv => total_tests (fun n => hv _ (Or.inl ⟨n, rfl⟩)) fun χ hχ => hv _ (Or.inr ⟨χ, hχ, rfl⟩)) ?_ e
  rintro _ (⟨n, rfl⟩ | ⟨χ, hχ, rfl⟩)
  · obtain ⟨K0, hK0⟩ := Blow.Ext.exists_K0 hκ hU hUb θ0 (testSeq_sol n).1
    have := (H.pair_test n hK0).1.sub_const (pairL (tim κ) (tLp (testSeq_sol n).1) Z)
    simpa only [map_sub, sub_self] using this
  · have := (H.grad_pair hχ).sub_const (pairL (tim κ) (gLp hχ) Z)
    rw [H.Z_lim.pairL_eq (H.grad_pair hχ), sub_zero] at this
    simpa only [map_sub, H.Z_lim.pairL_eq (H.grad_pair hχ)] using this

/-! ### The equation for all solenoidal tests -/

theorem setIntegral_inner_sub (Z K K' : Lp L2Field 2 (tim κ)) (A : Set ℝ) :
    (∫ r in A, (inner ℝ (Z r) (K r) : ℝ) ∂(tim κ)) - ∫ r in A, (inner ℝ (Z r) (K' r) : ℝ) ∂(tim κ) =
      ∫ r in A, (inner ℝ (Z r) ((K - K' : Lp L2Field 2 (tim κ)) r) : ℝ) ∂(tim κ) := by
  rw [← integral_sub (L2.integrable_inner Z K).restrict (L2.integrable_inner Z K').restrict]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_sub K K'] with r hr
  rw [hr, Pi.sub_apply, inner_sub_right]

/-- If the equation holds for the tests of the family then it holds for all solenoidal tests. -/
theorem eq_all_tests (hκ : 0 < κ) {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) {θ s : ℝ} {v z0 : L2Field}
    {K : ℕ → Lp L2Field 2 (tim κ)}
    (hK : ∀ n, ∀ᵐ s ∂(tim κ), (K n s : L2Field) =ᵐ[volume] linK (ust U θ s) (testSeq n))
    (h : ∀ n, (inner ℝ v (tLp (testSeq_sol n).1) : ℝ) =
      inner ℝ z0 (tLp (testSeq_sol n).1) + ∫ r in Iic s, (inner ℝ (Z r) (K n r) : ℝ) ∂(tim κ))
    {ψ : E3 → E3} (hψ : IsSmoothCompactSolenoidal ψ) {K' : Lp L2Field 2 (tim κ)}
    (hK' : ∀ᵐ s ∂(tim κ), (K' s : L2Field) =ᵐ[volume] linK (ust U θ s) ψ) :
    (inner ℝ v (tLp hψ.1) : ℝ) =
      inner ℝ z0 (tLp hψ.1) + ∫ r in Iic s, (inner ℝ (Z r) (K' r) : ℝ) ∂(tim κ) := by
  set B : ℝ := (√κ)⁻¹ * CU with hBdef
  have hCU : 0 ≤ CU := (norm_nonneg _).trans (hUb 0 0)
  have hB0 : 0 ≤ B := by positivity
  set m : ℝ := (measureUnivNNReal (tim κ) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ with hm
  have hm0 : 0 ≤ m := by positivity
  set C : ℝ := ‖v‖ + ‖z0‖ + ‖Z‖ * (m * (1 + 2 * B * 3)) with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ δ > 0, |(inner ℝ v (tLp hψ.1) : ℝ) - inner ℝ z0 (tLp hψ.1)
      - ∫ r in Iic s, (inner ℝ (Z r) (K' r) : ℝ) ∂(tim κ)| ≤ C * δ := by
    intro δ hδ
    obtain ⟨n, h1, h2, h3⟩ := testSeq_dense_norm hψ hδ
    have h4 : ‖K n - K'‖ ≤ m * (δ + 2 * B * (3 * δ)) := by
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [hK n, hK', Lp.coeFn_sub (K n) K', ae_restrict_mem measurableSet_Icc] with r h5 h6 h7 h8
      rw [h7, Pi.sub_apply]
      refine (norm_linK_Lp_test_sub_le (testSeq_sol n).1 hψ.1 hB0
        (fun y => norm_ust_le hUb hκ θ h8.1 y) h5 h6).trans ?_
      have h9 : ∑ i, ‖tLp (test_deriv (testSeq_sol n).1 i) - tLp (test_deriv hψ.1 i)‖ ≤ 3 * δ := by
        refine (Finset.sum_le_sum fun i _ => (h2 i).le).trans (le_of_eq ?_)
        simp
      gcongr
    have a1 : |(inner ℝ v (tLp (testSeq_sol n).1 - tLp hψ.1) : ℝ)| ≤ ‖v‖ * δ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _))
    have a2 : |(inner ℝ z0 (tLp (testSeq_sol n).1 - tLp hψ.1) : ℝ)| ≤ ‖z0‖ * δ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _))
    have a3 : |∫ r in Iic s, (inner ℝ (Z r) ((K n - K' : Lp L2Field 2 (tim κ)) r) : ℝ) ∂(tim κ)| ≤
        ‖Z‖ * (m * (δ + 2 * B * (3 * δ))) :=
      (abs_setIntegral_inner_le measurableSet_Iic).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    rw [← setIntegral_inner_sub] at a3
    rw [inner_sub_right] at a1 a2
    have h5 := h n
    have h6 : C * δ = ‖v‖ * δ + ‖z0‖ * δ + ‖Z‖ * (m * (δ + 2 * B * (3 * δ))) := by rw [hC]; ring
    rw [h6]
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have h0 : |(inner ℝ v (tLp hψ.1) : ℝ) - inner ℝ z0 (tLp hψ.1)
      - ∫ r in Iic s, (inner ℝ (Z r) (K' r) : ℝ) ∂(tim κ)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (key (ε / (C + 1)) (by positivity)).trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have := abs_nonpos_iff.1 h0
  linarith

/-- The limit path, zero outside its interval. -/
noncomputable def limZ (σ0 h0 : ℝ) (Z : Lp L2Field 2 (tim κ)) : ℝ → L2Field := (Ioo σ0 h0).indicator fun s => Z s

theorem Blow.Ext.limZ_ae (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) : Z =ᵐ[tim κ] limZ σ0 h0 Z := by
  filter_upwards [H.Z_off hκ hU hUb] with s hs
  by_cases h : s ∈ Ioo σ0 h0
  · rw [limZ, indicator_of_mem h]
  · rw [limZ, indicator_of_notMem h, hs h]

theorem Blow.Ext.restrict_le (H : W.Ext sub θ0 σ0 h0 z0 Z) : volume.restrict (Ioo σ0 h0) ≤ tim κ :=
  Measure.restrict_mono H.Ioo_subset le_rfl

theorem Blow.Ext.limZ_meas (H : W.Ext sub θ0 σ0 h0 z0 Z) : AEStronglyMeasurable (limZ σ0 h0 Z) volume :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
    ((Lp.aestronglyMeasurable Z).mono_measure H.restrict_le)

theorem Blow.Ext.limZ_sq (H : W.Ext sub θ0 σ0 h0 z0 Z) : ∫⁻ s, ‖limZ σ0 h0 Z s‖ₑ ^ 2 ≤ W.M := by
  have h1 : ∫⁻ s, ‖limZ σ0 h0 Z s‖ₑ ^ 2 = ∫⁻ s in Ioo σ0 h0, ‖Z s‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo σ0 h0
    · rw [limZ, indicator_of_mem hs, indicator_of_mem hs]
    · rw [limZ, indicator_of_notMem hs, indicator_of_notMem hs]
      simp
  rw [h1]
  refine (lintegral_mono' H.restrict_le le_rfl).trans ?_
  rw [← enorm_sq_Lp]
  exact enorm_sq_le_of_norm H.norm_Z_le

/-- The weak limit solves the limit equation. -/
theorem Blow.Ext.limSol (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) : LimSol U θ0 σ0 h0 z0 (limZ σ0 h0 Z) := by
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioo σ0 h0)), s ∈ Ioo σ0 h0 := ae_restrict_mem measurableSet_Ioo
  refine ⟨H.div_z0, H.limZ_meas.restrict, ?_, ?_, ?_⟩
  · exact (setLIntegral_le_lintegral _ _).trans_lt (H.limZ_sq.trans_lt ENNReal.coe_lt_top)
  · filter_upwards [hmem, ae_mono H.restrict_le H.div_Z] with s hs h1
    rwa [limZ, indicator_of_mem hs]
  · choose K0 hK0 using fun n => Blow.Ext.exists_K0 hκ hU hUb θ0 (testSeq_sol n).1
    filter_upwards [hmem, ae_mono H.restrict_le (ae_all_iff.2 fun n => (H.pair_test n (hK0 n)).2)]
      with s hs h1 ψ hψ
    obtain ⟨K', hK'⟩ := Blow.Ext.exists_K0 hκ hU hUb θ0 hψ.1
    have h2 := eq_all_tests (s := s) (v := Z s) (z0 := z0) (Z := Z) hκ hUb hK0 (fun n => by
      rw [h1 n, limC, indicator_of_mem hs]) hψ hK'
    rw [inner_tLp, inner_tLp, ← drift_eq (H.limZ_ae hκ hU hUb) hK' H.σ0_ge hs.1.le (hs.2.le.trans H.h0_le)
      fun r hr => by rw [limZ, indicator_of_notMem fun h => absurd h.1 (not_lt.2 hr)]] at h2
    rw [← h2]
    simp only [limZ, indicator_of_mem hs]

end Limit

end NoFeller.Stp
