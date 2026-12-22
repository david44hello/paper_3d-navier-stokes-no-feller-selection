-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Kernel
import Mathlib

@[expose] public section

/-!
# Compactness and norm continuity of the drift kernel

For a field `V` that vanishes at infinity the operator `KT h ∘ fluxT V` is compact. The adjoint of the free
semigroup is strongly continuous.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (lerayE inner_lerayE)
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology

/-- Bounded operators on the energy space. -/
abbrev Op : Type := EnergySpace →L[ℝ] EnergySpace

/-- The field tends to zero at infinity. -/
def Van (V : Space3 → Space3) : Prop := ∀ ε > 0, ∃ L : ℝ, ∀ y, L ≤ ‖y‖ → ‖V y‖ ≤ ε

/-! ### Compactness -/

theorem isCompactOperator_driftT_flux_of_decay {V : Space3 → Space3} (hVm : Measurable V) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ y, ‖V y‖ ≤ C / (1 + ‖y‖)) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator ((driftT t).comp (fluxT V)) := by
  have hm : ∀ l : Fin 3, Measurable fun y => V y l := fun l =>
    (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ).continuous.measurable.comp hVm
  have hb : ∀ (l : Fin 3) (y : Space3), |V y l| ≤ C / (1 + ‖y‖) := fun l y => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (V y) l).trans (hV y)
  have hd : ∀ i j k l : Fin 3, IsCompactOperator ((mult (driftSym t i j k)).comp (mulB fun y => V y l)) :=
    fun i j k l => isCompactOperator_drift ht i j k (hm l) hC (hb l)
  have hjk : ∀ j k : Fin 3, IsCompactOperator ((driftJK t j k).comp (fluxJK V j k)) := fun j k => by
    have e : (driftJK t j k).comp (fluxJK V j k) = colOp fun i => (mult (driftSym t i j k)).comp (fluxJK V j k) := by
      ext1 u
      refine L2Field_ext fun i => ?_
      rw [compL2_colOp, ContinuousLinearMap.comp_apply, compL2_driftJK]; rfl
    rw [e]
    refine isCompactOperator_colOp _ fun i => ?_
    have e2 : ((mult (driftSym t i j k)).comp (fluxJK V j k) : L2Field → L2Scalar) =
        (((mult (driftSym t i j k)).comp (mulB fun y => V y j) : L2Scalar → L2Scalar) ∘ compL2 k) +
        (((mult (driftSym t i j k)).comp (mulB fun y => V y k) : L2Scalar → L2Scalar) ∘ compL2 j) := by
      funext u
      simp only [fluxJK, ContinuousLinearMap.comp_apply, add_apply, map_add, Pi.add_apply, Function.comp_apply]
    rw [e2]
    exact ((hd i j k j).comp_clm (compL2 k)).add ((hd i j k k).comp_clm (compL2 j))
  have e : ((driftT t).comp (fluxT V) : L2Field → L2Field) =
      fun u => ∑ j, ∑ k, ((driftJK t j k).comp (fluxJK V j k)) u := by
    funext u; rw [ContinuousLinearMap.comp_apply, driftT_apply]; rfl
  rw [e]
  simp only [Fin.sum_univ_three]
  exact ((((hjk 0 0).add (hjk 0 1)).add (hjk 0 2)).add (((hjk 1 0).add (hjk 1 1)).add (hjk 1 2))).add
    (((hjk 2 0).add (hjk 2 1)).add (hjk 2 2))

theorem isCompactOperator_driftT_flux {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) (h0 : Van V) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator ((driftT t).comp (fluxT V)) := by
  classical
  have hC := hV.nonneg
  set W : ℕ → Space3 → Space3 := fun n => (Metric.ball (0 : Space3) n).indicator V with hW
  have hWb : ∀ n, Bdd (W n) C := fun n => by
    refine ⟨hV.meas.indicator Metric.isOpen_ball.measurableSet, fun y => ?_⟩
    by_cases hy : y ∈ Metric.ball (0 : Space3) n
    · simp only [hW, indicator_of_mem hy]; exact hV.bound y
    · simp only [hW, indicator_of_notMem hy, norm_zero]; exact hC
  have hWc : ∀ n, IsCompactOperator ((driftT t).comp (fluxT (W n))) := fun n => by
    refine isCompactOperator_driftT_flux_of_decay (hWb n).meas (C := C * (1 + n)) (by positivity) (fun y => ?_) ht
    rw [le_div_iff₀ (by positivity)]
    by_cases hy : y ∈ Metric.ball (0 : Space3) n
    · have h1 : ‖y‖ < n := by simpa using hy
      exact mul_le_mul ((hWb n).bound y) (by linarith) (by positivity) hC
    · simp only [hW, indicator_of_notMem hy, norm_zero, zero_mul]; positivity
  have hlim : Tendsto (fun n => fluxT (W n)) atTop (𝓝 (fluxT V)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L, hL⟩ := h0 (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge L
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (norm_fluxT_sub_le (hWb n) hV (ε := ε / 4) fun y => ?_).trans_lt (by linarith)
    by_cases hy : y ∈ Metric.ball (0 : Space3) n
    · simp only [hW, indicator_of_mem hy, sub_self, norm_zero]; positivity
    · simp only [hW, indicator_of_notMem hy, zero_sub, norm_neg]
      refine hL y ?_
      have h1 : (n : ℝ) ≤ ‖y‖ := by simpa using hy
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have hlim2 : Tendsto (fun n => (driftT t).comp (fluxT (W n))) atTop (𝓝 ((driftT t).comp (fluxT V))) :=
    ((ContinuousLinearMap.compL ℝ L2Field Ten L2Field (driftT t)).continuous.tendsto _).comp hlim
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto hlim2 (Eventually.of_forall hWc)

/-- The drift kernel with the coefficient `V` on the energy space. -/
noncomputable def KU (V : Space3 → Space3) (h : ℝ) : Op := (KT h).comp ((fluxT V).comp SolenoidalSubmodule.subtypeL)

theorem KU_apply (V : Space3 → Space3) (h : ℝ) (u : EnergySpace) : KU V h u = KT h (fluxT V u.1) := rfl

theorem norm_KU_le {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) (h : ℝ) :
    ‖KU V h‖ ≤ 108 * C * h ^ (-(1 / 2) : ℝ) := by
  have hC := hV.nonneg
  have h0 : 0 ≤ 54 * h ^ (-(1 / 2) : ℝ) := le_trans (norm_nonneg (KT h)) (norm_KT_le' h)
  refine ContinuousLinearMap.opNorm_le_bound _ (by nlinarith) fun u => ?_
  rw [KU_apply]
  calc ‖KT h (fluxT V u.1)‖ ≤ 54 * h ^ (-(1 / 2) : ℝ) * ‖fluxT V u.1‖ := (KT h).le_of_opNorm_le (norm_KT_le' h) _
    _ ≤ 54 * h ^ (-(1 / 2) : ℝ) * (2 * C * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((fluxT V).le_of_opNorm_le (norm_fluxT_le hV) u.1) h0
    _ = _ := by ring

theorem isCompactOperator_KU {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) (h0 : Van V) (h : ℝ) :
    IsCompactOperator (KU V h) := by
  rcases le_or_gt h 0 with hh | hh
  · have : KU V h = 0 := by unfold KU; rw [KT_of_nonpos hh, ContinuousLinearMap.zero_comp]
    rw [this]; exact isCompactOperator_zero
  · have h1 : IsCompactOperator (((dl (Real.exp (h / 2))).comp ((driftT (Real.exp h - 1)).comp (fluxT V))).comp
        SolenoidalSubmodule.subtypeL) :=
      ((isCompactOperator_driftT_flux hV h0 (exp_sub_one_pos hh)).clm_comp (dl (Real.exp (h / 2)))).comp_clm
        SolenoidalSubmodule.subtypeL
    have h2 : ∀ u : EnergySpace, (((dl (Real.exp (h / 2))).comp ((driftT (Real.exp h - 1)).comp (fluxT V))).comp
        SolenoidalSubmodule.subtypeL) u ∈ SolenoidalSubmodule := fun u => by
      have := (KU V h u).2
      rw [KU_apply, KT_coe hh] at this
      exact this
    have h3 := h1.codRestrict (V := SolenoidalSubmodule) h2 isClosed_solenoidalSubmodule
    convert h3 using 1
    funext u
    refine Subtype.ext ?_
    rw [KU_apply, KT_coe hh]; rfl

/-! ### The adjoint of the free semigroup -/

theorem inner_dl {c : ℝ} (hc : 0 < c) (f g : L2Field) : inner ℝ (dl c f) g = inner ℝ f (c⁻¹ • dl c⁻¹ g) := by
  rw [L2.inner_def, L2.inner_def]
  have e1 : ∫ x : Space3, inner ℝ (dl c f x) (g x) = ∫ x : Space3, c * inner ℝ (f (c • x)) (g (c⁻¹ • c • x)) := by
    refine integral_congr_ae ?_
    filter_upwards [dil_ae c f] with x hx
    rw [hx, real_inner_smul_left, inv_smul_smul₀ hc.ne']
  have e2 : ∫ x : Space3, inner ℝ (f x) ((c⁻¹ • dl c⁻¹ g : L2Field) x) =
      ∫ x : Space3, (c ^ 3)⁻¹ * (c * inner ℝ (f x) (g (c⁻¹ • x))) := by
    refine integral_congr_ae ?_
    filter_upwards [dil_ae c⁻¹ g, Lp.coeFn_smul c⁻¹ (dl c⁻¹ g)] with x hx hx2
    rw [hx2, Pi.smul_apply, hx, real_inner_smul_right, real_inner_smul_right]
    field_simp
  have e3 := Measure.integral_comp_smul (volume : Measure Space3) (fun y => c * inner ℝ (f y) (g (c⁻¹ • y))) c
  rw [e1, e2, integral_const_mul (c ^ 3)⁻¹]
  refine e3.trans ?_
  simp [abs_of_pos hc]

theorem inner_heatV {t : ℝ} (ht : 0 ≤ t) (f g : L2Field) : inner ℝ (heatV t f) g = inner ℝ f (heatV t g) := by
  rw [inner_eq_sum_compL2, inner_eq_sum_compL2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compL2_heatV, compL2_heatV, inner_mult_heatSym ht]

/-- The adjoint of the free semigroup, as an explicit formula. -/
theorem adjoint_freeT {τ : ℝ} (hτ : 0 ≤ τ) (w : EnergySpace) : adjoint (freeT τ) w =
    lerayE (heatV (Real.exp τ - 1) ((Real.exp (τ / 2))⁻¹ • dl (Real.exp (τ / 2))⁻¹ w.1)) := by
  refine ext_inner_left ℝ fun u => ?_
  rw [adjoint_inner_right, inner_lerayE, ← inner_heatV (exp_sub_one_nonneg hτ), ← inner_dl (Real.exp_pos _)]
  change inner ℝ (freeT τ u).1 w.1 = _
  rw [freeT_coe hτ]

theorem norm_adjoint_freeT_le {τ : ℝ} (hτ : 0 ≤ τ) : ‖adjoint (freeT τ)‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]; exact norm_freeT_le_one hτ

theorem continuousOn_adjoint_freeT (w : EnergySpace) : ContinuousOn (fun τ : ℝ => adjoint (freeT τ) w) (Ici 0) := by
  intro τ₀ hτ₀
  have hτ₀' : 0 ≤ τ₀ := hτ₀
  have hmem : ∀ᶠ τ in 𝓝[Ici 0] τ₀, 0 ≤ τ := self_mem_nhdsWithin
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[Ici 0] τ₀) (𝓝 τ₀) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun τ => adjoint (freeT τ) w) _ (𝓝 (adjoint (freeT τ₀) w))
  rw [adjoint_freeT hτ₀']
  refine Tendsto.congr' (hmem.mono fun τ hτ => (adjoint_freeT hτ w).symm) ?_
  refine (lerayE.continuous.tendsto _).comp ?_
  have hc1 : Continuous fun τ : ℝ => Real.exp τ - 1 := by fun_prop
  have hc2 : Continuous fun τ : ℝ => (Real.exp (τ / 2))⁻¹ :=
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (τ / 2)).inv₀ fun τ => (Real.exp_pos _).ne'
  have h1 : Tendsto (fun τ : ℝ => (Real.exp (τ / 2))⁻¹ • dl (Real.exp (τ / 2))⁻¹ w.1) (𝓝[Ici 0] τ₀)
      (𝓝 ((Real.exp (τ₀ / 2))⁻¹ • dl (Real.exp (τ₀ / 2))⁻¹ w.1)) :=
    ((hc2.tendsto τ₀).comp hid).smul (tendsto_dil (inv_pos.2 (Real.exp_pos _)) ((hc2.tendsto τ₀).comp hid) w.1)
  refine tendsto_clm_apply_of_bdd (M := 1) (hmem.mono fun τ hτ => ?_)
    (tendsto_heatV (hmem.mono fun τ hτ => exp_sub_one_nonneg hτ) (exp_sub_one_nonneg hτ₀') ((hc1.tendsto τ₀).comp hid) _) h1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact norm_heatV_apply_le (exp_sub_one_nonneg hτ) u

end NoFeller.Spectral
