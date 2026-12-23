-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowLin
public import NavierStokesPrevalence.Analysis.AubinLions.WeakCompact
import Mathlib

@[expose] public section

/-!
# Section 6: extraction of a weak limit from a sequence of rescaled paths
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### The rescaled background -/

section Ust

variable {U : ℝ → E3 → E3}

theorem ust_mod {per : ℝ} (hper : 0 < per) (hUp : ∀ τ, U (τ + per) = U τ) (θ : ℝ) :
    ust U (toIcoMod hper 0 θ) = ust U θ := by
  have hp : Function.Periodic U per := hUp
  funext s y
  rw [ust, ust, ← self_sub_toIcoDiv_zsmul hper 0 θ, sub_add_eq_add_sub, hp.sub_zsmul_eq]

theorem norm_ust_le {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) {s : ℝ}
    (hs : κ ≤ s) (y : E3) : ‖ust U θ s y‖ ≤ (√κ)⁻¹ * CU := by
  rw [ust, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s)]
  have h1 : 0 < √κ := Real.sqrt_pos.2 hκ
  have h2 : (√s)⁻¹ ≤ (√κ)⁻¹ := inv_anti₀ h1 (Real.sqrt_le_sqrt hs)
  exact mul_le_mul h2 (hUb _ _) (norm_nonneg _) (by positivity)

theorem measurable_ust (hU : Continuous (Function.uncurry U)) (θ : ℝ) :
    Measurable (Function.uncurry (ust U θ)) := by
  have h1 : Measurable fun p : ℝ × E3 => (√p.1)⁻¹ := (Real.continuous_sqrt.measurable.comp measurable_fst).inv
  have h2 : Measurable fun p : ℝ × E3 => θ + Real.log p.1 :=
    (Real.measurable_log.comp measurable_fst).const_add θ
  exact h1.smul (hU.measurable.comp (h2.prodMk (h1.smul measurable_snd)))

/-- Convergence of the phases gives locally uniform convergence of the backgrounds. -/
theorem ust_tendsto (hU : Continuous (Function.uncurry U)) {κ : ℝ} (hκ : 0 < κ) {θ : ℕ → ℝ} {θ0 : ℝ}
    (hθ : Tendsto θ atTop (𝓝 θ0)) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc κ 1, ∀ y, ‖y‖ ≤ R → ‖ust U (θ j) s y - ust U θ0 s y‖ ≤ η := by
  have hK : IsCompact (Icc (θ0 - 1) (θ0 + 1) ×ˢ (Icc κ 1 ×ˢ Metric.closedBall (0 : E3) R)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))
  have hc : ContinuousOn (fun p : ℝ × ℝ × E3 => ust U p.1 p.2.1 p.2.2)
      (Icc (θ0 - 1) (θ0 + 1) ×ˢ (Icc κ 1 ×ˢ Metric.closedBall (0 : E3) R)) := by
    have h0 : ∀ p ∈ (Icc (θ0 - 1) (θ0 + 1) ×ˢ (Icc κ 1 ×ˢ Metric.closedBall (0 : E3) R)), 0 < p.2.1 :=
      fun p hp => hκ.trans_le hp.2.1.1
    have h1 : ContinuousOn (fun p : ℝ × ℝ × E3 => (√p.2.1)⁻¹)
        (Icc (θ0 - 1) (θ0 + 1) ×ˢ (Icc κ 1 ×ˢ Metric.closedBall (0 : E3) R)) :=
      ContinuousOn.inv₀ (by fun_prop) fun p hp => (Real.sqrt_pos.2 (h0 p hp)).ne'
    have h2 : ContinuousOn (fun p : ℝ × ℝ × E3 => p.1 + Real.log p.2.1)
        (Icc (θ0 - 1) (θ0 + 1) ×ˢ (Icc κ 1 ×ˢ Metric.closedBall (0 : E3) R)) :=
      ContinuousOn.add (by fun_prop) (ContinuousOn.log (by fun_prop) fun p hp => (h0 p hp).ne')
    exact h1.smul (hU.comp_continuousOn (h2.prodMk (h1.smul (by fun_prop))))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) η hη
  filter_upwards [Metric.tendsto_nhds.1 hθ (min δ 1) (lt_min hδ one_pos)] with j hj s hs y hy
  have h1 : |θ j - θ0| < 1 := hj.trans_le (min_le_right _ _)
  rw [abs_lt] at h1
  have hy' : y ∈ Metric.closedBall (0 : E3) R := by simpa using hy
  have := h (θ j, s, y) ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hs, hy'⟩ (θ0, s, y)
    ⟨⟨by linarith, by linarith⟩, hs, hy'⟩ (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hj.trans_le (min_le_left _ _)) hδ)
  rw [dist_eq_norm] at this
  exact this.le

end Ust

/-! ### The paths as elements of `L²` -/

section Curves

variable {U : ℝ → E3 → E3} {κ : ℝ} (W : Blow U κ)

theorem Blow.lint_le (j : ℕ) : ∫⁻ s, ‖W.z j s‖ₑ ^ 2 ∂(tim κ) ≤ W.M :=
  (lintegral_mono' Measure.restrict_le_self le_rfl).trans (W.z_sq j)

theorem Blow.memLp (j : ℕ) : MemLp (W.z j) 2 (tim κ) :=
  (memLp_two_iff (W.z_meas j).restrict).2 ((W.lint_le j).trans_lt ENNReal.coe_lt_top)

/-- The path as an element of `L²(κ, 1; L²)`. -/
noncomputable def Blow.ZL (j : ℕ) : Lp L2Field 2 (tim κ) := (W.memLp j).toLp _

theorem Blow.ZL_ae (j : ℕ) : W.ZL j =ᵐ[tim κ] W.z j := (W.memLp j).coeFn_toLp

theorem Blow.enorm_ZL_sq_le (j : ℕ) : ‖W.ZL j‖ₑ ^ 2 ≤ W.M := by
  rw [Blow.ZL, enorm_sq_toLp]
  exact W.lint_le j

theorem norm_le_sqrt_of_enorm_sq {F : Type*} [NormedAddCommGroup F] {x : F} {M : ℝ≥0}
    (h : ‖x‖ₑ ^ 2 ≤ M) : ‖x‖ ≤ √M := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖x‖₊ ^ 2 ≤ M := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_pow]
    exact h
  exact_mod_cast h1

theorem enorm_sq_le_of_norm {F : Type*} [NormedAddCommGroup F] {x : F} {M : ℝ≥0}
    (h : ‖x‖ ≤ √M) : ‖x‖ₑ ^ 2 ≤ M := by
  have h1 : ‖x‖ ^ 2 ≤ M := by
    have := pow_le_pow_left₀ (norm_nonneg x) h 2
    rwa [Real.sq_sqrt (NNReal.coe_nonneg M)] at this
  have h2 : ‖x‖₊ ^ 2 ≤ M := by exact_mod_cast h1
  have h3 : ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ M := ENNReal.coe_le_coe.2 h2
  rwa [ENNReal.coe_pow] at h3

theorem Blow.norm_ZL_le (j : ℕ) : ‖W.ZL j‖ ≤ √W.M := norm_le_sqrt_of_enorm_sq (W.enorm_ZL_sq_le j)

/-- The backgrounds are bounded. -/
theorem Blow.V_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ s ∈ Icc κ 1, ∀ y, ‖W.V j s y‖ ≤ B := by
  obtain ⟨CV, h⟩ := W.V_tail
  refine ⟨|CV| + 1, by positivity, (h 1 one_pos).mono fun j hj s hs y => (hj s hs y).trans ?_⟩
  have h1 : 0 < 1 + ‖y‖ := by positivity
  have : CV / (1 + ‖y‖) ≤ |CV| := by
    rw [div_le_iff₀ h1]
    nlinarith [le_abs_self CV, abs_nonneg CV, norm_nonneg y, mul_nonneg (abs_nonneg CV) (norm_nonneg y)]
  linarith

/-- The data of a weak limit. -/
structure Blow.Ext (sub : ℕ → ℕ) (θ0 σ0 h0 : ℝ) (z0 : L2Field) (Z : Lp L2Field 2 (tim κ)) : Prop where
  mono : StrictMono sub
  σ_lim : Tendsto (fun j => W.σ (sub j)) atTop (𝓝 σ0)
  h_lim : Tendsto (fun j => W.h (sub j)) atTop (𝓝 h0)
  z0_lim : WTo (fun j => W.z0 (sub j)) z0
  Z_lim : WTo (fun j => W.ZL (sub j)) Z
  V_lim : ∀ R : ℝ, ∀ η > 0, ∀ᶠ j in atTop, ∀ s ∈ Icc κ 1, ∀ y, ‖y‖ ≤ R →
    ‖W.V (sub j) s y - ust U θ0 s y‖ ≤ η

theorem Blow.exists_ext (hκ : 0 < κ) (hU : Continuous (Function.uncurry U)) {per : ℝ}
    (hper : 0 < per) (hUp : ∀ τ, U (τ + per) = U τ) : ∃ sub θ0 σ0 h0 z0 Z, W.Ext sub θ0 σ0 h0 z0 Z := by
  have := secondCountable_L2Field
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have c2 : SecondCountableTopology (Lp L2Field 2 (tim κ)) := inferInstance
  obtain ⟨⟨θ0, σ0, h0⟩, -, s1, hs1, hl⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
      (s := Icc 0 per ×ˢ (Icc κ 1 ×ˢ Icc κ 1))
      (x := fun j => (toIcoMod hper 0 (W.θ j), W.σ j, W.h j)) (fun j =>
        ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' hper _), ⟨W.σ_ge j, (W.σ_le j).trans (W.h_le j)⟩,
          (W.σ_ge j).trans (W.σ_le j), W.h_le j⟩)
  have hl1 : Tendsto (fun j => toIcoMod hper 0 (W.θ (s1 j))) atTop (𝓝 θ0) :=
    (continuous_fst.tendsto _).comp hl
  have hl2 : Tendsto (fun j => W.σ (s1 j)) atTop (𝓝 σ0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hl
  have hl3 : Tendsto (fun j => W.h (s1 j)) atTop (𝓝 h0) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hl
  obtain ⟨s2, hs2, v, -, hv⟩ := AubinLions.exists_subseq_weak (ι := Unit) (fun j _ => W.z0 (s1 j))
    (C := W.M) (fun j _ => W.z0_le _)
  obtain ⟨s3, hs3, Z, -, hZ⟩ := AubinLions.exists_subseq_weak (ι := Unit) (fun j _ => W.ZL (s1 (s2 j)))
    (C := √W.M) (fun j _ => W.norm_ZL_le _)
  have ht : Tendsto (fun j => s2 (s3 j)) atTop atTop := (hs2.comp hs3).tendsto_atTop
  have hm : StrictMono fun j => s1 (s2 (s3 j)) := hs1.comp (hs2.comp hs3)
  refine ⟨fun j => s1 (s2 (s3 j)), θ0, σ0, h0, v (), Z (), hm, hl2.comp ht, hl3.comp ht,
    fun e => (hv () e).comp hs3.tendsto_atTop, fun e => hZ () e, fun R η hη => ?_⟩
  filter_upwards [hm.tendsto_atTop.eventually (W.V_conv R (η / 2) (by positivity)),
    ust_tendsto hU hκ (hl1.comp ht) R (η := η / 2) (by positivity)] with j h1 h2 s hs y hy
  have h3 := h1 s hs y hy
  have h4 := h2 s hs y hy
  simp only [Function.comp_apply, ust_mod hper hUp] at h4
  have := norm_sub_le_norm_sub_add_norm_sub (W.V (s1 (s2 (s3 j))) s y) (ust U (W.θ (s1 (s2 (s3 j)))) s y)
    (ust U θ0 s y)
  linarith

variable {W} {sub : ℕ → ℕ} {θ0 σ0 h0 : ℝ} {z0 : L2Field} {Z : Lp L2Field 2 (tim κ)}
  (H : W.Ext sub θ0 σ0 h0 z0 Z)
include H

theorem Blow.Ext.σ0_ge : κ ≤ σ0 := ge_of_tendsto' H.σ_lim fun _ => W.σ_ge _

theorem Blow.Ext.σ0_le : σ0 ≤ h0 := le_of_tendsto_of_tendsto' H.σ_lim H.h_lim fun _ => W.σ_le _

theorem Blow.Ext.h0_le : h0 ≤ 1 := le_of_tendsto' H.h_lim fun _ => W.h_le _

theorem Blow.Ext.Ioo_subset : Ioo σ0 h0 ⊆ Icc κ 1 := fun _ hs =>
  ⟨H.σ0_ge.trans hs.1.le, hs.2.le.trans H.h0_le⟩

theorem Blow.Ext.norm_Z_le : ‖Z‖ ≤ √W.M := H.Z_lim.norm_le (Eventually.of_forall fun _ => W.norm_ZL_le _)

theorem Blow.Ext.norm_z0_le : ‖z0‖ ≤ W.M := H.z0_lim.norm_le (Eventually.of_forall fun _ => W.z0_le _)

end Curves

end NoFeller.Stp
