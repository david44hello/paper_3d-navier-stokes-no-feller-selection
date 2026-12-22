-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockPath
public import NoFeller.Stopped.BBound
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: a sequence of rescaled paths as an object `Blow`
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c : ℝ} {K : ℕ → ℝ} {η : ℝ}

theorem lb_linD_smul (m : ℝ) (z : L2Field) (V φ : E3 → E3) :
    linD (m • z : L2Field) V φ = m * linD z V φ := by
  rw [linD_eq, linD_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul m z] with y hy
  rw [hy, Pi.smul_apply, inner_smul_left]; rfl

theorem lb_int_smul (m : ℝ) (z : L2Field) (φ : E3 → E3) :
    ∫ y, inner ℝ ((m • z : L2Field) y) (φ y) = m * ∫ y, inner ℝ (z y) (φ y) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul m z] with y hy
  rw [hy, Pi.smul_apply, inner_smul_left]; rfl

namespace Resc

variable (X : Resc F f a N c K η)

/-- The error in the equation of the path `m • Z` with the initial value `m₀ • Z0`. -/
noncomputable def dfc (m : ℝ → ℝ) (m₀ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (∫ y, inner ℝ ((m s • X.Z s : L2Field) y) (testSeq n y))
    - (∫ y, inner ℝ ((m₀ • X.Z0 : L2Field) y) (testSeq n y))
    - ∫ r in X.σ..s, linD (m r • X.Z r : L2Field) (Vr F f X.b X.T r) (testSeq n)

theorem lin_int_mul {m : ℝ → ℝ} (hm : Measurable m) (hm1 : ∀ s, |m s| ≤ 1) {n : ℕ}
    (hn : tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2)) :
    IntegrableOn (fun s => linD (m s • X.Z s : L2Field) (Vr F f X.b X.T s) (testSeq n)) (Ioo X.σ X.h) := by
  simp only [lb_linD_smul]
  exact (X.lin_int n hn).bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall hm1)

theorem dfc_meas {m : ℝ → ℝ} (hm : Measurable m) (hm1 : ∀ s, |m s| ≤ 1) (m₀ : ℝ) {n : ℕ}
    (hn : tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2)) :
    AEMeasurable (X.dfc m m₀ n) (volume.restrict (Ioo X.σ X.h)) := by
  have h1 : AEMeasurable (fun s => ∫ y, inner ℝ ((m s • X.Z s : L2Field) y) (testSeq n y)) volume := by
    simp only [← inner_tLp _ (testSeq_sol n).1]
    exact ((hm.aestronglyMeasurable.smul X.Z_meas).inner aestronglyMeasurable_const).aemeasurable
  have h2 : IntegrableOn (fun s => linD (m s • X.Z s : L2Field) (Vr F f X.b X.T s) (testSeq n)) (uIcc X.σ X.h) := by
    rw [uIcc_of_le X.σ_le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact X.lin_int_mul hm hm1 hn
  have hsub : Ioo X.σ X.h ⊆ uIcc X.σ X.h := by rw [uIcc_of_le X.σ_le]; exact Ioo_subset_Icc_self
  have h3 := (intervalIntegral.continuousOn_primitive_interval h2).mono hsub
  exact (h1.restrict.sub aemeasurable_const).sub (h3.aemeasurable measurableSet_Ioo)

end Resc

/-! ### Sequences -/

variable {ηs : ℕ → ℝ} (X : ∀ j, Resc F f a N c K (ηs j))

theorem lb_T_tendsto (hη : Tendsto ηs atTop (𝓝 0)) : Tendsto (fun j => (X j).T) atTop (𝓝 0) :=
  squeeze_zero (fun j => (X j).T_pos.le) (fun j => (X j).T_small) hη

theorem lb_sqrt_tendsto (hη : Tendsto ηs atTop (𝓝 0)) : Tendsto (fun j => √(X j).T) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (lb_T_tendsto X hη)
  rwa [Real.sqrt_zero] at h

theorem lb_scale_ev (hη : Tendsto ηs atTop (𝓝 0)) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in atTop, √(X j).T * R < r := by
  have h := (lb_sqrt_tendsto X hη).mul_const R
  rw [zero_mul] at h
  exact h.eventually (gt_mem_nhds hr)

theorem lb_supp_ev (hη : Tendsto ηs atTop (𝓝 0)) (n : ℕ) :
    ∀ᶠ j in atTop, tsupport (rtest (X j).T n) ⊆ Metric.ball 0 (1 / 2) := by
  obtain ⟨R, hR⟩ := (testSeq_sol n).1.2.isCompact.isBounded.subset_ball 0
  filter_upwards [lb_scale_ev X hη R (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj
  rw [rtest_eq]
  exact lb_small_supp (X j).T_pos hR hj.le

open Classical in
/-- The sequence of the paths `m • Z` as an object `Blow`. -/
theorem lb_blow (h0 : 0 < lam) (hρ : 0 < ρ) (ha : 0 < a) (hf : NiceRep D g f C₀) (hη : Tendsto ηs atTop (𝓝 0))
    {m : ℕ → ℝ → ℝ} (hm : ∀ j, Measurable (m j)) (hm1 : ∀ j s, |m j s| ≤ 1) {m₀ : ℝ} (hm₀ : |m₀| ≤ 1)
    (he : ∀ n, Tendsto (fun j => ∫⁻ s in Ioo (X j).σ (X j).h, ‖(X j).dfc (m j) m₀ n s‖ₑ ^ 2) atTop (𝓝 0)) :
    ∃ W : Blow Q.U (Real.exp (-N)), (∀ j, W.z0 j = m₀ • (X j).Z0) ∧ (∀ j, W.σ j = (X j).σ) ∧
      (∀ j, W.V j = Vr F f (X j).b (X j).T) ∧ ∀ j s, W.z j s = m j s • (X j).Z s := by
  obtain ⟨CB, hCB0, hCB⟩ := B_bounded Q
  have hT1 : ∀ j, (X j).T ≤ 1 := fun j => (X j).T_le.trans (by norm_num)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : ∀ j s, ‖(m j s • (X j).Z s : L2Field)‖ₑ ^ 2 ≤ ‖(X j).Z s‖ₑ ^ 2 := by
    intro j s
    gcongr
    rw [enorm_smul]
    refine mul_le_of_le_one_left bot_le ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hm1 j s)
  refine ⟨
    { θ := fun j => Real.log (X j).T
      V := fun j => Vr F f (X j).b (X j).T
      σ := fun j => (X j).σ
      h := fun j => (X j).h
      z := fun j s => m j s • (X j).Z s
      z0 := fun j => m₀ • (X j).Z0
      G := fun j => (X j).Gr
      e := fun j n => if tsupport (rtest (X j).T n) ⊆ Metric.ball 0 (1 / 2) then
        (Ioo (X j).σ (X j).h).indicator ((X j).dfc (m j) m₀ n) else 0
      M := 2
      V_meas := fun j => Vr_meas F hf (X j).hb (X j).T_pos (hT1 j)
      V_tail := ⟨F.C * Real.exp (N / 2), fun η hη' => ?_⟩
      V_conv := fun R η hη' => ?_
      σ_ge := fun j => (X j).σ_ge
      σ_le := fun j => (X j).σ_le
      h_le := fun j => (X j).h_le
      z_meas := fun j => (hm j).aestronglyMeasurable.smul (X j).Z_meas
      z_off := fun j s hs => by rw [(X j).Z_off hs, smul_zero]
      z_sq := fun j => ((lintegral_mono (hsq j)).trans (X j).Z_sq).trans (by norm_num)
      z0_le := fun j => ?_
      G_meas := fun j => (X j).Gr_meas
      G_int := fun j => (X j).z_grad.trans (by norm_num)
      grad := fun R => ?_
      div := fun R => ?_
      div0 := fun R => ?_
      equation := fun n => ?_
      e_meas := fun j n => ?_
      e_zero := fun n => ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · -- V_tail
    have h1 := lb_scale_ev X hη C₀ hη'
    filter_upwards [h1] with j hj s hs y
    exact (Vr_tail F hf hN (X j).hb (X j).T_pos (hT1 j) hs y).trans (add_le_add le_rfl hj.le)
  · -- V_conv
    have h1 : Tendsto (fun j => (X j).T ^ lam * (Real.exp (N / 2) * CB)) atTop (𝓝 0) := by
      have h2 := ((Real.continuousAt_rpow_const 0 lam (Or.inr h0.le)).tendsto.comp (lb_T_tendsto X hη)).mul_const
        (Real.exp (N / 2) * CB)
      rwa [Real.zero_rpow h0.ne', zero_mul] at h2
    filter_upwards [h1.eventually (gt_mem_nhds (half_pos hη')), lb_scale_ev X hη C₀ (half_pos hη'),
      lb_scale_ev X hη R (show 0 < ρ / 4 by linarith)] with j h2 h3 h4 s hs y hy
    refine (Vr_conv F h0 hf hCB hN (X j).hb (X j).T_pos (hT1 j) h4 hs hy).trans ?_
    linarith
  · -- z0_le
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hm₀).trans ?_
    exact_mod_cast (X j).Z0_le ha
  · -- grad
    filter_upwards [lb_scale_ev X hη R (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj
    filter_upwards [(X j).grad hj.le] with s hs _
    obtain ⟨G, hG, hG2⟩ := hs
    refine ⟨fun i => m j s • G i, (Finset.sum_le_sum fun i _ => ?_).trans hG, fun i ψ hψ hs => ?_⟩
    · gcongr
      rw [enorm_smul]
      refine mul_le_of_le_one_left bot_le ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hm1 j s)
    · rw [lb_int_smul, lb_int_smul, hG2 i ψ hψ hs, mul_neg]
  · -- div
    filter_upwards [lb_scale_ev X hη R (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj
    refine Eventually.of_forall fun s _ χ hχ hs => ?_
    rw [lb_int_smul, Resc.Z, lb_zL_div (X j).T_pos hj.le _ hχ hs, mul_zero]
  · -- div0
    filter_upwards [lb_scale_ev X hη R (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj χ hχ hs
    rw [lb_int_smul, Resc.Z0, lb_zL_div (X j).T_pos hj.le _ hχ hs, mul_zero]
  · -- equation
    filter_upwards [lb_supp_ev X hη n] with j hj
    refine Eventually.of_forall fun s hs => ?_
    rw [if_pos hj, indicator_of_mem hs, Resc.dfc]
    ring
  · -- e_meas
    split_ifs with hn
    · exact (aemeasurable_indicator_iff measurableSet_Ioo).2 ((X j).dfc_meas (hm j) (hm1 j) m₀ hn)
    · exact aemeasurable_const
  · -- e_zero
    refine (he n).congr' ?_
    filter_upwards [lb_supp_ev X hη n] with j hj
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [if_pos hj, indicator_of_mem hs]

end NoFeller.Stp
