-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LinTools
public import NavierStokesPrevalence.Analysis.HeatDrift.Duhamel

@[expose] public section

/-!
# Section 6: rescaled tests and dilations
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ## The rescaled test -/

/-- The rescaled test `c² φ(c x)`. -/
noncomputable def scT (c : ℝ) (φ : E3 → E3) (x : E3) : E3 := c ^ 2 • φ (c • x)

theorem fderiv_scale {φ : E3 → E3} (hφ : Differentiable ℝ φ) (a c : ℝ) (x : E3) :
    fderiv ℝ (fun x => a • φ (c • x)) x = (a * c) • fderiv ℝ φ (c • x) := by
  have h1 : HasFDerivAt (fun x : E3 => c • x) (c • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul c
  have h2 := (((hφ (c • x)).hasFDerivAt.comp x h1).const_smul a).fderiv
  refine h2.trans ?_
  ext v : 1
  simp [smul_smul]

theorem contDiff_scT {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) : ContDiff ℝ ∞ (scT c φ) :=
  (hφ.comp (contDiff_const_smul c)).const_smul (c ^ 2)

theorem fderiv_scT {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (x : E3) :
    fderiv ℝ (scT c φ) x = c ^ 3 • fderiv ℝ φ (c • x) := by
  refine (fderiv_scale (hφ.differentiable (by simp)) (c ^ 2) c x).trans ?_
  rw [← pow_succ]

theorem lap3_scT {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (x : E3) :
    lap3 (scT c φ) x = c ^ 4 • lap3 φ (c • x) := by
  simp only [lap3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => fderiv ℝ (scT c φ) z (EuclideanSpace.single i 1))
      = fun z => c ^ 3 • (fun w => fderiv ℝ φ w (EuclideanSpace.single i 1)) (c • z) := by
    funext z
    rw [fderiv_scT hφ]
    rfl
  have h2 : ContDiff ℝ ∞ fun w => fderiv ℝ φ w (EuclideanSpace.single i (1 : ℝ)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [h1, fderiv_scale (h2.differentiable (by simp)), ← pow_succ]
  rfl

theorem linK_scT {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (W : E3 → E3) (c : ℝ) (x : E3) :
    linK (fun y => c • W (c • y)) (scT c φ) x = c ^ 2 • scT c (linK W φ) x := by
  simp only [linK, scT, lap3_scT hφ, fderiv_scT hφ, map_smulₛₗ, smul_apply, map_smul,
    RingHom.id_apply, conj_trivial, smul_add, smul_smul]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

theorem scT_test {φ : E3 → E3} (hφ : IsSmoothCompactSolenoidal φ) {c : ℝ} (hc : c ≠ 0) :
    IsSmoothCompactSolenoidal (scT c φ) := by
  have h1 := isSolTest_space.2 hφ
  refine isSolTest_space.1 ⟨isTest_space_vec.2 ⟨contDiff_scT hφ.1.1 c, ?_⟩, fun x => ?_⟩
  · exact (hφ.1.2.comp_smul hc).smul_left (f := fun _ => c ^ 2)
  · have h2 : div3 (scT c φ) x = c ^ 3 * div3 φ (c • x) := by
      simp only [div3, fderiv_scT hφ.1.1, Finset.mul_sum]
      rfl
    rw [h2, h1.2, mul_zero]

/-- The rescaling of the test is dual to the dilation. -/
theorem integral_inner_scT (w : L2Field) {c : ℝ} (hc : 0 < c) (K : E3 → E3) :
    ∫ x, inner ℝ (w x) (scT c K x) = ∫ y, inner ℝ (HeatDrift.dil c⁻¹ w y) (K y) := by
  have h1 := Measure.integral_comp_smul (volume : Measure E3)
    (fun y => (inner ℝ (w (c⁻¹ • y)) (c ^ 2 • K y) : ℝ)) c
  rw [HeatDrift.finrank_space3, smul_eq_mul, ← integral_const_mul] at h1
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (h1.trans (integral_congr_ae ?_))
  · simp only [inv_smul_smul₀ hc.ne', scT]
  · filter_upwards [HeatDrift.dil_ae c⁻¹ w] with y hy
    rw [hy, inner_smul_left, inner_smul_right, abs_of_pos (by positivity), conj_trivial]
    field_simp

/-! ## Differentiable curves of tests -/

/-- A curve of fields with support in a fixed compact set that is differentiable at every point is
differentiable in `L²`. -/
theorem hasDerivAt_toL2 {F F' : ℝ → E3 → E3} {a b : ℝ} {K : Set E3} (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ univ))
    (h0 : ∀ r ∈ Icc a b, ∀ x ∉ K, F r x = 0) (h0' : ∀ r ∈ Icc a b, ∀ x ∉ K, F' r x = 0)
    (hd : ∀ r ∈ Icc a b, ∀ x, HasDerivAt (fun q => F q x) (F' r x) r) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => toL2 (F r)) (toL2 (F' t)) t := by
  have htI := Ioo_subset_Icc_self ht
  have hm := (continuousOn_toL2 hK hF h0).1
  have hm' := (continuousOn_toL2 hK hF' h0').1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hF'.mono (prod_mono_right (subset_univ K)))
  have hnhds : ∀ᶠ q in 𝓝[≠] t, q ∈ Icc a b ∧ q ≠ t := by
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2), self_mem_nhdsWithin] with q h1 h2
    exact ⟨h1, h2⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine HeatDrift.tendsto_Lp_two_of_dominated (g := K.indicator fun _ => M)
    (G := fun q x => slope (fun r => F r x) t q) (G₀ := F' t)
    (memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet _ (Or.inr hK.measure_lt_top.ne)) ?_
    (toL2_ae (hm' t htI)) ?_ (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hnhds] with q hq
    rw [slope_def_module]
    filter_upwards [toL2_ae (hm q hq.1), toL2_ae (hm t htI), Lp.coeFn_sub (toL2 (F q)) (toL2 (F t)),
      Lp.coeFn_smul (q - t)⁻¹ (toL2 (F q) - toL2 (F t))] with x h1 h2 h3 h4
    rw [h4, Pi.smul_apply, h3, Pi.sub_apply, h1, h2, slope_def_module]
  · filter_upwards [hnhds] with q hq
    refine Eventually.of_forall fun x => ?_
    rw [slope_def_module]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_smul, norm_inv]
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
        (fun r hr => (hd r hr x).hasDerivWithinAt) (fun r hr => hM (r, x) ⟨hr, hx⟩) (convex_Icc a b) htI hq.1
      have h2 : 0 < ‖q - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hq.2)
      rw [inv_mul_le_iff₀ h2, mul_comm]
      exact h1
    · rw [indicator_of_notMem hx, h0 q hq.1 x hx, h0 t htI x hx, sub_zero, smul_zero, norm_zero]
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hM (t, x) ⟨htI, hx⟩
    · rw [indicator_of_notMem hx, h0' t htI x hx, norm_zero]
  · exact hasDerivAt_iff_tendsto_slope.1 (hd t htI x)

/-- The generator of the rescaling, `χ = ψ + (y·∇)ψ / 2`. -/
noncomputable def genT (ψ : E3 → E3) (y : E3) : E3 := ψ y + (2⁻¹ : ℝ) • fderiv ℝ ψ y y

theorem continuous_genT {ψ : E3 → E3} (hψ : ContDiff ℝ ∞ ψ) : Continuous (genT ψ) := by
  have h1 : Continuous fun y => fderiv ℝ ψ y y :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_id
  exact hψ.continuous.add (h1.const_smul (2⁻¹ : ℝ))

theorem genT_eq_zero_off {ψ : E3 → E3} {x : E3} (hx : x ∉ tsupport ψ) : genT ψ x = 0 := by
  rw [genT, fderiv_eq_zero_off hx, image_eq_zero_of_notMem_tsupport hx]
  simp

theorem hasDerivAt_scT {ψ : E3 → E3} (hψ : ContDiff ℝ ∞ ψ) (θ τ : ℝ) (x : E3) :
    HasDerivAt (fun q => scT (Real.exp (-((q - θ) / 2))) ψ x)
      (-scT (Real.exp (-((τ - θ) / 2))) (genT ψ) x) τ := by
  have h1 : HasDerivAt (fun q : ℝ => Real.exp (-((q - θ) / 2)))
      (Real.exp (-((τ - θ) / 2)) * (-(1 / 2))) τ :=
    ((((hasDerivAt_id τ).sub_const θ).div_const 2).neg).exp
  have h2 := (hψ.differentiable (by simp) (Real.exp (-((τ - θ) / 2)) • x)).hasFDerivAt.comp_hasDerivAt τ
    (h1.smul_const x)
  refine ((h1.pow 2).smul h2).congr_deriv ?_
  simp only [scT, genT, map_smul, Pi.pow_apply, Function.comp_apply]
  module

/-- The rescaled fields have supports in one compact set for bounded times. -/
theorem scT_eq_zero_off {ψ : E3 → E3} (hψ : HasCompactSupport ψ) (θ b : ℝ) :
    ∃ K : Set E3, IsCompact K ∧ ∀ G : E3 → E3, (∀ x ∉ tsupport ψ, G x = 0) →
      ∀ r ≤ b, ∀ x ∉ K, scT (Real.exp (-((r - θ) / 2))) G x = 0 := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : E3)
  refine ⟨Metric.closedBall 0 (max R 0 * Real.exp ((b - θ) / 2)), isCompact_closedBall _ _,
    fun G hG r hr x hx => ?_⟩
  rw [scT, hG, smul_zero]
  intro hx'
  have h1 := hR hx'
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  refine hx ?_
  rw [mem_closedBall_zero_iff]
  have h2 : ‖x‖ = Real.exp ((r - θ) / 2) * (Real.exp (-((r - θ) / 2)) * ‖x‖) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h2, mul_comm]
  exact mul_le_mul (h1.trans (le_max_left _ _)) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    (le_max_right _ _)

theorem continuous_uncurry_scT {G : E3 → E3} (hG : Continuous G) (θ : ℝ) :
    Continuous (Function.uncurry fun r => scT (Real.exp (-((r - θ) / 2))) G) := by
  have h1 : Continuous fun p : ℝ × E3 => Real.exp (-((p.1 - θ) / 2)) := by fun_prop
  exact (h1.pow 2).smul (hG.comp (h1.smul continuous_snd))

/-- The rescaled test is a differentiable curve in `L²`. -/
theorem hasDerivAt_toL2_scT {ψ : E3 → E3} (hψ : IsSmoothCompactVec ψ) (θ τ : ℝ) :
    HasDerivAt (fun q => toL2 (scT (Real.exp (-((q - θ) / 2))) ψ))
      (toL2 fun x => -scT (Real.exp (-((τ - θ) / 2))) (genT ψ) x) τ := by
  obtain ⟨K, hK, h0⟩ := scT_eq_zero_off hψ.2 θ (τ + 1)
  refine hasDerivAt_toL2 (a := τ - 1) (b := τ + 1) hK (continuous_uncurry_scT hψ.1.continuous θ).continuousOn
    (F' := fun r x => -scT (Real.exp (-((r - θ) / 2))) (genT ψ) x)
    (continuous_uncurry_scT (continuous_genT hψ.1) θ).neg.continuousOn
    (fun r hr => h0 ψ (fun x hx => image_eq_zero_of_notMem_tsupport hx) r hr.2)
    (fun r hr x hx => by rw [h0 _ (fun x hx => genT_eq_zero_off hx) r hr.2 x hx, neg_zero])
    (fun r _ x => hasDerivAt_scT hψ.1 θ r x) ⟨by linarith, by linarith⟩

end NoFeller.Stp
