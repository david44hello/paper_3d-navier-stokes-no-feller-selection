-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LinTools
public import NavierStokesPrevalence.Analysis.Recovery
public import NavierStokesPrevalence.Analysis.ForcedHeat.Tests

@[expose] public section

/-!
# Section 6: uniqueness for the heat equation on solenoidal tests
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem isSmoothCompactVec_lap3 {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    IsSmoothCompactVec (lap3 φ) :=
  ⟨contDiff_lap3 hφ.1, HasCompactSupport.intro hφ.2.isCompact fun _ hx => lap3_eq_zero_off hφ.1 hx⟩

theorem memLp_test {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) : MemLp φ 2 (volume : Measure E3) :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

/-- The Laplacian of a space-time test is a continuous curve in `L²`. -/
theorem continuousOn_lap3_slice {η : ℝ × E3 → E3} (hη : ForcedHeat.IsTest η) (a b : ℝ) :
    ContinuousOn (fun s => toL2 (lap3 fun x => η (s, x))) (Icc a b) := by
  refine (continuousOn_toL2 (hη.2.isCompact.image continuous_snd) ?_ ?_).2
  · have h1 : (Function.uncurry fun s => lap3 fun x => η (s, x))
        = fun p : ℝ × E3 => ∑ k, ForcedHeat.dx k (ForcedHeat.dx k η) p := by
      funext p
      exact (laplacianVec_eq_lap3 (hη.isSmoothCompactVec p.1).1 p.2).symm.trans
        (ForcedHeat.laplacianVec_eq hη p.1 p.2)
    rw [h1]
    exact (continuous_finsetSum _ fun k _ => ((hη.dx k).dx k).1.continuous).continuousOn
  · intro s _ x hx
    refine lap3_eq_zero_off (hη.isSmoothCompactVec s).1 fun hx' => hx ?_
    refine closure_minimal (fun y hy => ?_) (hη.2.isCompact.image continuous_snd).isClosed hx'
    exact ⟨(s, y), subset_tsupport _ hy, rfl⟩

/-- A continuous curve in `H` that solves the heat equation on solenoidal tests and starts at zero
vanishes. -/
theorem heat_unique {σ h : ℝ} (h0 : 0 ≤ σ) (hσh : σ < h) (h1 : h ≤ 1) {E : ℝ → L2Field}
    (hE : Continuous E) (hdiv : ∀ s, IsWeaklyDivFree (E s))
    (hσ : ∀ φ, IsSmoothCompactSolenoidal φ → inner ℝ (E σ) (toL2 φ) = 0)
    (heq : ∀ φ, IsSmoothCompactSolenoidal φ → ∀ s ∈ Ioo σ h,
      HasDerivAt (fun r => inner ℝ (E r) (toL2 φ)) (inner ℝ (E s) (toL2 (lap3 φ))) s) :
    ∀ s ∈ Icc σ h, E s = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE.continuousOn (s := Icc σ h))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC σ (left_mem_Icc.2 hσh.le))
  have hsat : SatisfiesForcedHeatEq σ h (fun _ _ _ _ => 0) fun s => (E s : E3 → E3) := by
    refine ⟨fun s _ R _ => (Lp.memLp (E s)).restrict _, fun s _ φ hφ => hdiv s φ hφ,
      fun η hη hηc hsub hηd => ?_⟩
    have hT : ForcedHeat.IsTest η := ⟨hη, hηc⟩
    have hsol : ∀ s, IsSmoothCompactSolenoidal fun x => η (s, x) := fun s =>
      ⟨hT.isSmoothCompactVec s, hηd s⟩
    have hz : ∀ s ∉ Ioo σ h, ForcedHeat.slice η s = 0 := fun s hs =>
      ForcedHeat.slice_eq_zero hT fun x => by
        by_contra hx
        exact hs (hsub (subset_tsupport _ hx)).1
    let D : ℝ → ℝ := fun s => inner ℝ (E s) (toL2 (lap3 fun x => η (s, x)))
      + inner ℝ (E s) (ForcedHeat.slice (ForcedHeat.dt η) s)
    have hD : ContinuousOn D (Icc σ h) :=
      (hE.continuousOn.inner (𝕜 := ℝ) (continuousOn_lap3_slice hT σ h)).add
        (hE.inner (𝕜 := ℝ) (ForcedHeat.continuous_slice hT.dt)).continuousOn
    have hder : ∀ s ∈ Ioo σ h, HasDerivAt (fun r => inner ℝ (E r) (ForcedHeat.slice η r)) (D s) s := by
      intro s hs
      exact hasDerivAt_inner_of_weak hE.continuousAt (ForcedHeat.hasDerivAt_slice hT s)
        (heq _ (hsol s) s hs)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσh.le
      (hE.inner (𝕜 := ℝ) (ForcedHeat.continuous_slice hT)).continuousOn hder
      (hD.intervalIntegrable_of_Icc hσh.le)
    rw [hz σ (by simp), hz h (by simp), inner_zero_right, inner_zero_right, sub_zero,
      intervalIntegral.integral_of_le hσh.le, integral_Ioc_eq_integral_Ioo] at hint
    have hslice : ∀ s, ∫ y, (-inner ℝ (E s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
        - ∑ i : Fin 3, ∑ k : Fin 3, 0 * partialDerivScalar k (fun x => η (s, x) i) y) = -D s := by
      intro s
      simp only [zero_mul, Finset.sum_const_zero, sub_zero, inner_add_right]
      rw [integral_neg, integral_add, add_comm]
      · congr 1
        congr 1
        · rw [inner_toL2 _ (memLp_test (isSmoothCompactVec_lap3 (hsol s).1))]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            simp only [laplacianVec_eq_lap3 (hsol s).1.1 y])
        · refine ((inner_toL2 (E s) (hT.dt.memLp s)).trans (integral_congr_ae
            (Eventually.of_forall fun y => ?_))).symm
          simp only [ForcedHeat.timeDerivVec_eq hT]
      · refine Recovery.integrable_inner_memLp (Lp.memLp (E s)) ?_
        exact (hT.dt.memLp s).ae_eq (Eventually.of_forall fun y => (ForcedHeat.timeDerivVec_eq hT s y).symm)
      · refine Recovery.integrable_inner_memLp (Lp.memLp (E s)) ?_
        exact (memLp_test (isSmoothCompactVec_lap3 (hsol s).1)).ae_eq
          (Eventually.of_forall fun y => (laplacianVec_eq_lap3 (hsol s).1.1 y).symm)
    refine (integral_congr_ae (Eventually.of_forall hslice)).trans ?_
    rw [integral_neg, hint, neg_zero]
  obtain ⟨Ch, _, hL⟩ := exists_forced_heat_liouville
  obtain ⟨zH, gradZ, -, -, hzE, -, -, hen⟩ := hL σ h (1 / 2) C (fun _ _ _ _ => 0)
    (fun s => (E s : E3 → E3)) 0 h0 hσh h1 (by norm_num) (by norm_num) hC0
    (fun _ _ => MemLp.zero') hsat
    (fun s hs R hR => Recovery.setIntegral_ball_norm_sq_le (Lp.memLp (E s)) hC0
      (by
        rw [← HeatDrift.norm_sq_Lp_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC s hs) 2) hR)
    (fun η hη => ⟨(hE.inner (𝕜 := ℝ) continuous_const).continuousOn.congr fun s _ =>
        (inner_toL2 (E s) (memLp_test hη.1)).symm, by
          rw [← inner_toL2 (E σ) (memLp_test hη.1), hσ η hη]
          exact ((inner_toL2 (0 : L2Field) (memLp_test hη.1)).symm.trans (inner_zero_left _)).symm⟩)
  intro s hs
  have h2 := hen s hs
  have h3 : 0 ≤ ∫ r in Ioo σ s, ∫ y : E3, gradNormSq gradZ r y :=
    integral_nonneg fun r => integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ∫ r in Ioo σ s, ∫ _ : E3, tensorNormSq (fun _ _ => 0) = 0 := by simp [tensorNormSq]
  rw [h4, norm_zero, mul_zero] at h2
  have h5 : ‖zH s‖ = 0 := by nlinarith [norm_nonneg (zH s)]
  have h6 : zH s = 0 := norm_eq_zero.1 h5
  refine (Lp.ext ?_ : (zH s).1 = E s).symm.trans (by rw [h6]; rfl)
  exact hzE s hs

theorem isSmoothCompactSolenoidal_lap3 {φ : E3 → E3} (hφ : IsSmoothCompactSolenoidal φ) :
    IsSmoothCompactSolenoidal (lap3 φ) := by
  have h : lap3 φ = laplacianVec φ := funext fun x => (laplacianVec_eq_lap3 hφ.1.1 x).symm
  rw [h]
  exact HeatTests.laplacianVec_test hφ

/-- An element of `H` that is orthogonal to all solenoidal tests is zero. -/
theorem eq_zero_of_sol_tests {w : L2Field} (hw : IsWeaklyDivFree w)
    (h : ∀ φ, IsSmoothCompactSolenoidal φ → inner ℝ w (toL2 φ) = 0) : w = 0 :=
  heat_unique (E := fun _ => w) le_rfl one_pos le_rfl continuous_const (fun _ => hw) h
    (fun φ hφ s _ => by
      rw [h _ (isSmoothCompactSolenoidal_lap3 hφ)]
      exact hasDerivAt_const s _) 0 (left_mem_Icc.2 zero_le_one)

/-- A square integrable curve in `H` that solves the heat equation on solenoidal tests from zero
vanishes at almost every time. -/
theorem heat_unique_ae {σ h : ℝ} (h0 : 0 ≤ σ) (hσh : σ < h) (h1 : h ≤ 1) {e : ℝ → L2Field}
    (he : MemLp e 2 (volume.restrict (Ioo σ h)))
    (hdiv : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), IsWeaklyDivFree (e s))
    (heq : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), ∀ φ, IsSmoothCompactSolenoidal φ →
      inner ℝ (e s) (toL2 φ) = ∫ r in σ..s, inner ℝ (e r) (toL2 (lap3 φ))) :
    ∀ᵐ s ∂(volume.restrict (Ioo σ h)), e s = 0 := by
  let e1 : ℝ → L2Field := (Ioo σ h).indicator e
  have hee : ∀ s ∈ Ioo σ h, e1 s = e s := fun s hs => indicator_of_mem hs e
  have he1 : Integrable e1 := (integrable_indicator_iff measurableSet_Ioo).2 (he.integrable (by norm_num))
  let E : ℝ → L2Field := fun s => ∫ r in σ..s, e1 r
  have hE : Continuous E := intervalIntegral.continuous_primitive (fun _ _ => he1.intervalIntegrable) σ
  have hpair : ∀ (w : L2Field) s, inner ℝ (E s) w = ∫ r in σ..s, inner ℝ (e1 r) w := by
    intro w s
    have h2 := (innerSL ℝ w).intervalIntegral_comp_comm (he1.intervalIntegrable (a := σ) (b := s))
    simp only [innerSL_apply_apply] at h2
    rw [real_inner_comm]
    refine h2.symm.trans (intervalIntegral.integral_congr fun r _ => real_inner_comm _ _)
  have hae : ∀ᵐ r, r ∈ Ioo σ h → IsWeaklyDivFree (e r) ∧ ∀ φ, IsSmoothCompactSolenoidal φ →
      inner ℝ (e r) (toL2 φ) = ∫ r in σ..r, inner ℝ (e r) (toL2 (lap3 φ)) := by
    have := hdiv.and heq
    rwa [ae_restrict_iff' measurableSet_Ioo] at this
  have hEdiv : ∀ s, IsWeaklyDivFree (E s) := by
    intro s φ hφ
    have hm : MemLp (gradScalar φ) 2 (volume : Measure E3) :=
      (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
    rw [← inner_toL2 _ hm, hpair]
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [hae] with r hr _
    by_cases hrI : r ∈ Ioo σ h
    · rw [hee r hrI, inner_toL2 _ hm]
      exact (hr hrI).1 φ hφ
    · rw [show e1 r = 0 from indicator_of_notMem hrI e, inner_zero_left]
  have hweak : ∀ φ, IsSmoothCompactSolenoidal φ → ∀ s ∈ Icc σ h,
      inner ℝ (E s) (toL2 φ) = ∫ r in σ..s, inner ℝ (E r) (toL2 (lap3 φ)) := by
    intro φ hφ s hs
    rw [hpair]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae, Measure.ae_ne volume h] with r hr hrh hrs
    rw [uIoc_of_le hs.1] at hrs
    have hrI : r ∈ Ioo σ h := ⟨hrs.1, lt_of_le_of_ne (hrs.2.trans hs.2) hrh⟩
    rw [hee r hrI, (hr hrI).2 φ hφ, hpair]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun q hq => ?_)
    rw [uIoc_of_le hrI.1.le] at hq
    rw [hee q ⟨hq.1, hq.2.trans_lt hrI.2⟩]
  have hEσ : E σ = 0 := intervalIntegral.integral_same
  have hzero := heat_unique h0 hσh h1 hE hEdiv (fun φ _ => by rw [hEσ, inner_zero_left]) fun φ hφ s hs => by
    have hc : Continuous fun r => inner ℝ (E r) (toL2 (lap3 φ)) := hE.inner continuous_const
    have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable σ s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hweak φ hφ r (Ioo_subset_Icc_self hr)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral he1.locallyIntegrable] with s hs hsI
  have h2 : HasDerivAt E 0 s := by
    refine (hasDerivAt_const s (0 : L2Field)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with r hr
    exact hzero r (Ioo_subset_Icc_self hr)
  rw [← hee s hsI]
  exact (hs σ).unique h2

end NoFeller.Stp
