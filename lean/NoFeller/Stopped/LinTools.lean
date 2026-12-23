-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.Basic
public import NavierStokesPrevalence.Analysis.HeatDrift.Abstract
public import NavierStokesPrevalence.Analysis.HeatTests.Calculus

@[expose] public section

/-!
# Section 6: tests of the linearized drift as curves in `L²`
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ## Square integrable fields as elements of `L²` -/

open Classical in
/-- The class of a square integrable field in `L²`, zero for other fields. -/
noncomputable def toL2 (f : E3 → E3) : L2Field :=
  if h : MemLp f 2 (volume : Measure E3) then h.toLp f else 0

theorem toL2_ae {f : E3 → E3} (h : MemLp f 2 (volume : Measure E3)) : toL2 f =ᵐ[volume] f := by
  have h1 : toL2 f = h.toLp f := dite_eq_left h
  rw [h1]
  exact h.coeFn_toLp

theorem inner_toL2 (u : L2Field) {f : E3 → E3} (h : MemLp f 2 (volume : Measure E3)) :
    inner ℝ u (toL2 f) = ∫ y, inner ℝ (u y) (f y) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae h] with y hy
  rw [hy]

/-- A continuous curve of fields with support in a fixed compact set is continuous in `L²`. -/
theorem continuousOn_toL2 {F : ℝ → E3 → E3} {a b : ℝ} {K : Set E3} (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (h0 : ∀ r ∈ Icc a b, ∀ x ∉ K, F r x = 0) :
    (∀ r ∈ Icc a b, MemLp (F r) 2 (volume : Measure E3)) ∧
      ContinuousOn (fun r => toL2 (F r)) (Icc a b) := by
  have hc : ∀ r ∈ Icc a b, Continuous (F r) := fun r hr =>
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hr, mem_univ _⟩
  have hm : ∀ r ∈ Icc a b, MemLp (F r) 2 (volume : Measure E3) := fun r hr =>
    (hc r hr).memLp_of_hasCompactSupport (HasCompactSupport.intro hK (h0 r hr))
  refine ⟨hm, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hF.mono (prod_mono_right (subset_univ K)))
  have hb : ∀ r ∈ Icc a b, ∀ x, ‖F r x‖ ≤ K.indicator (fun _ => M) x := by
    intro r hr x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hM (r, x) ⟨hr, hx⟩
    · rw [indicator_of_notMem hx, h0 r hr x hx, norm_zero]
  intro r hr
  refine HeatDrift.tendsto_Lp_two_of_dominated (g := K.indicator fun _ => M) (G := F) (G₀ := F r)
    (memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet _ (Or.inr hK.measure_lt_top.ne)) ?_ (toL2_ae (hm r hr)) ?_
    (Eventually.of_forall (hb r hr)) (Eventually.of_forall fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact toL2_ae (hm q hq)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact Eventually.of_forall (hb q hq)
  · have h1 : ContinuousOn (fun q => F q x) (Icc a b) :=
      hF.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, mem_univ _⟩
    exact h1 r hr

/-! ## The field `linK` -/

theorem contDiff_lap3 {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lap3 φ) := by
  have h : lap3 φ = laplacianVec φ := funext fun x => (laplacianVec_eq_lap3 hφ x).symm
  rw [h]
  exact HeatTests.contDiff_laplacianVec hφ

theorem fderiv_eq_zero_off {φ : E3 → E3} {x : E3} (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)

theorem lap3_eq_zero_off {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) {x : E3} (hx : x ∉ tsupport φ) :
    lap3 φ x = 0 := by
  rw [← laplacianVec_eq_lap3 hφ]
  exact HeatTests.laplacianVec_eq_zero_of_notMem hx

theorem linK_eq_zero_off {V φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) {x : E3} (hx : x ∉ tsupport φ) :
    linK V φ x = 0 := by
  rw [linK, lap3_eq_zero_off hφ hx, fderiv_eq_zero_off hx]
  simp

theorem continuousOn_uncurry_linK {V : ℝ → E3 → E3} {φ : E3 → E3} {a b : ℝ}
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (Function.uncurry fun r => linK (V r) φ) (Icc a b ×ˢ univ) := by
  have hd : Continuous fun p : ℝ × E3 => fderiv ℝ φ p.2 :=
    (hφ.continuous_fderiv (by simp)).comp continuous_snd
  have h1 : ContinuousOn (fun p : ℝ × E3 => lap3 φ p.2) (Icc a b ×ˢ univ) :=
    ((contDiff_lap3 hφ).continuous.comp continuous_snd).continuousOn
  have h2 : ContinuousOn (fun p : ℝ × E3 =>
      ContinuousLinearMap.adjoint (fderiv ℝ φ p.2) (V p.1 p.2)) (Icc a b ×ˢ univ) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E3) (F := E3)).continuous.comp hd).continuousOn.clm_apply hV
  exact (h1.add h2).add (hd.continuousOn.clm_apply hV)

theorem linK_curve {V : ℝ → E3 → E3} {φ : E3 → E3} {a b : ℝ}
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) (hφ : IsSmoothCompactVec φ) :
    (∀ r ∈ Icc a b, MemLp (linK (V r) φ) 2 (volume : Measure E3)) ∧
      ContinuousOn (fun r => toL2 (linK (V r) φ)) (Icc a b) :=
  continuousOn_toL2 hφ.2.isCompact (continuousOn_uncurry_linK hV hφ.1)
    fun _ _ _ hx => linK_eq_zero_off hφ.1 hx

/-- The drift as an inner product in `L²`. -/
theorem linD_eq_inner_curve {V : ℝ → E3 → E3} {φ : E3 → E3} {a b : ℝ}
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) (hφ : IsSmoothCompactVec φ)
    {r : ℝ} (hr : r ∈ Icc a b) (z : L2Field) :
    linD z (V r) φ = inner ℝ z (toL2 (linK (V r) φ)) := by
  rw [linD_eq, inner_toL2 z ((linK_curve hV hφ).1 r hr)]

/-- The drift along a continuous curve is continuous. -/
theorem continuousOn_linD {V : ℝ → E3 → E3} {φ : E3 → E3} {a b : ℝ}
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) (hφ : IsSmoothCompactVec φ)
    {z : ℝ → L2Field} (hz : ContinuousOn z (Icc a b)) :
    ContinuousOn (fun r => linD (z r) (V r) φ) (Icc a b) :=
  (hz.inner (𝕜 := ℝ) (linK_curve hV hφ).2).congr fun r hr => linD_eq_inner_curve hV hφ hr (z r)

/-- The drift along a square integrable curve is integrable. -/
theorem integrableOn_linD {V : ℝ → E3 → E3} {φ : E3 → E3} {a b : ℝ}
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) (hφ : IsSmoothCompactVec φ)
    {z : ℝ → L2Field} (hz : MemLp z 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun r => linD (z r) (V r) φ) (Ioo a b) := by
  have hK := (linK_curve hV hφ).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hKm : AEStronglyMeasurable (fun r => toL2 (linK (V r) φ)) (volume.restrict (Ioo a b)) :=
    (hK.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have h1 : Integrable z (volume.restrict (Ioo a b)) := hz.integrable (by norm_num)
  refine (h1.norm.mul_const M).mono' ?_ ?_
  · refine (h1.aestronglyMeasurable.inner (𝕜 := ℝ) hKm).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (linD_eq_inner_curve hV hφ (Ioo_subset_Icc_self hr) (z r)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [linD_eq_inner_curve hV hφ (Ioo_subset_Icc_self hr) (z r)]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hM r (Ioo_subset_Icc_self hr)) (norm_nonneg _))

/-! ## The product rule -/

/-- The product rule for a continuous curve that is only weakly differentiable, against a
differentiable curve. -/
theorem hasDerivAt_inner_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v q : ℝ → H} {q' : H} {d s : ℝ} (hv : ContinuousAt v s) (hq : HasDerivAt q q' s)
    (hw : HasDerivAt (fun r => inner ℝ (v r) (q s)) d s) :
    HasDerivAt (fun r => inner ℝ (v r) (q r)) (d + inner ℝ (v s) q') s := by
  rw [hasDerivAt_iff_tendsto_slope] at hq hw ⊢
  have h1 : Tendsto (fun r => inner ℝ (v r) (slope q s r)) (𝓝[≠] s) (𝓝 (inner ℝ (v s) q')) :=
    (hv.tendsto.mono_left nhdsWithin_le_nhds).inner hq
  refine (hw.add h1).congr fun r => ?_
  simp only [slope_def_module, inner_smul_right, inner_sub_right, smul_eq_mul]
  ring

end NoFeller.Stp
