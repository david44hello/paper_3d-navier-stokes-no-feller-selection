-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundOps
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

@[expose] public section

/-!
# Section 6: weakly continuous paths are measurable and locally bounded, and so is their drift
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

section Hilbert

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The distance to a point is lower semicontinuous along a weakly continuous curve. -/
theorem weakCurve_lsc {u : X → H} (h : ∀ v, Continuous fun t => (inner ℝ (u t) v : ℝ)) (v : H) :
    LowerSemicontinuous fun t => ‖u t - v‖ := by
  intro t₀ c hc
  change c < ‖u t₀ - v‖ at hc
  rcases eq_or_ne (u t₀ - v) 0 with h0 | h0
  · rw [h0, norm_zero] at hc
    exact Eventually.of_forall fun t => hc.trans_le (norm_nonneg _)
  have hpos : 0 < ‖u t₀ - v‖ := norm_pos_iff.2 h0
  have hcont : Continuous fun t => (inner ℝ (u t - v) (u t₀ - v) : ℝ) := by
    simp only [inner_sub_left]
    exact (h _).sub continuous_const
  have h1 : c * ‖u t₀ - v‖ < inner ℝ (u t₀ - v) (u t₀ - v) := by
    rw [real_inner_self_eq_norm_mul_norm]
    exact mul_lt_mul_of_pos_right hc hpos
  filter_upwards [hcont.continuousAt.eventually_const_lt h1] with t ht
  exact lt_of_mul_lt_mul_right (ht.trans_le (real_inner_le_norm _ _)) hpos.le

/-- A weakly continuous curve in a separable Hilbert space is Borel measurable. -/
theorem weakCurve_measurable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {u : X → H}
    (h : ∀ v, Continuous fun t => (inner ℝ (u t) v : ℝ)) : Measurable u := by
  refine measurable_of_isOpen fun U hU => ?_
  choose! r hr hrU using Metric.isOpen_iff.1 hU
  obtain ⟨T, hTU, hT, hTe⟩ := TopologicalSpace.isOpen_biUnion_countable U (fun x => Metric.ball x (r x))
    fun _ _ => Metric.isOpen_ball
  have h1 : U = ⋃ x ∈ T, Metric.ball x (r x) := by
    rw [hTe]
    refine Subset.antisymm (fun x hx => mem_biUnion hx (Metric.mem_ball_self (hr x hx))) ?_
    exact iUnion₂_subset hrU
  rw [h1, preimage_iUnion₂]
  refine MeasurableSet.biUnion hT fun x _ => ?_
  have h2 : u ⁻¹' Metric.ball x (r x) = {t | ‖u t - x‖ < r x} := by
    ext t
    rw [mem_preimage, mem_ball_iff_norm]
    rfl
  rw [h2]
  exact measurableSet_lt (weakCurve_lsc h x).measurable measurable_const

/-- A weakly continuous curve is bounded on compact sets. -/
theorem weakCurve_bounded [CompleteSpace H] {u : X → H}
    (h : ∀ v, Continuous fun t => (inner ℝ (u t) v : ℝ)) {K : Set X} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ K, ‖u t‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : K => innerSL ℝ (u t)) fun v => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h v).continuousOn
    exact ⟨C, fun t => hC t t.2⟩
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have := hC ⟨t, ht⟩
  rw [innerSL_apply_norm] at this
  exact this.trans (le_max_left _ _)

end Hilbert

variable {D : Dom}

theorem path_isTest_fderiv {φ : E3 → E3} (h : D.IsTest φ) : D.IsTest (fderiv ℝ φ) where
  smooth := h.smooth.fderiv_right (by simp)
  support := fun hD => (h.support hD).fderiv ℝ
  periodic := fun hD k x => fderiv_periodic (h.periodic hD k) x

/-- The drift as a quadratic form on `L²`. -/
theorem drift_eq_inner {φ : E3 → E3} (h : D.IsTest φ) (u : D.H) :
    D.drift u φ = inner ℝ u.1 (tL (isTest_lap3 h))
      + inner ℝ u.1 (mulL2 ((path_isTest_fderiv h).memLp ⊤) u.1) := by
  have h1 := mulL2_ae ((path_isTest_fderiv h).memLp ⊤) u.1
  rw [inner_tL, inner_eq_integral _ _ (Eventually.of_forall fun _ => rfl) h1,
    ← integral_add (integrable_inner_test _ (isTest_lap3 h))
      (integrable_inner_ae _ _ (Eventually.of_forall fun _ => rfl) h1)]
  rfl

theorem drift_integrable {φ : E3 → E3} (h : D.IsTest φ) (u : D.H) :
    Integrable (fun x => (inner ℝ (u.1 x) (lap3 φ x) + inner ℝ (u.1 x) (fderiv ℝ φ x (u.1 x)) : ℝ))
      D.vol :=
  (integrable_inner_test _ (isTest_lap3 h)).add
    (integrable_inner_ae _ _ (Eventually.of_forall fun _ => rfl)
      (mulL2_ae ((path_isTest_fderiv h).memLp ⊤) u.1))

theorem path_drift_continuous {φ : E3 → E3} (h : D.IsTest φ) : Continuous fun u : D.H => D.drift u φ := by
  simp only [drift_eq_inner h]
  have hc : Continuous fun u : D.H => u.1 := continuous_subtype_val
  exact (hc.inner continuous_const).add (hc.inner ((ContinuousLinearMap.continuous _).comp hc))

theorem path_drift_le {φ : E3 → E3} (h : D.IsTest φ) :
    ∃ M, 0 ≤ M ∧ ∀ u : D.H, |D.drift u φ| ≤ M * (‖u‖ + ‖u‖ ^ 2) := by
  set T := mulL2 ((path_isTest_fderiv h).memLp ⊤) with hT
  refine ⟨‖tL (isTest_lap3 h)‖ + ‖T‖, by positivity, fun u => ?_⟩
  have h0 : ‖u.1‖ = ‖u‖ := rfl
  have h1 := abs_real_inner_le_norm u.1 (tL (isTest_lap3 h))
  have h2 := abs_real_inner_le_norm u.1 (T u.1)
  have h3 : ‖u.1‖ * ‖T u.1‖ ≤ ‖u.1‖ * (‖T‖ * ‖u.1‖) := by gcongr; exact T.le_opNorm _
  rw [drift_eq_inner h]
  refine (abs_add_le _ _).trans ?_
  rw [h0] at h1 h2 h3
  nlinarith [mul_nonneg (norm_nonneg T) (norm_nonneg u),
    mul_nonneg (norm_nonneg (tL (isTest_lap3 h))) (sq_nonneg ‖u‖)]

theorem completeSpace_H (D : Dom) : CompleteSpace D.H :=
  Submodule.instOrthogonalCompleteSpace (Submodule.span ℝ D.gradients)

/-- The drift along a weakly continuous path is integrable on bounded time intervals. -/
theorem path_drift_integrable {φ : E3 → E3} (h : D.IsTest φ) {u : ℝ≥0 → D.H}
    (hu : ∀ v : D.H, Continuous fun t => (inner ℝ (u t) v : ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun r => D.drift (u r.toNNReal) φ) volume a b := by
  haveI := separable_L2 D
  haveI : SecondCountableTopology D.H := TopologicalSpace.Subtype.secondCountableTopology _
  haveI := completeSpace_H D
  have hu' : ∀ v : D.H, Continuous fun t : ℝ => (inner ℝ (u t.toNNReal) v : ℝ) := fun v =>
    (hu v).comp continuous_real_toNNReal
  have hm : Measurable fun r : ℝ => D.drift (u r.toNNReal) φ :=
    (path_drift_continuous h).measurable.comp (weakCurve_measurable hu')
  obtain ⟨C, hC0, hC⟩ := weakCurve_bounded hu' (isCompact_uIcc (a := a) (b := b))
  obtain ⟨M, hM0, hM⟩ := path_drift_le h
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M * (C + C ^ 2)) (by simp) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun r hr => ?_)
  have h1 := hC r (uIoc_subset_uIcc hr)
  rw [Real.norm_eq_abs]
  refine (hM _).trans ?_
  gcongr

end NoFeller.Stp
