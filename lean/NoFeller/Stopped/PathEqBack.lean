-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.PathEqCurve

@[expose] public section

/-!
# Section 6: the background tested with a fixed field, as a function of time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ}

/-- `∫ ∂_r V_b(r) · φ`. -/
noncomputable def backDot (b r : ℝ) (φ : E3 → E3) : ℝ :=
  ∫ x, inner ℝ (deriv (fun s => F.V b s x) r) (φ x) ∂D.vol

theorem path_dV_bound (hb : b ∈ Icc (0 : ℝ) 1) {a c : ℝ} (ha : 0 < a) (hc : c < 1) :
    ∃ M, 0 ≤ M ∧ ∀ r ∈ Icc a c, ∀ x, ‖deriv (fun s => F.V b s x) r‖ ≤ M := by
  have hK : IsCompact (Icc a c ×ˢ Metric.closedBall (0 : E3) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun p : ℝ × E3 => fderiv ℝ (Function.uncurry (F.V b)) p (1, 0))
      (Icc a c ×ˢ Metric.closedBall (0 : E3) ρ) := by
    rintro ⟨r, x⟩ ⟨hr, -⟩
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry (F.V b)) (r, x) :=
      V_contDiffAt F hb ⟨ha.trans_le hr.1, hr.2.trans_lt hc⟩ x
    exact ((h1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun r hr x => ?_⟩
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hr.1, hr.2.trans_lt hc⟩
  rcases le_or_gt ρ ‖x‖ with hx | hx
  · rw [dV_zero F hb hr' hx, norm_zero]
    exact le_max_right _ _
  · rw [(dV_eq F hb hr' x).deriv]
    exact (hM (r, x) ⟨hr, mem_closedBall_zero_iff.2 hx.le⟩).trans (le_max_left _ _)

theorem back_pair_eq (hb : b ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (φ : E3 → E3) :
    D.pair (F.VH b r) φ = ∫ x, inner ℝ (F.V b r x) (φ x) ∂D.vol := by
  refine integral_congr_ae ?_
  filter_upwards [F.VH_eq b hb r hr] with x hx
  rw [hx]

/-- The time derivative of the tested background. -/
theorem back_hasDerivAt (hb : b ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {φ : E3 → E3}
    (hφ : D.IsTest φ) : HasDerivAt (fun s => D.pair (F.VH b s) φ) (backDot F b r φ) r := by
  have hs : Icc (r / 2) ((1 + r) / 2) ∈ 𝓝 r := Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])
  have hsub : ∀ s ∈ Icc (r / 2) ((1 + r) / 2), s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
  obtain ⟨M, hM0, hM⟩ := path_dV_bound F hb (a := r / 2) (c := (1 + r) / 2) (by linarith [hr.1])
    (by linarith [hr.2])
  have hφc := hφ.smooth.continuous
  have hV : ∀ s ∈ Ioc (0 : ℝ) 1, Integrable (fun x => (inner ℝ (F.V b s x) (φ x) : ℝ)) D.vol := by
    intro s hs
    refine (integrable_inner_test (F.VH b s).1 hφ).congr ?_
    filter_upwards [F.VH_eq b hb s hs] with x hx
    rw [hx]
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.vol)
    (F := fun s x => (inner ℝ (F.V b s x) (φ x) : ℝ))
    (F' := fun s x => inner ℝ (deriv (fun s => F.V b s x) s) (φ x))
    (bound := fun x => M * ‖φ x‖) hs ?_ (hV r ⟨hr.1, hr.2.le⟩) ?_ ?_
    (hφ.integrable.norm.const_mul M) ?_).2
  · refine key.congr_of_eventuallyEq ?_
    filter_upwards [hs] with s hs
    exact back_pair_eq F hb ⟨(hsub s hs).1, (hsub s hs).2.le⟩ φ
  · filter_upwards [hs] with s hs
    exact (hV s ⟨(hsub s hs).1, (hsub s hs).2.le⟩).aestronglyMeasurable
  · exact ((dV_contDiff F hb hr).continuous.inner hφc).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact hM s hs x
  · refine Eventually.of_forall fun x s hs => ?_
    have h1 := (dV_eq F hb (hsub s hs) x)
    simpa [h1.deriv] using h1.inner ℝ (hasDerivAt_const s (φ x))

/-- The fundamental theorem of calculus for the tested background. -/
theorem back_ftc (hb : b ∈ Icc (0 : ℝ) 1) {ε q : ℝ} (hε : 0 < ε) (hq : ε ≤ q) (hq1 : q < 1)
    {φ : E3 → E3} (hφ : D.IsTest φ) :
    IntervalIntegrable (fun r => backDot F b r φ) volume ε q ∧
      ∫ r in ε..q, backDot F b r φ = D.pair (F.VH b q) φ - D.pair (F.VH b ε) φ := by
  have hd : ∀ r ∈ uIcc ε q, HasDerivAt (fun s => D.pair (F.VH b s) φ) (backDot F b r φ) r := by
    intro r hr
    rw [uIcc_of_le hq] at hr
    exact back_hasDerivAt F hb ⟨hε.trans_le hr.1, hr.2.trans_lt hq1⟩ hφ
  have hi : IntervalIntegrable (fun r => backDot F b r φ) volume ε q := by
    obtain ⟨M, hM0, hM⟩ := path_dV_bound F hb hε hq1
    rw [intervalIntegrable_iff]
    have hm : AEStronglyMeasurable (fun r => backDot F b r φ) (volume.restrict (uIoc ε q)) := by
      refine (measurable_deriv fun s => D.pair (F.VH b s) φ).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      exact (hd r (uIoc_subset_uIcc hr)).deriv
    have hc : IntegrableOn (fun _ : ℝ => ∫ x, M * ‖φ x‖ ∂D.vol) (uIoc ε q) volume :=
      integrableOn_const (by simp)
    refine Integrable.mono' hc hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    have hr' := uIoc_subset_uIcc hr
    rw [uIcc_of_le hq] at hr'
    refine norm_integral_le_of_norm_le (hφ.integrable.norm.const_mul M)
      (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans ?_)
    gcongr
    exact hM r hr' x
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi⟩

/-- Integration by parts, twice. -/
theorem integral_lap_parts {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : Per D ψ) :
    ∫ x, inner ℝ (lap3 φ x) (ψ x) ∂D.vol
      = -∑ j, ∫ x, inner ℝ (fderiv ℝ φ x (ej j)) (fderiv ℝ ψ x (ej j)) ∂D.vol := by
  have h1 : ∀ j, D.IsTest fun x => fderiv ℝ (fun y => fderiv ℝ φ y (ej j)) x (ej j) := fun j =>
    (hφ.fderiv_apply (ej j)).fderiv_apply (ej j)
  simp only [lap3, sum_inner]
  rw [integral_finsetSum _ fun j _ => ((h1 j).innerPer hψ).integrable, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_parts (hφ.fderiv_apply (ej j)) hψ (ej j), neg_neg]

theorem integral_lap_comm {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : D.IsTest ψ) :
    ∫ x, inner ℝ (lap3 φ x) (ψ x) ∂D.vol = ∫ x, inner ℝ (φ x) (lap3 ψ x) ∂D.vol := by
  have h : ∫ x, inner ℝ (φ x) (lap3 ψ x) ∂D.vol = ∫ x, inner ℝ (lap3 ψ x) (φ x) ∂D.vol :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  rw [h, integral_lap_parts hφ hψ.per, integral_lap_parts hψ hφ.per]
  congr 1
  exact Finset.sum_congr rfl fun j _ => integral_congr_ae
    (Eventually.of_forall fun x => real_inner_comm _ _)

theorem test_quad {φ ψ χ : E3 → E3} (hφ : D.IsTest φ) (hψ : Per D ψ) (hχ : Per D χ) :
    Integrable (fun x => (inner ℝ (φ x) (fderiv ℝ χ x (ψ x)) : ℝ)) D.vol := by
  have h : Per D fun x => fderiv ℝ χ x (ψ x) :=
    ⟨(hχ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply hψ.smooth, fun hD k x => by
      rw [fderiv_periodic (hχ.periodic hD k), hψ.periodic hD]⟩
  exact (hφ.innerPer h).integrable

/-- The equation of the background, tested. -/
theorem backDot_eq (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    backDot F b r φ = ∫ x, inner ℝ (vb F b r x) (lap3 φ x) ∂D.vol
      + ∫ x, inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x)) ∂D.vol
      - ∫ x, ∑ j, inner ℝ (F.defect b r j x) (fderiv ℝ φ x (ej j)) ∂D.vol := by
  have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  have hv : D.IsTest (vb F b r) := (vb_solTest F hρ' hb hr').1
  have hdv : D.IsTest (dvb F b r) := (dvb_solTest F hρ' hb hr).1
  have h0 : backDot F b r φ = ∫ x, inner ℝ (dvb F b r x) (φ x) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cell D] with x hx
    rw [dvb, ext_apply_cell D _ hx]
  have h1 := F.equation b hb r hr φ hφ
  have h2 : ∫ x, (inner ℝ (deriv (fun r => F.V b r x) r - lap3 (F.V b r) x) (φ x)
        - inner ℝ (F.V b r x) (fderiv ℝ φ x (F.V b r x))) ∂D.vol
      = ∫ x, (inner ℝ (dvb F b r x) (φ x) - inner ℝ (lap3 (vb F b r) x) (φ x)
        - inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x))) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cell D] with x hx
    have h3 : lap3 (vb F b r) x = lap3 (F.V b r) x :=
      lap3_congr (ext_eventuallyEq D (V_tsupport F hρ' hb hr') hx)
    rw [h3, dvb, vb, ext_apply_cell D _ hx, ext_apply_cell D _ hx, inner_sub_left]
  have i1 : Integrable (fun x => (inner ℝ (dvb F b r x) (φ x) : ℝ)) D.vol :=
    (hdv.innerPer hφ.1.per).integrable
  have i2 : Integrable (fun x => (inner ℝ (lap3 (vb F b r) x) (φ x) : ℝ)) D.vol :=
    ((isTest_lap3 hv).innerPer hφ.1.per).integrable
  have i3 : Integrable (fun x => (inner ℝ (vb F b r x) (fderiv ℝ φ x (vb F b r x)) : ℝ)) D.vol :=
    test_quad hv hv.per hφ.1.per
  have i12 : Integrable (fun x => (inner ℝ (dvb F b r x) (φ x) - inner ℝ (lap3 (vb F b r) x) (φ x) : ℝ))
      D.vol := i1.sub i2
  rw [h2, integral_sub i12 i3, integral_sub i1 i2, integral_lap_comm hv hφ.1] at h1
  rw [h0]
  change _ = _ - ∫ x, ∑ j, inner ℝ (F.defect b r j x) (fderiv ℝ φ x (EuclideanSpace.single j 1)) ∂D.vol
  linarith

end NoFeller.Stp
