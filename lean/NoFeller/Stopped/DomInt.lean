-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.DomBasic

@[expose] public section

/-!
# Section 6: tests on a domain are bounded and integrable, integration by parts
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A basis vector. -/
noncomputable abbrev ej (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem ext_of_periodic (D : Dom) {φ : E3 → G}
    (hp : D ≠ .space → ∀ (k : Fin 3 → ℤ) x, φ (x + latt k) = φ x) : D.ext φ = φ := by
  have key : (∀ (k : Fin 3 → ℤ) x, φ (x + latt k) = φ x) → (fun x => φ (wrap3 x)) = φ := by
    intro h
    funext x
    obtain ⟨k, hk⟩ := exists_latt x
    have := h k (wrap3 x)
    rw [hk, sub_add_cancel] at this
    rw [hk, this]
  cases D
  · rfl
  · exact key (hp (by simp))
  · exact key (hp (by simp))

theorem _root_.NoFeller.Dom.IsTest.fderiv_apply {D : Dom} {φ : E3 → G} (h : D.IsTest φ) (v : E3) :
    D.IsTest fun x => fderiv ℝ φ x v where
  smooth := (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  support := fun hD => (h.support hD).fderiv_apply (𝕜 := ℝ) v
  periodic := fun hD k x => by
    have : (fun y => φ (y + latt k)) = φ := funext (h.periodic hD k)
    rw [← fderiv_comp_add_right, this]

theorem cube_norm_le {x : E3} (hx : x ∈ cube) : ‖x‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
  have h : ∀ i, ‖x i‖ ^ 2 ≤ 1 / 4 := fun i => by
    have h1 : |x i| ≤ 1 / 2 := abs_le.2 ⟨by linarith [(hx i).1], (hx i).2.le⟩
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x i)]
  exact ⟨by norm_num, by linarith [h 0, h 1, h 2]⟩

theorem _root_.NoFeller.Dom.IsTest.bdd {D : Dom} {φ : E3 → G} (h : D.IsTest φ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  have key : (∀ (k : Fin 3 → ℤ) x, φ (x + latt k) = φ x) → ∃ C, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
    intro hp
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun x => ?_⟩
    obtain ⟨k, hk⟩ := exists_latt x
    have h1 := hp k (wrap3 x)
    rw [hk, sub_add_cancel] at h1
    rw [h1, ← hk]
    exact hC _ (by simpa using cube_norm_le (wrap3_mem x))
  cases D
  · obtain ⟨C, hC⟩ := (h.support rfl).exists_bound_of_continuous h.smooth.continuous
    exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
  · exact key (h.periodic (by simp))
  · exact key (h.periodic (by simp))

theorem _root_.NoFeller.Dom.IsTest.zero_far {D : Dom} {φ : E3 → G} (h : D.IsTest φ) :
    ∃ R, 0 < R ∧ ∀ x v : E3, x ∈ cell D → R + ‖v‖ < ‖x‖ → φ (x + v) = 0 := by
  cases D
  · obtain ⟨R, hR⟩ := (h.support rfl).isCompact.isBounded.subset_closedBall 0
    refine ⟨max R 1, by positivity, fun x v _ hx => ?_⟩
    by_contra h0
    have h1 := hR (subset_tsupport φ h0)
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ‖x‖ ≤ ‖x + v‖ + ‖v‖ := by simpa using norm_sub_le (x + v) v
    linarith [le_max_left R 1]
  all_goals
    refine ⟨1, one_pos, fun x v hx h1 => ?_⟩
    have := cube_norm_le hx
    linarith [norm_nonneg v]

theorem vol_closedBall_lt (D : Dom) (R : ℝ) : D.vol (Metric.closedBall 0 R) < ⊤ :=
  (vol_le D _).trans_lt measure_closedBall_lt_top

theorem _root_.NoFeller.Dom.IsTest.memLp {D : Dom} {φ : E3 → G} (h : D.IsTest φ) (p : ℝ≥0∞) :
    MemLp φ p D.vol := by
  obtain ⟨C, hC0, hC⟩ := h.bdd
  obtain ⟨R, hR0, hR⟩ := h.zero_far
  have h1 : MemLp ((Metric.closedBall (0 : E3) R).indicator φ) p D.vol := by
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
    haveI : IsFiniteMeasure (D.vol.restrict (Metric.closedBall (0 : E3) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact vol_closedBall_lt D R⟩
    exact MemLp.of_bound h.smooth.continuous.aestronglyMeasurable C (Eventually.of_forall hC)
  refine (memLp_congr_ae ?_).1 h1
  filter_upwards [ae_mem_cell D] with x hx
  by_cases hxR : x ∈ Metric.closedBall (0 : E3) R
  · rw [indicator_of_mem hxR]
  · rw [indicator_of_notMem hxR]
    rw [mem_closedBall_zero_iff, not_le] at hxR
    have := hR x 0 hx (by simpa using hxR)
    rw [add_zero] at this
    exact this.symm

theorem _root_.NoFeller.Dom.IsTest.integrable {D : Dom} {φ : E3 → G} (h : D.IsTest φ) :
    Integrable φ D.vol := memLp_one_iff_integrable.1 (h.memLp 1)

/-- The integral of a derivative of a test vanishes. -/
theorem integral_fderiv_zero {D : Dom} {φ : E3 → ℝ} (h : D.IsTest φ) (v : E3) :
    ∫ x, fderiv ℝ φ x v ∂D.vol = 0 := by
  obtain ⟨C, hC0, hC⟩ := (h.fderiv_apply v).bdd
  obtain ⟨R, hR0, hR⟩ := (h.fderiv_apply v).zero_far
  have hconst : ∀ t : ℝ, ∫ x, φ (x + t • v) ∂D.vol = ∫ x, φ x ∂D.vol := by
    intro t
    have h1 : ∀ x, φ (x + t • v) = φ (D.shift (t • v) x) := fun x => by
      rw [← D.ext_add φ x (t • v), ext_of_periodic D h.periodic]
    simp only [h1]
    have hm := D.measurePreserving_shift (t • v)
    rw [← integral_map hm.measurable.aemeasurable (f := φ)
      h.smooth.continuous.aestronglyMeasurable, hm.map_eq]
  have hline : ∀ (x : E3) (t : ℝ), HasDerivAt (fun s : ℝ => φ (x + s • v)) (fderiv ℝ φ (x + t • v) v) t := by
    intro x t
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((h.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.vol) (x₀ := (0 : ℝ))
    (s := Metric.ball 0 1) (F := fun t x => φ (x + t • v)) (F' := fun t x => fderiv ℝ φ (x + t • v) v)
    (bound := (Metric.closedBall (0 : E3) (R + ‖v‖)).indicator fun _ => C)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t =>
      (h.smooth.continuous.comp (continuous_add_const _)).aestronglyMeasurable)
    (by simpa using h.integrable)
    (((h.fderiv_apply v).smooth.continuous.comp (continuous_add_const _)).aestronglyMeasurable)
    (by
      filter_upwards [ae_mem_cell D] with x hx t ht
      by_cases hxR : x ∈ Metric.closedBall (0 : E3) (R + ‖v‖)
      · rw [indicator_of_mem hxR]; exact hC _
      · rw [indicator_of_notMem hxR]
        rw [mem_closedBall_zero_iff, not_le] at hxR
        have h1 : ‖t • v‖ ≤ ‖v‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg v) (by simpa using (mem_ball_zero_iff.1 ht).le)
        rw [hR x (t • v) hx (by linarith), norm_zero])
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (vol_closedBall_lt D _).ne))
    (Eventually.of_forall fun x t _ => hline x t)
  have h2 := key.2
  simp only [hconst, zero_smul, add_zero] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- Smooth fields, periodic on the torus. -/
structure Per (D : Dom) (φ : E3 → G) : Prop where
  smooth : ContDiff ℝ ∞ φ
  periodic : D ≠ .space → ∀ (k : Fin 3 → ℤ) x, φ (x + latt k) = φ x

theorem _root_.NoFeller.Dom.IsTest.per {D : Dom} {φ : E3 → G} (h : D.IsTest φ) : Per D φ :=
  ⟨h.smooth, h.periodic⟩

theorem Per.fderiv_apply {D : Dom} {φ : E3 → G} (h : Per D φ) (v : E3) :
    Per D fun x => fderiv ℝ φ x v where
  smooth := (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  periodic := fun hD k x => by
    have : (fun y => φ (y + latt k)) = φ := funext (h.periodic hD k)
    rw [← fderiv_comp_add_right, this]

theorem Per.isTest {D : Dom} {φ : E3 → G} (h : Per D φ) (hD : D ≠ .space) : D.IsTest φ :=
  ⟨h.smooth, fun h' => absurd h' hD, h.periodic⟩

theorem _root_.NoFeller.Dom.IsTest.innerPer {D : Dom} {φ ψ : E3 → E3} (h : D.IsTest φ) (h' : Per D ψ) :
    D.IsTest fun x => (inner ℝ (φ x) (ψ x) : ℝ) where
  smooth := h.smooth.inner ℝ h'.smooth
  support := fun hD => (h.support hD).mono' (fun x hx => subset_tsupport φ fun h0 => hx (by
    change (inner ℝ (φ x) (ψ x) : ℝ) = 0
    rw [h0, inner_zero_left]))
  periodic := fun hD k x => by rw [h.periodic hD, h'.periodic hD]

theorem _root_.NoFeller.Dom.IsTest.smul {D : Dom} {p : E3 → ℝ} {ψ : E3 → G} (h : D.IsTest p)
    (h' : Per D ψ) : D.IsTest fun x => p x • ψ x where
  smooth := h.smooth.smul h'.smooth
  support := fun hD => (h.support hD).smul_right
  periodic := fun hD k x => by rw [h.periodic hD, h'.periodic hD]

theorem fderiv_inner_apply' {φ ψ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (x v : E3) :
    fderiv ℝ (fun y => (inner ℝ (φ y) (ψ y) : ℝ)) x v
      = inner ℝ (φ x) (fderiv ℝ ψ x v) + inner ℝ (fderiv ℝ φ x v) (ψ x) :=
  fderiv_inner_apply ℝ (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x) v

/-- Integration by parts on the domain. -/
theorem integral_parts {D : Dom} {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : Per D ψ) (v : E3) :
    ∫ x, inner ℝ (φ x) (fderiv ℝ ψ x v) ∂D.vol = -∫ x, inner ℝ (fderiv ℝ φ x v) (ψ x) ∂D.vol := by
  have h := integral_fderiv_zero (hφ.innerPer hψ) v
  simp only [fderiv_inner_apply' hφ.smooth hψ.smooth] at h
  rw [integral_add (hφ.innerPer (hψ.fderiv_apply v)).integrable
    ((hφ.fderiv_apply v).innerPer hψ).integrable] at h
  linarith

theorem sum_single (v : E3) : ∑ i, v i • ej i = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem clm_eq_sum (L : E3 →L[ℝ] G) (v : E3) : L v = ∑ i, v i • L (ej i) := by
  conv_lhs => rw [← sum_single v, map_sum]
  simp only [map_smul]

/-- `∫ Y · ∇p = 0` for a test `p` and a smooth field `Y` without divergence. -/
theorem integral_div_zero {D : Dom} {p : E3 → ℝ} {Y : E3 → E3} (hp : D.IsTest p) (hY : Per D Y)
    (hd : ∀ x, div3 Y x = 0) : ∫ x, fderiv ℝ p x (Y x) ∂D.vol = 0 := by
  have hYi : ∀ i, Per D fun x => Y x i := fun i =>
    ⟨(EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp hY.smooth,
      fun hD k x => by rw [hY.periodic hD]⟩
  have h1 : ∀ i, D.IsTest fun x => p x • Y x i := fun i => hp.smul (hYi i)
  have h2 : ∀ x, fderiv ℝ p x (Y x) = ∑ i, fderiv ℝ (fun y => p y • Y y i) x (ej i) := by
    intro x
    have h3 : ∀ i, fderiv ℝ (fun y => p y • Y y i) x (ej i)
        = p x * fderiv ℝ Y x (ej i) i + Y x i * fderiv ℝ p x (ej i) := by
      intro i
      have hY' : fderiv ℝ (fun y => Y y i) x (ej i) = fderiv ℝ Y x (ej i) i :=
        partialDerivScalar_apply (hY.smooth.differentiable (by simp) x) i i
      rw [fderiv_fun_smul (hp.smooth.differentiable (by simp) x)
        ((hYi i).smooth.differentiable (by simp) x)]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, hY']
      ring
    have h4 := hd x
    rw [div3] at h4
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h4, mul_zero, zero_add]
    rw [clm_eq_sum]
    simp only [smul_eq_mul]
  simp only [h2]
  rw [integral_finsetSum _ fun i _ => ((h1 i).fderiv_apply (ej i)).integrable]
  exact Finset.sum_eq_zero fun i _ => integral_fderiv_zero (h1 i) (ej i)

end NoFeller.Stp
