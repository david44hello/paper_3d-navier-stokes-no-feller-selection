-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.Basic
public import NoFeller.Assembly.Translate

@[expose] public section

/-!
# Section 6: calculus of the tests on the domain

Periodic extension of functions with support in the open cube, integration by parts over the
domain, and the fundamental lemma of the calculus of variations for the tests.
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology Pointwise

/-! ## The open cube -/

/-- The open unit cube. -/
def ocube : Set E3 := {x | ∀ i, x i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}

theorem isOpen_ocube : IsOpen ocube := by
  have : ocube = ⋂ i, (fun x : E3 => x i) ⁻¹' Ioo (-(1 / 2) : ℝ) (1 / 2) := by ext; simp [ocube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

theorem ocube_subset : ocube ⊆ cube := fun _ hx i => Ioo_subset_Ico_self (hx i)

theorem ae_ocube : ∀ᵐ x ∂((volume : Measure E3).restrict cube), x ∈ ocube := by
  have h : ∀ i : Fin 3, ∀ᵐ x : E3, x i ≠ -(1 / 2) := fun i =>
    (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae 
      (Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i _)
  filter_upwards [ae_restrict_mem measurableSet_cube, ae_restrict_of_ae (ae_all_iff.2 h)]
    with x hx h1 i
  exact ⟨lt_of_le_of_ne (hx i).1 (h1 i).symm, (hx i).2⟩

theorem cube_subset_ball : cube ⊆ Metric.closedBall (0 : E3) 1 := by
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_
  have h : ∀ i, ‖x i‖ ^ 2 ≤ 1 / 4 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [(hx i).1, (hx i).2]
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem volume_cube_lt_top : (volume : Measure E3) cube < ⊤ :=
  (measure_mono cube_subset_ball).trans_lt (isCompact_closedBall _ _).measure_lt_top

instance isLocallyFiniteMeasure_vol (D : Dom) : IsLocallyFiniteMeasure D.vol := by
  cases D <;> unfold Dom.vol <;> infer_instance

/-! ## Periodic extension -/

theorem wrap3_eq (x : E3) : ∃ k, x = wrap3 x + latt k := by
  refine ⟨fun i => ⌊x i + 1 / 2⌋, ?_⟩
  ext i
  simp [wrap3, latt]

theorem latt_neg (k : Fin 3 → ℤ) : latt (-k) = -latt k := by
  ext i
  simp [latt]

theorem isClosed_range_latt : IsClosed (range latt) := by
  have : range latt = ⋂ i, (fun x : E3 => x i) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [mem_range, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨k, rfl⟩ i
      exact ⟨k i, rfl⟩
    · intro h
      choose k hk using h
      refine ⟨k, ?_⟩
      ext i
      exact hk i
  rw [this]
  exact isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- The periodic extension of a smooth function with support in the open cube is smooth. -/
theorem contDiff_wrap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ ocube) :
    ContDiff ℝ ∞ fun x => f (wrap3 x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hA : IsClosed (range latt + tsupport f) := isClosed_range_latt.add_right_of_isCompact hc
  by_cases hx : x ∈ range latt + tsupport f
  · obtain ⟨_, ⟨k, rfl⟩, a, ha, rfl⟩ := hx
    have h1 : ∀ᶠ y in 𝓝 (latt k + a), y - latt k ∈ ocube := by
      refine (continuous_sub_right (latt k)).continuousAt.eventually_mem (isOpen_ocube.mem_nhds ?_)
      simpa using hs ha
    have h2 : (fun y => f (wrap3 y)) =ᶠ[𝓝 (latt k + a)] fun y => f (y - latt k) := by
      filter_upwards [h1] with y hy
      have h3 := wrap3_add_latt (y - latt k) k
      rw [sub_add_cancel, wrap3_of_mem (ocube_subset hy)] at h3
      rw [h3]
    exact ((hf.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq h2
  · have h2 : (fun y => f (wrap3 y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy
      by_contra h0
      obtain ⟨k, hk⟩ := wrap3_eq y
      refine hy ?_
      rw [hk, add_comm (wrap3 y)]
      exact Set.add_mem_add ⟨k, rfl⟩ (subset_tsupport _ h0)
    exact contDiffAt_const.congr_of_eventuallyEq h2

/-- The open set of the points of the domain that carries tests with small support. -/
def core : Dom → Set E3
  | .space => univ
  | _ => ocube

theorem isOpen_core (D : Dom) : IsOpen (core D) := by
  cases D
  · exact isOpen_univ
  · exact isOpen_ocube
  · exact isOpen_ocube

theorem ae_core (D : Dom) : ∀ᵐ x ∂D.vol, x ∈ core D := by
  cases D
  · exact Eventually.of_forall fun _ => mem_univ _
  · exact ae_ocube
  · exact ae_ocube

/-- A smooth function with compact support in the core extends to a test. -/
theorem isTest_ext_core (D : Dom) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ core D) :
    D.IsTest (D.ext f) := by
  cases D
  · exact ⟨hf, fun _ => hc, fun h => absurd rfl h⟩
  · exact ⟨contDiff_wrap hf hc hs, fun h => Dom.noConfusion h,
      fun _ k x => congrArg f (wrap3_add_latt x k)⟩
  · exact ⟨contDiff_wrap hf hc hs, fun h => Dom.noConfusion h,
      fun _ k x => congrArg f (wrap3_add_latt x k)⟩

/-- The fundamental lemma of the calculus of variations for the tests on the domain. -/
theorem ae_eq_zero_of_tests (D : Dom) {v : E3 → E3} (hv : LocallyIntegrable v D.vol)
    (h : ∀ φ : E3 → E3, D.IsTest φ → ∫ x, inner ℝ (v x) (φ x) ∂D.vol = 0) :
    ∀ᵐ x ∂D.vol, v x = 0 := by
  have h1 := (isOpen_core D).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := D.vol)
    (hv.locallyIntegrableOn _) fun g hg hc hs => by
      refine ext_inner_left ℝ fun e => ?_
      rw [inner_zero_right, ← integral_inner
        (hv.integrable_smul_left_of_hasCompactSupport hg.continuous hc)]
      have hc' : HasCompactSupport fun x => g x • e := hc.smul_right
      have ht := isTest_ext_core D (f := fun x => g x • e) (hg.smul contDiff_const) hc'
        ((tsupport_smul_subset_left g fun _ => e).trans hs)
      refine (integral_congr_ae ?_).trans (h _ ht)
      filter_upwards [D.ext_ae fun x => g x • e] with x hx
      rw [hx, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  filter_upwards [h1, ae_core D] with x h1 h2 using h1 h2

/-! ## Operations on tests -/

section Ops

variable {D : Dom} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_periodic {φ : E3 → G} {a : E3} (h : ∀ x, φ (x + a) = φ x) (x : E3) :
    fderiv ℝ φ (x + a) = fderiv ℝ φ x := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun f => fderiv ℝ f x) (funext h)

theorem isTest_fderiv {φ : E3 → G} (h : D.IsTest φ) (v : E3) :
    D.IsTest fun x => fderiv ℝ φ x v :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    fun hD => (h.support hD).fderiv_apply ℝ v,
    fun hD k x => by rw [fderiv_periodic (h.periodic hD k)]⟩

theorem isTest_differentiable {φ : E3 → G} (h : D.IsTest φ) : Differentiable ℝ φ :=
  h.smooth.differentiable (by simp)

theorem isTest_add {φ ψ : E3 → G} (h : D.IsTest φ) (h' : D.IsTest ψ) :
    D.IsTest fun x => φ x + ψ x :=
  ⟨h.smooth.add h'.smooth, fun hD => (h.support hD).add (h'.support hD),
    fun hD k x => by rw [h.periodic hD, h'.periodic hD]⟩

theorem isTest_const_smul {φ : E3 → G} (c : ℝ) (h : D.IsTest φ) : D.IsTest fun x => c • φ x :=
  ⟨h.smooth.const_smul c, fun hD => (h.support hD).smul_left (f := fun _ => c),
    fun hD k x => by rw [h.periodic hD]⟩

theorem isTest_zero : D.IsTest fun _ : E3 => (0 : G) :=
  ⟨contDiff_const, fun _ => HasCompactSupport.zero, fun _ _ _ => rfl⟩

theorem isTest_sum {ι : Type*} (s : Finset ι) {φ : ι → E3 → G} (h : ∀ i ∈ s, D.IsTest (φ i)) :
    D.IsTest fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTest_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isTest_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isTest_lap3 {φ : E3 → E3} (h : D.IsTest φ) : D.IsTest (lap3 φ) :=
  isTest_sum _ fun _ _ => isTest_fderiv (isTest_fderiv h _) _

theorem isTest_inner {φ ψ : E3 → E3} (h : D.IsTest φ) (h' : D.IsTest ψ) :
    D.IsTest fun x => (inner ℝ (φ x) (ψ x) : ℝ) :=
  ⟨h.smooth.inner ℝ h'.smooth, fun hD => (h.support hD).mono fun x hx h0 => hx (by simp [h0]),
    fun hD k x => by rw [h.periodic hD, h'.periodic hD]⟩

theorem isTest_smul {q : E3 → ℝ} {φ : E3 → G} (h : D.IsTest q) (h' : D.IsTest φ) :
    D.IsTest fun x => q x • φ x :=
  ⟨h.smooth.smul h'.smooth, fun hD => (h.support hD).smul_right,
    fun hD k x => by rw [h.periodic hD, h'.periodic hD]⟩

theorem isTest_coord {φ : E3 → E3} (h : D.IsTest φ) (i : Fin 3) : D.IsTest fun x => φ x i :=
  ⟨(EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp h.smooth,
    fun hD => (h.support hD).mono fun x hx h0 => hx (by simp [h0]),
    fun hD k x => by rw [h.periodic hD]⟩

theorem isTest_memLp {φ : E3 → G} (h : D.IsTest φ) (p : ℝ≥0∞) : MemLp φ p D.vol := by
  have key : MemLp φ p ((volume : Measure E3).restrict cube) := by
    have : IsFiniteMeasure ((volume : Measure E3).restrict cube) :=
      ⟨by simpa using volume_cube_lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    refine MemLp.of_bound h.smooth.continuous.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_cube] with x hx using hC x (cube_subset_ball hx)
  cases D
  · exact h.smooth.continuous.memLp_of_hasCompactSupport (h.support rfl)
  · exact key
  · exact key

theorem isTest_integrable {φ : E3 → G} (h : D.IsTest φ) : Integrable φ D.vol :=
  memLp_one_iff_integrable.1 (isTest_memLp h 1)

/-- A test as an element of `L²`. -/
noncomputable def tL {φ : E3 → E3} (h : D.IsTest φ) : D.L2 := (isTest_memLp h 2).toLp φ

theorem tL_ae {φ : E3 → E3} (h : D.IsTest φ) : ∀ᵐ x ∂D.vol, tL h x = φ x :=
  (isTest_memLp h 2).coeFn_toLp

theorem inner_tL (w : D.L2) {φ : E3 → E3} (h : D.IsTest φ) :
    inner ℝ w (tL h) = ∫ x, inner ℝ (w x) (φ x) ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tL_ae h] with x hx
  rw [hx]

theorem integrable_inner_test (w : D.L2) {φ : E3 → E3} (h : D.IsTest φ) :
    Integrable (fun x => (inner ℝ (w x) (φ x) : ℝ)) D.vol := by
  refine (L2.integrable_inner (𝕜 := ℝ) w (tL h)).congr ?_
  filter_upwards [tL_ae h] with x hx
  rw [hx]

end Ops

/-! ## Integration by parts -/

theorem integral_fderiv_cube {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x) (i : Fin 3) :
    ∫ x in cube, fderiv ℝ f x (EuclideanSpace.single i 1) = 0 := by
  set e : E3 := EuclideanSpace.single i 1 with he
  set F : E3 → ℝ := fun x => fderiv ℝ f x e with hF
  have hFt : Dom.torus.IsTest F :=
    isTest_fderiv ⟨hf, fun h => Dom.noConfusion h, fun _ => hp⟩ e
  have hFc : Continuous F := hFt.smooth.continuous
  have h1 : ∀ x, ∫ s in Ioc (0 : ℝ) 1, F (x + s • e) = 0 := by
    intro x
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (x + s • e)) (F (x + s • e)) s := by
      intro s _
      have := ((hf.differentiable (by simp) (x + s • e)).hasFDerivAt).comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const e).const_add x)
      simp only [id, one_smul] at this
      exact this
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hFc.comp (by fun_prop)).intervalIntegrable _ _)]
    have hl : (1 : ℝ) • e = latt (Pi.single i 1) := by
      ext j
      by_cases hj : j = i <;> simp [he, latt, hj]
    rw [hl, hp, zero_smul, add_zero, sub_self]
  have h2 : ∀ s : ℝ, ∫ x in cube, F (x + s • e) = ∫ x in cube, F x := by
    intro s
    have hm := Dom.torus.measurePreserving_shift (s • e)
    have h3 := integral_map (μ := Dom.torus.vol) hm.measurable.aemeasurable (f := F)
      hFc.aestronglyMeasurable
    rw [hm.map_eq] at h3
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h3.symm
    obtain ⟨k, hk⟩ := wrap3_eq (x + s • e)
    change F (x + s • e) = F (wrap3 (x + s • e))
    conv_lhs => rw [hk]
    exact hFt.periodic (by simp) k _
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict cube) :=
    ⟨by simpa using volume_cube_lt_top⟩
  have hint : Integrable (Function.uncurry fun (x : E3) (s : ℝ) => F (x + s • e))
      (((volume : Measure E3).restrict cube).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    have hc : Continuous (Function.uncurry fun (x : E3) (s : ℝ) => F (x + s • e)) :=
      hFc.comp (by fun_prop)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E3) 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_cube.prod measurableSet_Ioc)] with x hx
    exact hC x ⟨cube_subset_ball hx.1, Ioc_subset_Icc_self hx.2⟩
  have h4 := integral_integral_swap hint
  simp only [h1, h2, integral_zero] at h4
  simpa using h4.symm

/-- The integral of a derivative of a test vanishes. -/
theorem integral_fderiv_test {D : Dom} {f : E3 → ℝ} (hf : D.IsTest f) (i : Fin 3) :
    ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) ∂D.vol = 0 := by
  cases D
  · have h1 : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) (volume : Measure E3) :=
      isTest_integrable (isTest_fderiv hf (EuclideanSpace.single i 1))
    have h2 : Integrable f (volume : Measure E3) := isTest_integrable hf
    have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure E3))
      (f := fun _ => (1 : ℝ)) (g := f) (v := EuclideanSpace.single i 1)
      (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using h1) (by simpa using h2)
      (fun x _ => differentiableAt_const _) (fun x _ => isTest_differentiable hf x)
    simp only [ContinuousLinearMap.mul_apply', one_mul, fderiv_fun_const, Pi.zero_apply,
      _root_.zero_apply, zero_mul, integral_zero, neg_zero] at h
    exact h
  · exact integral_fderiv_cube hf.smooth (hf.periodic (by simp)) i
  · exact integral_fderiv_cube hf.smooth (hf.periodic (by simp)) i

/-- Integration by parts for tests. -/
theorem integral_inner_fderiv {D : Dom} {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : D.IsTest ψ)
    (i : Fin 3) : ∫ x, inner ℝ (fderiv ℝ φ x (EuclideanSpace.single i 1)) (ψ x) ∂D.vol
      = -∫ x, inner ℝ (φ x) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol := by
  have h := integral_fderiv_test (isTest_inner hφ hψ) i
  have h1 : ∀ x, fderiv ℝ (fun x => (inner ℝ (φ x) (ψ x) : ℝ)) x (EuclideanSpace.single i 1)
      = inner ℝ (φ x) (fderiv ℝ ψ x (EuclideanSpace.single i 1))
        + inner ℝ (fderiv ℝ φ x (EuclideanSpace.single i 1)) (ψ x) := fun x =>
    fderiv_inner_apply ℝ (isTest_differentiable hφ x) (isTest_differentiable hψ x) _
  simp only [h1] at h
  rw [integral_add (isTest_integrable (isTest_inner hφ (isTest_fderiv hψ _)))
    (isTest_integrable (isTest_inner (isTest_fderiv hφ _) hψ))] at h
  linarith

/-- Solenoidal tests are orthogonal to the gradients of tests. -/
theorem integral_inner_gradient {D : Dom} {φ : E3 → E3} {q : E3 → ℝ} (hφ : D.IsSolTest φ)
    (hq : D.IsTest q) : ∫ x, inner ℝ (φ x) (gradient q x) ∂D.vol = 0 := by
  have h1 : ∀ x, (inner ℝ (φ x) (gradient q x) : ℝ)
      = ∑ i, fderiv ℝ (fun y => q y • φ y i) x (EuclideanSpace.single i 1) := by
    intro x
    have h2 : ∀ i, fderiv ℝ (fun y => q y • φ y i) x (EuclideanSpace.single i 1)
        = q x * fderiv ℝ φ x (EuclideanSpace.single i 1) i
          + fderiv ℝ q x (EuclideanSpace.single i 1) * φ x i := by
      intro i
      have h3 := (isTest_differentiable hq x).hasFDerivAt.smul
        ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
          (isTest_differentiable hφ.1 x).hasFDerivAt)
      exact congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h3.fderiv
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4 := hφ.2 x
    rw [div3] at h4
    rw [h4, mul_zero, zero_add, ← gradScalar_eq, PiLp.inner_apply]
    rfl
  simp only [h1]
  rw [integral_finsetSum _ fun i _ =>
    isTest_integrable (isTest_fderiv (isTest_smul hq (isTest_coord hφ.1 i)) _)]
  exact Finset.sum_eq_zero fun i _ => integral_fderiv_test (isTest_smul hq (isTest_coord hφ.1 i)) i

end NoFeller.Stp
