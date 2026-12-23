-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.PathEqCurve
public import NoFeller.Stopped.StopEnergyMeas

@[expose] public section

/-!
# A countable dense family of solenoidal tests

Dense in the sense that the pairing and the drift of every field converge, with a bound that depends
only on the norm of the field.
-/

namespace NoFeller.Evt

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom}

/-- Outside the ball of radius `R` the test vanishes with its derivatives, almost everywhere on the
domain. -/
def OnBall (D : Dom) (R : ℕ) (φ : E3 → E3) : Prop :=
  D.IsSolTest φ ∧ ∀ᵐ x ∂D.vol, x ∉ Metric.closedBall (0 : E3) R →
    φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ lap3 φ x = 0

theorem exists_onBall {φ : E3 → E3} (h : D.IsSolTest φ) : ∃ R, OnBall D R φ := by
  obtain ⟨R₁, -, h1⟩ := h.1.zero_far
  obtain ⟨R₂, -, h2⟩ := (path_isTest_fderiv h.1).zero_far
  obtain ⟨R₃, -, h3⟩ := (isTest_lap3 h.1).zero_far
  refine ⟨⌈max R₁ (max R₂ R₃)⌉₊, h, ?_⟩
  filter_upwards [ae_mem_cell D] with x hx hxR
  rw [mem_closedBall_zero_iff, not_le] at hxR
  have h4 := (Nat.le_ceil (max R₁ (max R₂ R₃))).trans_lt hxR
  have h5 := (max_lt_iff.1 h4).1
  have h6 := max_lt_iff.1 (max_lt_iff.1 h4).2
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1 x 0 hx (by simpa using h5)
  · simpa using h2 x 0 hx (by simpa using h6.1)
  · simpa using h3 x 0 hx (by simpa using h6.2)

/-- A test with its gradient and its Laplacian as a continuous function. -/
noncomputable def jet {R : ℕ} (φ : {φ // OnBall D R φ}) : C(E3, E3 × (E3 →L[ℝ] E3) × E3) :=
  ⟨fun x => (φ.1 x, fderiv ℝ φ.1 x, lap3 φ.1 x),
    φ.2.1.1.smooth.continuous.prodMk ((path_isTest_fderiv φ.2.1.1).smooth.continuous.prodMk
      (isTest_lap3 φ.2.1.1).smooth.continuous)⟩

theorem isSolTest_zero : D.IsSolTest fun _ => 0 :=
  ⟨isTest_zero, fun x => by simp [div3]⟩

/-- On one ball: countably many tests that are dense for uniform convergence with two derivatives. -/
theorem exists_dense_ball (D : Dom) (R : ℕ) : ∃ S : Set {φ // OnBall D R φ}, S.Countable ∧
    ∀ φ : {φ // OnBall D R φ}, ∀ δ > 0, ∃ ψ ∈ S, ∀ x ∈ Metric.closedBall (0 : E3) R,
      dist (jet φ x) (jet ψ x) < δ := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense (range (jet (D := D) (R := R)))
  refine ⟨Set.range fun f : S => f.1.2.choose, ?_, fun φ δ hδ => ?_⟩
  · haveI := hS.to_subtype
    exact countable_range _
  · have h1 : ∀ᶠ f in 𝓝 (jet φ), ∀ x ∈ Metric.closedBall (0 : E3) R, dist (jet φ x) (f x) < δ :=
      Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
        (tendsto_id (x := 𝓝 (jet φ))) _ (isCompact_closedBall 0 _)) δ hδ
    have h2 := (continuous_subtype_val.tendsto (⟨jet φ, φ, rfl⟩ : range (jet (D := D) (R := R)))).eventually h1
    obtain ⟨f, hf, hfS⟩ := mem_closure_iff_nhds.1 (hd _) _ h2
    refine ⟨_, ⟨⟨f, hfS⟩, rfl⟩, ?_⟩
    have h3 : jet (f.2.choose) = f.1 := f.2.choose_spec
    rw [h3]
    exact hf

/-- Two tests are close up to second derivatives, with support in one ball. -/
def Near (D : Dom) (R : ℕ) (δ : ℝ) (φ ψ : E3 → E3) : Prop :=
  ∀ᵐ x ∂D.vol, ‖φ x - ψ x‖ ≤ (Metric.closedBall (0 : E3) R).indicator (fun _ => δ) x ∧
    ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ (Metric.closedBall (0 : E3) R).indicator (fun _ => δ) x ∧
    ‖lap3 φ x - lap3 ψ x‖ ≤ (Metric.closedBall (0 : E3) R).indicator (fun _ => δ) x

/-- **A dense sequence of solenoidal tests.** -/
theorem exists_dense_tests (D : Dom) : ∃ ψ : ℕ → E3 → E3, (∀ n, D.IsSolTest (ψ n)) ∧
    ∀ φ, D.IsSolTest φ → ∃ R : ℕ, ∀ δ > 0, ∃ n, Near D R δ φ (ψ n) := by
  choose S hS hd using exists_dense_ball D
  have h1 : (⋃ R, Subtype.val '' S R ∪ {fun _ => (0 : E3)}).Countable :=
    countable_iUnion fun R => ((hS R).image _).union (countable_singleton _)
  obtain ⟨ψ, hψ⟩ := h1.exists_eq_range ⟨fun _ => 0, mem_iUnion.2 ⟨0, Or.inr rfl⟩⟩
  refine ⟨ψ, fun n => ?_, fun φ hφ => ?_⟩
  · have h2 : ψ n ∈ ⋃ R, Subtype.val '' S R ∪ {fun _ => (0 : E3)} := hψ ▸ mem_range_self n
    obtain ⟨R, ⟨f, -, hf⟩ | h3⟩ := mem_iUnion.1 h2
    · rw [← hf]; exact f.2.1
    · rw [mem_singleton_iff.1 h3]; exact isSolTest_zero
  · obtain ⟨R, hR⟩ := exists_onBall hφ
    refine ⟨R, fun δ hδ => ?_⟩
    obtain ⟨f, hf, h3⟩ := hd R ⟨φ, hR⟩ δ hδ
    have h4 : f.1 ∈ range ψ := hψ ▸ mem_iUnion.2 ⟨R, Or.inl ⟨f, hf, rfl⟩⟩
    obtain ⟨n, hn⟩ := h4
    refine ⟨n, ?_⟩
    rw [hn]
    filter_upwards [hR.2, f.2.2] with x h5 h6
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R
    · have h7 := h3 x hx
      simp only [indicator_of_mem hx]
      simp only [jet, ContinuousMap.coe_mk] at h7
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at h7
      simp only [dist_eq_norm] at h7
      exact ⟨h7.1.le, h7.2.1.le, h7.2.2.le⟩
    · simp only [indicator_of_notMem hx]
      obtain ⟨a1, a2, a3⟩ := h5 hx
      obtain ⟨b1, b2, b3⟩ := h6 hx
      simp [a1, a2, a3, b1, b2, b3]

/-! ### The solenoidal tests as a linear space -/

theorem lap3_add {φ ψ : E3 → E3} (h : D.IsTest φ) (h' : D.IsTest ψ) (x : E3) :
    lap3 (φ + ψ) x = lap3 φ x + lap3 ψ x := by
  have hd := isTest_differentiable h
  have hd' := isTest_differentiable h'
  have h1 : ∀ i : Fin 3, (fun z => fderiv ℝ (φ + ψ) z (EuclideanSpace.single i 1))
      = fun z => fderiv ℝ φ z (EuclideanSpace.single i 1) + fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
    intro i
    funext z
    rw [fderiv_add (hd z) (hd' z)]
    rfl
  unfold lap3
  simp only [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_add (isTest_differentiable (isTest_fderiv h _) x)
    (isTest_differentiable (isTest_fderiv h' _) x)]
  rfl

theorem lap3_smul {φ : E3 → E3} (h : D.IsTest φ) (c : ℝ) (x : E3) : lap3 (c • φ) x = c • lap3 φ x := by
  have hd := isTest_differentiable h
  have h1 : ∀ i : Fin 3, (fun z => fderiv ℝ (c • φ) z (EuclideanSpace.single i 1))
      = fun z => c • fderiv ℝ φ z (EuclideanSpace.single i 1) := by
    intro i
    funext z
    rw [fderiv_const_smul (hd z)]
    rfl
  unfold lap3
  simp only [h1]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_const_smul (isTest_differentiable (isTest_fderiv h _) x)]
  rfl

/-- The space of solenoidal tests. -/
def testSpace (D : Dom) : Submodule ℝ (E3 → E3) where
  carrier := {φ | D.IsSolTest φ}
  zero_mem' := isSolTest_zero
  add_mem' := fun {φ ψ} h h' => ⟨isTest_add h.1 h'.1, fun x => by
    have h1 : div3 (φ + ψ) x = div3 φ x + div3 ψ x := by
      unfold div3
      rw [fderiv_add (isTest_differentiable h.1 x) (isTest_differentiable h'.1 x)]
      simp [Finset.sum_add_distrib]
    rw [h1, h.2 x, h'.2 x, add_zero]⟩
  smul_mem' := fun c φ h => ⟨isTest_const_smul c h.1, fun x => by
    have h1 : div3 (c • φ) x = c * div3 φ x := by
      unfold div3
      rw [fderiv_const_smul (isTest_differentiable h.1 x)]
      simp [Finset.mul_sum]
    rw [h1, h.2 x, mul_zero]⟩

/-- The pairing as a linear functional of the test. -/
noncomputable def pairL (v : D.H) : testSpace D →ₗ[ℝ] ℝ where
  toFun φ := D.pair v φ.1
  map_add' φ ψ := by
    unfold Dom.pair
    rw [← integral_add (integrable_inner_test _ φ.2.1) (integrable_inner_test _ ψ.2.1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact inner_add_right _ _ _
  map_smul' c φ := by
    unfold Dom.pair
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact real_inner_smul_right _ _ _

/-- The drift as a linear functional of the test. -/
noncomputable def driftL (v : D.H) : testSpace D →ₗ[ℝ] ℝ where
  toFun φ := D.drift v φ.1
  map_add' φ ψ := by
    unfold Dom.drift
    rw [← integral_add (drift_integrable φ.2.1 v) (drift_integrable ψ.2.1 v)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change inner ℝ (v.1 x) (lap3 (φ.1 + ψ.1) x) + inner ℝ (v.1 x) (fderiv ℝ (φ.1 + ψ.1) x (v.1 x)) = _
    rw [lap3_add φ.2.1 ψ.2.1, fderiv_add (isTest_differentiable φ.2.1 x) (isTest_differentiable ψ.2.1 x),
      ContinuousLinearMap.add_apply, inner_add_right, inner_add_right]
    ring
  map_smul' c φ := by
    unfold Dom.drift
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change inner ℝ (v.1 x) (lap3 (c • φ.1) x) + inner ℝ (v.1 x) (fderiv ℝ (c • φ.1) x (v.1 x)) = _
    rw [lap3_smul φ.2.1, fderiv_const_smul (isTest_differentiable φ.2.1 x),
      ContinuousLinearMap.smul_apply, real_inner_smul_right, real_inner_smul_right]
    ring

/-- The bound for the difference of the pairings and of the drifts of close tests. -/
theorem near_bound {R : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ ψ : E3 → E3} (hφ : D.IsSolTest φ) (hψ : D.IsSolTest ψ)
    (h : Near D R δ φ ψ) (v : D.H) :
    |D.pair v φ - D.pair v ψ| ≤ δ * ((D.vol (Metric.closedBall 0 R)).toReal + 2 * ‖v‖ ^ 2) ∧
      |D.drift v φ - D.drift v ψ| ≤ δ * ((D.vol (Metric.closedBall 0 R)).toReal + 2 * ‖v‖ ^ 2) := by
  have hle : ∀ x, (Metric.closedBall (0 : E3) R).indicator (fun _ => δ) x ≤ δ := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R <;> simp [hx, hδ]
  constructor
  · have e : D.pair v φ - D.pair v ψ = quad D v (fun x => φ x - ψ x) fun _ => 0 := by
      unfold Dom.pair quad
      rw [← integral_sub (integrable_inner_test _ hφ.1) (integrable_inner_test _ hψ.1)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [inner_sub_right]
    rw [e]
    refine quad_abs_le hδ measurableSet_closedBall (vol_closedBall_lt D R) ?_ ?_ v
    · filter_upwards [h] with x hx using hx.1
    · exact ae_of_all _ fun x => by simpa using hδ
  · have e : D.drift v φ - D.drift v ψ = quad D v (fun x => lap3 φ x - lap3 ψ x)
        fun x => fderiv ℝ φ x - fderiv ℝ ψ x := by
      unfold Dom.drift quad
      rw [← integral_sub (drift_integrable hφ.1 v) (drift_integrable hψ.1 v)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [inner_sub_right, ContinuousLinearMap.sub_apply]
      ring
    rw [e]
    refine quad_abs_le hδ measurableSet_closedBall (vol_closedBall_lt D R) ?_ ?_ v
    · filter_upwards [h] with x hx using hx.2.2
    · filter_upwards [h] with x hx using hx.2.1.trans (hle x)

end NoFeller.Evt
