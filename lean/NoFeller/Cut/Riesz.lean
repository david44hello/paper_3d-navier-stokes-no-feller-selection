-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# A measurable family of Riesz representatives

A family of functionals on test functions, bounded by the norm of the image of the test in a
separable Hilbert space, is represented by vectors that depend measurably on the parameter.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Weakly measurable maps into a separable Hilbert space are strongly measurable. -/
theorem stronglyMeasurable_of_inner [CompleteSpace W] [SecondCountableTopology W]
    {X : Type*} [MeasurableSpace X] {d : X → W} (h : ∀ w, Measurable fun x => inner ℝ (d x) w) :
    StronglyMeasurable d := by
  borelize W
  refine Measurable.stronglyMeasurable ?_
  -- distances to points are measurable
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense W
  have hnorm : ∀ w, Measurable fun x => ‖d x - w‖ := by
    intro w
    have hr : ∀ r : ℝ, MeasurableSet {x | ‖d x - w‖ ≤ r} := by
      intro r
      rcases lt_or_ge r 0 with hr0 | hr0
      · have : {x | ‖d x - w‖ ≤ r} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact hr0.trans_le (norm_nonneg _)
        rw [this]; exact MeasurableSet.empty
      · have : {x | ‖d x - w‖ ≤ r} = ⋂ v ∈ s, {x | inner ℝ (d x) v - inner ℝ w v ≤ r * ‖v‖} := by
          ext x
          simp only [mem_ofPred_eq, mem_iInter]
          constructor
          · intro hx v _
            rw [← inner_sub_left]
            exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
          · intro hx
            have hall : ∀ v, inner ℝ (d x - w) v ≤ r * ‖v‖ := by
              have hcl : IsClosed {v : W | inner ℝ (d x - w) v ≤ r * ‖v‖} :=
                isClosed_le (by fun_prop) (by fun_prop)
              intro v
              have : closure s ⊆ {v : W | inner ℝ (d x - w) v ≤ r * ‖v‖} :=
                closure_minimal (fun v hv => by
                  rw [mem_ofPred_eq, inner_sub_left]; exact hx v hv) hcl
              exact this (hsd v)
            have h1 := hall (d x - w)
            rw [real_inner_self_eq_norm_sq, pow_two] at h1
            rcases eq_or_lt_of_le (norm_nonneg (d x - w)) with h2 | h2
            · rw [← h2]; exact hr0
            · exact le_of_mul_le_mul_right h1 h2
        rw [this]
        exact MeasurableSet.biInter hsc fun v _ =>
          measurableSet_le ((h v).sub measurable_const) measurable_const
    exact measurable_of_Iic hr
  refine measurable_of_isOpen fun U hU => ?_
  -- an open set is a countable union of balls
  have hcov : ∀ y ∈ U, ∃ w ∈ s, ∃ n : ℕ, y ∈ Metric.ball w (1 / (n + 1)) ∧
      Metric.ball w (1 / ((n : ℝ) + 1)) ⊆ U := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨w, hw, hd⟩ := hsd.exists_dist_lt y hp
    refine ⟨w, hw, n, hd, fun z hz => hball ?_⟩
    rw [Metric.mem_ball] at hz ⊢
    calc dist z y ≤ dist z w + dist w y := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hz (by rwa [dist_comm])
      _ < ε := by linarith
  have hU' : d ⁻¹' U = ⋃ w ∈ s, ⋃ n ∈ {n : ℕ | Metric.ball w (1 / ((n : ℝ) + 1)) ⊆ U},
      {x | ‖d x - w‖ < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨w, hw, n, h1, h2⟩ := hcov _ hx
      exact ⟨w, hw, n, h2, by rwa [Metric.mem_ball, dist_eq_norm] at h1⟩
    · rintro ⟨w, _, n, h2, h1⟩
      exact h2 (by rwa [Metric.mem_ball, dist_eq_norm])
  rw [hU']
  exact MeasurableSet.biUnion hsc fun w _ => MeasurableSet.biUnion (to_countable _) fun n _ =>
    measurableSet_lt (hnorm w) measurable_const

/-- **A measurable family of Riesz representatives.** -/
theorem exists_riesz_family [CompleteSpace W] [SecondCountableTopology W] {T : Type*}
    [AddCommGroup T] [Module ℝ T] (e : T →ₗ[ℝ] W) (l : ℝ → T →ₗ[ℝ] ℝ) (M : ℝ → ℝ) (S : Set ℝ)
    (hM0 : ∀ t ∈ S, 0 ≤ M t) (hM : ∀ t ∈ S, ∀ φ, |l t φ| ≤ M t * ‖e φ‖)
    (hmeas : ∀ φ, Measurable (S.indicator fun t => l t φ)) :
    ∃ d : ℝ → W, StronglyMeasurable d ∧ (∀ t ∈ S, ‖d t‖ ≤ M t) ∧
      ∀ t ∈ S, ∀ φ, inner ℝ (d t) (e φ) = l t φ := by
  classical
  set K : Submodule ℝ W := (LinearMap.range e).topologicalClosure with hK
  have hcl : IsClosed (K : Set W) := Submodule.isClosed_topologicalClosure _
  have cK : CompleteSpace K := hcl.completeSpace_coe
  have hmem : ∀ φ, e φ ∈ K := fun φ => Submodule.le_topologicalClosure _ ⟨φ, rfl⟩
  set e' : T →ₗ[ℝ] K := e.codRestrict K hmem with he'
  have hdense : DenseRange e' := by
    intro y
    have h1 : (y : W) ∈ closure (range e) := y.2
    rw [Metric.mem_closure_iff] at h1 ⊢
    intro ε hε
    obtain ⟨_, ⟨φ, rfl⟩, hd⟩ := h1 ε hε
    exact ⟨e' φ, ⟨φ, rfl⟩, hd⟩
  have hb : ∀ t ∈ S, ∀ φ, ‖l t φ‖ ≤ M t * ‖e' φ‖ := fun t ht φ => hM t ht φ
  set L : ℝ → StrongDual ℝ K := fun t => (l t).extendOfNorm e' with hL
  set d : ℝ → W := fun t => if t ∈ S then (((InnerProductSpace.toDual ℝ K).symm (L t) : K) : W) else 0
    with hd
  have hdS : ∀ t ∈ S, d t = (((InnerProductSpace.toDual ℝ K).symm (L t) : K) : W) := fun t ht => by
    simp only [hd]; rw [ite_eq_left ht]
  have hin : ∀ t ∈ S, ∀ φ, inner ℝ (d t) (e φ) = l t φ := by
    intro t ht φ
    rw [hdS t ht]
    have h1 : inner ℝ (((InnerProductSpace.toDual ℝ K).symm (L t) : K) : W) (e φ)
        = inner ℝ ((InnerProductSpace.toDual ℝ K).symm (L t)) (e' φ) := rfl
    rw [h1, InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq hdense ⟨M t, hb t ht⟩ φ
  have hdK : ∀ t, d t ∈ K := fun t => by
    simp only [hd]; split_ifs
    · exact Subtype.mem _
    · exact K.zero_mem
  refine ⟨d, stronglyMeasurable_of_inner fun w => ?_, fun t ht => ?_, hin⟩
  · -- reduce to the projection of `w`
    have h1 : ∀ t, inner ℝ (d t) w = inner ℝ (d t) (K.starProjection w) := by
      intro t
      have h2 := K.starProjection_inner_eq_zero w (d t) (hdK t)
      rw [real_inner_comm, inner_sub_right] at h2
      linarith
    simp only [h1]
    have h3 : K.starProjection w ∈ closure (range e) := K.starProjection_apply_mem w
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 h3
    choose φ hφ using hy
    refine measurable_of_tendsto_metrizable (f := fun n t => inner ℝ (d t) (y n)) (fun n => ?_)
      (tendsto_pi_nhds.2 fun t => (tendsto_const_nhds (x := d t)).inner hlim)
    have h4 : (fun t => inner ℝ (d t) (y n)) = S.indicator fun t => l t (φ n) := by
      funext t
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht, ← hφ n, hin t ht]
      · rw [indicator_of_notMem ht]
        simp only [hd]; rw [ite_eq_right ht, inner_zero_left]
    rw [h4]; exact hmeas _
  · rw [hdS t ht]
    change ‖(InnerProductSpace.toDual ℝ K).symm (L t)‖ ≤ M t
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hdense (hM0 t ht) (hb t ht)

end NoFeller.Cut
