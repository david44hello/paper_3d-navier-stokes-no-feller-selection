-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.BackEq
import Mathlib

@[expose] public section

/-!
# Measurable curves in `H`, their gradients and the space-time bound for `‖u‖₄²`
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A weakly measurable curve in a separable Hilbert space has measurable distances. -/
theorem dist_of_weak {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H] {U : α → H}
    (hU : ∀ w, Measurable fun s => (inner ℝ (U s) w : ℝ)) (v : H) : Measurable fun s => dist (U s) v := by
  have : Nonempty H := ⟨0⟩
  set d : ℕ → H := TopologicalSpace.denseSeq H with hd
  refine measurable_of_Iic fun c => ?_
  by_cases hc : 0 ≤ c
  · have h1 : (fun s => dist (U s) v) ⁻¹' Iic c = ⋂ n, {s | (inner ℝ (U s) (d n) : ℝ) - inner ℝ v (d n) ≤ c * ‖d n‖} := by
      ext s
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_setOf_eq]
      constructor
      · intro h n
        rw [← inner_sub_left]
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rwa [← dist_eq_norm]
      · intro h
        have h2 : ∀ w, (inner ℝ (U s - v) w : ℝ) ≤ c * ‖w‖ := fun w => by
          have hcl : IsClosed {w : H | (inner ℝ (U s - v) w : ℝ) ≤ c * ‖w‖} := isClosed_le (by fun_prop) (by fun_prop)
          refine hcl.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq H) w)
          rintro _ ⟨n, rfl⟩
          change (inner ℝ (U s - v) (d n) : ℝ) ≤ c * ‖d n‖
          rw [inner_sub_left]
          exact h n
        have h3 := h2 (U s - v)
        rw [real_inner_self_eq_norm_sq, sq] at h3
        rw [dist_eq_norm]
        rcases (norm_nonneg (U s - v)).eq_or_lt with h4 | h4
        · rw [← h4]
          exact hc
        · exact le_of_mul_le_mul_right h3 h4
    rw [h1]
    exact MeasurableSet.iInter fun n => measurableSet_le ((hU _).sub measurable_const) measurable_const
  · have h1 : (fun s => dist (U s) v) ⁻¹' Iic c = ∅ := by
      ext s
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.1 hc).trans_le dist_nonneg
    rw [h1]
    exact MeasurableSet.empty

/-- It is enough to know the pairings with the tests. -/
theorem weak_of_tests {α : Type*} [MeasurableSpace α] {D : Dom} {U : α → D.L2}
    (hU : ∀ φ (h : D.IsTest φ), Measurable fun s => (inner ℝ (U s) (tL h) : ℝ)) (w : D.L2) : Measurable fun s => (inner ℝ (U s) w : ℝ) := by
  set S : Submodule ℝ D.L2 := Submodule.span ℝ {f | ∃ φ, ∃ h : D.IsTest φ, f = tL h} with hS
  have hSo : Sᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => eq_zero_of_tests D v fun φ hφ => ?_
    rw [← inner_tL v hφ, real_inner_comm]
    exact (Submodule.mem_orthogonal S v).1 hv _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)
  have hd : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hSo, Submodule.bot_orthogonal_eq_top]
  have hw : w ∈ closure (S : Set D.L2) := by
    rw [← Submodule.topologicalClosure_coe, hd]
    trivial
  have hspan : ∀ f ∈ S, Measurable fun s => (inner ℝ (U s) f : ℝ) := fun f hf => by
    refine Submodule.span_induction (p := fun f _ => Measurable fun s => (inner ℝ (U s) f : ℝ)) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨φ, h, rfl⟩
      exact hU φ h
    · simp only [inner_zero_right]
      exact measurable_const
    · intro x y _ _ h1 h2
      simp only [inner_add_right]
      exact h1.add h2
    · intro c x _ h1
      simp only [inner_smul_right]
      exact h1.const_mul c
  obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.1 hw
  refine measurable_of_tendsto_metrizable (fun n => hspan (x n) (hx n)) (tendsto_pi_nhds.2 fun s => ?_)
  exact tendsto_const_nhds.inner hxl

variable {D : Dom}

theorem wgrad_eq {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) : D.wgrad u = g := by
  have h1 : ∃ g, D.IsWeakGrad u g := ⟨g, h⟩
  rw [Dom.wgrad, dite_eq_left h1]
  exact weakGrad_unique h1.choose_spec h

theorem wgrad_none {u : D.L2} (h : ¬∃ g, D.IsWeakGrad u g) : D.wgrad u = 0 := by
  rw [Dom.wgrad, dite_eq_right h]

theorem dissip_top {u : D.H} (h : ¬∃ g, D.IsWeakGrad u.1 g) : ¬D.dissip u < ⊤ := fun h1 => by
  obtain ⟨g, hg, -⟩ := exists_weakGrad h1
  exact h ⟨g, hg⟩

theorem dissip_fin {u : D.H} (h : ∃ g, D.IsWeakGrad u.1 g) : D.dissip u < ⊤ := by
  obtain ⟨g, hg⟩ := h
  rw [dissip_eq hg]
  exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.pow_lt_top enorm_lt_top

/-- The weak gradient along a measurable curve is measurable. -/
theorem wgrad_dist {α : Type*} [MeasurableSpace α] {U : α → D.H} (hU : Measurable U) (j : Fin 3) (v : D.L2) :
    Measurable fun s => dist (D.wgrad (U s).1 j) v := by
  have h2c := separable_L2 D
  refine dist_of_weak (weak_of_tests fun φ hφ => ?_) v
  have hA : MeasurableSet {s | D.dissip (U s) < ⊤} := measurableSet_lt ((measurable_dissip D).comp hU) measurable_const
  have h1 : (fun s => (inner ℝ (D.wgrad (U s).1 j) (tL hφ) : ℝ))
      = {s | D.dissip (U s) < ⊤}.indicator fun s => -(inner ℝ (U s).1 (tL (isTest_fderiv hφ (ej j))) : ℝ) := by
    funext s
    by_cases hs : D.dissip (U s) < ⊤
    · rw [indicator_of_mem (show s ∈ {s | D.dissip (U s) < ⊤} from hs), inner_tL, inner_tL]
      obtain ⟨g, hg, -⟩ := exists_weakGrad hs
      rw [wgrad_eq hg]
      exact hg φ hφ j
    · rw [indicator_of_notMem (show s ∉ {s | D.dissip (U s) < ⊤} from hs), wgrad_none fun h => hs (dissip_fin h)]
      simp
  rw [h1]
  refine Measurable.indicator ?_ hA
  have h3 : Continuous fun u : D.H => (inner ℝ u.1 (tL (isTest_fderiv hφ (ej j))) : ℝ) := continuous_subtype_val.inner continuous_const
  exact (h3.measurable.comp hU).neg

/-- A measurable curve in `H` with its gradient has jointly measurable versions. -/
theorem exists_versions {α : Type*} [MeasurableSpace α] {U : α → D.H} (hU : Measurable U) :
    ∃ (v : α → E3 → E3) (g : α → Fin 3 → E3 → E3), Measurable (Function.uncurry v) ∧ (∀ j, Measurable fun q : α × E3 => g q.1 j q.2) ∧
      (∀ s, v s =ᵐ[D.vol] (U s).1) ∧ ∀ s j, g s j =ᵐ[D.vol] D.wgrad (U s).1 j := by
  have h2c := separable_L2 D
  obtain ⟨v, h1, h2⟩ := joint_version (U := fun s => (U s).1) fun w => by
    have h3 : Continuous fun u : D.H => dist u.1 w := continuous_subtype_val.dist continuous_const
    exact h3.measurable.comp hU
  choose g h4 h5 using fun j => joint_version (U := fun s => D.wgrad (U s).1 j) (wgrad_dist hU j)
  exact ⟨v, fun s j => g j s, h1, h4, h2, fun s j => h5 j s⟩

end NoFeller.Pth
