-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.DomGrad

@[expose] public section

/-!
# Section 6: the energy identity, bounded multipliers on `L²` and the residual

A bounded measurable field of matrices acts on `L²`. With it the residual becomes an element of
`L²` that depends measurably on time.
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- The action of a bounded field of matrices on `L²`. -/
noncomputable def mulL2 {A : E3 → E3 →L[ℝ] E3} (hA : MemLp A ⊤ D.vol) : D.L2 →L[ℝ] D.L2 :=
  (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)).holderL D.vol ⊤ 2 2 (hA.toLp A)

theorem mulL2_ae {A : E3 → E3 →L[ℝ] E3} (hA : MemLp A ⊤ D.vol) (u : D.L2) :
    ∀ᵐ x ∂D.vol, mulL2 hA u x = A x (u x) := by
  have h : (mulL2 hA u : D.L2) =ᵐ[D.vol] fun x =>
      (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)) (hA.toLp A x) (u x) :=
    ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)) (hA.toLp A) u
  filter_upwards [h, hA.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  rfl

theorem memLp_top_of_cont {G : Type*} [NormedAddCommGroup G] [SecondCountableTopology G]
    {A : E3 → G} (hc : Continuous A)
    {C : ℝ} (hC : ∀ x, ‖A x‖ ≤ C) : MemLp A ⊤ D.vol :=
  memLp_top_of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Pairings of `L²` elements as integrals. -/
theorem inner_eq_integral (u v : D.L2) {a b : E3 → E3} (hu : ∀ᵐ x ∂D.vol, u x = a x)
    (hv : ∀ᵐ x ∂D.vol, v x = b x) : (inner ℝ u v : ℝ) = ∫ x, inner ℝ (a x) (b x) ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x h1 h2
  rw [h1, h2]

theorem integrable_inner_ae (u v : D.L2) {a b : E3 → E3} (hu : ∀ᵐ x ∂D.vol, u x = a x)
    (hv : ∀ᵐ x ∂D.vol, v x = b x) : Integrable (fun x => (inner ℝ (a x) (b x) : ℝ)) D.vol := by
  refine (L2.integrable_inner (𝕜 := ℝ) u v).congr ?_
  filter_upwards [hu, hv] with x h1 h2
  rw [h1, h2]

theorem cube_subset_closure_interior : cube ⊆ closure (interior cube) := by
  have hc : Convex ℝ cube := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Ico (-(1 / 2) : ℝ) (1 / 2)) (hx i) (hy i) ha hb hab
  have hi : (interior cube).Nonempty :=
    ⟨0, mem_interior.2 ⟨Metric.ball 0 (1 / 2), fun x hx => mem_cube_of_norm (by simpa using hx),
      Metric.isOpen_ball, by simp⟩⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure

/-- Continuous periodic functions that agree almost everywhere agree. -/
theorem eq_of_ae_per {G : Type*} [TopologicalSpace G] [T2Space G] {a b : E3 → G}
    (ha : Continuous a) (hb : Continuous b)
    (hpa : D ≠ .space → ∀ (k : Fin 3 → ℤ) x, a (x + latt k) = a x)
    (hpb : D ≠ .space → ∀ (k : Fin 3 → ℤ) x, b (x + latt k) = b x) (h : a =ᵐ[D.vol] b) : a = b := by
  have h1 : EqOn a b (cell D) := by
    rw [vol_eq] at h
    refine Measure.eqOn_of_ae_eq h ha.continuousOn hb.continuousOn ?_
    cases D
    · simp [cell]
    all_goals exact cube_subset_closure_interior
  have key : D ≠ .space → (∀ x ∈ cube, x ∈ cell D) → a = b := fun hD hc => by
    funext x
    obtain ⟨k, hk⟩ := exists_latt x
    have h2 := h1 (hc _ (wrap3_mem x))
    rw [← sub_add_cancel x (latt k), hpa hD, hpb hD, ← hk, h2]
  cases D
  · funext x; exact h1 (mem_univ x)
  · exact key (by simp) fun x hx => hx
  · exact key (by simp) fun x hx => hx

/-! ## The smooth representative -/

section Nice

variable {g : D.H} {f : E3 → E3} {C₀ : ℝ} (hf : NiceRep D g f C₀)
include hf

theorem NiceRep.nonneg : 0 ≤ C₀ := (norm_nonneg _).trans (hf.bound 0)

theorem NiceRep.cont : Continuous f := hf.per.smooth.continuous

theorem NiceRep.cont_fderiv : Continuous (fderiv ℝ f) := hf.per.smooth.continuous_fderiv (by simp)

theorem NiceRep.memLp : MemLp f 2 D.vol := (memLp_congr_ae hf.ae).1 (Lp.memLp g.1)

theorem NiceRep.memLp_dj (j : Fin 3) : MemLp (fun x => fderiv ℝ f x (ej j)) 2 D.vol := by
  refine hf.grad.of_le (hf.cont_fderiv.clm_apply continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  refine ((fderiv ℝ f x).le_opNorm _).trans ?_
  simp

/-- The derivatives of the smooth representative as elements of `L²`. -/
noncomputable def NiceRep.dL (j : Fin 3) : D.L2 := (hf.memLp_dj j).toLp _

theorem NiceRep.dL_ae (j : Fin 3) : ∀ᵐ x ∂D.vol, hf.dL j x = fderiv ℝ f x (ej j) :=
  (hf.memLp_dj j).coeFn_toLp

theorem NiceRep.weakGrad : D.IsWeakGrad g.1 hf.dL := fun φ hφ i => by
  have h1 : ∫ x, inner ℝ (hf.dL i x) (φ x) ∂D.vol
      = ∫ x, inner ℝ (φ x) (fderiv ℝ f x (ej i)) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [hf.dL_ae i] with x hx
    rw [hx, real_inner_comm]
  have h2 : ∫ x, inner ℝ (g.1 x) (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol
      = ∫ x, inner ℝ (fderiv ℝ φ x (ej i)) (f x) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae] with x hx
    rw [hx, real_inner_comm]
  rw [h1, h2, integral_parts hφ hf.per]

/-- The smooth representative has no divergence. -/
theorem NiceRep.div_zero (x : E3) : div3 f x = 0 := by
  have hs : Per D fun x => div3 f x := by
    refine ⟨ContDiff.sum fun i _ => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp
      (hf.per.fderiv_apply (ej i)).smooth, fun hD k x => ?_⟩
    have h1 : ∀ i, fderiv ℝ f (x + latt k) (ej i) = fderiv ℝ f x (ej i) := fun i =>
      (hf.per.fderiv_apply (ej i)).periodic hD k x
    simp only [div3, h1]
  have hd : Per D fun x => div3 f x • ej 0 :=
    ⟨hs.smooth.smul contDiff_const, fun hD k x => by rw [hs.periodic hD]⟩
  have hint : ∀ q : E3 → ℝ, D.IsTest q → ∫ x, div3 f x * q x ∂D.vol = 0 := by
    intro q hq
    have h0 : ∫ x, inner ℝ (g.1 x) (gradient q x) ∂D.vol = 0 := by
      have h1 := (gradient_memLp hq).coeFn_toLp
      rw [← inner_grad _ h1]
      exact (Submodule.mem_orthogonal _ _).1 g.2 _ (Submodule.subset_span (Or.inl ⟨q, hq, h1⟩))
    have h2 : ∫ x, fderiv ℝ q x (f x) ∂D.vol = 0 := by
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [hf.ae] with x hx
      rw [hx, real_inner_comm, inner_gradient_left]
    have hfi : ∀ i, Per D fun x => f x i := fun i =>
      ⟨(EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp hf.per.smooth,
        fun hD k x => by rw [hf.per.periodic hD]⟩
    have h1 : ∀ i, D.IsTest fun x => q x • f x i := fun i => hq.smul (hfi i)
    have h3 : ∀ x, div3 f x * q x + fderiv ℝ q x (f x)
        = ∑ i, fderiv ℝ (fun y => q y • f y i) x (ej i) := by
      intro x
      have h3 : ∀ i, fderiv ℝ (fun y => q y • f y i) x (ej i)
          = q x * fderiv ℝ f x (ej i) i + f x i * fderiv ℝ q x (ej i) := by
        intro i
        have hY' : fderiv ℝ (fun y => f y i) x (ej i) = fderiv ℝ f x (ej i) i :=
          partialDerivScalar_apply (hf.per.smooth.differentiable (by simp) x) i i
        rw [fderiv_fun_smul (hq.smooth.differentiable (by simp) x)
          ((hfi i).smooth.differentiable (by simp) x)]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hY']
        ring
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [clm_eq_sum (fderiv ℝ q x) (f x), mul_comm]
      simp only [smul_eq_mul]
      rfl
    have h4 : ∫ x, (div3 f x * q x + fderiv ℝ q x (f x)) ∂D.vol = 0 := by
      simp only [h3]
      rw [integral_finsetSum _ fun i _ => ((h1 i).fderiv_apply (ej i)).integrable]
      exact Finset.sum_eq_zero fun i _ => integral_fderiv_zero (h1 i) (ej i)
    have h5 : D.IsTest fun x => div3 f x * q x := by
      have h7 := hq.smul hs
      simpa only [smul_eq_mul, mul_comm] using h7
    have h6 : D.IsTest fun x => fderiv ℝ q x (f x) := by
      have h8 := isTest_sum (D := D) Finset.univ fun i _ => ((hq.fderiv_apply (ej i)).smul (hfi i))
      have h9 : (fun x => fderiv ℝ q x (f x)) = fun x => ∑ i, fderiv ℝ q x (ej i) • f x i := by
        funext x
        rw [clm_eq_sum]
        simp only [smul_eq_mul, mul_comm]
      rw [h9]
      exact h8
    rw [integral_add h5.integrable h6.integrable, h2, add_zero] at h4
    exact h4
  have h1 := ae_eq_zero_of_tests D (hd.smooth.continuous.locallyIntegrable) fun φ hφ => by
    have := hint _ (isTest_coord hφ 0)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change inner ℝ (div3 f x • ej 0) (φ x) = div3 f x * φ x 0
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have h2 := eq_of_ae_per hd.smooth.continuous (continuous_const (y := (0 : E3))) hd.periodic
    (fun _ _ _ => rfl) h1
  have := congrArg (fun v : E3 => v 0) (congrFun h2 x)
  simpa using this

end Nice

end NoFeller.Stp
