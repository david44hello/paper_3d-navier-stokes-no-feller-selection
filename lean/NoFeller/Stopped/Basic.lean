-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Profile
public import NoFeller.Defs.Stochastic
public import NavierStokesPrevalence.Defs.Unified

@[expose] public section

/-!
# Section 6: the dictionary between the two libraries, and the linearized drift
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The linearized drift tested with `φ`:
`∫ z · Δφ + V · (z · ∇)φ + z · (V · ∇)φ`, as in `IsLinSol`. -/
noncomputable def linD (z V φ : E3 → E3) : ℝ :=
  ∫ y, (inner ℝ (z y) (lap3 φ y) + inner ℝ (V y) (fderiv ℝ φ y (z y))
    + inner ℝ (z y) (fderiv ℝ φ y (V y)))

/-- The field `K` with `linD z V φ = ⟨z, K⟩`. -/
noncomputable def linK (V φ : E3 → E3) (y : E3) : E3 :=
  lap3 φ y + ContinuousLinearMap.adjoint (fderiv ℝ φ y) (V y) + fderiv ℝ φ y (V y)

theorem inner_linK (z V φ : E3 → E3) (y : E3) :
    inner ℝ (z y) (linK V φ y) = inner ℝ (z y) (lap3 φ y) + inner ℝ (V y) (fderiv ℝ φ y (z y))
      + inner ℝ (z y) (fderiv ℝ φ y (V y)) := by
  rw [linK, inner_add_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (V y)]

theorem linD_eq (z V φ : E3 → E3) : linD z V φ = ∫ y, inner ℝ (z y) (linK V φ y) := by
  simp only [linD, inner_linK]

/-- `u_*` in rescaled variables, with phase `θ`: `s^{-1/2} U(θ + log s, y / √s)`. -/
noncomputable def ust (U : ℝ → E3 → E3) (θ s : ℝ) (y : E3) : E3 :=
  (√s)⁻¹ • U (θ + Real.log s) ((√s)⁻¹ • y)

theorem basis3_eq (i : Fin 3) : basis3 i = EuclideanSpace.single i (1 : ℝ) := rfl

theorem isTest_space_vec {φ : E3 → E3} : Dom.space.IsTest φ ↔ IsSmoothCompactVec φ :=
  ⟨fun h => ⟨h.smooth, h.support rfl⟩, fun h => ⟨h.1, fun _ => h.2, fun h' => absurd rfl h'⟩⟩

theorem isTest_space_scalar {φ : E3 → ℝ} : Dom.space.IsTest φ ↔ IsSmoothCompactScalar φ :=
  ⟨fun h => ⟨h.smooth, h.support rfl⟩, fun h => ⟨h.1, fun _ => h.2, fun h' => absurd rfl h'⟩⟩

theorem gradScalar_eq (φ : E3 → ℝ) (x : E3) : gradScalar φ x = gradient φ x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left]
  have hv : v = ∑ i, v i • basis3 i := by
    ext j
    simp [basis3, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

theorem partialDerivScalar_apply {φ : E3 → E3} {x : E3} (h : DifferentiableAt ℝ φ x)
    (i k : Fin 3) : partialDerivScalar k (fun y => φ y i) x = fderiv ℝ φ x (basis3 k) i := by
  have := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  exact congrArg (fun L : E3 →L[ℝ] ℝ => L (basis3 k)) this

theorem divVec_eq_div3 {φ : E3 → E3} {x : E3} (h : DifferentiableAt ℝ φ x) :
    divVec φ x = div3 φ x := by
  simp only [divVec, div3, partialDerivScalar_apply h]
  rfl

theorem isSolTest_space {φ : E3 → E3} :
    Dom.space.IsSolTest φ ↔ IsSmoothCompactSolenoidal φ := by
  constructor
  · intro h
    refine ⟨isTest_space_vec.1 h.1, fun x => ?_⟩
    rw [divVec_eq_div3 (h.1.smooth.differentiable (by simp) x)]
    exact h.2 x
  · intro h
    refine ⟨isTest_space_vec.2 h.1, fun x => ?_⟩
    rw [← divVec_eq_div3 (h.1.1.differentiable (by simp) x)]
    exact h.2 x

theorem laplacianVec_eq_lap3 {φ : E3 → E3} (h : ContDiff ℝ ∞ φ) (x : E3) :
    laplacianVec φ x = lap3 φ x := by
  ext i
  have h1 : ∀ k : Fin 3, ContDiff ℝ ∞ fun z => fderiv ℝ φ z (basis3 k) := fun k =>
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  change laplacianScalar (fun y => φ y i) x = _
  have h2 : ∀ k : Fin 3, partialDerivScalar k (fun y => gradScalar (fun y => φ y i) y k) x
      = fderiv ℝ (fun z => fderiv ℝ φ z (basis3 k)) x (basis3 k) i := by
    intro k
    rw [← partialDerivScalar_apply ((h1 k).differentiable (by simp) x)]
    refine congrArg (fun f : E3 → ℝ => partialDerivScalar k f x) (funext fun y => ?_)
    exact partialDerivScalar_apply (h.differentiable (by simp) y) i k
  simp only [laplacianScalar, divVec, h2, lap3, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem mem_sol_space (u : Dom.space.L2) : u ∈ Dom.space.sol ↔ IsWeaklyDivFree u := by
  have key : ∀ (f : Dom.space.L2) (φ : E3 → ℝ), f =ᵐ[volume] gradient φ →
      inner ℝ f u = ∫ x, inner ℝ (u x) (gradScalar φ x) := by
    intro f φ hf
    rw [real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx, gradScalar_eq]
  refine (Submodule.mem_orthogonal (Submodule.span ℝ Dom.space.gradients) u).trans ?_
  constructor
  · intro h φ hφ
    have hv : MemLp (gradScalar φ) 2 (volume : Measure E3) :=
      (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
    have hm : MemLp (gradScalar φ) 2 Dom.space.vol := hv
    have ha : (hm.toLp _ : Dom.space.L2) =ᵐ[Dom.space.vol] gradient φ := by
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, gradScalar_eq]
    refine (key _ φ ha).symm.trans ?_
    exact h _ (Submodule.subset_span (Or.inl ⟨φ, isTest_space_scalar.2 hφ, ha⟩))
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨φ, hφ, hf⟩ | ⟨h0, _⟩
      · exact (key f φ hf).trans (h φ (isTest_space_scalar.1 hφ))
      · cases h0
    | zero => exact inner_zero_left _
    | add f g _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c f _ h1 => rw [inner_smul_left, h1, mul_zero]

theorem sol_space_eq : (Dom.space.sol : Submodule ℝ L2Field) = SolenoidalSubmodule :=
  Submodule.ext mem_sol_space

/-- The weak gradient on `ℝ³`, in the words of the library. -/
theorem isWeakGrad_space (u : L2Field) (g : Fin 3 → L2Field) :
    Dom.space.IsWeakGrad u g ↔ ∀ i : Fin 3, ∀ η : E3 → E3, IsSmoothCompactVec η →
      ∫ y, inner ℝ (g i y) (η y) = -∫ y, inner ℝ (u y) (partialDerivVec i η y) :=
  ⟨fun h i η hη => h η (isTest_space_vec.2 hη) i, fun h η hη i => h i η (isTest_space_vec.1 hη)⟩

end NoFeller.Stp
