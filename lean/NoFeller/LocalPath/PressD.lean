-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PressLoc
public import NoFeller.LocalPath.DeRhamMain
import Mathlib

@[expose] public section

/-!
# The pressure operator in `L²` on every domain

For a tensor `T` in `L²` the function `-tr (Π T)`, where `Π` is the projection on the closure of the Hessians of
tests, solves `-Δp = ∑ ∂_i ∂_j T_{ij}` and has mean zero on the torus.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- Real functions in `L²` of the domain. -/
abbrev S2 (D : Dom) : Type := Lp ℝ 2 D.vol

/-- Tensors in `L²` of the domain. -/
abbrev T2 (D : Dom) : Type := PiLp 2 fun _ : Fin 3 × Fin 3 => S2 D

variable {D : Dom}

theorem inner_S2 (f : S2 D) {g : E3 → ℝ} (hg : MemLp g 2 D.vol) :
    (inner ℝ f (hg.toLp g) : ℝ) = ∫ x, f x * g x ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x h2
  rw [h2]
  simp [mul_comm]

theorem isTest_pd2 {φ : E3 → ℝ} (h : D.IsTest φ) (i k : Fin 3) : D.IsTest (pd2 φ i k) :=
  isTest_fderiv (isTest_fderiv h _) _

theorem lapS_eq_pd2 (φ : E3 → ℝ) (x : E3) : lapS φ x = ∑ i, pd2 φ i i x := rfl

theorem isTest_lapS {φ : E3 → ℝ} (h : D.IsTest φ) : D.IsTest (lapS φ) :=
  isTest_sum _ fun i _ => isTest_pd2 h i i

theorem pd2_comm {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i k : Fin 3) (x : E3) : pd2 φ i k x = pd2 φ k i x :=
  RieszPressure.partialDeriv_comm hφ k i x

/-- The Hessian of a test as a tensor in `L²`. -/
noncomputable def hess {φ : E3 → ℝ} (h : D.IsTest φ) : T2 D :=
  WithLp.toLp 2 fun p => ((isTest_pd2 h p.1 p.2).memLp 2).toLp

/-- The closed span of the Hessians. -/
noncomputable def hessS (D : Dom) : Submodule ℝ (T2 D) :=
  (Submodule.span ℝ {X | ∃ (φ : E3 → ℝ) (h : D.IsTest φ), X = hess h}).topologicalClosure

instance : (hessS D).HasOrthogonalProjection :=
  haveI : CompleteSpace (hessS D) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  inferInstance

/-- The trace of a tensor. -/
noncomputable def trT (D : Dom) : T2 D →L[ℝ] S2 D := ∑ i : Fin 3, PiLp.proj 2 (fun _ : Fin 3 × Fin 3 => S2 D) (i, i)

theorem trT_apply (X : T2 D) : trT D X = ∑ i, X (i, i) := by
  simp [trT, sum_apply]

/-- The pressure operator. -/
noncomputable def pressD (D : Dom) : T2 D →L[ℝ] S2 D := -(trT D ∘L (hessS D).starProjection)

theorem hessS_induct {p : T2 D → Prop} (hc : IsClosed {X | p X}) (h0 : p 0) (ha : ∀ X Y, p X → p Y → p (X + Y))
    (hs : ∀ (c : ℝ) X, p X → p (c • X)) (hg : ∀ (φ : E3 → ℝ) (h : D.IsTest φ), p (hess h)) {X : T2 D}
    (hX : X ∈ hessS D) : p X := by
  have h1 : (Submodule.span ℝ {X | ∃ (φ : E3 → ℝ) (h : D.IsTest φ), X = hess h} : Set (T2 D)) ⊆ {X | p X} := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY => obtain ⟨φ, h, rfl⟩ := hY; exact hg φ h
    | zero => exact h0
    | add Y Z _ _ h1 h2 => exact ha Y Z h1 h2
    | smul c Y _ h1 => exact hs c Y h1
  exact closure_minimal h1 hc hX

/-- Integration by parts for real tests. -/
theorem parts_real {f g : E3 → ℝ} (hf : D.IsTest f) (hg : D.IsTest g) (v : E3) :
    ∫ x, f x * fderiv ℝ g x v ∂D.vol = -∫ x, fderiv ℝ f x v * g x ∂D.vol := by
  have hm : ∀ {a b : E3 → ℝ}, D.IsTest a → D.IsTest b → D.IsTest fun x => a x * b x := fun ha hb =>
    ha.smul hb.per
  have h := integral_fderiv_zero (hm hf hg) v
  have e1 : ∀ x, fderiv ℝ (fun x => f x * g x) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := fun x => by
    rw [fderiv_fun_mul (hf.smooth.differentiable (by simp) x) (hg.smooth.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [e1] at h
  rw [integral_add (hm hf (isTest_fderiv hg v)).integrable (hm (isTest_fderiv hf v) hg).integrable] at h
  linarith

/-- The square of the Hessian and of the Laplacian. -/
theorem hess_parts {f g : E3 → ℝ} (hf : D.IsTest f) (hg : D.IsTest g) (i k : Fin 3) :
    ∫ x, pd2 f i i x * pd2 g k k x ∂D.vol = ∫ x, pd2 f i k x * pd2 g i k x ∂D.vol := by
  have h1 := parts_real (isTest_pd2 hf i i) (isTest_fderiv hg (ej k)) (ej k)
  have h2 := parts_real (isTest_pd2 hf i k) (isTest_fderiv hg (ej k)) (ej i)
  have h3 : ∀ x, fderiv ℝ (pd2 f i i) x (ej k) = fderiv ℝ (pd2 f i k) x (ej i) := fun x =>
    RieszPressure.partialDeriv_comm (isTest_fderiv hf (ej i)).smooth k i x
  have h4 : ∀ x, pd2 g i k x = fderiv ℝ (fun z => fderiv ℝ g z (ej k)) x (ej i) := fun x => pd2_comm hg.smooth i k x
  change ∫ x, pd2 f i i x * fderiv ℝ (fun z => fderiv ℝ g z (ej k)) x (ej k) ∂D.vol = _
  rw [h1]
  simp only [h3, h4]
  exact h2.symm

theorem lap_memLp {φ : E3 → ℝ} (h : D.IsTest φ) : MemLp (lapS φ) 2 D.vol := (isTest_lapS h).memLp 2

theorem trT_hess {φ : E3 → ℝ} (h : D.IsTest φ) : trT D (hess h) = (lap_memLp h).toLp := by
  rw [trT_apply]
  refine Lp.ext ?_
  have e1 := Lp.coeFn_finsetSum Finset.univ fun i : Fin 3 => ((isTest_pd2 h i i).memLp 2).toLp
  have e2 : ∀ᵐ x ∂D.vol, ∀ i : Fin 3, ((isTest_pd2 h i i).memLp 2).toLp _ x = pd2 φ i i x :=
    ae_all_iff.2 fun i => ((isTest_pd2 h i i).memLp 2).coeFn_toLp
  filter_upwards [e1, e2, (lap_memLp h).coeFn_toLp] with x h1 h2 h3
  change (∑ i, ((isTest_pd2 h i i).memLp 2).toLp _ : S2 D) x = _
  rw [h1, h3, Finset.sum_apply, lapS_eq_pd2]
  exact Finset.sum_congr rfl fun i _ => h2 i

theorem inner_hess (X : T2 D) {φ : E3 → ℝ} (h : D.IsTest φ) :
    inner ℝ X (hess h) = ∑ i, ∑ k, ∫ x, X (i, k) x * pd2 φ i k x ∂D.vol := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => inner_S2 _ ((isTest_pd2 h i k).memLp 2)

/-- The trace is an isometry on the Hessians. -/
theorem trT_inner {X : T2 D} (hX : X ∈ hessS D) {φ : E3 → ℝ} (h : D.IsTest φ) :
    (inner ℝ (trT D X) ((lap_memLp h).toLp) : ℝ) = inner ℝ X (hess h) := by
  refine hessS_induct (p := fun X => (inner ℝ (trT D X) ((lap_memLp h).toLp) : ℝ) = inner ℝ X (hess h)) ?_ ?_ ?_ ?_ ?_ hX
  · exact isClosed_eq (((trT D).continuous).inner continuous_const) (continuous_id.inner continuous_const)
  · simp
  · intro X Y h1 h2
    rw [map_add, inner_add_left, inner_add_left, h1, h2]
  · intro c X h1
    rw [map_smul, inner_smul_left, inner_smul_left, h1]
  · intro ψ hψ
    rw [trT_hess, inner_hess, inner_S2]
    have e1 : ∀ i k, ∫ x, (hess hψ) (i, k) x * pd2 φ i k x ∂D.vol = ∫ x, pd2 ψ i i x * pd2 φ k k x ∂D.vol := fun i k => by
      rw [hess_parts hψ h]
      refine integral_congr_ae ?_
      filter_upwards [((isTest_pd2 hψ i k).memLp 2).coeFn_toLp] with x hx
      change ((isTest_pd2 hψ i k).memLp 2).toLp _ x * _ = _
      rw [hx]
    simp only [e1]
    have e2 : ∫ x, (lap_memLp hψ).toLp _ x * lapS φ x ∂D.vol = ∫ x, ∑ i, ∑ k, pd2 ψ i i x * pd2 φ k k x ∂D.vol := by
      refine integral_congr_ae ?_
      filter_upwards [(lap_memLp hψ).coeFn_toLp] with x hx
      rw [hx, lapS_eq_pd2, lapS_eq_pd2, Finset.sum_mul_sum]
    have hi : ∀ i k, Integrable (fun x => pd2 ψ i i x * pd2 φ k k x) D.vol := fun i k =>
      ((isTest_pd2 hψ i i).smul (isTest_pd2 h k k).per).integrable
    rw [e2, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hi i k

/-- **The equation of the pressure operator.** -/
theorem pressD_eq (T : T2 D) {φ : E3 → ℝ} (h : D.IsTest φ) :
    ∫ x, pressD D T x * lapS φ x ∂D.vol = -∑ i, ∑ k, ∫ x, T (i, k) x * pd2 φ i k x ∂D.vol := by
  have hm : hess h ∈ hessS D := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h, rfl⟩)
  rw [← inner_S2 _ (lap_memLp h), ← inner_hess]
  change (inner ℝ (-(trT D ((hessS D).starProjection T))) _ : ℝ) = _
  rw [inner_neg_left, trT_inner (Submodule.starProjection_apply_mem _ _) h]
  have h1 := Submodule.starProjection_inner_eq_zero (K := hessS D) T (hess h) hm
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [← h1]

/-- The pressure has mean zero on the torus. -/
theorem pressD_mean (hD : D ≠ .space) (T : T2 D) : ∫ x, pressD D T x ∂D.vol = 0 := by
  have h1 : D.IsTest fun _ : E3 => (1 : ℝ) := isTest_const hD 1
  have key : ∀ X ∈ hessS D, (inner ℝ (trT D X) ((h1.memLp 2).toLp) : ℝ) = 0 := fun X hX => by
    refine hessS_induct (p := fun X => (inner ℝ (trT D X) ((h1.memLp 2).toLp) : ℝ) = 0) ?_ ?_ ?_ ?_ ?_ hX
    · exact isClosed_eq (((trT D).continuous).inner continuous_const) continuous_const
    · simp
    · intro X Y h1 h2
      rw [map_add, inner_add_left, h1, h2, add_zero]
    · intro c X h1
      rw [map_smul, inner_smul_left, h1, mul_zero]
    · intro ψ hψ
      rw [trT_hess, inner_S2]
      have e2 : ∫ x, (lap_memLp hψ).toLp _ x * (1 : ℝ) ∂D.vol = ∫ x, ∑ i, pd2 ψ i i x ∂D.vol := by
        refine integral_congr_ae ?_
        filter_upwards [(lap_memLp hψ).coeFn_toLp] with x hx
        rw [hx, lapS_eq_pd2, mul_one]
      rw [e2, integral_finsetSum _ fun i _ => (isTest_pd2 hψ i i).integrable]
      exact Finset.sum_eq_zero fun i _ => integral_fderiv_zero (isTest_fderiv hψ (ej i)) (ej i)
  have h2 := key _ (Submodule.starProjection_apply_mem (hessS D) T)
  have h3 : (inner ℝ (pressD D T) ((h1.memLp 2).toLp) : ℝ) = 0 := by
    change (inner ℝ (-(trT D ((hessS D).starProjection T))) _ : ℝ) = _
    rw [inner_neg_left, h2, neg_zero]
  rw [inner_S2] at h3
  simpa using h3

end NoFeller.Pth
