-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Compact
public import NavierStokesPrevalence.Analysis.ForcedHeat.Slices
import Mathlib

@[expose] public section

/-!
# Test fields under dilations and the heat flow

`Ed h` is the adjoint of the dilation in the free semigroup and `Ts h = e^{(e^h - 1)Δ} Ed h` the adjoint of the free
semigroup on `L²`. On test fields `Ts` has the right derivative `Δφ - y·∇φ/2 - φ` at time zero.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (IsDeriv slice slice_ae hasDerivAt_slice)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### Fields as elements of `L²` -/

open Classical in
/-- The class of a square integrable field. -/
noncomputable def cl (φ : Space3 → Space3) : L2Field := if h : MemLp φ 2 volume then h.toLp φ else 0

theorem cl_ae {φ : Space3 → Space3} (h : MemLp φ 2 volume) : cl φ =ᵐ[volume] φ := by
  rw [cl, dite_eq_left h]; exact h.coeFn_toLp

theorem eq_cl {φ : Space3 → Space3} (h : MemLp φ 2 volume) {u : L2Field} (hu : u =ᵐ[volume] φ) : u = cl φ :=
  Lp.ext (hu.trans (cl_ae h).symm)

theorem memLp_test {φ : Space3 → Space3} (h : IsSmoothCompactVec φ) : MemLp φ 2 volume :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

theorem cl_test_ae {φ : Space3 → Space3} (h : IsSmoothCompactVec φ) : cl φ =ᵐ[volume] φ := cl_ae (memLp_test h)

theorem cl_add {φ ψ : Space3 → Space3} (h : MemLp φ 2 volume) (h' : MemLp ψ 2 volume) :
    cl (fun x => φ x + ψ x) = cl φ + cl ψ := by
  refine (eq_cl (h.add h') ?_).symm
  filter_upwards [Lp.coeFn_add (cl φ) (cl ψ), cl_ae h, cl_ae h'] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; rfl

theorem cl_smul {φ : Space3 → Space3} (h : MemLp φ 2 volume) (c : ℝ) : cl (fun x => c • φ x) = c • cl φ := by
  refine (eq_cl (h.const_smul c) ?_).symm
  filter_upwards [Lp.coeFn_smul c (cl φ), cl_ae h] with x h1 h2
  rw [h1, Pi.smul_apply, h2]; rfl

theorem inner_cl {φ : Space3 → Space3} (h : MemLp φ 2 volume) (u : L2Field) : inner ℝ u (cl φ) = ∫ x, inner ℝ (u x) (φ x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cl_ae h] with x hx
  rw [hx]

/-! ### Derivatives of test fields -/

/-- The partial derivative of a field. -/
noncomputable def dk (k : Fin 3) (φ : Space3 → Space3) (x : Space3) : Space3 := fderiv ℝ φ x (basis3 k)

/-- `-φ - y·∇φ/2`. -/
noncomputable def Bf (φ : Space3 → Space3) (x : Space3) : Space3 := -φ x - (2⁻¹ : ℝ) • fderiv ℝ φ x x

/-- The adjoint `Δφ - y·∇φ/2 - φ` of the free linear operator. -/
noncomputable def Ladj (φ : Space3 → Space3) (x : Space3) : Space3 := lap3 φ x - (2⁻¹ : ℝ) • fderiv ℝ φ x x - φ x

theorem lap3_eq (φ : Space3 → Space3) (x : Space3) : lap3 φ x = ∑ k, dk k (dk k φ) x := rfl

theorem Ladj_eq (φ : Space3 → Space3) (x : Space3) : Ladj φ x = lap3 φ x + Bf φ x := by unfold Ladj Bf; abel

section Smooth
variable {φ : Space3 → Space3}

theorem contDiff_dk (h : ContDiff ℝ ∞ φ) (k : Fin 3) : ContDiff ℝ ∞ (dk k φ) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem test_dk (h : IsSmoothCompactVec φ) (k : Fin 3) : IsSmoothCompactVec (dk k φ) :=
  ⟨contDiff_dk h.1 k, h.2.fderiv_apply ℝ _⟩

theorem test_add {ψ : Space3 → Space3} (h : IsSmoothCompactVec φ) (h' : IsSmoothCompactVec ψ) :
    IsSmoothCompactVec fun x => φ x + ψ x := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem test_lap3 (h : IsSmoothCompactVec φ) : IsSmoothCompactVec (lap3 φ) := by
  have e : lap3 φ = fun x => (dk 0 (dk 0 φ) x + dk 1 (dk 1 φ) x) + dk 2 (dk 2 φ) x := by
    funext x; rw [lap3_eq, Fin.sum_univ_three]
  rw [e]
  exact test_add (test_add (test_dk (test_dk h 0) 0) (test_dk (test_dk h 1) 1)) (test_dk (test_dk h 2) 2)

theorem test_Bf (h : IsSmoothCompactVec φ) : IsSmoothCompactVec (Bf φ) := by
  have h0 := h.1
  have h0' : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (m := ∞) (by simp)
  refine ⟨by unfold Bf; fun_prop, ?_⟩
  refine HasCompactSupport.intro h.2 fun x hx => ?_
  have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h2 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun h3 => hx (tsupport_fderiv_subset ℝ h3)
  simp [Bf, h1, h2]

theorem test_Ladj (h : IsSmoothCompactVec φ) : IsSmoothCompactVec (Ladj φ) := by
  have e : Ladj φ = fun x => lap3 φ x + Bf φ x := funext (Ladj_eq φ)
  rw [e]; exact test_add (test_lap3 h) (test_Bf h)

theorem cl_Ladj (h : IsSmoothCompactVec φ) : cl (Ladj φ) = cl (lap3 φ) + cl (Bf φ) := by
  rw [← cl_add (memLp_test (test_lap3 h)) (memLp_test (test_Bf h))]
  congr 1; exact funext (Ladj_eq φ)

theorem isDeriv_cl (h : IsSmoothCompactVec φ) (k : Fin 3) : IsDeriv k (cl φ) (cl (dk k φ)) := by
  refine (weakGrad_iff (cl φ) fun k => cl (dk k φ)).1 (fun i η hη => ?_) k
  have e1 : ∫ x : Space3, inner ℝ (cl (dk i φ) x) (η x) = ∫ x : Space3, inner ℝ (partialDerivVec i φ x) (η x) := by
    refine integral_congr_ae ?_
    filter_upwards [cl_test_ae (test_dk h i)] with x hx
    rw [hx]; rfl
  have e2 : ∫ x : Space3, inner ℝ (cl φ x) (partialDerivVec i η x) = ∫ x : Space3, inner ℝ (φ x) (partialDerivVec i η x) := by
    refine integral_congr_ae ?_
    filter_upwards [cl_test_ae h] with x hx
    rw [hx]
  rw [e1, e2]; exact ForcedHeat.integral_partialDerivVec h hη i

end Smooth

/-! ### Dilations -/

/-- The factor `e^{-h/2}`. -/
noncomputable def ce (h : ℝ) : ℝ := Real.exp (-(h / 2))

theorem ce_pos (h : ℝ) : 0 < ce h := Real.exp_pos _
theorem ce_zero : ce 0 = 1 := by simp [ce]
theorem ce_add (h k : ℝ) : ce (h + k) = ce h * ce k := by unfold ce; rw [← Real.exp_add]; congr 1; ring
theorem ce_inv (h : ℝ) : (Real.exp (h / 2))⁻¹ = ce h := (Real.exp_neg _).symm

/-- `Ed h g (x) = e^{-h} g(e^{-h/2} x)`. -/
noncomputable def Ed (h : ℝ) : L2Field →L[ℝ] L2Field := ce h • dl (ce h)

/-- The same on functions. -/
noncomputable def dilF (h : ℝ) (φ : Space3 → Space3) (x : Space3) : Space3 := (ce h * ce h) • φ (ce h • x)

theorem Ed_apply (h : ℝ) (g : L2Field) : Ed h g = ce h • dl (ce h) g := rfl

theorem Ed_ae (h : ℝ) (g : L2Field) : Ed h g =ᵐ[volume] dilF h g := by
  filter_upwards [Lp.coeFn_smul (ce h) (dl (ce h) g), dil_ae (ce h) g] with x h1 h2
  rw [Ed_apply, h1, Pi.smul_apply, h2, dilF, smul_smul]

theorem Ed_zero (g : L2Field) : Ed 0 g = g := by rw [Ed_apply, ce_zero, dil_one, one_smul]

theorem Ed_add (h k : ℝ) (g : L2Field) : Ed (h + k) g = Ed h (Ed k g) := by
  rw [Ed_apply, Ed_apply, Ed_apply, map_smul, dil_dil (ce_pos h).ne', ce_add, smul_smul]

theorem inner_dl_exp (h : ℝ) (f g : L2Field) : inner ℝ (dl (Real.exp (h / 2)) f) g = inner ℝ f (Ed h g) := by
  rw [inner_dl (Real.exp_pos _), ce_inv]; rfl

theorem test_dilF {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) (h : ℝ) : IsSmoothCompactVec (dilF h φ) := by
  have h0 := hφ.1
  have h1 : HasCompactSupport fun x => φ (ce h • x) := hφ.2.comp_smul (ce_pos h).ne'
  have h2 : ContDiff ℝ ∞ (dilF h φ) := by
    unfold dilF
    generalize ce h = c
    fun_prop
  refine ⟨h2, h1.mono fun x hx h3 => hx ?_⟩
  have h4 : φ (ce h • x) = 0 := h3
  rw [dilF, h4, smul_zero]

theorem Ed_cl {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) (h : ℝ) : Ed h (cl φ) = cl (dilF h φ) := by
  refine eq_cl (memLp_test (test_dilF hφ h)) ?_
  filter_upwards [Ed_ae h (cl φ), ae_comp_smul (ce_pos h).ne' (cl_test_ae hφ)] with x h1 h2
  rw [h1, dilF, h2]; rfl

theorem fderiv_dilF {φ : Space3 → Space3} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) (x v : Space3) :
    fderiv ℝ (dilF h φ) x v = (ce h * ce h) • fderiv ℝ φ (ce h • x) (ce h • v) := by
  have h1 : HasFDerivAt (fun x : Space3 => ce h • x) (ce h • ContinuousLinearMap.id ℝ Space3) x :=
    (ce h • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
  have h2 := ((hφ.differentiable (by simp) (ce h • x)).hasFDerivAt.comp x h1).const_smul (ce h * ce h)
  have h3 : fderiv ℝ (dilF h φ) x = (ce h * ce h) • (fderiv ℝ φ (ce h • x)).comp (ce h • ContinuousLinearMap.id ℝ Space3) := h2.fderiv
  rw [h3]; rfl

theorem dk_dilF {φ : Space3 → Space3} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) (k : Fin 3) :
    dk k (dilF h φ) = fun x => ce h • dilF h (dk k φ) x := by
  funext x
  unfold dk
  rw [fderiv_dilF hφ, map_smul, dilF, smul_comm]

theorem Bf_dilF {φ : Space3 → Space3} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) : Bf (dilF h φ) = dilF h (Bf φ) := by
  funext x
  unfold Bf
  rw [fderiv_dilF hφ, dilF, dilF, smul_sub, smul_neg, smul_comm (2⁻¹ : ℝ)]

theorem sol_dilF {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) (h : ℝ) : IsSmoothCompactSolenoidal (dilF h φ) := by
  refine ⟨test_dilF hφ.1 h, fun x => ?_⟩
  have e : ∀ (ψ : Space3 → Space3), ContDiff ℝ ∞ ψ → ∀ x, divVec ψ x = ∑ i, (dk i ψ x) i := fun ψ hψ x => by
    unfold divVec
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
    have h2 : fderiv ℝ (fun y => ψ y i) x = (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (fderiv ℝ ψ x) := h1.fderiv
    unfold partialDerivScalar dk
    rw [h2]; rfl
  rw [e _ (test_dilF hφ.1 h).1]
  have h1 := hφ.2 (ce h • x)
  rw [e _ hφ.1.1] at h1
  have h2 : ∀ i, (dk i (dilF h φ) x) i = ce h * (ce h * ce h) * (dk i φ (ce h • x)) i := fun i => by
    rw [dk_dilF hφ.1.1]; simp only [dilF, PiLp.smul_apply, smul_eq_mul]; ring
  simp_rw [h2, ← Finset.mul_sum, h1, mul_zero]

/-- The generator of the dilations. -/
theorem hasDerivAt_Ed_zero {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) :
    HasDerivAt (fun h => Ed h (cl φ)) (cl (Bf φ)) 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ζ : ℝ × Space3 → Space3 := fun p => χ p.1 • dilF p.1 φ p.2 with hζ
  have hce : ContDiff ℝ ∞ ce := by unfold ce; fun_prop
  have hζt : ForcedHeat.IsTest ζ := by
    refine ⟨?_, ?_⟩
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × Space3 => ce p.1 := hce.comp contDiff_fst
      exact (χ.contDiff.comp contDiff_fst).smul ((h1.mul h1).smul (hφ.1.comp (h1.smul contDiff_snd)))
    · obtain ⟨r, hr⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Space3)
      refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) 2).prod (isCompact_closedBall (0 : Space3) (Real.exp 1 * |r|)))
        fun p hp => ?_
      rw [Set.mem_prod, not_and_or] at hp
      by_cases h1 : p.1 ∈ Metric.closedBall (0 : ℝ) 2
      · have h2 := hp.resolve_left (not_not.2 h1)
        have h3 : φ (ce p.1 • p.2) = 0 := by
          by_contra h0
          refine h2 ?_
          have h4 := hr (subset_tsupport φ h0)
          rw [mem_closedBall_zero_iff] at h4 h1 ⊢
          rw [norm_smul, Real.norm_of_nonneg (ce_pos _).le] at h4
          have h5 : Real.exp (-1) ≤ ce p.1 := Real.exp_le_exp.2 (by
            rw [Real.norm_eq_abs, abs_le] at h1; linarith [h1.2])
          have h6 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
          have h7 : Real.exp (-1) * ‖p.2‖ ≤ |r| := (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans (h4.trans (le_abs_self r))
          calc ‖p.2‖ = Real.exp 1 * (Real.exp (-1) * ‖p.2‖) := by rw [← mul_assoc, h6, one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
        simp only [hζ, dilF, h3, smul_zero]
      · have h3 : χ p.1 = 0 := by
          refine χ.zero_of_le_dist ?_
          rw [Metric.mem_closedBall, not_le] at h1
          exact h1.le
        simp only [hζ, h3, zero_smul]
  have hnear : ∀ᶠ k : ℝ in 𝓝 0, χ k = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with k hk
    exact χ.one_of_mem_closedBall hk
  have h1 := hasDerivAt_slice hζt 0
  have h2 : slice (ForcedHeat.dt ζ) 0 = cl (Bf φ) := by
    refine eq_cl (memLp_test (test_Bf hφ)) ?_
    filter_upwards [slice_ae hζt.dt 0] with x hx
    rw [hx]
    have h3 := ForcedHeat.hasDerivAt_time hζt 0 x
    refine h3.unique ?_
    have h4 : HasDerivAt ce (-(1 / 2)) 0 := by
      have h5 : HasDerivAt (fun h : ℝ => -(h / 2)) (-(1 / 2)) 0 := ((hasDerivAt_id (0 : ℝ)).div_const 2).neg
      have h6 := h5.exp
      refine h6.congr_deriv ?_
      simp
    have h5 : HasDerivAt (fun k : ℝ => ce k • x) (-(1 / 2 : ℝ) • x) 0 := h4.smul_const x
    have h6 : HasDerivAt (fun k : ℝ => φ (ce k • x)) (fderiv ℝ φ (ce 0 • x) (-(1 / 2 : ℝ) • x)) 0 :=
      (hφ.1.differentiable (by simp) (ce 0 • x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5
    have h7 := (h4.mul h4).smul h6
    have h8 : HasDerivAt (fun k : ℝ => dilF k φ x) (Bf φ x) 0 := by
      refine h7.congr_deriv ?_
      simp only [Pi.mul_apply, ce_zero, one_smul, mul_one, one_mul, map_smul, Bf]
      module
    refine h8.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with k hk
    simp only [hζ, hk, one_smul]
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with k hk
  refine Lp.ext ?_
  filter_upwards [slice_ae hζt k, (cl_test_ae (test_dilF hφ k))] with x h3 h4
  rw [Ed_cl hφ, h3, h4]; simp only [hζ, hk, one_smul]

theorem hasDerivAt_Ed {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) (h : ℝ) :
    HasDerivAt (fun h => Ed h (cl φ)) (Ed h (cl (Bf φ))) h := by
  have h1 : HasDerivAt (fun k : ℝ => Ed (k - h) (cl φ)) (cl (Bf φ)) h := by
    have h2 : HasDerivAt (fun h => Ed h (cl φ)) (cl (Bf φ)) (h - h) := by rw [sub_self]; exact hasDerivAt_Ed_zero hφ
    exact h2.comp_sub_const h h
  refine ((Ed h).hasFDerivAt.comp_hasDerivAt h h1).congr_of_eventuallyEq (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply]
  rw [← Ed_add, add_sub_cancel]

end NoFeller.Spectral
