-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Phase
public import NoFeller.RayCont.Graph

@[expose] public section

/-!
# The free equation with normalized phase, as a relation on one Banach space
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {φ : ℝ → E3 → E3} {ν κ P : ℝ}

/-! ### Tests -/

/-- What is built from a test by local operations is tame. -/
theorem tame_local {F : Type*} [Zero F] {q : ℝ → E3 → F} (hs : ∃ r, ∀ τ y, q τ y ≠ 0 → ‖y‖ ≤ r) {χ : ℝ → E3 → E3}
    (hc : Continuous (Function.uncurry χ)) (hp : ∀ τ, χ (τ + 1) = χ τ)
    (hz : ∀ τ y, (∀ᶠ z in 𝓝 y, q τ z = 0) → χ τ y = 0) : Tame χ := by
  obtain ⟨R, hR⟩ := hs
  refine ⟨hc, hp, R, fun τ y hne => ?_⟩
  by_contra hc'
  push Not at hc'
  refine hne (hz τ y ?_)
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hc'] with z hz'
  by_contra h0
  exact absurd (hR τ z h0) (not_le.2 hz')

theorem Tame.add {χ : ℝ → E3 → E3} (h : Tame φ) (h' : Tame χ) : Tame fun τ y => φ τ y + χ τ y := by
  obtain ⟨R, hR⟩ := h.support
  obtain ⟨R', hR'⟩ := h'.support
  refine ⟨h.cont.add h'.cont, fun τ => by funext y; simp only [h.periodic τ, h'.periodic τ], max R R',
    fun τ y hne => ?_⟩
  by_cases h0 : φ τ y = 0
  · have h1 : χ τ y ≠ 0 := fun h1 => hne (by rw [h0, h1, add_zero])
    exact (hR' τ y h1).trans (le_max_right _ _)
  · exact (hR τ y h0).trans (le_max_left _ _)

theorem Tame.smul (h : Tame φ) (a : ℝ) : Tame fun τ y => a • φ τ y := by
  obtain ⟨R, hR⟩ := h.support
  exact ⟨h.cont.const_smul a, fun τ => by funext y; simp only [h.periodic τ], R,
    fun τ y hne => hR τ y (right_ne_zero_of_smul hne)⟩

theorem fderiv_zero_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F} {y : E3}
    (h : ∀ᶠ z in 𝓝 y, f z = 0) : fderiv ℝ f y = 0 := by
  have : f =ᶠ[𝓝 y] fun _ => 0 := h
  rw [this.fderiv_eq]; simp

theorem test_dir (h : IsPhysTest 1 φ) (v : E3) : IsPhysTest 1 fun τ y => fderiv ℝ (φ τ) y v := by
  obtain ⟨R, hR⟩ := h.support
  refine ⟨?_, fun τ => by funext y; simp only [h.periodic τ], ?_⟩
  · have : (Function.uncurry fun τ y => fderiv ℝ (φ τ) y v)
        = fun z => fderiv ℝ (Function.uncurry φ) z (0, v) := funext fun z => slice_fderiv h z.1 z.2 v
    rw [this]
    exact (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · refine ⟨R, fun τ y hne => ?_⟩
    by_contra hc
    push Not at hc
    refine hne ?_
    rw [fderiv_zero_of, zero_apply]
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hc] with z hz
    by_contra h0
    exact absurd (hR τ z h0) (not_le.2 hz)

/-- The gradient of a scalar test. -/
noncomputable def grd (q : ℝ → E3 → ℝ) (τ : ℝ) (y : E3) : E3 :=
  (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ (q τ) y)

theorem inner_grd (q : ℝ → E3 → ℝ) (τ : ℝ) (y v : E3) : inner ℝ v (grd q τ y) = fderiv ℝ (q τ) y v := by
  rw [real_inner_comm, grd, InnerProductSpace.toDual_symm_apply]

theorem slice_scalar {q : ℝ → E3 → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry q)) (τ : ℝ) (y : E3) :
    fderiv ℝ (q τ) y = (fderiv ℝ (Function.uncurry q) (τ, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3) := by
  have h1 : HasFDerivAt (Function.uncurry q) (fderiv ℝ (Function.uncurry q) (τ, y)) (τ, y) :=
    (h.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 := h1.comp y ((hasFDerivAt_const τ y).prodMk (hasFDerivAt_id y))
  rw [show q τ = Function.uncurry q ∘ fun y => (τ, y) from rfl, h2.fderiv]
  rfl

theorem tame_grd {q : ℝ → E3 → ℝ} (h : IsPhysTest 1 q) : Tame (grd q) := by
  refine tame_local h.support ?_ (fun τ => by funext y; simp only [grd, h.periodic τ]) fun τ y hz => ?_
  · have : Function.uncurry (grd q) = fun z => (InnerProductSpace.toDual ℝ E3).symm
        ((fderiv ℝ (Function.uncurry q) z).comp (ContinuousLinearMap.inr ℝ ℝ E3)) := by
      funext z; exact congrArg _ (slice_scalar h.smooth z.1 z.2)
    rw [this]
    exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
      ((h.smooth.continuous_fderiv (by simp)).clm_comp continuous_const)
  · rw [grd, fderiv_zero_of hz, map_zero]

/-- The spatial part of the adjoint operator. -/
noncomputable def opA (ν : ℝ) (φ : ℝ → E3 → E3) (τ : ℝ) (y : E3) : E3 :=
  (2⁻¹ : ℝ) • fderiv ℝ (φ τ) y y + φ τ y - ν • lap3 (φ τ) y

theorem tame_opA (h : IsPhysTest 1 φ) (ν : ℝ) : Tame (opA ν φ) := by
  have h1 : Tame fun τ y => fderiv ℝ (φ τ) y y := by
    refine tame_local h.support ?_ (fun τ => by funext y; simp only [h.periodic τ]) fun τ y hz => by
      rw [fderiv_zero_of hz, zero_apply]
    have : (Function.uncurry fun τ y => fderiv ℝ (φ τ) y y)
        = fun z => fderiv ℝ (Function.uncurry φ) z (0, z.2) := funext fun z => slice_fderiv h z.1 z.2 z.2
    rw [this]
    exact (h.smooth.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  have h2 : ∀ i : Fin 3, Tame fun τ y => fderiv ℝ (fun z => fderiv ℝ (φ τ) z (ee i)) y (ee i) := fun i =>
    tame_of_test (test_dir (test_dir h (ee i)) (ee i))
  have h3 : Tame fun τ y => lap3 (φ τ) y := by
    have := ((h2 0).add (h2 1)).add (h2 2)
    refine (funext fun τ => funext fun y => ?_ : (fun τ y => lap3 (φ τ) y) = _) ▸ this
    rw [lap3, Fin.sum_univ_three]
  have := ((h1.smul 2⁻¹).add (tame_of_test h)).add (h3.smul (-ν))
  refine (funext fun τ => funext fun y => ?_ : opA ν φ = _) ▸ this
  rw [opA, neg_smul, sub_eq_add_neg]

/-! ### The relation -/

/-- `w` solves `κ ∂_θ w - y·∇w/2 - ν Δw - w/2 = P f` weakly on the phase circle, with weak derivatives `g`. -/
structure Rel (ν κ : ℝ) (f w : XX) (g : Fin 3 → XX) : Prop where
  div : ∀ q : ℝ → E3 → ℝ, IsPhysTest 1 q → pair w (grd q) = 0
  eq : ∀ φ, IsPhysTest 1 φ → (∀ τ y, div3 (φ τ) y = 0) →
    pair w (opA ν φ) - κ * pair w (dph φ) = pair f φ
  der : ∀ i φ, IsPhysTest 1 φ → pair (g i) φ = -pair w fun τ y => fderiv ℝ (φ τ) y (ee i)

theorem pair_sub (h : Tame φ) (u v : XX) : pair (u - v) φ = pair u φ - pair v φ := by
  rw [← pairL_apply h, map_sub, pairL_apply h, pairL_apply h]

theorem pair_smul (h : Tame φ) (a : ℝ) (u : XX) : pair (a • u) φ = a * pair u φ := by
  rw [← pairL_apply h, map_smul, pairL_apply h, smul_eq_mul]

theorem pair_add (h : Tame φ) (u v : XX) : pair (u + v) φ = pair u φ + pair v φ := by
  rw [← pairL_apply h, map_add, pairL_apply h, pairL_apply h]

variable {f w f' w' : XX} {g g' : Fin 3 → XX}

theorem Rel.sub (h : Rel ν κ f w g) (h' : Rel ν κ f' w' g') : Rel ν κ (f - f') (w - w') fun i => g i - g' i := by
  refine ⟨fun q hq => ?_, fun φ hφ hd => ?_, fun i φ hφ => ?_⟩
  · rw [pair_sub (tame_grd hq), h.div q hq, h'.div q hq, sub_zero]
  · rw [pair_sub (tame_opA hφ ν), pair_sub (tame_dph hφ), pair_sub (tame_of_test hφ), ← h.eq φ hφ hd,
      ← h'.eq φ hφ hd]
    ring
  · rw [pair_sub (tame_of_test hφ), pair_sub (tame_of_test (test_dir hφ (ee i))), h.der i φ hφ, h'.der i φ hφ]
    ring

theorem dph_shift (φ : ℝ → E3 → E3) (r : ℝ) : (fun τ => dph φ (τ - r)) = dph fun τ => φ (τ - r) := by
  funext τ y
  simp only [dph]
  exact (deriv_comp_sub_const (f := fun r => φ r y) r τ).symm

theorem Rel.trans (h : Rel ν κ f w g) (r : ℝ) : Rel ν κ (TT r f) (TT r w) fun i => TT r (g i) := by
  refine ⟨fun q hq => ?_, fun φ hφ hd => ?_, fun i φ hφ => ?_⟩
  · rw [pair_TT (tame_grd hq).periodic]
    obtain ⟨R, hR⟩ := hq.support
    refine h.div (fun τ => q (τ - r)) ⟨hq.smooth.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd),
      fun τ => ?_, R, fun τ y => hR _ y⟩
    rw [show τ + 1 - r = τ - r + 1 by ring, hq.periodic]
  · rw [pair_TT (tame_opA hφ ν).periodic, pair_TT (tame_dph hφ).periodic, pair_TT hφ.periodic, dph_shift]
    exact h.eq _ (test_shift hφ r) fun τ y => hd _ y
  · rw [pair_TT hφ.periodic, pair_TT (test_dir hφ (ee i)).periodic]
    exact h.der i _ (test_shift hφ r)

theorem pair_avg (h : Tame φ) (s : ℝ) (u : XX) :
    pair (avg s u) φ = ∫ r in (0 : ℝ)..1, pair (TT (s * r) u) φ := by
  rw [← pairL_apply h, clm_avg]
  simp only [pairL_apply h]

theorem pair_cont (h : Tame φ) (s : ℝ) (u : XX) : Continuous fun r : ℝ => pair (TT (s * r) u) φ := by
  simp only [← pairL_apply h]
  exact (pairL h).continuous.comp (avg_cont s u)

theorem Rel.avg (h : Rel ν κ f w g) (s : ℝ) : Rel ν κ (avg s f) (avg s w) fun i => RayC.avg s (g i) := by
  refine ⟨fun q hq => ?_, fun φ hφ hd => ?_, fun i φ hφ => ?_⟩
  · rw [pair_avg (tame_grd hq)]
    simp only [(h.trans _).div q hq, intervalIntegral.integral_zero]
  · rw [pair_avg (tame_opA hφ ν), pair_avg (tame_dph hφ), pair_avg (tame_of_test hφ),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((pair_cont (tame_opA hφ ν) s w).intervalIntegrable 0 1)
        (((pair_cont (tame_dph hφ) s w).const_mul κ).intervalIntegrable 0 1)]
    simp only [(h.trans _).eq φ hφ hd]
  · rw [pair_avg (tame_of_test hφ), pair_avg (tame_of_test (test_dir hφ (ee i))), ← intervalIntegral.integral_neg]
    simp only [(h.trans _).der i φ hφ]

/-- **Change of the period.** An average of a solution solves the equation with another period, with a source
that is changed by a difference quotient. -/
theorem Rel.change (h : Rel ν κ f w g) {s : ℝ} (hs : s ≠ 0) (κ' : ℝ) :
    Rel ν κ' (RayC.avg s f + (κ' - κ) • s⁻¹ • (TT s w - w)) (RayC.avg s w) fun i => RayC.avg s (g i) := by
  have h1 := h.avg s
  refine ⟨h1.div, fun φ hφ hd => ?_, h1.der⟩
  have t := tame_of_test hφ
  have e := pair_avg_dph hφ w hs
  have e' := h1.eq φ hφ hd
  rw [pair_add t, pair_smul t, ← e', e]
  ring

end NoFeller.RayC
