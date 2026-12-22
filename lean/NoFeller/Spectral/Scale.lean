-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.HeatPart
public import NoFeller.Spectral.ModeCurve
public import NoFeller.Defs.Ray
import Mathlib

@[expose] public section

/-!
# Change of the viscosity to one

With `s ^ 2 = ν` the background at viscosity `ν` becomes `s⁻¹ U(τ, s y)` at viscosity one.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The rescaled field. -/
noncomputable def sc (s : ℝ) (f : E3 → E3) (y : E3) : E3 := s⁻¹ • f (s • y)

section Calc
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iterF_scale (f : E3 → F) (c s : ℝ) (k : ℕ) : iteratedFDeriv ℝ k (fun y => c • f (s • y)) =
    fun y => (c * s ^ k) • iteratedFDeriv ℝ k f (s • y) := by
  induction k with
  | zero => funext y; ext m; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    funext y; ext m
    rw [iteratedFDeriv_succ_apply_left, ih]
    have h1 : fderiv ℝ (fun y => (c * s ^ k) • iteratedFDeriv ℝ k f (s • y)) y = (c * s ^ k) • (s • fderiv ℝ (iteratedFDeriv ℝ k f) (s • y)) := by
      rw [← fderiv_comp_smul]
      exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (c * s ^ k) (f := fun y => iteratedFDeriv ℝ k f (s • y))) y
    rw [h1]
    simp only [ContinuousMultilinearMap.smul_apply, smul_apply, iteratedFDeriv_succ_apply_left]
    rw [smul_smul]; congr 1; ring

theorem fderiv_scale (f : E3 → F) (c s : ℝ) (y : E3) : fderiv ℝ (fun y => c • f (s • y)) y = (c * s) • fderiv ℝ f (s • y) := by
  rw [mul_smul, ← fderiv_comp_smul]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) c (f := fun y => f (s • y))) y

theorem lap3_scale (f : E3 → E3) (c s : ℝ) (y : E3) : lap3 (fun y => c • f (s • y)) y = (c * s * s) • lap3 f (s • y) := by
  unfold lap3
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => fderiv ℝ (fun y => c • f (s • y)) z (EuclideanSpace.single i 1)) =
      fun z => (c * s) • (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) (s • z) := funext fun z => by rw [fderiv_scale]; rfl
  rw [h1]
  exact congrArg (fun L : E3 →L[ℝ] E3 => L (EuclideanSpace.single i 1)) (fderiv_scale (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) (c * s) s y)

theorem div3_scale (f : E3 → E3) (c s : ℝ) (y : E3) : div3 (fun y => c • f (s • y)) y = c * s * div3 f (s • y) := by
  unfold div3
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [fderiv_scale]; rfl

theorem eLpNorm_scale {s : ℝ} (hs : s ≠ 0) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ g : E3 → F, eLpNorm (fun y => g (s • y)) 2 volume = K * eLpNorm g 2 volume := by
  have hm : MeasurableEmbedding fun y : E3 => s • y := (Homeomorph.smulOfNeZero s hs).measurableEmbedding
  refine ⟨ENNReal.ofReal (abs (s ^ Module.finrank ℝ E3)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal, by finiteness, fun g => ?_⟩
  have h1 := hm.eLpNorm_map_measure (g := g) (p := 2) (μ := (volume : Measure E3))
  rw [Measure.map_addHaar_smul volume hs, eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero (by simp)] at h1
  exact h1.symm

theorem memLp_scale {s : ℝ} (hs : s ≠ 0) {g : E3 → F} (hg : MemLp g 2 volume) (c : ℝ) : MemLp (fun y => c • g (s • y)) 2 volume := by
  obtain ⟨K, hK, h⟩ := eLpNorm_scale (F := F) hs
  have h1 : MemLp (fun y => g (s • y)) 2 volume := by
    rw [memLp_iff, h]; exact ENNReal.mul_lt_top hK.lt_top hg
  exact h1.const_smul c

theorem tendsto_scale {s : ℝ} (hs : s ≠ 0) {ι : Type*} {l : Filter ι} {g : ι → E3 → F}
    (hg : Tendsto (fun i => eLpNorm (g i) 2 volume) l (𝓝 0)) (c : ℝ) :
    Tendsto (fun i => eLpNorm (fun y => c • g i (s • y)) 2 volume) l (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := eLpNorm_scale (F := F) hs
  have h1 : ∀ i, eLpNorm (fun y => c • g i (s • y)) 2 volume = ‖c‖ₑ * (K * eLpNorm (g i) 2 volume) := fun i => by
    rw [← h]; exact eLpNorm_const_smul c _ 2 volume
  simp only [h1]
  have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hg (Or.inr hK)) (Or.inr (enorm_ne_top (x := c)))
  simpa using h2

theorem remainder_scale {s : ℝ} (hs : s ≠ 0) {D : ℝ → E3 → E3} (k : ℕ) (h1 : ∀ τ, MemLp (iteratedFDeriv ℝ k (D τ)) 2 (volume : Measure E3))
    (h2 : ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y => iteratedFDeriv ℝ k (D τ) y - iteratedFDeriv ℝ k (D τ₀) y) 2 (volume : Measure E3)) (𝓝 τ₀) (𝓝 0)) :
    (∀ τ, MemLp (iteratedFDeriv ℝ k fun y => s⁻¹ • D τ (s • y)) 2 (volume : Measure E3)) ∧
    ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y => iteratedFDeriv ℝ k (fun y => s⁻¹ • D τ (s • y)) y -
      iteratedFDeriv ℝ k (fun y => s⁻¹ • D τ₀ (s • y)) y) 2 (volume : Measure E3)) (𝓝 τ₀) (𝓝 0) := by
  have e : ∀ τ, iteratedFDeriv ℝ k (fun y => s⁻¹ • D τ (s • y)) = fun y => (s⁻¹ * s ^ k) • iteratedFDeriv ℝ k (D τ) (s • y) :=
    fun τ => iterF_scale (D τ) s⁻¹ s k
  refine ⟨fun τ => by rw [e]; exact memLp_scale hs (h1 τ) _, fun τ₀ => ?_⟩
  have h3 := tendsto_scale hs (h2 τ₀) (s⁻¹ * s ^ k)
  simp only [smul_sub] at h3
  simp only [e]; exact h3

theorem integral_scale_eq {s : ℝ} (hs : s ≠ 0) {f g : E3 → ℝ} (h : ∫ x, f x = ∫ x, g x) : ∫ y, f (s • y) = ∫ y, g (s • y) := by
  rw [Measure.integral_comp_smul, Measure.integral_comp_smul, h]

end Calc

theorem zoom_sc (s : ℝ) (A : E3 → E3) (τ : ℝ) : zoom (sc s A) τ = sc s (zoom A τ) := by
  funext y
  unfold zoom sc
  rw [smul_comm]; congr 3
  rw [smul_comm]

/-- The heat evolution at viscosity `s ^ 2` in the rescaled variables. -/
theorem heatVisc_scale {s : ℝ} (hs : 0 < s) (f : E3 → E3) (y : E3) : sc s (heatVisc (s ^ 2) f) y = heatOne (sc s f) y := by
  have h1 := Measure.integral_comp_smul (volume : Measure E3)
    (fun z => ((4 * Real.pi * s ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (-‖s • y - z‖ ^ 2 / (4 * s ^ 2))) • f z) s
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have e0 : heatVisc (s ^ 2) f (s • y) = s ^ 3 • ∫ z, ((4 * Real.pi * s ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (-‖s • y - s • z‖ ^ 2 / (4 * s ^ 2))) • f (s • z) := by
    rw [h1, hdim, smul_smul, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_smul]; rfl
  have e1 : (4 * Real.pi * s ^ 2) ^ (-(3 / 2) : ℝ) = (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (s ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 3, ← Real.rpow_neg hs.le]
    congr 1; norm_num
  unfold sc
  rw [e0, heatOne, smul_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have e2 : -‖s • y - s • z‖ ^ 2 / (4 * s ^ 2) = -‖y - z‖ ^ 2 / 4 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]; field_simp
  rw [e2, e1, smul_smul, smul_smul]
  congr 1; field_simp

theorem solTest_scale {φ : E3 → E3} (hφ : Dom.space.IsSolTest φ) {s : ℝ} (hs : s ≠ 0) : Dom.space.IsSolTest fun x => φ (s⁻¹ • x) := by
  rw [solTest_iff] at hφ
  have h1 : ContDiff ℝ ∞ fun x => φ (s⁻¹ • x) := hφ.1.1.comp (contDiff_const_smul s⁻¹)
  have h2 : HasCompactSupport fun x => φ (s⁻¹ • x) := hφ.1.2.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs))
  have h3 := ((solTest_iff φ).2 hφ).2
  refine ⟨⟨h1, fun _ => h2, fun h0 => absurd rfl h0⟩, fun x => ?_⟩
  have h4 := div3_scale φ 1 s⁻¹ x
  simp only [one_smul] at h4
  rw [h4, h3, mul_zero]

/-- The family of backgrounds at viscosity one. -/
theorem back_scale (Y : BackgroundRay) {s : ℝ} (hs : 0 < s) (hν : s ^ 2 = Y.ν) {R : ℝ} (hR : Y.R₀ ≤ R) :
    Back (2 * Y.c / R) (fun τ => sc s (Y.U R τ)) (sc s (Y.A R)) := by
  have hR0 : 0 < R := Y.R₀_pos.trans_le hR
  have hs' := hs.ne'
  have hsm := Y.smooth R hR
  have hslice : ∀ τ, ContDiff ℝ ∞ (Y.U R τ) := fun τ => hsm.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨by have := Y.c_pos; positivity, ?_, fun τ => ?_, fun τ y => ?_, fun k => ?_, fun r hr => ?_, fun τ φ hφ => ?_, ?_, fun j => ?_, fun x => ?_, ?_, fun k hk => ?_⟩
  · exact (hsm.comp (contDiff_fst.prodMk (contDiff_snd.const_smul s))).const_smul s⁻¹
  · simp only [Y.periodic R hR]
  · change div3 (fun y => s⁻¹ • Y.U R τ (s • y)) y = 0
    rw [div3_scale, Y.div_free R hR, mul_zero]
  · obtain ⟨C, hC⟩ := Y.bounded R hR k
    refine ⟨|s⁻¹ * s ^ k| * C, fun τ y => ?_⟩
    change ‖iteratedFDeriv ℝ k (fun y => s⁻¹ • Y.U R τ (s • y)) y‖ ≤ _
    rw [iterF_scale, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC τ _) (abs_nonneg _)
  · obtain ⟨L, hL⟩ := Y.vanishing R hR (s * r) (by positivity)
    refine ⟨L / s, fun τ y hy => ?_⟩
    have h1 := hL τ (s • y) (by rw [norm_smul, Real.norm_of_nonneg hs.le]; rwa [div_le_iff₀ hs, mul_comm] at hy)
    change ‖s⁻¹ • Y.U R τ (s • y)‖ ≤ r
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]; exact h1
  · have h1 := integral_scale_eq hs' (Y.equation R hR τ _ (solTest_scale hφ hs'))
    have hφ1 : ∀ x v, fderiv ℝ (fun x => φ (s⁻¹ • x)) x v = s⁻¹ • fderiv ℝ φ (s⁻¹ • x) v := fun x v => by
      have := fderiv_scale φ 1 s⁻¹ x
      simp only [one_smul, one_mul] at this
      rw [this]; rfl
    have e1 : ∀ y, inner ℝ (deriv (fun r => Y.U R r (s • y)) τ - Y.ν • lap3 (Y.U R τ) (s • y)
        - (2⁻¹ : ℝ) • (fderiv ℝ (Y.U R τ) (s • y) (s • y) + Y.U R τ (s • y))) (φ (s⁻¹ • s • y)) =
        s * inner ℝ (deriv (fun r => sc s (Y.U R r) y) τ - lap3 (sc s (Y.U R τ)) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (sc s (Y.U R τ)) y y + sc s (Y.U R τ) y)) (φ y) := fun y => by
      have hd : Differentiable ℝ fun r => Y.U R r (s • y) := (hsm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      have a1 : deriv (fun r => sc s (Y.U R r) y) τ = s⁻¹ • deriv (fun r => Y.U R r (s • y)) τ := ((hd τ).hasDerivAt.const_smul s⁻¹).deriv
      have a2 : lap3 (sc s (Y.U R τ)) y = s • lap3 (Y.U R τ) (s • y) := by
        change lap3 (fun y => s⁻¹ • Y.U R τ (s • y)) y = _
        rw [lap3_scale]; congr 1; field_simp
      have a3 : fderiv ℝ (sc s (Y.U R τ)) y y = s⁻¹ • fderiv ℝ (Y.U R τ) (s • y) (s • y) := by
        change fderiv ℝ (fun y => s⁻¹ • Y.U R τ (s • y)) y y = _
        rw [fderiv_scale, map_smul, smul_smul, inv_mul_cancel₀ hs', one_smul, one_smul]
      rw [a1, a2, a3, ← real_inner_smul_left, smul_smul, inv_mul_cancel₀ hs', one_smul, ← hν]
      congr 1
      unfold sc
      simp only [smul_sub, smul_add, smul_smul]
      rw [mul_inv_cancel₀ hs', one_smul, show s * (2⁻¹ * s⁻¹) = 2⁻¹ by field_simp, show s * s = s ^ 2 by ring]
    have e2 : ∀ y, inner ℝ (Y.U R τ (s • y)) (fderiv ℝ (fun x => φ (s⁻¹ • x)) (s • y) (Y.U R τ (s • y))) =
        s * inner ℝ (sc s (Y.U R τ) y) (fderiv ℝ φ y (sc s (Y.U R τ) y)) := fun y => by
      rw [hφ1, smul_smul, inv_mul_cancel₀ hs', one_smul]
      unfold sc
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp
    simp only [e1, e2, integral_const_mul] at h1
    exact mul_left_cancel₀ hs' h1
  · exact ((Y.A_smooth R hR).comp (contDiff_const_smul s).contDiffOn fun x hx => smul_ne_zero hs' hx).const_smul s⁻¹
  · obtain ⟨C, hC⟩ := Y.A_bound R hR j
    refine ⟨|s⁻¹ * s ^ j| * (C * s ^ (-(1 + j) : ℝ)), fun x hx => ?_⟩
    change ‖iteratedFDeriv ℝ j (fun y => s⁻¹ • Y.A R (s • y)) x‖ ≤ _
    rw [iterF_scale, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC _ (smul_ne_zero hs' hx)).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg _), mul_assoc]
  · unfold sc
    rw [show 2 * Y.c / R / 2 = Y.c / R by ring, show -(2 * Y.c / R) / 2 = -Y.c / R by ring, smul_comm s, Y.A_homogeneous R hR, smul_comm]
  · obtain ⟨x, hx, hx'⟩ := Y.A_ne_zero R hR
    refine ⟨s⁻¹ • x, smul_ne_zero (inv_ne_zero hs') hx, ?_⟩
    unfold sc
    rw [smul_smul, mul_inv_cancel₀ hs', one_smul]
    exact smul_ne_zero (inv_ne_zero hs') hx'
  · obtain ⟨h1, h2⟩ := Y.remainder R hR k hk
    have e1 : ∀ τ, (fun y => sc s (Y.U R τ) y - heatOne (zoom (sc s (Y.A R)) τ) y) =
        fun y => s⁻¹ • (fun x => Y.U R τ x - heatVisc Y.ν (zoom (Y.A R) τ) x) (s • y) := fun τ => funext fun y => by
      rw [zoom_sc, ← heatVisc_scale hs, hν]; unfold sc; simp only [smul_sub]
    have h3 := remainder_scale hs' (D := fun τ x => Y.U R τ x - heatVisc Y.ν (zoom (Y.A R) τ) x) k h1 h2
    refine ⟨fun τ => ?_, fun τ₀ => ?_⟩
    · have h4 := h3.1 τ
      rw [← e1 τ] at h4; exact h4
    · have h4 := h3.2 τ₀
      simp only [← e1] at h4; exact h4

end NoFeller.Spectral
