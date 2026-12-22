-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.ScaleMode
public import NoFeller.Spectral.LargeEnd
public import NoFeller.Spectral.Select
import Mathlib

@[expose] public section

/-!
# The choice of the lifting radius
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FredholmRiesz NavierStokesPrevalence.FredholmRiesz.Complexify
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The background of the ray at viscosity one. -/
noncomputable def VR (Y : BackgroundRay) (R τ : ℝ) : E3 → E3 := sc (Real.sqrt Y.ν) (Y.U R τ)

/-- The datum of the ray at viscosity one. -/
noncomputable def AR (Y : BackgroundRay) (R : ℝ) : E3 → E3 := sc (Real.sqrt Y.ν) (Y.A R)

/-- The period. -/
noncomputable def PR (Y : BackgroundRay) (R : ℝ) : ℝ := 2 * Y.c / R

variable (Y : BackgroundRay)

theorem sqrt_pos : 0 < Real.sqrt Y.ν := Real.sqrt_pos.2 Y.ν_pos

theorem back_ray {R : ℝ} (hR : Y.R₀ ≤ R) : Back (PR Y R) (VR Y R) (AR Y R) := back_scale Y (sqrt_pos Y) (Real.sq_sqrt Y.ν_pos.le) hR

/-- Bounds that are uniform in the radius. -/
theorem uniform_ray : ∃ C, 0 < C ∧ ∀ R ≥ Y.R₀, ∀ τ y, ‖VR Y R τ y‖ ≤ C ∧ ‖fderiv ℝ (VR Y R τ) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := Y.uniform
  have hs := sqrt_pos Y
  refine ⟨|(Real.sqrt Y.ν)⁻¹| * |C| + |C| + 1, by positivity, fun R hR τ y => ?_⟩
  obtain ⟨h1, h2⟩ := hC R hR τ (Real.sqrt Y.ν • y)
  have h3 := le_abs_self C
  have h4 : 0 ≤ |(Real.sqrt Y.ν)⁻¹| * |C| := by positivity
  constructor
  · unfold VR sc
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left (h1.trans h3) (abs_nonneg (Real.sqrt Y.ν)⁻¹)
    linarith [abs_nonneg C]
  · change ‖fderiv ℝ (fun y => (Real.sqrt Y.ν)⁻¹ • Y.U R τ (Real.sqrt Y.ν • y)) y‖ ≤ _
    rw [fderiv_scale, inv_mul_cancel₀ hs.ne', one_smul]; linarith

theorem bg_ray : ∃ C, ∀ R ≥ Y.R₀, Bg (VR Y R) C := by
  obtain ⟨C, hC0, hC⟩ := uniform_ray Y
  refine ⟨C, fun R hR => ?_⟩
  obtain ⟨C', h⟩ := (back_ray Y hR).bg
  exact ⟨hC0, fun τ => ⟨(h.bdd τ).1, fun y => (hC R hR τ y).1⟩, h.van, h.unif⟩

theorem continuousOn_of_norm {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : X → E →L[ℝ] F} {s : Set X} (h : ∀ x ∈ s, ∀ ε > 0, ∀ᶠ y in 𝓝[s] x, ‖A y - A x‖ ≤ ε) : ContinuousOn A s := fun x hx => by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h x hx (ε / 2) (by positivity)] with y hy
  rw [dist_eq_norm]; linarith

/-- The coefficient depends continuously on the radius and the time. -/
theorem continuousOn_ray (R₁ : ℝ) : ContinuousOn (fun q : ℝ × ℝ => coef (VR Y q.1) q.2) (Icc Y.R₀ R₁ ×ˢ univ) := by
  obtain ⟨C, hC⟩ := bg_ray Y
  have hs := sqrt_pos Y
  refine continuousOn_of_norm fun q₀ hq₀ ε hε => ?_
  obtain ⟨R, τ⟩ := q₀
  have hR := hq₀.1
  have hR' : Y.R₀ ≤ R := hR.1
  have hR0 : 0 < R := Y.R₀_pos.trans_le hR'
  obtain ⟨δ, hδ, h1⟩ := Y.continuous R hR' (Real.sqrt Y.ν * (ε / 8)) (by positivity)
  have h2 := (hC R hR').unif τ (ε / 8) (by positivity)
  have hcont : Tendsto (fun q : ℝ × ℝ => q.2 * q.1 / R) (𝓝[Icc Y.R₀ R₁ ×ˢ univ] (R, τ)) (𝓝 τ) := by
    have h3 : Continuous fun q : ℝ × ℝ => q.2 * q.1 / R := by fun_prop
    have h4 := h3.tendsto (R, τ)
    rw [show ((R, τ) : ℝ × ℝ).2 * ((R, τ) : ℝ × ℝ).1 / R = τ by simp only; field_simp] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hfst : ∀ᶠ q : ℝ × ℝ in 𝓝[Icc Y.R₀ R₁ ×ˢ univ] (R, τ), |q.1 - R| < δ := by
    have h3 : Continuous fun q : ℝ × ℝ => |q.1 - R| := by fun_prop
    have h4 := h3.tendsto (R, τ)
    simp only [sub_self, abs_zero] at h4
    exact (h4.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
  filter_upwards [hcont.eventually h2, hfst, self_mem_nhdsWithin] with q h3 h4 h5
  have h5' : Y.R₀ ≤ q.1 := h5.1.1
  have hq0 : 0 < q.1 := Y.R₀_pos.trans_le h5'
  have hc := Y.c_pos
  have h6 : ∀ y, ‖VR Y q.1 q.2 y - VR Y R τ y‖ ≤ ε / 4 := fun y => by
    have a1 := h1 q.1 h5' h4 (q.2 * q.1 / (2 * Y.c)) (Real.sqrt Y.ν • y)
    rw [show 2 * Y.c / q.1 * (q.2 * q.1 / (2 * Y.c)) = q.2 by field_simp, show 2 * Y.c / R * (q.2 * q.1 / (2 * Y.c)) = q.2 * q.1 / R by field_simp] at a1
    have a2 : ‖VR Y q.1 q.2 y - VR Y R (q.2 * q.1 / R) y‖ ≤ ε / 8 := by
      unfold VR sc
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]; exact a1
    calc _ = ‖(VR Y q.1 q.2 y - VR Y R (q.2 * q.1 / R) y) + (VR Y R (q.2 * q.1 / R) y - VR Y R τ y)‖ := by congr 1; abel
      _ ≤ ε / 8 + ε / 8 := (norm_add_le _ _).trans (add_le_add a2 (h3 y))
      _ = _ := by ring
  exact (norm_coef_sub_le ((hC _ h5').bdd _) ((hC R hR').bdd τ) (by positivity) h6).trans (by linarith)

theorem cylRad_smul {s : ℝ} (hs : 0 ≤ s) (y : E3) : cylRad (s • y) = s * cylRad y := by
  unfold cylRad
  have : (s • y) 0 ^ 2 + (s • y) 1 ^ 2 = s ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hs]

/-- For a large radius the period map has no eigenvalue outside the unit disk. -/
theorem large_ray : ∃ R₁ ≥ Y.R₀, ∀ z, HasEig (complexifyCLM (freeSys.evo (coef (VR Y R₁)) 0 (PR Y R₁))) z → ‖z‖ ≤ 1 := by
  obtain ⟨C, hC0, hC⟩ := uniform_ray Y
  obtain ⟨L, hL, R₂, hR₂, h1⟩ := Y.rings (1 / 16) (by norm_num)
  have hs := sqrt_pos Y
  set N := expN C L with hN
  set R₁ := max R₂ (Real.sqrt Y.ν * max 1 (8 * kapW N C)) with hR₁
  have hR1 : Y.R₀ ≤ R₁ := hR₂.trans (le_max_left _ _)
  have hR0 : 0 < R₁ := Y.R₀_pos.trans_le hR1
  have h2 : max 1 (8 * kapW N C) ≤ R₁ / Real.sqrt Y.ν := by
    rw [le_div_iff₀ hs, mul_comm]; exact le_max_right _ _
  refine ⟨R₁, hR1, fun z hz => ?_⟩
  refine large_no_eig (L := L) (R := R₁ / Real.sqrt Y.ν) (back_ray Y hR1) ⟨hC0.le, hL, by positivity, fun τ y => (hC R₁ hR1 τ y).1,
    fun τ y => (hC R₁ hR1 τ y).2, fun τ y hy => ?_⟩ hN ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) hz
  change ‖fderiv ℝ (fun y => (Real.sqrt Y.ν)⁻¹ • Y.U R₁ τ (Real.sqrt Y.ν • y)) y‖ ≤ _
  rw [fderiv_scale, inv_mul_cancel₀ hs.ne', one_smul]
  refine h1 R₁ (le_max_left _ _) τ _ ?_
  rw [cylRad_smul hs.le]
  have hL0 : 0 < L := one_pos.trans_le hL
  refine hy.imp (fun h => ?_) fun h => ?_
  · rw [lt_div_iff₀ hL0, lt_div_iff₀ hs] at h
    rw [lt_div_iff₀ hL0]; linarith
  · rw [← mul_div_assoc, div_lt_iff₀ hs] at h; linarith

theorem continuousOn_period (R₁ : ℝ) : ContinuousOn (PR Y) (Icc Y.R₀ R₁) := fun R hR =>
  (continuousAt_const.div continuousAt_id (Y.R₀_pos.trans_le hR.1).ne').continuousWithinAt

theorem inl_real_smul (r : ℝ) (v : EnergySpace) : (Complexify.inl (r • v) : Complexify EnergySpace) = (r : ℂ) • Complexify.inl v := by
  apply Complexify.ext
  · rw [complex_smul_re, inl_re, inl_re, inl_im, Complex.ofReal_re, smul_zero, sub_zero]
  · rw [complex_smul_im, inl_re, inl_im, inl_im, Complex.ofReal_im, smul_zero, zero_smul, add_zero]

/-- At the first radius the period map has the eigenvalue of the growing mode. -/
theorem first_ray : ∃ z : ℂ, ‖z‖ = Real.exp (Y.σ * PR Y Y.R₀) ∧ HasEig (complexifyCLM (freeSys.evo (coef (VR Y Y.R₀)) 0 (PR Y Y.R₀))) z := by
  obtain ⟨b, hb⟩ := Y.mode
  obtain ⟨C, hC⟩ := bg_ray Y
  have hB := back_ray Y le_rfl
  rw [← Real.sq_sqrt Y.ν_pos.le] at hb
  obtain ⟨v, hv0, hv⟩ := mode_eigenvector hB.per_pos (hC _ le_rfl) hB.periodic (modeW_scale (sqrt_pos Y) hb)
  refine ⟨(Real.exp (Y.σ * PR Y Y.R₀) : ℝ), by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], Complexify.inl v, fun h0 => hv0 ?_, ?_⟩
  · have := congrArg Complexify.re h0; exact this
  · have e : ∀ w : EnergySpace, freeSys.evo (coef (VR Y Y.R₀)) 0 (PR Y Y.R₀) v = w → complexifyCLM (freeSys.evo (coef (VR Y Y.R₀)) 0 (PR Y Y.R₀)) (Complexify.inl v) = Complexify.inl w :=
      fun w hw => by rw [complexifyCLM_inl, hw]
    rw [e _ hv]
    exact inl_real_smul _ v

/-- There is a radius at which the largest eigenvalue is outside the unit disk and as close to it as we like. -/
theorem exists_radius {δ : ℝ} (hδ : 0 < δ) : ∃ R ≥ Y.R₀, ∃ z, HasEig (complexifyCLM (freeSys.evo (coef (VR Y R)) 0 (PR Y R))) z ∧ 1 < ‖z‖ ∧
    ‖z‖ < Real.exp (δ * PR Y R) ∧ ∀ r > ‖z‖, ∃ C : ℝ, ∀ n : ℕ, ‖(freeSys.evo (coef (VR Y R)) 0 (PR Y R)) ^ n‖ ≤ C * r ^ n := by
  obtain ⟨C, hC⟩ := bg_ray Y
  obtain ⟨R₁, hR₁, h1⟩ := large_ray Y
  obtain ⟨z, hz, hz'⟩ := first_ray Y
  have hP0 : ∀ R ∈ Icc Y.R₀ R₁, 0 < PR Y R := fun R hR => (back_ray Y hR.1).per_pos
  have hδ' : 0 < min δ Y.σ := lt_min hδ Y.σ_pos
  obtain ⟨R, hR, w, hw, h2, h3, h4⟩ := FreeSys.exists_parameter (F := freeSys) (A := fun R => coef (VR Y R)) hR₁ (fun R hR => (hC R hR.1).good) (continuousOn_ray Y R₁)
    (continuousOn_period Y R₁) hP0 hδ' ⟨z, by
      rw [hz]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) (hP0 _ ⟨le_rfl, hR₁⟩).le), hz'⟩ h1
  exact ⟨R, hR.1, w, hw, h2, h3.trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (hP0 R hR).le)), h4⟩

end NoFeller.Spectral
