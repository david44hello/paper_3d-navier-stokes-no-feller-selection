-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Ray
public import NoFeller.RayExists.Upgrade
public import NoFeller.RayExists.RemWin
import Mathlib

@[expose] public section

/-!
# The difference from the heat evolution of the datum is continuous in `H²`

One smooth periodic bounded solution `U` in similarity variables, and a datum `A`. At one time `τ₁` the solution is
the sum of a field `V₁` below a multiple of `1/ρ` and a field in `L^{11/4}`. Because of the period this is the
solution at all times `τ₁ - n per`, and the physical field of `V₁` at these times converges to `A` almost everywhere.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The norm of the interface. -/
theorem eLpNorm_two {VV : Type} [NormedAddCommGroup VV] {ff : E3 → VV} (hf : AEStronglyMeasurable ff volume) :
    eLpNorm ff 2 (volume : Measure E3) = twoN fun x => ‖ff x‖ₑ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp [lpN]

/-- **One more derivative** in a limit, when the derivative after the next one stays bounded. -/
theorem tendsto_deriv {FF : ℝ → E3 → E3} (hF : ∀ tau, ContDiff ℝ ∞ (FF tau)) (k : ℕ) {l : Filter ℝ} {D : ℝ≥0∞} (hD0 : D ≠ ⊤)
    (hD : ∀ᶠ tau in l, twoN (fun y => ‖iteratedFDeriv ℝ (k + 2) (FF tau) y‖ₑ) ≤ D)
    (h : Tendsto (fun tau => twoN fun y => ‖iteratedFDeriv ℝ k (FF tau) y‖ₑ) l (𝓝 0)) :
    Tendsto (fun tau => twoN fun y => ‖iteratedFDeriv ℝ (k + 1) (FF tau) y‖ₑ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ep hep
  rcases eq_or_ne ep ⊤ with he | he
  · exact Eventually.of_forall fun _ => he ▸ le_top
  -- the step
  set r := ep.toReal with hr
  have r0 : 0 < r := ENNReal.toReal_pos hep.ne' he
  set d := D.toReal with hd
  have d0 : 0 ≤ d := ENNReal.toReal_nonneg
  set hh := r / (6 * (d + 1)) with hhh
  have h0 : 0 < hh := by positivity
  have s1 : Tendsto (fun tau => 3 * (ENNReal.ofReal hh⁻¹ * (2 * twoN fun y => ‖iteratedFDeriv ℝ k (FF tau) y‖ₑ))) l (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 3 * (ENNReal.ofReal hh⁻¹ * 2)) h (Or.inr (by finiteness))
    rw [mul_zero] at this
    exact this.congr fun tau => by ring
  have s2 : 3 * (ENNReal.ofReal hh * D) ≤ ep / 2 := by
    rw [← ENNReal.ofReal_toReal hD0, ← ENNReal.ofReal_toReal he, ← hd, ← hr, ← ENNReal.ofReal_mul h0.le,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hhh, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  filter_upwards [hD, (ENNReal.tendsto_nhds_zero.1 s1) (ep / 2) (ENNReal.half_pos hep.ne')] with tau h1 h2
  refine (landau isNorm_two (hF tau) k h0).trans ?_
  rw [mul_add, ← ENNReal.add_halves ep]
  exact add_le_add h2 (le_trans (by gcongr) s2)

/-- **The remainder** (the field `remainder` of `BackgroundRay`, with `per = 2 c / R`). -/
theorem remainder_of_simWeak {nu per MM CA : ℝ} (hn : 0 < nu) (hP : 0 < per) (hP1 : per ≤ 1)
    {Us : ℝ → E3 → E3} (hs : ContDiff ℝ ∞ (Function.uncurry Us)) (hper : ∀ tau, Us (tau + per) = Us tau)
    (hw : SimWeak nu per MM fun i tau y => Us tau y i)
    {A : E3 → E3} {tau1 : ℝ} (hA : ∀ x, A (Real.exp (per / 2) • x) = Real.exp (-(per / 2)) • A x)
    {V1 : E3 → E3} (hV : AEStronglyMeasurable V1 volume) (hdom : ∀ y, ‖V1 y‖ * cylRad y ≤ CA)
    (hcor : MemLp (fun y => Us tau1 y - V1 y) (11 / 4) (volume : Measure E3))
    (hlim : ∀ᵐ x : E3, Tendsto (fun n : ℕ => Real.exp (-((tau1 - n * per) / 2)) •
      V1 (Real.exp (-((tau1 - n * per) / 2)) • x)) atTop (𝓝 (A x))) :
    ∀ k ≤ 2, (∀ tau, MemLp (iteratedFDeriv ℝ k fun y => Us tau y - heatVisc nu (zoom A tau) y) 2 (volume : Measure E3)) ∧
      ∀ tau0, Tendsto (fun tau => eLpNorm (fun y =>
        iteratedFDeriv ℝ k (fun z => Us tau z - heatVisc nu (zoom A tau) z) y
          - iteratedFDeriv ℝ k (fun z => Us tau0 z - heatVisc nu (zoom A tau0) z) y) 2 (volume : Measure E3)) (𝓝 tau0) (𝓝 0) := by
  obtain ⟨sn, B, hphy⟩ := exists_phy (A := A) hn hP hP1 hs hper hw hV hdom hcor hlim
  have wper := wf_periodic (nu := nu) hper hA
  -- every time has a translate in the window
  have shift : ∀ tau0 : ℝ, ∃ s : ℝ, tau0 + s ∈ Ioo (-3 : ℝ) 0 ∧ ∀ tau, wf nu Us A (tau + s) = wf nu Us A tau := fun tau0 => by
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hP tau0 (-2)
    exact ⟨m • per, ⟨by linarith [hm.1], by linarith [hm.2]⟩, fun tau => wper.zsmul m tau⟩
  have smooth : ∀ tau, ContDiff ℝ ∞ (wf nu Us A tau) := fun tau => by
    obtain ⟨s, hs1, hs2⟩ := shift tau
    rw [← hs2]; exact wf_smooth hn hphy hs1.2
  have ci : ∀ k tau, Continuous (iteratedFDeriv ℝ k (wf nu Us A tau)) := fun k tau =>
    (smooth tau).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  -- the window
  have win : ∀ k ≤ 2, ∀ tau0 ∈ Ioo (-3 : ℝ) 0, Tendsto (fun tau => twoN fun y =>
      ‖iteratedFDeriv ℝ k (fun z => wf nu Us A tau z - wf nu Us A tau0 z) y‖ₑ) (𝓝 tau0) (𝓝 0) := by
    intro k hk tau0 ht0
    have hF : ∀ tau, ContDiff ℝ ∞ fun z => wf nu Us A tau z - wf nu Us A tau0 z := fun tau => (smooth tau).sub (smooth tau0)
    have ev : ∀ᶠ tau in 𝓝 tau0, tau ∈ Ioo (-3 : ℝ) 0 := isOpen_Ioo.mem_nhds ht0
    have bd : ∀ j, ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ tau in 𝓝 tau0, twoN (fun y =>
        ‖iteratedFDeriv ℝ j (fun z => wf nu Us A tau z - wf nu Us A tau0 z) y‖ₑ) ≤ D := fun j => by
      obtain ⟨D, hD0, hD⟩ := wf_two (A := A) hn hphy j
      refine ⟨D + D, by finiteness, ?_⟩
      filter_upwards [ev] with tau htau
      have e : ∀ y, iteratedFDeriv ℝ j (fun z => wf nu Us A tau z - wf nu Us A tau0 z) y
          = iteratedFDeriv ℝ j (wf nu Us A tau) y - iteratedFDeriv ℝ j (wf nu Us A tau0) y := fun y =>
        iteratedFDeriv_sub_apply ((smooth tau).of_le (by exact_mod_cast le_top)).contDiffAt ((smooth tau0).of_le (by exact_mod_cast le_top)).contDiffAt
      simp only [e]
      refine (isNorm_two.mono fun y => enorm_sub_le).trans ((isNorm_two.add (ci j tau).enorm.measurable (ci j tau0).enorm.measurable).trans ?_)
      exact add_le_add (hD tau htau) (hD tau0 ht0)
    -- the function itself
    have z0 : Tendsto (fun tau => twoN fun y => ‖iteratedFDeriv ℝ 0 (fun z => wf nu Us A tau z - wf nu Us A tau0 z) y‖ₑ) (𝓝 tau0) (𝓝 0) := by
      have fin : ∫⁻ y, ‖wf nu Us A tau0 y‖ₑ ^ 2 ≠ ⊤ := by
        obtain ⟨D, hD0, hD⟩ := wf_two (A := A) hn hphy 0
        have h1 := hD tau0 ht0
        rw [lpN_le_iff (by norm_num)] at h1
        have e : ∀ y, ‖iteratedFDeriv ℝ 0 (wf nu Us A tau0) y‖ₑ = ‖wf nu Us A tau0 y‖ₑ := fun y => en_congr norm_iteratedFDeriv_zero
        simp only [e, ENNReal.rpow_two] at h1
        exact ne_top_of_le_ne_top (by finiteness) h1
      have h2 := l2_conv (mu := (volume : Measure E3)) (F := fun tau => wf nu Us A tau) (g := wf nu Us A tau0)
        (fun tau => (smooth tau).continuous.enorm.measurable.aemeasurable) (smooth tau0).continuous.enorm.measurable.aemeasurable
        (fun tau => (hF tau).continuous.enorm.measurable.aemeasurable) (fun y => pt_cont hn hphy hs ht0 y) fin (norm_cont hn hphy ht0)
      have h3 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞) |>.comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      refine h3.congr fun tau => ?_
      have e : ∀ y, ‖iteratedFDeriv ℝ 0 (fun z => wf nu Us A tau z - wf nu Us A tau0 z) y‖ₑ = ‖wf nu Us A tau y - wf nu Us A tau0 y‖ₑ :=
        fun y => en_congr norm_iteratedFDeriv_zero
      simp only [e, lpN, ENNReal.rpow_two, Function.comp]
    obtain ⟨D2, hD20, hD2⟩ := bd 2
    obtain ⟨D3, hD30, hD3⟩ := bd 3
    have z1 := tendsto_deriv hF 0 hD20 hD2 z0
    have z2 := tendsto_deriv hF 1 hD30 hD3 z1
    interval_cases k
    · exact z0
    · exact z1
    · exact z2
  intro k hk
  refine ⟨fun tau => ?_, fun tau0 => ?_⟩
  · obtain ⟨s, hs1, hs2⟩ := shift tau
    obtain ⟨D, hD0, hD⟩ := wf_two (A := A) hn hphy k
    have h1 := hD _ hs1
    rw [hs2] at h1
    have m1 : AEStronglyMeasurable (iteratedFDeriv ℝ k (wf nu Us A tau)) (volume : Measure E3) := (ci k tau).aestronglyMeasurable
    have h2 : eLpNorm (iteratedFDeriv ℝ k (wf nu Us A tau)) 2 (volume : Measure E3) < ⊤ := by
      rw [eLpNorm_two m1]; exact h1.trans_lt (lt_top_iff_ne_top.2 hD0)
    exact h2
  · obtain ⟨s, hs1, hs2⟩ := shift tau0
    have h1 := (win k hk _ hs1).comp ((continuous_add_const s).tendsto tau0)
    refine h1.congr fun tau => ?_
    simp only [Function.comp, hs2]
    have e : ∀ y, iteratedFDeriv ℝ k (fun z => wf nu Us A tau z - wf nu Us A tau0 z) y
        = iteratedFDeriv ℝ k (wf nu Us A tau) y - iteratedFDeriv ℝ k (wf nu Us A tau0) y := fun y =>
      iteratedFDeriv_sub_apply ((smooth tau).of_le (by exact_mod_cast le_top)).contDiffAt ((smooth tau0).of_le (by exact_mod_cast le_top)).contDiffAt
    simp only [e]
    exact (eLpNorm_two ((ci k tau).sub (ci k tau0)).aestronglyMeasurable).symm

end NoFeller.Ray
