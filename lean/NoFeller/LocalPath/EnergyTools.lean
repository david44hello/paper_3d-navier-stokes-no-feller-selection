-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.SolMove
import Mathlib

@[expose] public section

/-!
# Tools for the energy inequality of the deviation
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The time derivative of a field. -/
noncomputable def dtV (V : ℝ → E3 → E3) (s : ℝ) (x : E3) : E3 := fderiv ℝ (Function.uncurry V) (s, x) (1, 0)

/-- The background near the center for the times in `(0, 1)`. -/
structure BgP (V : ℝ → E3 → E3) (pV : ℝ → E3 → ℝ) (D : ℝ → Fin 3 → E3 → E3) : Prop where
  jt : JT (Ioo 0 1) (Metric.closedBall 0 (1 / 8)) (Function.uncurry V)
  bgf : ∀ s ∈ Ioo (0 : ℝ) 1, Bgf (V s)
  beq : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 1)), Beq (V s) (dtV V s) (pV s) (D s)

/-- Integrability in time of a space integral. -/
theorem time_int {c : ℝ → E3 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : AEStronglyMeasurable (fun q : ℝ × E3 => c q.1 q.2) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure E3))) {β : ℝ → ℝ≥0∞}
    (h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc a b)), ∫⁻ y, ‖c s y‖ₑ ≤ β s) (h2 : ∫⁻ s in Icc a b, β s < ⊤) :
    IntervalIntegrable (fun s => ∫ y, c s y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have h3 : Integrable (fun q : ℝ × E3 => c q.1 q.2) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure E3)) := by
    refine ⟨hc, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hc.enorm]
    exact (lintegral_mono_ae h1).trans_lt h2
  exact h3.integral_prod_left

theorem Fld.sub {u V : E3 → E3} {gu : Fin 3 → E3 → E3} (hu : Fld u gu) (hV : Bgf V) : Fld (fun x => u x - V x) fun j x => gu j x - pdv V j x where
  mem := hu.mem.sub hV.fld.mem
  gmem := fun j => (hu.gmem j).sub (hV.fld.gmem j)
  wg := fun j η hη hs => by
    have h1 := hu.wg j η hη hs
    have h2 := hV.fld.wg j η hη hs
    have hc : Continuous fun x => fderiv ℝ η x (ej j) := (contDiff_pd hη.1 (ej j)).continuous
    have hk := hη.2.fderiv_apply ℝ (ej j)
    simp only [inner_sub_left]
    rw [integral_sub (integrable_inner_test' (hu.gmem j) hη.1.continuous hη.2) (integrable_inner_test' (hV.fld.gmem j) hη.1.continuous hη.2),
      integral_sub (integrable_inner_test' hu.mem hc hk) (integrable_inner_test' hV.fld.mem hc hk), h1, h2]
    ring
  div := fun φ h1 h2 h3 => by
    have k1 := hu.div φ h1 h2 h3
    have k2 := hV.fld.div φ h1 h2 h3
    have hi : ∀ {f : E3 → E3}, MemLp f 2 (volume : Measure E3) → Integrable fun x => fderiv ℝ φ x (f x) := fun {f} hf => by
      have h4 : ∀ j, Integrable fun x => dw φ j x * f x j := fun j =>
        mul_int ((contDiff_pd h1 (ej j)).continuous.memLp_of_hasCompactSupport (h2.fderiv_apply ℝ (ej j))) (coord_mem hf j)
      refine (integrable_finsetSum Finset.univ fun j _ => h4 j).congr (Eventually.of_forall fun x => ?_)
      simp only [Wt.fderiv_sum]
    simp only [map_sub]
    rw [integral_sub (hi hu.mem) (hi hV.fld.mem), k1, k2, sub_zero]
  dens := fun δ hδ => by
    obtain ⟨φ, h1, h2, h3, h4⟩ := hu.dens δ hδ
    have hV' := hV.ctest
    refine ⟨fun x => φ x - V x, ⟨⟨h1.1.1.sub hV.smooth, h1.1.2.sub hV.compact⟩, ?_⟩, fun x hx => ?_, ?_, fun j => ?_⟩
    · refine (tsupport_sub φ V).trans (union_subset h1.2 hV'.2)
    · have h5 : fderiv ℝ (fun x => φ x - V x) x = fderiv ℝ φ x - fderiv ℝ V x :=
        fderiv_fun_sub (h1.1.1.differentiable (by simp) x) (hV.smooth.differentiable (by simp) x)
      have h6 := h2 x hx
      have h7 := hV.div x
      rw [div3] at h6 h7 ⊢
      rw [h5]
      simp only [_root_.sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
      rw [h6, h7, sub_zero]
    · refine le_trans (le_of_eq ?_) h3
      simp only [sub_sub_sub_cancel_right]
    · refine le_trans (le_of_eq ?_) (h4 j)
      have h5 : ∀ x, fderiv ℝ (fun x => φ x - V x) x = fderiv ℝ φ x - fderiv ℝ V x := fun x =>
        fderiv_fun_sub (h1.1.1.differentiable (by simp) x) (hV.smooth.differentiable (by simp) x)
      simp only [h5, _root_.sub_apply, pdv, sub_sub_sub_cancel_right]

theorem JT.smul {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → E3} (h : JT J K Z) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) : JT J K fun p => χ p.2 • Z p where
  isOpen := h.isOpen
  compact := h.compact
  smooth := (hχ.comp contDiff_snd).contDiffOn.smul h.smooth
  zero := fun q hq y hy => by simp only [h.zero q hq y hy, smul_zero]

theorem JT.smul_dt {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → E3} (h : JT J K Z) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {q : ℝ} (hq : q ∈ J) (y : E3) :
    fderiv ℝ (fun p : ℝ × E3 => χ p.2 • Z p) (q, y) (1, 0) = χ y • fderiv ℝ Z (q, y) (1, 0) :=
  ((h.smul hχ).hasDeriv hq y).unique ((h.hasDeriv hq y).const_smul (χ y))

/-- The energy density of the background. -/
theorem JT.sq {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → E3} (h : JT J K Z) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    JT J K fun p => χ p.2 * (inner ℝ (Z p) (Z p) / 2 : ℝ) where
  isOpen := h.isOpen
  compact := h.compact
  smooth := (hχ.comp contDiff_snd).contDiffOn.mul ((h.smooth.inner ℝ h.smooth).div_const 2)
  zero := fun q hq y hy => by simp [h.zero q hq y hy]

theorem JT.sq_dt {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → E3} (h : JT J K Z) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {q : ℝ} (hq : q ∈ J) (y : E3) :
    fderiv ℝ (fun p : ℝ × E3 => χ p.2 * (inner ℝ (Z p) (Z p) / 2 : ℝ)) (q, y) (1, 0) = inner ℝ (Z (q, y)) (χ y • fderiv ℝ Z (q, y) (1, 0)) := by
  have h1 := h.hasDeriv hq y
  have h2 := ((h1.inner ℝ h1).div_const 2).const_mul (χ y)
  rw [((h.sq hχ).hasDeriv hq y).unique h2, inner_smul_right, real_inner_comm (Z (q, y))]
  ring

/-- **The energy of the background.** -/
theorem BgP.energy {V : ℝ → E3 → E3} {pV : ℝ → E3 → ℝ} {D : ℝ → Fin 3 → E3 → E3} (H : BgP V pV D) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {a b : ℝ}
    (hab : a ≤ b) (hI : Icc a b ⊆ Ioo 0 1) :
    IntervalIntegrable (fun s => ∫ x, (inner ℝ (V s x) (χ x • dtV V s x) : ℝ)) volume a b ∧
      ∫ x, χ x * (‖V b x‖ ^ 2 / 2) = (∫ x, χ x * (‖V a x‖ ^ 2 / 2)) + ∫ s in a..b, ∫ x, (inner ℝ (V s x) (χ x • dtV V s x) : ℝ) := by
  have hJ := H.jt.sq hχ
  have hM := hJ.movTest hI
  have hc : IntegrableOn (fun _ : E3 => (1 : ℝ)) (Metric.closedBall (0 : E3) (1 / 8)) := by
    refine integrableOn_const ?_
    exact measure_closedBall_lt_top.ne
  have h1 := hM.contOn hc
  have h2 := MovPair.ftc (fun q hq => hM.hasDeriv hc hq) h1 (left_mem_Icc.2 hab)
  have e1 : ∀ s ∈ Icc a b, ∫ y, (inner ℝ (1 : ℝ) (fderiv ℝ (fun p : ℝ × E3 => χ p.2 * (inner ℝ (Function.uncurry V p) (Function.uncurry V p) / 2 : ℝ)) (s, y) (1, 0)) : ℝ)
      = ∫ x, (inner ℝ (V s x) (χ x • dtV V s x) : ℝ) := fun s hs => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [H.jt.sq_dt hχ (hI hs) y]
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    rfl
  have e2 : ∀ s, ∫ y, (inner ℝ (1 : ℝ) (χ y * (inner ℝ (V s y) (V s y) / 2 : ℝ)) : ℝ) = ∫ x, χ x * (‖V s x‖ ^ 2 / 2) := fun s => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_one, real_inner_self_eq_norm_sq]
  constructor
  · refine (h1.intervalIntegrable_of_Icc hab).congr fun s hs => ?_
    rw [uIoc_of_le hab] at hs
    exact e1 s ⟨hs.1.le, hs.2⟩
  · rw [← e2 b, ← e2 a]
    refine h2.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    exact e1 s hs

end NoFeller.Pth
