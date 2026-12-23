-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.EnergyW
import Mathlib

@[expose] public section

/-!
# The local energy inequality of the deviation: the main statement
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The localized energy of a difference. -/
theorem energy_split {χ : E3 → ℝ} (hχ : Wt χ) {u V : E3 → E3} (hu : MemLp u 2 (volume : Measure E3)) (hV : MemLp V 2 (volume : Measure E3)) :
    ∫ x, χ x * (‖u x - V x‖ ^ 2 / 2) = (∫ x, χ x * (‖u x‖ ^ 2 / 2)) - (∫ x, inner ℝ (u x) (χ x • V x)) + ∫ x, χ x * (‖V x‖ ^ 2 / 2) := by
  have hi : ∀ {f : E3 → E3}, MemLp f 2 (volume : Measure E3) → Integrable fun x => χ x * (‖f x‖ ^ 2 / 2) := fun {f} hf => by
    refine ((int_inner (cs_smul hf hχ.smooth.continuous hχ.compact) hf).const_mul (1 / 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    ring
  have h1 : Integrable fun x => (inner ℝ (u x) (χ x • V x) : ℝ) := int_inner hu (cs_smul hV hχ.smooth.continuous hχ.compact)
  have h2 : Integrable fun x => χ x * (‖u x‖ ^ 2 / 2) - inner ℝ (u x) (χ x • V x) := (hi hu).sub h1
  rw [← integral_sub (hi hu) h1, ← integral_add h2 (hi hV)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [norm_sub_sq_real, inner_smul_right]
  ring

namespace SolP

variable {a b : ℝ} {u m : ℝ → E3 → E3} {gu : ℝ → Fin 3 → E3 → E3} {p : ℝ → E3 → ℝ} (S : SolP a b u m gu p)
include S

/-- **The local energy inequality of the deviation.** -/
theorem energy_w (hab : a ≤ b) {χ : E3 → ℝ} (hχ : Wt χ) {V : ℝ → E3 → E3} {pV : ℝ → E3 → ℝ} {D : ℝ → Fin 3 → E3 → E3} (H : BgP V pV D)
    (hI : Icc a b ⊆ Ioo 0 1) :
    IntervalIntegrable (fun s => fluxA χ (V s) (fun x => u s x - V s x) (fun j x => gu s j x - pdv (V s) j x) (D s) fun x => p s x - pV s x) volume a b ∧
    ∀ (G : ℝ → ℝ) (N : ℝ), IntervalIntegrable G volume a b →
      (∫ x, χ x * (‖u b x‖ ^ 2 / 2)) + (∫ s in a..b, ∫ x, χ x * ∑ j, ‖gu s j x‖ ^ 2)
        ≤ (∫ x, χ x * (‖u a x‖ ^ 2 / 2)) + (∫ s in a..b, ((∫ x, (‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * fderiv ℝ χ x (u s x))) + G s)) + N →
      (∫ x, χ x * (‖u b x - V b x‖ ^ 2 / 2)) + (∫ s in a..b, ∫ x, χ x * ∑ j, ‖gu s j x - pdv (V s) j x‖ ^ 2)
        ≤ (∫ x, χ x * (‖u a x - V a x‖ ^ 2 / 2))
          + (∫ s in a..b, fluxA χ (V s) (fun x => u s x - V s x) (fun j x => gu s j x - pdv (V s) j x) (D s) fun x => p s x - pV s x)
          + (∫ s in a..b, G s) + N
          - ((∫ x, (inner ℝ (m b x) (χ x • V b x) : ℝ)) - ∫ s in a..b, ∫ x, (inner ℝ (m s x) (χ x • dtV V s x) : ℝ)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have i1 := S.disU_int hab hχ
  have i2 : IntervalIntegrable (fun s => ∫ x, (‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * fderiv ℝ χ x (u s x))) volume a b := by
    have := S.fluxU_int hab hχ
    simpa only [Wt.fderiv_sum] using this
  have i3 := S.disW_int hab hχ H hI
  obtain ⟨i4, e4⟩ := H.energy hχ.smooth hab hI
  have hK : Metric.closedBall (0 : E3) (1 / 8) ⊆ Metric.ball 0 (1 / 4) := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨i5, i6, i7, e5⟩ := S.moving hab (H.jt.smul hχ.smooth) hI hK
  replace i5 : IntervalIntegrable (fun s => driftP (u s) (p s) fun x => χ x • V s x) volume a b := i5
  have dt : ∀ s ∈ Icc a b, ∀ y, fderiv ℝ (fun p : ℝ × E3 => χ p.2 • Function.uncurry V p) (s, y) (1, 0) = χ y • dtV V s y := fun s hs y =>
    H.jt.smul_dt hχ.smooth (hI hs) y
  have dt' : ∀ f : ℝ → E3 → E3, EqOn (fun r => ∫ y, (inner ℝ (f r y) (fderiv ℝ (fun p : ℝ × E3 => χ p.2 • Function.uncurry V p) (r, y) (1, 0)) : ℝ))
      (fun r => ∫ y, (inner ℝ (f r y) (χ y • dtV V r y) : ℝ)) (Icc a b) := fun f r hr => by
    simp only [dt r hr]
  have i6' := i6.congr ((dt' u).mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self))
  have e6 := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) ((dt' u).mono (by rw [uIcc_of_le hab]))
  have e7 := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) ((dt' m).mono (by rw [uIcc_of_le hab]))
  rw [e6, e7] at e5
  -- the identity at almost every time
  have hid : ∀ᵐ s, s ∈ uIoc a b →
      fluxA χ (V s) (fun x => u s x - V s x) (fun j x => gu s j x - pdv (V s) j x) (D s) (fun x => p s x - pV s x)
      = (∫ x, χ x * ∑ j, ‖gu s j x - pdv (V s) j x‖ ^ 2) - (∫ x, χ x * ∑ j, ‖gu s j x‖ ^ 2)
        + (∫ x, (‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * fderiv ℝ χ x (u s x)))
        - driftP (u s) (p s) (fun x => χ x • V s x) + (∫ x, (inner ℝ (V s x) (χ x • dtV V s x) : ℝ)) - ∫ x, (inner ℝ (u s x) (χ x • dtV V s x) : ℝ) := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).1 S.slice
    have h2 := (ae_restrict_iff' measurableSet_Ioo).1 H.beq
    filter_upwards [h1, h2] with s h3 h4 hs
    rw [uIoc_of_le hab] at hs
    have hs' : s ∈ Icc a b := Ioc_subset_Icc_self hs
    obtain ⟨k1, k2, k3⟩ := h3 hs'
    have hV := H.bgf s (hI hs')
    have k4 : ∫⁻ x, ‖u s x - V s x‖ₑ ^ 4 < ⊤ := by
      have := four_add k1.mem k2 hV.smooth.continuous.neg (hV.compact.neg)
      simpa only [Pi.neg_apply, ← sub_eq_add_neg] using this
    have h5 := slice_id hχ hV (h4 (hI hs')) (k1.sub hV) k4 k3
    simp only [sub_add_cancel] at h5
    linarith
  have j1 := (((((i3.sub i1).add i2).sub i5).add i4).sub i6')
  have i8 : IntervalIntegrable (fun s => fluxA χ (V s) (fun x => u s x - V s x) (fun j x => gu s j x - pdv (V s) j x) (D s) fun x => p s x - pV s x) volume a b := by
    refine j1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
    filter_upwards [hid] with s hs hsI using (hs hsI).symm
  refine ⟨i8, fun G N iG hE => ?_⟩
  have e8 : ∫ s in a..b, fluxA χ (V s) (fun x => u s x - V s x) (fun j x => gu s j x - pdv (V s) j x) (D s) (fun x => p s x - pV s x)
      = (∫ s in a..b, ∫ x, χ x * ∑ j, ‖gu s j x - pdv (V s) j x‖ ^ 2) - (∫ s in a..b, ∫ x, χ x * ∑ j, ‖gu s j x‖ ^ 2)
        + (∫ s in a..b, ∫ x, (‖u s x‖ ^ 2 / 2 * lapS χ x + (‖u s x‖ ^ 2 / 2 + p s x) * fderiv ℝ χ x (u s x)))
        - (∫ s in a..b, driftP (u s) (p s) (fun x => χ x • V s x)) + (∫ s in a..b, ∫ x, (inner ℝ (V s x) (χ x • dtV V s x) : ℝ))
        - ∫ s in a..b, ∫ x, (inner ℝ (u s x) (χ x • dtV V s x) : ℝ) := by
    rw [intervalIntegral.integral_congr_ae hid, intervalIntegral.integral_sub ((((i3.sub i1).add i2).sub i5).add i4) i6',
      intervalIntegral.integral_add (((i3.sub i1).add i2).sub i5) i4, intervalIntegral.integral_sub ((i3.sub i1).add i2) i5,
      intervalIntegral.integral_add (i3.sub i1) i2, intervalIntegral.integral_sub i3 i1]
  rw [intervalIntegral.integral_add i2 iG] at hE
  have mV : ∀ s ∈ Icc a b, MemLp (V s) 2 (volume : Measure E3) := fun s hs => (H.bgf s (hI hs)).fld.mem
  rw [energy_split hχ (S.u_mem b hb) (mV b hb), energy_split hχ (S.u_mem a ha) (mV a ha), e8]
  change (∫ y, (inner ℝ (u b y) (χ y • V b y) : ℝ)) = (∫ y, (inner ℝ (u a y) (χ y • V a y) : ℝ))
    + (∫ r in a..b, driftP (u r) (p r) fun y => χ y • V r y) + (∫ r in a..b, ∫ y, (inner ℝ (u r y) (χ y • dtV V r y) : ℝ))
    + ((∫ y, (inner ℝ (m b y) (χ y • V b y) : ℝ)) - ∫ r in a..b, ∫ y, (inner ℝ (m r y) (χ y • dtV V r y) : ℝ)) at e5
  linarith

end SolP

end NoFeller.Pth
