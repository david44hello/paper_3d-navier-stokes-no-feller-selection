-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Mild
import Mathlib

@[expose] public section

/-!
# A mild solution in `L⁴` of time and space is bounded in time with values in `L⁴`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-- The integral of `c^{-2/3}`. -/
noncomputable def ctt : ℝ≥0∞ := ∫⁻ c in Ioo (0 : ℝ) 1, ENNReal.ofReal (c ^ (-(2 / 3) : ℝ))

theorem ctt_lt : ctt < ⊤ := by
  have h1 : IntervalIntegrable (fun c : ℝ => c ^ (-(2 / 3) : ℝ)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h1
  exact h2.lintegral_lt_top

/-- Young's inequality for the weight. -/
theorem young_weight {c : ℝ} (hc : 0 < c) (y : ℝ≥0∞) :
    ENNReal.ofReal (√c)⁻¹ * y ≤ ENNReal.ofReal (c ^ (-(2 / 3) : ℝ)) + y ^ (4 : ℝ) := by
  have h := ENNReal.young_inequality (ENNReal.ofReal (√c)⁻¹) y (p := 4 / 3) (q := 4)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
  refine h.trans (add_le_add ?_ ?_)
  · refine (ENNReal.div_le_of_le_mul ?_ : _ ≤ ENNReal.ofReal (√c)⁻¹ ^ (4 / 3 : ℝ)).trans (le_of_eq ?_)
    · refine le_mul_of_one_le_right zero_le ?_
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le, ← Real.rpow_mul hc.le]
      norm_num
  · refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le ?_)
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The time integral read backwards. -/
theorem lintegral_back {ff : ℝ → ℝ≥0∞} (hf : Measurable ff) (s t : ℝ) :
    ∫⁻ c in Ioo (0 : ℝ) (t - s), ff (t - c) = ∫⁻ r in Ioo s t, ff r := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) ((Ioo s t).indicator ff) t]
  refine lintegral_congr fun c => ?_
  by_cases h : c ∈ Ioo (0 : ℝ) (t - s)
  · rw [indicator_of_mem h, indicator_of_mem (show t - c ∈ Ioo s t from ⟨by linarith [h.2], by linarith [h.1]⟩)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩]

variable {KK : E3 → Bil VV} {kk : E3 → ℝ} {MM : ℝ} {vv : ℝ → E3 → VV}

/-- The norm in `L⁴` as a function of time is measurable. -/
theorem measurable_four (h : StronglyMeasurable (Function.uncurry vv)) : Measurable fun t => fourN fun x => ‖vv t x‖ₑ := by
  have h1 : Measurable fun p : ℝ × E3 => ‖vv p.1 p.2‖ₑ ^ (4 : ℝ) := h.enorm.pow_const _
  exact (h1.lintegral_prod_right').pow_const _

/-- **Bounds in `L⁴` at every time.** -/
theorem exists_four (hK : Ker KK kk) (hM : 0 ≤ MM) {a b a' : ℝ} (hv : Mild KK a b MM vv)
    (h4 : ∫⁻ t in Ioo a b, ∫⁻ x, ‖vv t x‖ₑ ^ (4 : ℝ) < ⊤) (ha : a < a') (hb : a' ≤ b) (hb1 : b ≤ a + 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Ioo a' b, fourN (fun x => ‖vv t x‖ₑ) ≤ B := by
  set ff : ℝ → ℝ≥0∞ := fun t => fourN fun x => ‖vv t x‖ₑ with hff
  have mf : Measurable ff := measurable_four hv.sm
  have ef : ∀ t, ff t ^ (4 : ℝ) = ∫⁻ x, ‖vv t x‖ₑ ^ (4 : ℝ) := fun t => lpN_pow (by norm_num) _
  -- a time with a finite norm
  obtain ⟨s, hs, hsf⟩ : ∃ s ∈ Ioo a a', ff s < ⊤ := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ff t ^ (4 : ℝ) < ⊤ := by
      refine ae_lt_top (mf.pow_const _) ?_
      simp only [ef]; exact h4.ne
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo a a')), ff t ^ (4 : ℝ) < ⊤ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb) h1
    haveI : NeBot (ae (volume.restrict (Ioo a a'))) := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
    obtain ⟨s, h3, h4⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
    refine ⟨s, h4, ?_⟩
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos (by norm_num)] at h3
    exact lt_irrefl _ h3
  set I4 := ∫⁻ t in Ioo a b, ∫⁻ x, ‖vv t x‖ₑ ^ (4 : ℝ) with hI4
  refine ⟨ff s + mass kk * (ENNReal.ofReal MM * (ctt + I4)), ?_, fun t ht => ?_⟩
  · have := hK.mass_lt
    have := ctt_lt
    exact ENNReal.add_ne_top.2 ⟨hsf.ne, ENNReal.mul_ne_top hK.mass_lt.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ctt_lt.ne, h4.ne⟩))⟩
  have hst : s < t := hs.2.trans ht.1
  have hsI : s ∈ Ioo a b := ⟨hs.1, hst.trans ht.2⟩
  have cs : CB (vv s) MM := hv.slice hsI
  have hN := isNorm_four
  have cpot : Continuous fun x => pot (fun z r x => KK z (vv r x) (vv r x)) (t - s) t x := by
    have c1 : Continuous (vv t) := (hv.slice ⟨ha.trans ht.1, ht.2⟩).cont
    have c2 : Continuous fun x => Ray.ht (t - s) (vv s) x := (continuous_ht cs).comp (by fun_prop : Continuous fun x : E3 => (t - s, x))
    refine (c1.sub c2).congr fun x => ?_
    change vv t x - Ray.ht (t - s) (vv s) x = _
    rw [hv.eq s t hs.1 hst ht.2 x]; abel
  have h1 : ff t ≤ ff s + fourN fun x => ‖pot (fun z r x => KK z (vv r x) (vv r x)) (t - s) t x‖ₑ := by
    have e : ff t = fourN fun x => ‖Ray.ht (t - s) (vv s) x + pot (fun z r x => KK z (vv r x) (vv r x)) (t - s) t x‖ₑ :=
      congrArg fourN (funext fun x => by rw [hv.eq s t hs.1 hst ht.2 x])
    have c2 : Continuous fun x => Ray.ht (t - s) (vv s) x := (continuous_ht cs).comp (by fun_prop : Continuous fun x : E3 => (t - s, x))
    rw [e]
    refine (hN.mono fun x => enorm_add_le _ _).trans ((hN.add c2.enorm.measurable cpot.enorm.measurable).trans ?_)
    exact add_le_add (hN.ht_le cs.cont _) le_rfl
  refine h1.trans (add_le_add le_rfl ?_)
  have hD := dom1_bil hK hv.sm hv.sm hM hv.le hv.le
  refine (hN.pot_le (HH := fun z r x => KK z (vv r x) (vv r x)) hD.sm measurableSet_Ioo (kk := fun z => ENNReal.ofReal (kk z)) hK.meas.ennreal_ofReal
    (beta := fun r => ENNReal.ofReal MM * ff r) (mf.const_mul _) fun z c hc => ?_).trans ?_
  · have hr : t - c ∈ Ioo a b := ⟨by linarith [hc.2, hs.1], by linarith [hc.1, ht.2]⟩
    have b1 : ∀ x, ‖KK z (vv (t - c) x) (vv (t - c) x)‖ₑ ≤ (ENNReal.ofReal (kk z) * ENNReal.ofReal MM) * ‖vv (t - c) x‖ₑ := fun x => by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hK.nonneg z), ← ENNReal.ofReal_mul (mul_nonneg (hK.nonneg z) hM)]
      refine ENNReal.ofReal_le_ofReal ((bil_le' (hK.le z) _ _).trans ?_)
      have := hv.le _ hr x
      have := hK.nonneg z
      gcongr
    refine (hN.mono b1).trans (le_of_eq ?_)
    rw [hN.smul _ (hv.slice hr).cont.enorm.measurable, mul_assoc]
  · change mass kk * _ ≤ _
    gcongr
    calc _ ≤ ∫⁻ c in Ioo (0 : ℝ) (t - s), ENNReal.ofReal MM * (ENNReal.ofReal (c ^ (-(2 / 3) : ℝ)) + ff (t - c) ^ (4 : ℝ)) := by
          refine setLIntegral_mono (by fun_prop) fun c hc => ?_
          calc _ = ENNReal.ofReal MM * (ENNReal.ofReal (√c)⁻¹ * ff (t - c)) := by ring
            _ ≤ _ := by gcongr; exact young_weight hc.1 _
      _ = ENNReal.ofReal MM * ((∫⁻ c in Ioo (0 : ℝ) (t - s), ENNReal.ofReal (c ^ (-(2 / 3) : ℝ)))
            + ∫⁻ c in Ioo (0 : ℝ) (t - s), ff (t - c) ^ (4 : ℝ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
      _ ≤ _ := by
          gcongr
          · exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith [hs.1, ht.2]))
          · rw [lintegral_back (ff := fun r => ff r ^ (4 : ℝ)) (mf.pow_const _)]
            simp only [ef]
            exact lintegral_mono_set (Ioo_subset_Ioo hs.1.le ht.2.le)

end NoFeller.Ray
