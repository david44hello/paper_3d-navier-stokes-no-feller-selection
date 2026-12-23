-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Norms
import Mathlib

@[expose] public section

/-!
# Pointwise convergence and convergence of the norms give convergence in `L²`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {VV Al : Type} [NormedAddCommGroup VV]

theorem sq_split (a b : VV) :
    ‖a - b‖ₑ ^ 2 ≤ min (‖a - b‖ₑ ^ 2) (9 * ‖b‖ₑ ^ 2) + 3 * (‖a‖ₑ ^ 2 - min (‖a‖ₑ ^ 2) (‖b‖ₑ ^ 2)) := by
  rcases le_total (‖a - b‖ₑ ^ 2) (9 * ‖b‖ₑ ^ 2) with h | h
  · rw [min_eq_left h]; exact le_self_add
  rw [min_eq_right h]
  have hba : ‖b‖ₑ ≤ ‖a‖ₑ := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : ‖a - b‖ₑ < 3 * ‖b‖ₑ := by
      calc ‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := enorm_sub_le
        _ < ‖b‖ₑ + ‖b‖ₑ := ENNReal.add_lt_add_right enorm_ne_top hcon
        _ ≤ _ := by rw [← two_mul]; gcongr; norm_num
    have h2 := ENNReal.pow_lt_pow_left two_ne_zero h1
    rw [mul_pow] at h2
    norm_num at h2
    exact absurd h (not_le.2 h2)
  have h3 : ‖b‖ₑ ^ 2 ≤ ‖a‖ₑ ^ 2 := by gcongr
  rw [min_eq_right h3]
  set d := ‖a‖ₑ ^ 2 - ‖b‖ₑ ^ 2 with hd
  have h4 : ‖a‖ₑ ^ 2 = d + ‖b‖ₑ ^ 2 := (tsub_add_cancel_of_le h3).symm
  have h5 : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
    have r : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have r2 := ENNReal.ofReal_le_ofReal r
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)] at r2
    simpa only [ofReal_norm, ENNReal.ofReal_ofNat] using r2
  rw [h4] at h5
  calc _ ≤ _ := h5
    _ = 4 * ‖b‖ₑ ^ 2 + 2 * d := by ring
    _ ≤ _ := by gcongr <;> norm_num

/-- **Convergence in `L²`** from pointwise convergence and convergence of the norms. -/
theorem l2_conv [MeasurableSpace Al] {mu : Measure Al} {J : Type} {l : Filter J} [l.IsCountablyGenerated] {F : J → Al → VV} {g : Al → VV}
    (mF : ∀ j, AEMeasurable (fun x => ‖F j x‖ₑ) mu) (mg : AEMeasurable (fun x => ‖g x‖ₑ) mu)
    (md : ∀ j, AEMeasurable (fun x => ‖F j x - g x‖ₑ) mu)
    (pt : ∀ x, Tendsto (fun j => F j x) l (𝓝 (g x))) (hg : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂mu ≠ ⊤)
    (hn : Tendsto (fun j => ∫⁻ x, ‖F j x‖ₑ ^ 2 ∂mu) l (𝓝 (∫⁻ x, ‖g x‖ₑ ^ 2 ∂mu))) :
    Tendsto (fun j => ∫⁻ x, ‖F j x - g x‖ₑ ^ 2 ∂mu) l (𝓝 0) := by
  have hg9 : ∫⁻ x, 9 * ‖g x‖ₑ ^ 2 ∂mu ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by finiteness)]; exact ENNReal.mul_ne_top (by finiteness) hg
  have t1 : Tendsto (fun j => ∫⁻ x, min (‖F j x - g x‖ₑ ^ 2) (9 * ‖g x‖ₑ ^ 2) ∂mu) l (𝓝 (∫⁻ _x, 0 ∂mu)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => 9 * ‖g x‖ₑ ^ 2)
      (Eventually.of_forall fun j => ((md j).pow_const 2).min ((mg.pow_const 2).const_mul 9))
      (Eventually.of_forall fun j => ae_of_all _ fun x => min_le_right _ _) hg9 (ae_of_all _ fun x => ?_)
    have h1 : Tendsto (fun j => ‖F j x - g x‖ₑ ^ 2) l (𝓝 0) := by
      have h2 := (continuous_enorm.tendsto _).comp ((pt x).sub_const (g x))
      rw [sub_self, enorm_zero] at h2
      have := ENNReal.Tendsto.pow (n := 2) h2
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun j => min_le_left _ _
  have t2 : Tendsto (fun j => ∫⁻ x, min (‖F j x‖ₑ ^ 2) (‖g x‖ₑ ^ 2) ∂mu) l (𝓝 (∫⁻ x, ‖g x‖ₑ ^ 2 ∂mu)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ 2)
      (Eventually.of_forall fun j => ((mF j).pow_const 2).min (mg.pow_const 2))
      (Eventually.of_forall fun j => ae_of_all _ fun x => min_le_right _ _) hg (ae_of_all _ fun x => ?_)
    have h2 := ENNReal.Tendsto.pow (n := 2) ((continuous_enorm.tendsto _).comp (pt x))
    have h3 := h2.min (tendsto_const_nhds (x := ‖g x‖ₑ ^ 2))
    rwa [min_self] at h3
  have t3 := ENNReal.Tendsto.sub hn t2 (Or.inl hg)
  rw [tsub_self] at t3
  have t4 := t1.add (ENNReal.Tendsto.const_mul t3 (Or.inr (by simp : (3 : ℝ≥0∞) ≠ ⊤)))
  rw [lintegral_zero, mul_zero, add_zero] at t4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t4 (fun _ => zero_le) fun j => ?_
  have m2 : AEMeasurable (fun x => min (‖F j x‖ₑ ^ 2) (‖g x‖ₑ ^ 2)) mu := ((mF j).pow_const 2).min (mg.pow_const 2)
  have fin : ∫⁻ x, min (‖F j x‖ₑ ^ 2) (‖g x‖ₑ ^ 2) ∂mu ≠ ⊤ :=
    ((lintegral_mono fun x => min_le_right _ _).trans_lt (lt_top_iff_ne_top.2 hg)).ne
  refine (lintegral_mono fun x => sq_split (F j x) (g x)).trans (le_of_eq ?_)
  rw [lintegral_add_left' (((md j).pow_const 2).min ((mg.pow_const 2).const_mul 9)), lintegral_const_mul' _ _ (by finiteness),
    lintegral_sub' m2 fin (ae_of_all _ fun x => min_le_left _ _)]

end NoFeller.Ray
