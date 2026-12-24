-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Tens

@[expose] public section

/-!
# The energy flux at one time
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- A smooth weight whose first and second derivatives are at most `c`. -/
structure WD (χ : E3 → ℝ) (c : ℝ≥0) : Prop where
  smooth : ContDiff ℝ ∞ χ
  grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ c
  lap : ∀ x, |lapS χ x| ≤ c

variable {χ : E3 → ℝ} {c : ℝ≥0}

theorem WD.cont_lap (h : WD χ c) : Continuous (lapS χ) := by
  unfold lapS
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ χ z (EuclideanSpace.single i 1) :=
    (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

theorem WD.cont_grad (h : WD χ c) : Continuous (fderiv ℝ χ) :=
  (h.smooth.fderiv_right (m := ∞) (by simp)).continuous

/-- The integrand of the flux. -/
noncomputable def fxI (χ : E3 → ℝ) (u b : E3 → E3) (p : E3 → ℝ) (x : E3) : ℝ :=
  ‖u x‖ ^ 2 / 2 * lapS χ x + fderiv ℝ χ x ((‖u x‖ ^ 2 / 2) • b x + p x • u x)

theorem fxI_aesm (h : WD χ c) (u b : D.L2) (P : S2 D) : AEStronglyMeasurable (fxI χ u b P) D.vol := by
  unfold fxI
  have h1 : AEStronglyMeasurable (fun x => ‖u x‖ ^ 2 / 2) D.vol :=
    (((aesm u).norm.aemeasurable.pow_const 2).div_const 2).aestronglyMeasurable
  refine (h1.mul h.cont_lap.aestronglyMeasurable).add ?_
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := ℝ)).continuous.comp_aestronglyMeasurable
    ((h.cont_grad.aestronglyMeasurable (μ := D.vol)).prodMk
      ((h1.smul (aesm b)).add ((Lp.aestronglyMeasurable P).smul (aesm u))))

/-- The size of the integrand. -/
theorem fxI_le (h : WD χ c) (u b : E3 → E3) (p : E3 → ℝ) (x : E3) : ‖fxI χ u b p x‖ₑ
    ≤ c * (‖u x‖ₑ ^ 2 + (‖u x‖ₑ ^ 2 * ‖b x‖ₑ + ‖p x‖ₑ * ‖u x‖ₑ)) := by
  have h0 : ‖(‖u x‖ ^ 2 / 2 : ℝ)‖ₑ ≤ ‖u x‖ₑ ^ 2 := by
    rw [← ofReal_norm (u x), ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_of_nonneg (by positivity)]; linarith [sq_nonneg ‖u x‖]
  have h1 : ‖lapS χ x‖ₑ ≤ c := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h.lap x)
  have h2 : ‖fderiv ℝ χ x‖ₑ ≤ c := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h.grad x)
  unfold fxI
  calc _ ≤ ‖‖u x‖ ^ 2 / 2 * lapS χ x‖ₑ + ‖fderiv ℝ χ x ((‖u x‖ ^ 2 / 2) • b x + p x • u x)‖ₑ := enorm_add_le _ _
    _ ≤ ‖u x‖ₑ ^ 2 * c + c * (‖u x‖ₑ ^ 2 * ‖b x‖ₑ + ‖p x‖ₑ * ‖u x‖ₑ) := by
        refine add_le_add ?_ ?_
        · rw [enorm_mul]; gcongr
        · refine ((fderiv ℝ χ x).le_opNorm_enorm _).trans ?_
          gcongr
          refine (enorm_add_le _ _).trans ?_
          rw [enorm_smul, enorm_smul]
          gcongr
    _ = _ := by ring

/-- The size of the difference of two integrands. -/
theorem fxI_sub_le (h : WD χ c) (u b w : E3 → E3) (p π : E3 → ℝ) (x : E3) :
    ‖fxI χ u b p x - fxI χ w w π x‖ₑ ≤ c * (‖u x - w x‖ₑ * (‖u x‖ₑ + ‖w x‖ₑ)
      + (‖u x‖ₑ ^ 2 * ‖b x - w x‖ₑ + ‖u x - w x‖ₑ * (‖u x‖ₑ ^ 2 + 2 * ‖w x‖ₑ ^ 2)
        + (‖p x - π x‖ₑ * ‖u x‖ₑ + ‖π x‖ₑ * ‖u x - w x‖ₑ))) := by
  have h0 : ‖(‖u x‖ ^ 2 / 2 : ℝ)‖ₑ ≤ ‖u x‖ₑ ^ 2 := by
    rw [← ofReal_norm (u x), ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_of_nonneg (by positivity)]; linarith [sq_nonneg ‖u x‖]
  have h1 : ‖lapS χ x‖ₑ ≤ c := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h.lap x)
  have h2 : ‖fderiv ℝ χ x‖ₑ ≤ c := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h.grad x)
  have h3 : ‖(‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2 : ℝ)‖ₑ ≤ ‖u x - w x‖ₑ * (‖u x‖ₑ + ‖w x‖ₑ) := by
    rw [← ofReal_norm (u x), ← ofReal_norm (w x), ← ofReal_norm (u x - w x),
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2 = (‖u x‖ - ‖w x‖) * ((‖u x‖ + ‖w x‖) / 2) := by ring
    rw [h4, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖u x‖ + ‖w x‖) / 2)]
    refine mul_le_mul (abs_norm_sub_norm_le _ _) ?_ (by positivity) (norm_nonneg _)
    linarith [norm_nonneg (u x), norm_nonneg (w x)]
  have h5 : (‖u x‖ₑ + ‖w x‖ₑ) * ‖w x‖ₑ ≤ ‖u x‖ₑ ^ 2 + 2 * ‖w x‖ₑ ^ 2 := by
    have h6 : ‖u x‖ₑ * ‖w x‖ₑ ≤ ‖u x‖ₑ ^ 2 + ‖w x‖ₑ ^ 2 := by
      rcases le_total ‖u x‖ₑ ‖w x‖ₑ with h | h
      · calc _ ≤ ‖w x‖ₑ * ‖w x‖ₑ := by gcongr
          _ = ‖w x‖ₑ ^ 2 := (sq _).symm
          _ ≤ _ := le_add_self
      · calc _ ≤ ‖u x‖ₑ * ‖u x‖ₑ := by gcongr
          _ = ‖u x‖ₑ ^ 2 := (sq _).symm
          _ ≤ _ := le_self_add
    calc _ = ‖u x‖ₑ * ‖w x‖ₑ + ‖w x‖ₑ ^ 2 := by ring
      _ ≤ (‖u x‖ₑ ^ 2 + ‖w x‖ₑ ^ 2) + ‖w x‖ₑ ^ 2 := by gcongr
      _ = _ := by ring
  have e : fxI χ u b p x - fxI χ w w π x = (‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2) * lapS χ x
      + fderiv ℝ χ x (((‖u x‖ ^ 2 / 2) • (b x - w x) + (‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2) • w x)
        + ((p x - π x) • u x + π x • (u x - w x))) := by
    have e1 : ((‖u x‖ ^ 2 / 2) • (b x - w x) + (‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2) • w x)
        + ((p x - π x) • u x + π x • (u x - w x))
        = ((‖u x‖ ^ 2 / 2) • b x + p x • u x) - ((‖w x‖ ^ 2 / 2) • w x + π x • w x) := by
      simp only [smul_sub, sub_smul]; abel
    rw [e1, map_sub, fxI, fxI]; ring
  rw [e]
  calc _ ≤ ‖(‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2) * lapS χ x‖ₑ + ‖fderiv ℝ χ x (((‖u x‖ ^ 2 / 2) • (b x - w x)
        + (‖u x‖ ^ 2 / 2 - ‖w x‖ ^ 2 / 2) • w x) + ((p x - π x) • u x + π x • (u x - w x)))‖ₑ := enorm_add_le _ _
    _ ≤ (‖u x - w x‖ₑ * (‖u x‖ₑ + ‖w x‖ₑ)) * c + c * ((‖u x‖ₑ ^ 2 * ‖b x - w x‖ₑ
        + (‖u x - w x‖ₑ * (‖u x‖ₑ + ‖w x‖ₑ)) * ‖w x‖ₑ) + (‖p x - π x‖ₑ * ‖u x‖ₑ + ‖π x‖ₑ * ‖u x - w x‖ₑ)) := by
        refine add_le_add ?_ ?_
        · rw [enorm_mul]; gcongr
        · refine ((fderiv ℝ χ x).le_opNorm_enorm _).trans ?_
          gcongr
          refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans ?_) ((enorm_add_le _ _).trans ?_))
          · rw [enorm_smul, enorm_smul]; gcongr
          · rw [enorm_smul, enorm_smul]
    _ ≤ (‖u x - w x‖ₑ * (‖u x‖ₑ + ‖w x‖ₑ)) * c + c * ((‖u x‖ₑ ^ 2 * ‖b x - w x‖ₑ
        + ‖u x - w x‖ₑ * (‖u x‖ₑ ^ 2 + 2 * ‖w x‖ₑ ^ 2)) + (‖p x - π x‖ₑ * ‖u x‖ₑ + ‖π x‖ₑ * ‖u x - w x‖ₑ)) := by
        rw [mul_assoc ‖u x - w x‖ₑ (‖u x‖ₑ + ‖w x‖ₑ) ‖w x‖ₑ]; gcongr
    _ = _ := by ring

/-! ### Integration in space -/

theorem int_mul_le {f g : E3 → ℝ≥0∞} (hf : AEMeasurable f D.vol) (hg : AEMeasurable g D.vol) {a b : ℝ≥0∞}
    (ha : ∫⁻ x, f x ^ 2 ∂D.vol = a ^ 2) (hb : ∫⁻ x, g x ^ 2 ∂D.vol = b ^ 2) :
    ∫⁻ x, f x * g x ∂D.vol ≤ a * b := by
  have h := cs_sq D.vol hf hg
  rw [ha, hb, ← mul_pow] at h
  by_contra hlt
  exact absurd h (not_le.2 (ENNReal.pow_lt_pow_left (by norm_num) (not_le.1 hlt)))

theorem int_four (u : D.L2) : ∫⁻ x, (‖u x‖ₑ ^ 2) ^ 2 ∂D.vol = h4 D u ^ 2 := by
  rw [h4_sq]; exact lintegral_congr fun x => by rw [← pow_mul]

theorem int_two (u : D.L2) : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂D.vol = ‖u‖ₑ ^ 2 := (Stp.enorm_sq_Lp u).symm

theorem int_twoS (P : S2 D) : ∫⁻ x, ‖P x‖ₑ ^ 2 ∂D.vol = ‖P‖ₑ ^ 2 := (Stp.enorm_sq_Lp P).symm

/-- **The size of the flux.** -/
theorem flux_le (h : WD χ c) (u b : D.L2) (P : S2 D) : ∫⁻ x, ‖fxI χ u b P x‖ₑ ∂D.vol
    ≤ c * (‖u‖ₑ ^ 2 + (h4 D u * ‖b‖ₑ + ‖P‖ₑ * ‖u‖ₑ)) := by
  have mu := (aesm u).enorm
  have mb := (aesm b).enorm
  have mP := (Lp.aestronglyMeasurable P).enorm
  refine (lintegral_mono fun x => fxI_le h u b P x).trans ?_
  have m1 : AEMeasurable (fun x => ‖u x‖ₑ ^ 2 * ‖b x‖ₑ) D.vol := (mu.pow_const 2).mul mb
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' (mu.pow_const 2),
    lintegral_add_left' m1, int_two]
  gcongr
  · exact int_mul_le (mu.pow_const 2) mb (int_four u) (int_two b)
  · exact int_mul_le mP mu (int_twoS P) (int_two u)

/-- **The difference of two fluxes.** -/
theorem flux_sub_le (h : WD χ c) (u b w : D.L2) (P Q : S2 D) :
    ∫⁻ x, ‖fxI χ u b P x - fxI χ w w Q x‖ₑ ∂D.vol
      ≤ c * (‖u - w‖ₑ * (‖u‖ₑ + ‖w‖ₑ) + (h4 D u * ‖b - w‖ₑ + ‖u - w‖ₑ * (h4 D u + 2 * h4 D w)
        + (‖P - Q‖ₑ * ‖u‖ₑ + ‖Q‖ₑ * ‖u - w‖ₑ))) := by
  have mu := (aesm u).enorm
  have mw := (aesm w).enorm
  have mbw := (aesm (b - w)).enorm
  have muw := (aesm (u - w)).enorm
  have mQ := (Lp.aestronglyMeasurable Q).enorm
  have mPQ := (Lp.aestronglyMeasurable (P - Q)).enorm
  have h1 : ∫⁻ x, ‖fxI χ u b P x - fxI χ w w Q x‖ₑ ∂D.vol ≤ ∫⁻ x, c * (((‖(u - w : D.L2) x‖ₑ * ‖u x‖ₑ)
      + ‖(u - w : D.L2) x‖ₑ * ‖w x‖ₑ) + ((‖u x‖ₑ ^ 2 * ‖(b - w : D.L2) x‖ₑ
        + (‖u x‖ₑ ^ 2 * ‖(u - w : D.L2) x‖ₑ + 2 * (‖w x‖ₑ ^ 2 * ‖(u - w : D.L2) x‖ₑ)))
          + (‖(P - Q : S2 D) x‖ₑ * ‖u x‖ₑ + ‖Q x‖ₑ * ‖(u - w : D.L2) x‖ₑ))) ∂D.vol := by
    refine lintegral_mono_ae ?_
    filter_upwards [Lp.coeFn_sub u w, Lp.coeFn_sub b w, Lp.coeFn_sub P Q] with x e1 e2 e3
    refine (fxI_sub_le h u b w P Q x).trans (le_of_eq ?_)
    rw [e1, e2, e3, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]; ring
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  gcongr
  have m1 : AEMeasurable (fun x => ‖(u - w : D.L2) x‖ₑ * ‖u x‖ₑ) D.vol := muw.mul mu
  have m2 : AEMeasurable (fun x => ‖(u - w : D.L2) x‖ₑ * ‖u x‖ₑ + ‖(u - w : D.L2) x‖ₑ * ‖w x‖ₑ) D.vol :=
    m1.add (muw.mul mw)
  have m3 : AEMeasurable (fun x => ‖u x‖ₑ ^ 2 * ‖(b - w : D.L2) x‖ₑ) D.vol := (mu.pow_const 2).mul mbw
  have m4 : AEMeasurable (fun x => ‖u x‖ₑ ^ 2 * ‖(u - w : D.L2) x‖ₑ) D.vol := (mu.pow_const 2).mul muw
  have m5 : AEMeasurable (fun x => ‖u x‖ₑ ^ 2 * ‖(b - w : D.L2) x‖ₑ + (‖u x‖ₑ ^ 2 * ‖(u - w : D.L2) x‖ₑ
      + 2 * (‖w x‖ₑ ^ 2 * ‖(u - w : D.L2) x‖ₑ))) D.vol :=
    m3.add (m4.add (((mw.pow_const 2).mul muw).const_mul 2))
  have m6 : AEMeasurable (fun x => ‖(P - Q : S2 D) x‖ₑ * ‖u x‖ₑ) D.vol := mPQ.mul mu
  rw [lintegral_add_left' m2, lintegral_add_left' m1, lintegral_add_left' m5, lintegral_add_left' m3,
    lintegral_add_left' m4, lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' m6]
  have a1 := int_mul_le muw mu (int_two (u - w)) (int_two u)
  have a2 := int_mul_le muw mw (int_two (u - w)) (int_two w)
  have a3 := int_mul_le (mu.pow_const 2) mbw (int_four u) (int_two (b - w))
  have a4 := int_mul_le (mu.pow_const 2) muw (int_four u) (int_two (u - w))
  have a5 := int_mul_le (mw.pow_const 2) muw (int_four w) (int_two (u - w))
  have a6 := int_mul_le mPQ mu (int_twoS (P - Q)) (int_two u)
  have a7 := int_mul_le mQ muw (int_twoS Q) (int_two (u - w))
  refine (add_le_add (add_le_add a1 a2) (add_le_add (add_le_add a3 (add_le_add a4 (mul_le_mul_right a5 2)))
    (add_le_add a6 a7))).trans (le_of_eq ?_)
  ring

end NoFeller.Lim
