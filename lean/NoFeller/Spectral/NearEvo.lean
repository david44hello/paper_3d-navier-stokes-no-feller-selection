-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Evolution
public import Mathlib.Analysis.Convolution
import Mathlib

@[expose] public section

/-!
# Approximate solutions are close to the evolution in `L¹` of time
-/

namespace NoFeller.Spectral

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution

/-- The singular Gronwall inequality in `L¹` of time. -/
theorem gronwall_L1 {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C) {W e : ℝ → ℝ} (hW : ContinuousOn W (Icc a b)) (he : ContinuousOn e (Icc a b))
    (hW0 : ∀ t ∈ Icc a b, 0 ≤ W t) (he0 : ∀ t ∈ Icc a b, 0 ≤ e t)
    (h : ∀ t ∈ Icc a b, W t ≤ ∫ s in Ioo a t, C * (t - s) ^ (-(1 / 2) : ℝ) * (W s + e s)) :
    ∫ t in Ioo a b, W t ≤ Real.exp (vRate C * (b - a)) * ∫ t in Ioo a b, e t := by
  have hκ := vRate_pos hC
  set κ := vRate C with hκd
  set w : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun h => C * (Real.exp (-(κ * h)) * h ^ (-(1 / 2) : ℝ)) with hw
  set q : ℝ → ℝ := (Ioo a b).indicator fun s => Real.exp (-(κ * (s - a))) * (W s + e s) with hq
  have hexpc : Continuous fun s : ℝ => Real.exp (-(κ * (s - a))) := by fun_prop
  have hiW : IntegrableOn (fun s => Real.exp (-(κ * (s - a))) * W s) (Ioo a b) :=
    ((hexpc.continuousOn.mul hW).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hie : IntegrableOn (fun s => Real.exp (-(κ * (s - a))) * e s) (Ioo a b) :=
    ((hexpc.continuousOn.mul he).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hwi : Integrable w := (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_weight hC)
  have hqi : Integrable q := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ((hiW.add hie).congr (Eventually.of_forall fun s => ?_))
    simp only [Pi.add_apply]; ring
  have hw0 : ∀ x, 0 ≤ w x := fun x => indicator_nonneg (fun x hx => weight_nonneg hC (le_of_lt hx)) x
  have hq0 : ∀ x, 0 ≤ q x := fun x => indicator_nonneg (fun s hs => mul_nonneg (Real.exp_pos _).le
    (add_nonneg (hW0 s (Ioo_subset_Icc_self hs)) (he0 s (Ioo_subset_Icc_self hs)))) x
  set c : ℝ → ℝ := w ⋆[lsmul ℝ ℝ, volume] q with hc
  have hci : Integrable c := hwi.integrable_convolution (lsmul ℝ ℝ) hqi
  have hc0 : ∀ x, 0 ≤ c x := fun x => integral_nonneg fun t => mul_nonneg (hw0 _) (hq0 _)
  have hcI : ∫ x, c x = (1 / 2) * ∫ x, q x := by
    rw [hc, integral_convolution (lsmul ℝ ℝ) hwi hqi, hw, integral_indicator measurableSet_Ioi, integral_weight hC]; rfl
  have hceq : ∀ t ∈ Ioo a b, Real.exp (-(κ * (t - a))) * W t ≤ c t := fun t ht => by
    have e1 : c t = ∫ r in Ioo 0 (t - a), w r * q (t - r) := by
      change ∫ r, w r * q (t - r) = _
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
      by_cases h1 : 0 < r
      · have : t - r ∉ Ioo a b := fun h2 => hr ⟨h1, by linarith [h2.1]⟩
        rw [hq, indicator_of_notMem this, mul_zero]
      · rw [hw, indicator_of_notMem (by simpa using h1), zero_mul]
    have e2 : ∫ s in Ioo a t, Real.exp (-(κ * (t - a))) * (C * (t - s) ^ (-(1 / 2) : ℝ) * (W s + e s)) = c t := by
      rw [e1, setIntegral_reflect ht.1.le]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have h1 : t - r ∈ Ioo a b := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
      have h2 : r ∈ Ioi (0 : ℝ) := hr.1
      simp only [hw, hq]
      rw [indicator_of_mem h2, indicator_of_mem h1, sub_sub_cancel,
        show -(κ * (t - a)) = -(κ * r) + -(κ * (t - r - a)) by ring, Real.exp_add]; ring
    rw [← e2, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h t (Ioo_subset_Icc_self ht)) (Real.exp_pos _).le
  set X := ∫ s in Ioo a b, Real.exp (-(κ * (s - a))) * W s with hX
  set Y := ∫ s in Ioo a b, Real.exp (-(κ * (s - a))) * e s with hY
  have hqI : ∫ x, q x = X + Y := by
    rw [hq, integral_indicator measurableSet_Ioo, hX, hY, ← integral_add hiW hie]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)
  have h1 : X ≤ (1 / 2) * (X + Y) := by
    rw [← hqI, ← hcI]
    exact (setIntegral_mono_on hiW hci.integrableOn measurableSet_Ioo hceq).trans
      (setIntegral_le_integral hci (Eventually.of_forall hc0))
  have h2 : X ≤ Y := by linarith
  have h3 : Y ≤ ∫ t in Ioo a b, e t := by
    refine setIntegral_mono_on hie (he.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun s hs => ?_
    exact mul_le_of_le_one_left (he0 s (Ioo_subset_Icc_self hs)) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ.le (by linarith [hs.1]))))
  have h4 : ∫ t in Ioo a b, W t ≤ Real.exp (κ * (b - a)) * X := by
    rw [hX, ← integral_const_mul]
    refine setIntegral_mono_on (hW.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hiW.const_mul _) measurableSet_Ioo fun s hs => ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (hW0 s (Ioo_subset_Icc_self hs)) (Real.one_le_exp ?_)
    have := mul_nonneg hκ.le (show 0 ≤ b - s by linarith [hs.2]); linarith
  exact h4.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : FreeSys H T} {A : ℝ → H →L[ℝ] T} {a : ℝ}

/-- An approximate solution is close to the evolution of its initial value. -/
theorem Good.near_evo (hA : F.Good A a) {σ τ : ℝ} (hστ : σ ≤ τ) {f : ℝ → H} {E : ℝ → T} (hE : ContinuousOn E (Icc σ τ))
    (hf : F.Mild (fun r => A r (f r) + E r) σ τ f) :
    ∫ t in Ioo σ τ, ‖f t - F.evo A σ t (f σ)‖ ≤ Real.exp (vRate (F.C * a) * (τ - σ)) * (a⁻¹ * ∫ t in Ioo σ τ, ‖E t‖) := by
  have hAf := hA.continuousOn_source hf.cont
  have hev := hA.mild_evo σ (f σ) hστ
  have hw := hf.sub hev (hAf.add hE) (hA.continuousOn_source hev.cont)
  set w : ℝ → H := fun t => f t - F.evo A σ t (f σ) with hwd
  have hwc : ContinuousOn w (Icc σ τ) := hw.cont
  have hw0 : w σ = 0 := by rw [hwd]; simp only [hA.evo_self, sub_self]
  rw [← integral_const_mul]
  refine gronwall_L1 (e := fun t => a⁻¹ * ‖E t‖) hστ hA.rate_pos hwc.norm (hE.norm.const_mul _) (fun _ _ => norm_nonneg _)
    (fun _ _ => mul_nonneg (inv_nonneg.2 hA.pos.le) (norm_nonneg _)) fun t ht => ?_
  have h1 := hw.eq t ht
  change w t = F.S (t - σ) (w σ) - _ at h1
  rw [hw0, map_zero, zero_sub] at h1
  change ‖w t‖ ≤ ∫ s in Ioo σ t, F.C * a * (t - s) ^ (-(1 / 2) : ℝ) * (‖w s‖ + a⁻¹ * ‖E s‖)
  rw [h1, norm_neg]
  have hmono : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc_right ht.2
  have hM : ContinuousOn (fun s => ‖w s‖ + a⁻¹ * ‖E s‖) (Icc σ t) := (hwc.norm.add (hE.norm.const_mul _)).mono hmono
  obtain ⟨M, hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  refine norm_integral_le_of_norm_le ?_ ?_
  · refine Integrable.mono' ((integrableOn_sing ht.1 (F.C * a)).mul_const M) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioo
      have hts : 0 < t - s := sub_pos.2 hs.2
      have h2 : ContinuousAt (fun s : ℝ => F.C * a * (t - s) ^ (-(1 / 2) : ℝ)) s :=
        continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hts.ne'))
      exact h2.continuousWithinAt.mul ((hM s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h3 : 0 ≤ F.C * a * (t - s) ^ (-(1 / 2) : ℝ) := mul_nonneg hA.rate_pos.le (Real.rpow_nonneg (sub_nonneg.2 hs.2.le) _)
      rw [norm_mul, Real.norm_of_nonneg h3]
      exact mul_le_mul_of_nonneg_left (hM' s (Ioo_subset_Icc_self hs)) h3
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have e1 : A s (f s) + E s - A s (F.evo A σ s (f σ)) = A s (w s) + E s := by rw [hwd]; simp only [map_sub]; abel
    rw [e1]
    have h4 : ‖A s (w s) + E s‖ ≤ a * (‖w s‖ + a⁻¹ * ‖E s‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [mul_add, mul_inv_cancel_left₀ hA.pos.ne']
      exact add_le_add (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA.bound s) (norm_nonneg _))) le_rfl
    calc _ ≤ F.C * (t - s) ^ (-(1 / 2) : ℝ) * (a * (‖w s‖ + a⁻¹ * ‖E s‖)) :=
          ((F.K _).le_opNorm _).trans (mul_le_mul (F.K_norm _) h4 (norm_nonneg _) (F.K_rpow_nonneg _))
      _ = _ := by ring

end FreeSys

end NoFeller.Spectral
