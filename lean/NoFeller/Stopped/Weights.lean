-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Section 6: weights in time and geometric time blocks
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- `∫_q^t d p^{-d-1} dp = q^{-d} - t^{-d}`. -/
theorem lintegral_weight {d q t : ℝ} (hd : 0 < d) (hq : 0 < q) (hqt : q ≤ t) :
    ∫⁻ p in Ioo q t, ENNReal.ofReal (d * p ^ (-d - 1)) = ENNReal.ofReal (q ^ (-d) - t ^ (-d)) := by
  have hpos : ∀ p ∈ uIcc q t, p ≠ 0 := fun p hp => by
    rw [uIcc_of_le hqt] at hp
    exact (hq.trans_le hp.1).ne'
  have hderiv : ∀ p ∈ uIcc q t, HasDerivAt (fun p : ℝ => -p ^ (-d)) (d * p ^ (-d - 1)) p := by
    intro p hp
    have h := (Real.hasDerivAt_rpow_const (p := -d) (Or.inl (hpos p hp))).neg
    convert h using 1
    ring
  have hcont : ContinuousOn (fun p : ℝ => d * p ^ (-d - 1)) (uIcc q t) := fun p hp =>
    (continuousAt_const.mul (Real.continuousAt_rpow_const p _ (Or.inl (hpos p hp)))).continuousWithinAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint : IntegrableOn (fun p : ℝ => d * p ^ (-d - 1)) (Ioc q t) := by
    have := hcont.intervalIntegrable (μ := volume)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hqt] at this
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint,
    ← intervalIntegral.integral_of_le hqt, h1]
  · congr 1; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    exact mul_nonneg hd.le (Real.rpow_nonneg (hq.trans hp.1).le _)

/-- The weight `q^{-d}` as a mixture of terminal times: an atom at `t` and the density `d p^{-d-1}`. -/
theorem weight_identity {d t ε h : ℝ} (hd : 0 < d) (hε : 0 < ε) (hh : h ≤ t) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo ε h))) :
    ENNReal.ofReal (t ^ (-d)) * (∫⁻ q in Ioo ε h, f q)
        + ∫⁻ p in Ioo ε t, ENNReal.ofReal (d * p ^ (-d - 1)) * ∫⁻ q in Ioo ε (min h p), f q
      = ∫⁻ q in Ioo ε h, ENNReal.ofReal (q ^ (-d)) * f q := by
  have hw : Measurable fun p : ℝ => ENNReal.ofReal (d * p ^ (-d - 1)) := by fun_prop
  have h1 : ∀ p : ℝ, ENNReal.ofReal (d * p ^ (-d - 1)) * ∫⁻ q in Ioo ε (min h p), f q
      = ∫⁻ q in Ioo ε h, ENNReal.ofReal (d * p ^ (-d - 1)) * (Iio p).indicator f q := by
    intro p
    have hs : Ioo ε (min h p) = Iio p ∩ Ioo ε h := by
      ext x; simp only [mem_Ioo, mem_inter_iff, mem_Iio, lt_min_iff]; tauto
    rw [lintegral_const_mul'' _ (hf.indicator measurableSet_Iio), lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hs]
  have hjoint : AEMeasurable (Function.uncurry fun p q : ℝ =>
      ENNReal.ofReal (d * p ^ (-d - 1)) * (Iio p).indicator f q)
      ((volume.restrict (Ioo ε t)).prod (volume.restrict (Ioo ε h))) := by
    have e : (Function.uncurry fun p q : ℝ => ENNReal.ofReal (d * p ^ (-d - 1)) * (Iio p).indicator f q)
        = fun z : ℝ × ℝ => ENNReal.ofReal (d * z.1 ^ (-d - 1))
          * {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z => f z.2) z := by
      funext ⟨p, q⟩
      by_cases hqp : q < p <;> simp [Function.uncurry, indicator, hqp]
    rw [e]
    exact (hw.comp measurable_fst).aemeasurable.mul
      ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
        (measurableSet_lt measurable_snd measurable_fst))
  have h2 : ∫⁻ p in Ioo ε t, ENNReal.ofReal (d * p ^ (-d - 1)) * ∫⁻ q in Ioo ε (min h p), f q
      = ∫⁻ q in Ioo ε h, ENNReal.ofReal (q ^ (-d) - t ^ (-d)) * f q := by
    simp only [h1]
    rw [lintegral_lintegral_swap hjoint]
    refine setLIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    have h3 : ∀ p : ℝ, ENNReal.ofReal (d * p ^ (-d - 1)) * (Iio p).indicator f q
        = (Ioi q).indicator (fun p => ENNReal.ofReal (d * p ^ (-d - 1)) * f q) p := by
      intro p
      by_cases hqp : q < p <;> simp [indicator, hqp]
    simp only [h3]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      lintegral_mul_const _ hw]
    have hs : Ioi q ∩ Ioo ε t = Ioo q t := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hq.1.trans h.1, h.2⟩⟩
    rw [hs, lintegral_weight hd (hε.trans hq.1) (hq.2.le.trans hh)]
  rw [h2, ← lintegral_const_mul'' _ hf, ← lintegral_add_left' (hf.const_mul _)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
  have hq0 := hε.trans hq.1
  have ht0 := hq0.trans_le (hq.2.le.trans hh)
  have h4 : t ^ (-d) ≤ q ^ (-d) := Real.rpow_le_rpow_of_nonpos hq0 (hq.2.le.trans hh) (by linarith)
  rw [← add_mul, ← ENNReal.ofReal_add (Real.rpow_nonneg ht0.le _) (sub_nonneg.2 h4)]
  congr 2; ring

/-- The time `t e^{-k}`. -/
noncomputable def tk (t : ℝ) (k : ℕ) : ℝ := t * Real.exp (-k)

theorem tk_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < tk t k := mul_pos ht (Real.exp_pos _)

theorem tk_le {t : ℝ} (ht : 0 < t) (k : ℕ) : tk t k ≤ t :=
  mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.2 (by simp))

/-- The short blocks cover `(ε, h)` up to a null set. -/
theorem lintegral_le_blocks {t ε h : ℝ} (hε : 0 < ε) (hh : h ≤ t) (f : ℝ → ℝ≥0∞) :
    ∫⁻ q in Ioo ε h, f q
      ≤ ∑' k, ∫⁻ q in Ioo (max ε (tk t k * Real.exp (-1))) (min h (tk t k)), f q := by
  refine le_trans ?_ (lintegral_iUnion_le _ _)
  refine lintegral_mono_set' ?_
  have hnull : ∀ᵐ q : ℝ, ∀ k, q ≠ tk t k := ae_all_iff.2 fun k => Measure.ae_ne volume _
  filter_upwards [hnull] with q hq hqI
  have hq0 : 0 < q := hε.trans hqI.1
  have hqt : q < t := hqI.2.trans_le hh
  have ht : 0 < t := hq0.trans hqt
  have hx0 : 0 ≤ Real.log (t / q) := Real.log_nonneg ((one_le_div hq0).2 hqt.le)
  set k := ⌊Real.log (t / q)⌋₊ with hk
  have h1 : (k : ℝ) ≤ Real.log (t / q) := Nat.floor_le hx0
  have h2 : Real.log (t / q) < k + 1 := Nat.lt_floor_add_one _
  have hlog : Real.exp (Real.log (t / q)) = t / q := Real.exp_log (div_pos ht hq0)
  have h3 : q ≤ tk t k := by
    have := Real.exp_le_exp.2 h1
    rw [hlog, le_div_iff₀ hq0] at this
    rw [tk, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have h4 : tk t k * Real.exp (-1) < q := by
    have := Real.exp_lt_exp.2 h2
    rw [hlog, div_lt_iff₀ hq0, Real.exp_add] at this
    rw [tk, Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div,
      div_lt_iff₀ (by positivity)]
    linarith
  exact mem_iUnion.2 ⟨k, max_lt hqI.1 h4, lt_min hqI.2 (lt_of_le_of_ne h3 (hq k))⟩

/-- The long blocks overlap at most `N + 1` times. -/
theorem blocks_overlap {t ε h : ℝ} (ht : 0 < t) (N : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo ε h))) :
    ∑' k, ∫⁻ q in Ioo (max ε (tk t k * Real.exp (-N))) (min h (tk t k)), f q
      ≤ (N + 1) * ∫⁻ q in Ioo ε h, f q := by
  set A : ℕ → Set ℝ := fun k => Ioo (tk t k * Real.exp (-N)) (tk t k) with hA
  have h1 : ∀ k, ∫⁻ q in Ioo (max ε (tk t k * Real.exp (-N))) (min h (tk t k)), f q
      = ∫⁻ q in Ioo ε h, (A k).indicator f q := by
    intro k
    have hs : Ioo (max ε (tk t k * Real.exp (-N))) (min h (tk t k)) = A k ∩ Ioo ε h := by
      ext x; simp only [hA, mem_Ioo, mem_inter_iff, max_lt_iff, lt_min_iff]; tauto
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, hs]
  simp only [h1]
  rw [← lintegral_tsum fun k => hf.indicator measurableSet_Ioo, ← lintegral_const_mul'' _ hf]
  refine lintegral_mono fun q => ?_
  have h2 : ∀ k, (A k).indicator f q = (A k).indicator 1 q * f q := by
    intro k
    by_cases hq : q ∈ A k <;> simp [hq]
  change ∑' k, (A k).indicator f q ≤ _
  rw [tsum_congr h2, ENNReal.tsum_mul_right]
  gcongr
  by_cases hex : ∃ k, q ∈ A k
  · classical
    set k₀ := Nat.find hex with hk₀
    have hk0 : q ∈ A k₀ := Nat.find_spec hex
    have h3 : ∀ k, k ∉ Finset.Ico k₀ (k₀ + N) → (A k).indicator (1 : ℝ → ℝ≥0∞) q = 0 := by
      intro k hk
      refine indicator_of_notMem (fun hq => hk ?_) _
      refine Finset.mem_Ico.2 ⟨Nat.find_min' hex hq, ?_⟩
      have h4 : tk t k₀ * Real.exp (-N) < tk t k := hk0.1.trans hq.2
      rw [tk, tk, mul_assoc, ← Real.exp_add] at h4
      have h5 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left h4 ht.le)
      have h6 : (k : ℝ) < k₀ + N := by linarith
      exact_mod_cast h6
    rw [tsum_eq_sum h3]
    calc ∑ k ∈ Finset.Ico k₀ (k₀ + N), (A k).indicator (1 : ℝ → ℝ≥0∞) q
        ≤ ∑ _k ∈ Finset.Ico k₀ (k₀ + N), 1 :=
          Finset.sum_le_sum fun k _ => indicator_le_self' (fun _ _ => zero_le) _
      _ = N := by simp
      _ ≤ N + 1 := le_self_add
  · push Not at hex
    simp only [indicator_of_notMem (hex _), tsum_zero]
    exact zero_le

/-- The geometric series of the powers of `t e^{-k}`. -/
theorem tsum_tk_rpow {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∑' k, ENNReal.ofReal (tk t k ^ p) = ENNReal.ofReal (t ^ p / (1 - Real.exp (-p))) := by
  have h1 : ∀ k : ℕ, tk t k ^ p = t ^ p * Real.exp (-p) ^ k := by
    intro k
    rw [tk, Real.mul_rpow ht.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_nat_mul]
    ring_nf
  have hlt : Real.exp (-p) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos (-p)).le hlt).mul_left (t ^ p)
  simp only [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq,
    div_eq_mul_inv]

end NoFeller.Stp
