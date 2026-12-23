-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.FinalEnergy
public import NoFeller.Stopped.LongBlock

@[expose] public section

/-!
# Section 6: summation over the geometric time blocks
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {b : ℝ}

/-- The conclusion of `long_block` for one background. -/
def BlockBound (f : E3 → E3) (a c : ℝ) (N : ℕ) (C T₀ b : ℝ) : Prop :=
  ∀ ε T h : ℝ, 0 < ε → ε ≤ h → h ≤ T → T ≤ T₀ →
      ∀ (w : ℝ → D.H) (ν : ℕ → ℝ → ℝ), w ε = 0 →
        AEStronglyMeasurable w (volume.restrict (Ioo ε h)) →
        (∀ n, AEMeasurable (ν n) (volume.restrict (Ioo ε h))) →
        ∫⁻ q in Ioo (max ε (T * Real.exp (-N))) h, den a q (w q) ≤ 1 →
        (∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) → ∀ q ∈ Icc ε h,
          D.pair (w q) (D.ext (rtest T n))
            = (∫ r in ε..q, flux F f b r (w r) (D.ext (rtest T n))) + ν n q) →
        ∫⁻ q in Ioo (max ε (T * Real.exp (-1))) h,
            ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * pot F f b q (w q)
          ≤ ENNReal.ofReal (c / (N + 1)) * (∫⁻ q in Ioo (max ε (T * Real.exp (-N))) h, den a q (w q))
            + ENNReal.ofReal (C * T ^ (-(1 / 2 + 2 * a))) * ((∫⁻ q in Ioo ε T, res2 F f b q)
              + ENNReal.ofReal T⁻¹
                * ∫⁻ q in Ioo ε h, ∑' n, ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2)

/-- The error of block `k`. -/
noncomputable def blockErr (f : E3 → E3) (a C b ε t h : ℝ) (ν : ℕ → ℕ → ℝ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * tk t k ^ (-(1 / 2 + 2 * a))) * ((∫⁻ q in Ioo ε (tk t k), res2 F f b q)
    + ENNReal.ofReal (tk t k)⁻¹
      * ∫⁻ q in Ioo ε (min h (tk t k)), ∑' n, ENNReal.ofReal (wgt n) * ‖ν k n q‖ₑ ^ 2)

theorem path_blocks {a c C T₀ : ℝ} {N : ℕ} (hLB : BlockBound F f a c N C T₀ b) (hc : 0 ≤ c)
    {ε t h : ℝ} (hε : 0 < ε) (hεh : ε ≤ h) (hht : h ≤ t) (ht : t ≤ T₀) {w : ℝ → D.H}
    (hw0 : w ε = 0) (hwm : AEStronglyMeasurable w (volume.restrict (Ioo ε h)))
    (hA : ∫⁻ q in Ioo ε h, den a q (w q) ≤ 1) {ν : ℕ → ℕ → ℝ → ℝ}
    (hν : ∀ k n, AEMeasurable (ν k n) (volume.restrict (Ioo ε h)))
    (heq : ∀ k n, tsupport (rtest (tk t k) n) ⊆ Metric.ball 0 (1 / 2) → ∀ q ∈ Icc ε h,
      D.pair (w q) (D.ext (rtest (tk t k) n))
        = (∫ r in ε..q, flux F f b r (w r) (D.ext (rtest (tk t k) n))) + ν k n q) :
    ∫⁻ q in Ioo ε h, ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * pot F f b q (w q)
      ≤ ENNReal.ofReal c * (∫⁻ q in Ioo ε h, den a q (w q)) + ∑' k, blockErr F f a C b ε t h ν k := by
  have ht0 : 0 < t := hε.trans_le (hεh.trans hht)
  have hdm : AEMeasurable (fun q => den a q (w q)) (volume.restrict (Ioo ε h)) :=
    (measurable_den (D := D) a).comp_aemeasurable
      ((measurable_id.aemeasurable (μ := volume.restrict (Ioo ε h))).prodMk hwm.aemeasurable)
  refine (lintegral_le_blocks hε hht _).trans ?_
  have hk : ∀ k, ∫⁻ q in Ioo (max ε (tk t k * Real.exp (-1))) (min h (tk t k)),
        ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * pot F f b q (w q)
      ≤ ENNReal.ofReal (c / (N + 1))
          * (∫⁻ q in Ioo (max ε (tk t k * Real.exp (-N))) (min h (tk t k)), den a q (w q))
        + blockErr F f a C b ε t h ν k := by
    intro k
    rcases le_or_gt ε (tk t k) with h1 | h1
    · have hsub : Ioo ε (min h (tk t k)) ⊆ Ioo ε h := Ioo_subset_Ioo_right (min_le_left _ _)
      refine hLB ε (tk t k) (min h (tk t k)) hε (le_min hεh h1) (min_le_right _ _)
        ((tk_le ht0 k).trans ht) w (ν k) hw0 (hwm.mono_set hsub)
        (fun n => (hν k n).mono_set hsub) ?_ ?_
      · exact (lintegral_mono_set (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))).trans hA
      · exact fun n hn q hq => heq k n hn q ⟨hq.1, hq.2.trans (min_le_left _ _)⟩
    · have he : Ioo (max ε (tk t k * Real.exp (-1))) (min h (tk t k)) = ∅ :=
        Ioo_eq_empty (not_lt.2 ((min_le_right _ _).trans (h1.le.trans (le_max_left _ _))))
      rw [he]; simp
  refine (ENNReal.tsum_le_tsum hk).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_right (blocks_overlap ht0 N hdm) _).trans (le_of_eq ?_)
  rw [← mul_assoc]
  congr 1
  have h2 : ((N : ℝ≥0∞) + 1) = ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- A density whose integral over `(ε, T)` is `O(T + T^p)`, with the weight `q^{-d}`. -/
theorem weighted_density {d p B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) {ε t : ℝ}
    (hε : 0 < ε) (hεt : ε ≤ t) (ht : t ≤ 1) {k : ℝ → ℝ≥0∞}
    (hk : ∀ T, ε ≤ T → T ≤ 1 → ∫⁻ q in Ioo ε T, k q ≤ ENNReal.ofReal (B * (T + T ^ p))) :
    ∫⁻ q in Ioo ε t, ENNReal.ofReal (q ^ (-d)) * k q
      ≤ ∑' j, ENNReal.ofReal (Real.exp d * B * (tk t j ^ (1 - d) + tk t j ^ (p - d))) := by
  have ht0 : 0 < t := hε.trans_le hεt
  refine (lintegral_le_blocks hε le_rfl _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  rcases le_or_gt ε (tk t j) with h1 | h1
  · have hT := tk_pos ht0 j
    have hT1 := (tk_le ht0 j).trans ht
    have h2 : ∀ q ∈ Ioo (max ε (tk t j * Real.exp (-1))) (min t (tk t j)),
        ENNReal.ofReal (q ^ (-d)) * k q ≤ ENNReal.ofReal (Real.exp d * tk t j ^ (-d)) * k q := by
      intro q hq
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h3 : tk t j * Real.exp (-1) ≤ q := (le_max_right _ _).trans hq.1.le
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)).trans (le_of_eq ?_)
      rw [Real.mul_rpow hT.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
      congr 2; ring
    refine (setLIntegral_mono' measurableSet_Ioo h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right ((lintegral_mono_set (Ioo_subset_Ioo (le_max_left _ _)
      (min_le_right _ _))).trans (hk _ h1 hT1)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add hT, Real.rpow_add hT, Real.rpow_one]
    ring
  · have he : Ioo (max ε (tk t j * Real.exp (-1))) (min t (tk t j)) = ∅ :=
      Ioo_eq_empty (not_lt.2 ((min_le_right _ _).trans (h1.le.trans (le_max_left _ _))))
    rw [he]; simp

/-- The sum of the block constants. -/
theorem tsum_blocks {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 < t →
      ∑' j, ENNReal.ofReal (B * (tk t j ^ x + tk t j ^ y)) ≤ ENNReal.ofReal (C * (t ^ x + t ^ y)) := by
  have h1 : ∀ z : ℝ, 0 < z → 0 < 1 - Real.exp (-z) := fun z hz => by
    have := Real.exp_lt_one_iff.2 (show -z < 0 by linarith)
    linarith
  refine ⟨B * (1 / (1 - Real.exp (-x)) + 1 / (1 - Real.exp (-y))),
    mul_nonneg hB (add_nonneg (one_div_nonneg.2 (h1 x hx).le) (one_div_nonneg.2 (h1 y hy).le)),
    fun t ht => ?_⟩
  have hpos : ∀ (j : ℕ) (z : ℝ), 0 ≤ tk t j ^ z := fun j z => Real.rpow_nonneg (tk_pos ht j).le _
  have hx' := Real.rpow_nonneg ht.le x
  have hy' := Real.rpow_nonneg ht.le y
  simp only [ENNReal.ofReal_mul hB, ENNReal.ofReal_add (hpos _ _) (hpos _ _)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_tk_rpow ht hx, tsum_tk_rpow ht hy,
    ← ENNReal.ofReal_add (div_nonneg hx' (h1 x hx).le) (div_nonneg hy' (h1 y hy).le),
    ← ENNReal.ofReal_mul hB, mul_assoc, ENNReal.ofReal_mul hB]
  rw [ENNReal.ofReal_mul hB]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have e1 : 0 ≤ 1 / (1 - Real.exp (-x)) := one_div_nonneg.2 (h1 x hx).le
  have e2 : 0 ≤ 1 / (1 - Real.exp (-y)) := one_div_nonneg.2 (h1 y hy).le
  rw [div_eq_mul_one_div (t ^ x), div_eq_mul_one_div (t ^ y)]
  nlinarith [mul_nonneg hx' e2, mul_nonneg hy' e1]

end NoFeller.Stp
