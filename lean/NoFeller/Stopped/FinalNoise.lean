-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.FinalSum

@[expose] public section

/-!
# Section 6: the expected noise in one time block
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {D : Dom} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {u : ℝ≥0 → Ω → D.H} {ε S : ℝ≥0}

/-- The expected integral of a density with bounded expectation. -/
theorem expect_timeLInt_le [SFinite P] {gg : ℝ≥0 → Ω → ℝ≥0∞} (hg : Measurable (Function.uncurry gg))
    {K : ℝ} (hK : 0 ≤ K) (hgK : ∀ r ≤ S, ∫⁻ ω, gg r ω ∂P ≤ ENNReal.ofReal K) {s : ℝ≥0} (hs : s ≤ S) :
    ∫⁻ ω, timeLInt s (fun r => gg r ω) ∂P ≤ ENNReal.ofReal (K * s) := by
  have h3 : ∫⁻ ω, timeLInt s (fun r => gg r ω) ∂P
      = ∫⁻ r in Icc (0 : ℝ) s, ∫⁻ ω, gg r.toNNReal ω ∂P := by
    refine lintegral_lintegral_swap (f := fun ω (r : ℝ) => gg r.toNNReal ω) ?_
    exact (hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      measurable_fst)).aemeasurable
  rw [h3]
  have h4 : ∫⁻ r in Icc (0 : ℝ) s, ∫⁻ ω, gg r.toNNReal ω ∂P ≤ ∫⁻ _r in Icc (0 : ℝ) s, ENNReal.ofReal K := by
    refine setLIntegral_mono measurable_const fun r hr => ?_
    exact hgK _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs)
  refine h4.trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hK]

open Classical in
/-- The noise in block `k`, tested with the rescaled test `n`; zero when that test does not fit into the
ball of radius `1/2`. -/
noncomputable def nuk (nz : (E3 → E3) → ℝ≥0 → Ω → ℝ) (D : Dom) (ε : ℝ≥0) (t : ℝ) (k n : ℕ) (ω : Ω)
    (q : ℝ) : ℝ :=
  if tsupport (rtest (tk t k) n) ⊆ Metric.ball 0 (1 / 2) then
    nz (D.ext (rtest (tk t k) n)) (q - ε).toNNReal ω else 0

variable {nz : (E3 → E3) → ℝ≥0 → Ω → ℝ} {t : ℝ}

theorem nuk_measurable (ht : 0 < t)
    (hnm : ∀ φ, D.IsSolTest φ → Measurable fun p : ℝ≥0 × Ω => nz φ p.1 p.2) (k n : ℕ) :
    Measurable fun p : ℝ × Ω => nuk nz D ε t k n p.2 p.1 := by
  unfold nuk
  by_cases h : tsupport (rtest (tk t k) n) ⊆ Metric.ball 0 (1 / 2)
  · simp only [if_pos h]
    exact Measurable.comp (g := fun p : ℝ≥0 × Ω => nz (D.ext (rtest (tk t k) n)) p.1 p.2)
      (f := fun p : ℝ × Ω => ((p.1 - ε).toNNReal, p.2))
      (hnm _ (rtest_solTest (tk_pos ht k) h))
      ((measurable_real_toNNReal.comp (measurable_fst.sub_const _)).prodMk measurable_snd)
  · simp only [if_neg h]; exact measurable_const

/-- The weighted sum over the tests is jointly measurable. -/
theorem nuk_sum_measurable (ht : 0 < t)
    (hnm : ∀ φ, D.IsSolTest φ → Measurable fun p : ℝ≥0 × Ω => nz φ p.1 p.2) (k : ℕ) :
    Measurable fun p : ℝ × Ω =>
      ∑' n, ENNReal.ofReal (wgt n) * ‖nuk nz D ε t k n p.2 p.1‖ₑ ^ 2 :=
  Measurable.ennreal_tsum fun n => ((nuk_measurable ht hnm k n).enorm.pow_const 2).const_mul _

theorem expect_noise_block [SFinite P] (ht : 0 < t) (htS : t ≤ ε + S)
    (hnm : ∀ φ, D.IsSolTest φ → Measurable fun p : ℝ≥0 × Ω => nz φ p.1 p.2)
    {gg : ℝ≥0 → Ω → ℝ≥0∞} (hg : Measurable (Function.uncurry gg))
    {K : ℝ} (hK : 0 ≤ K) (hgK : ∀ r ≤ S, ∫⁻ ω, gg r ω ∂P ≤ ENNReal.ofReal K)
    (hn2 : ∀ φ, D.IsSolTest φ → ∀ s, ∫⁻ ω, ‖nz φ s ω‖ₑ ^ 2 ∂P
      ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ∫⁻ ω, timeLInt s (fun r => gg r ω) ∂P) (k : ℕ) :
    ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (tk t k), ∑' n, ENNReal.ofReal (wgt n)
      * ‖nuk nz D ε t k n ω q‖ₑ ^ 2) ∂P ≤ ENNReal.ofReal (2 * K * tk t k ^ 2) := by
  have hT := tk_pos ht k
  have hTt := tk_le ht k
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  rw [lintegral_lintegral_swap (f := fun ω (q : ℝ) => ∑' n, ENNReal.ofReal (wgt n)
    * ‖nuk nz D ε t k n ω q‖ₑ ^ 2) (((nuk_sum_measurable ht hnm k).comp measurable_swap).aemeasurable)]
  have h1 : ∀ q ∈ Ioo (ε : ℝ) (tk t k), ∫⁻ ω, ∑' n, ENNReal.ofReal (wgt n)
      * ‖nuk nz D ε t k n ω q‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (2 * K * tk t k) := by
    intro q hq
    have hqS : (q - ε).toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 (by linarith [hq.2])
    have hm : ∀ n, Measurable fun ω => ‖nuk nz D ε t k n ω q‖ₑ ^ 2 := fun n =>
      (Measurable.comp (g := fun p : ℝ × Ω => nuk nz D ε t k n p.2 p.1) (f := fun ω : Ω => (q, ω))
        (nuk_measurable ht hnm k n) measurable_prodMk_left).enorm.pow_const 2
    rw [lintegral_tsum fun n => ((hm n).const_mul _).aemeasurable]
    have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (wgt n) * ‖nuk nz D ε t k n ω q‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal (K * tk t k) * ENNReal.ofReal ((1 / 2) ^ n) := by
      intro n
      rw [lintegral_const_mul _ (hm n)]
      by_cases h : tsupport (rtest (tk t k) n) ⊆ Metric.ball 0 (1 / 2)
      · have h3 := hn2 _ (rtest_solTest hT h) (q - ε).toNNReal
        have h4 := expect_timeLInt_le hg hK hgK hqS
        have h5 : ENNReal.ofReal (K * ((q - ε).toNNReal : ℝ≥0)) ≤ ENNReal.ofReal (K * tk t k) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK)
          rw [Real.coe_toNNReal _ (by linarith [hq.1])]
          linarith [hq.2]
        simp only [nuk, if_pos h]
        calc _ ≤ ENNReal.ofReal (wgt n) * ((∫⁻ x, ‖D.ext (rtest (tk t k) n) x‖ₑ ^ 2 ∂D.vol)
              * ENNReal.ofReal (K * tk t k)) :=
              mul_le_mul_right (h3.trans (mul_le_mul_right (h4.trans h5) _)) _
          _ = (ENNReal.ofReal (wgt n) * ∫⁻ x, ‖D.ext (rtest (tk t k) n) x‖ₑ ^ 2 ∂D.vol)
              * ENNReal.ofReal (K * tk t k) := by rw [mul_assoc]
          _ ≤ ENNReal.ofReal ((1 / 2) ^ n) * ENNReal.ofReal (K * tk t k) :=
              mul_le_mul_left (rtest_norm hT n) _
          _ = _ := mul_comm _ _
      · simp [nuk, if_neg h]
    refine (ENNReal.tsum_le_tsum h2).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      summable_geometric_two, tsum_geometric_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (setLIntegral_mono measurable_const h1).trans ?_
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ 2 * K * tk t k := by positivity
  nlinarith

end NoFeller.Stp
