-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Chart

@[expose] public section

/-!
# The supremum and the `L⁴` norm on `ℝ³`, treated together

The regularity theorem for mild solutions uses four properties of a norm: it is monotone,
subadditive, invariant under translations, and obeys Minkowski's integral inequality.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The properties of a norm on nonnegative functions that the regularity theorem uses. -/
structure IsNorm (NN : (E3 → ℝ≥0∞) → ℝ≥0∞) : Prop where
  mono : ∀ {ff gg : E3 → ℝ≥0∞}, (∀ x, ff x ≤ gg x) → NN ff ≤ NN gg
  add : ∀ {ff gg : E3 → ℝ≥0∞}, Measurable ff → Measurable gg →
    NN (fun x => ff x + gg x) ≤ NN ff + NN gg
  shift : ∀ (ff : E3 → ℝ≥0∞) (cc : E3), NN (fun x => ff (x - cc)) = NN ff
  smul : ∀ (aa : ℝ≥0∞) {ff : E3 → ℝ≥0∞}, Measurable ff → NN (fun x => aa * ff x) = aa * NN ff
  mink : ∀ {Om : Type} [MeasurableSpace Om] (mu : Measure Om) [SFinite mu]
    (FF : Om → E3 → ℝ≥0∞) (bb : Om → ℝ≥0∞), Measurable (Function.uncurry FF) → Measurable bb →
    (∀ om, NN (FF om) ≤ bb om) → NN (fun x => ∫⁻ om, FF om x ∂mu) ≤ ∫⁻ om, bb om ∂mu
  /-- Fatou's lemma. -/
  fatou : ∀ (FF : ℕ → E3 → ℝ≥0∞) (gg : E3 → ℝ≥0∞) (bb : ℝ≥0∞), (∀ nn, Measurable (FF nn)) →
    (∀ nn, NN (FF nn) ≤ bb) → (∀ x, Tendsto (fun nn => FF nn x) atTop (𝓝 (gg x))) → NN gg ≤ bb

/-- The supremum. -/
noncomputable def supN (ff : E3 → ℝ≥0∞) : ℝ≥0∞ := ⨆ x, ff x

/-- The norm of `L^p`. -/
noncomputable def lpN (pp : ℝ) (ff : E3 → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ x, ff x ^ pp) ^ (1 / pp)

/-- The norm of `L⁴`. -/
noncomputable abbrev fourN (ff : E3 → ℝ≥0∞) : ℝ≥0∞ := lpN 4 ff

/-- The norm of `L²`. -/
noncomputable abbrev twoN (ff : E3 → ℝ≥0∞) : ℝ≥0∞ := lpN 2 ff

theorem isNorm_sup : IsNorm supN where
  mono h := iSup_mono h
  add _ _ := iSup_le fun x => add_le_add (le_iSup _ x) (le_iSup _ x)
  shift ff cc := (Equiv.subRight cc).iSup_comp (g := ff)
  smul aa _ _ := by simp only [supN, ENNReal.mul_iSup]
  mink mu _ FF bb _ _ h := iSup_le fun x => lintegral_mono fun om => (le_iSup (FF om) x).trans (h om)
  fatou FF gg bb _ hb ht := iSup_le fun x =>
    le_of_tendsto (ht x) (Eventually.of_forall fun nn => (le_iSup (FF nn) x).trans (hb nn))

theorem lpN_pow {pp : ℝ} (hp : 0 < pp) (ff : E3 → ℝ≥0∞) : lpN pp ff ^ pp = ∫⁻ x, ff x ^ pp := by
  rw [lpN, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

theorem lpN_le_iff {pp : ℝ} (hp : 0 < pp) {ff : E3 → ℝ≥0∞} {bb : ℝ≥0∞} :
    lpN pp ff ≤ bb ↔ ∫⁻ x, ff x ^ pp ≤ bb ^ pp := by
  rw [← lpN_pow hp, ENNReal.rpow_le_rpow_iff hp]

theorem rpow_split {pp : ℝ} (hp : 1 < pp) (aa : ℝ≥0∞) : aa ^ pp = aa * aa ^ (pp - 1) := by
  conv_lhs => rw [show pp = 1 + (pp - 1) by ring]
  rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]

theorem lp_mink {pp : ℝ} (hp : 1 < pp) {Om : Type} [MeasurableSpace Om] (mu : Measure Om) [SFinite mu]
    (FF : Om → E3 → ℝ≥0∞) (bb : Om → ℝ≥0∞) (hF : Measurable (Function.uncurry FF))
    (h : ∀ om, lpN pp (FF om) ≤ bb om) :
    lpN pp (fun x => ∫⁻ om, FF om x ∂mu) ≤ ∫⁻ om, bb om ∂mu := by
  have p0 : 0 < pp := by linarith
  set HH : E3 → ℝ≥0∞ := fun x => ∫⁻ om, FF om x ∂mu with hH
  have mH : Measurable HH := hF.lintegral_prod_left'
  -- truncations
  let TT : ℕ → E3 → ℝ≥0∞ := fun nn => (Metric.ball (0 : E3) nn).indicator fun x => min (HH x) nn
  have mT : ∀ nn, Measurable (TT nn) := fun nn =>
    (mH.min measurable_const).indicator measurableSet_ball
  have TH : ∀ nn x, TT nn x ≤ HH x := fun nn x => by
    by_cases hx : x ∈ Metric.ball (0 : E3) nn
    · simp only [TT, indicator_of_mem hx]; exact min_le_left _ _
    · simp only [TT, indicator_of_notMem hx]; exact zero_le
  have fin : ∀ nn, ∫⁻ x, TT nn x ^ pp < ∞ := fun nn => by
    calc ∫⁻ x, TT nn x ^ pp
        ≤ ∫⁻ x, (Metric.ball (0 : E3) nn).indicator (fun _ => (nn : ℝ≥0∞) ^ pp) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.ball (0 : E3) nn
          · simp only [TT, indicator_of_mem hx]
            exact ENNReal.rpow_le_rpow (min_le_right _ _) p0.le
          · simp only [TT, indicator_of_notMem hx]
            rw [ENNReal.zero_rpow_of_pos p0]
      _ = (nn : ℝ≥0∞) ^ pp * volume (Metric.ball (0 : E3) nn) := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg p0.le (by simp))
          measure_ball_lt_top
  have key : ∀ nn, lpN pp (TT nn) ≤ ∫⁻ om, bb om ∂mu := by
    intro nn
    have e1 : ∫⁻ x, TT nn x ^ pp ≤ (∫⁻ om, bb om ∂mu) * lpN pp (TT nn) ^ (pp - 1) := by
      calc ∫⁻ x, TT nn x ^ pp ≤ ∫⁻ x, HH x * TT nn x ^ (pp - 1) := by
            refine lintegral_mono fun x => ?_
            rw [rpow_split hp]
            gcongr; exact TH nn x
        _ = ∫⁻ x, ∫⁻ om, FF om x * TT nn x ^ (pp - 1) ∂mu := by
            refine lintegral_congr fun x => ?_
            exact (lintegral_mul_const _ (hF.comp measurable_prodMk_right)).symm
        _ = ∫⁻ om, (∫⁻ x, FF om x * TT nn x ^ (pp - 1)) ∂mu := by
            refine lintegral_lintegral_swap (f := fun x om => FF om x * TT nn x ^ (pp - 1)) ?_
            exact ((hF.comp measurable_swap).mul
              (((mT nn).comp measurable_fst).pow_const _)).aemeasurable
        _ ≤ ∫⁻ om, bb om * lpN pp (TT nn) ^ (pp - 1) ∂mu := by
            refine lintegral_mono fun om => ?_
            have hc : Real.HolderConjugate pp (pp / (pp - 1)) := Real.HolderConjugate.conjExponent hp
            refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc
              (hF.comp measurable_prodMk_left).aemeasurable
              ((mT nn).pow_const _).aemeasurable).trans ?_
            refine mul_le_mul' (h om) (le_of_eq ?_)
            rw [lpN, ← ENNReal.rpow_mul]
            have q : pp - 1 ≠ 0 := by linarith
            congr 1
            · refine lintegral_congr fun x => ?_
              rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ q]
            · field_simp
        _ = _ := lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (fin nn).ne))
    rcases eq_or_ne (lpN pp (TT nn)) 0 with h0 | h0
    · rw [h0]; exact zero_le
    have ht : lpN pp (TT nn) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (fin nn).ne
    rw [← lpN_pow p0, rpow_split hp] at e1
    exact (ENNReal.mul_le_mul_iff_left (by simp [h0, hp.le]) (by simp [ht, hp.le])).1 e1
  -- monotone convergence
  have mono : ∀ x, Monotone fun nn => TT nn x := fun x n1 n2 hn => by
    by_cases hx : x ∈ Metric.ball (0 : E3) n1
    · have hx' : x ∈ Metric.ball (0 : E3) n2 :=
        Metric.ball_subset_ball (by exact_mod_cast hn) hx
      simp only [TT, indicator_of_mem hx, indicator_of_mem hx']
      exact min_le_min le_rfl (by exact_mod_cast hn)
    · simp only [TT, indicator_of_notMem hx]; exact zero_le
  have lim : ∀ x, ⨆ nn, TT nn x = HH x := fun x => by
    refine le_antisymm (iSup_le fun nn => TH nn x) (le_of_forall_lt fun cc hc => ?_)
    obtain ⟨n1, h1⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
    obtain ⟨n2, h2⟩ := exists_nat_gt ‖x‖
    refine lt_of_lt_of_le ?_ (le_iSup (fun nn => TT nn x) (max n1 n2))
    have hx : x ∈ Metric.ball (0 : E3) (max n1 n2 : ℕ) := by
      rw [mem_ball_zero_iff]; exact h2.trans_le (by exact_mod_cast le_max_right n1 n2)
    simp only [TT, indicator_of_mem hx]
    exact lt_min hc (h1.trans_le (by exact_mod_cast le_max_left n1 n2))
  rw [lpN_le_iff p0]
  have e : ∀ x, HH x ^ pp = ⨆ nn, TT nn x ^ pp := fun x => by
    rw [← lim x]
    exact (ENNReal.orderIsoRpow pp p0).map_iSup _
  simp_rw [e]
  rw [lintegral_iSup (fun nn => (mT nn).pow_const _) fun n1 n2 hn x =>
    ENNReal.rpow_le_rpow (mono x hn) p0.le]
  exact iSup_le fun nn => (lpN_le_iff p0).1 (key nn)

theorem isNorm_lp {pp : ℝ} (hp : 1 < pp) : IsNorm (lpN pp) where
  mono h := ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) (by linarith))
    (by positivity)
  add hf hg := ENNReal.lintegral_Lp_add_le (p := pp) (μ := (volume : Measure E3))
      hf.aemeasurable hg.aemeasurable hp.le
  shift ff cc := by
    rw [lpN, lpN, lintegral_sub_right_eq_self (fun x => ff x ^ pp) cc]
  smul aa ff hf := by
    have p0 : 0 < pp := by linarith
    simp only [lpN]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ p0.le]
    rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel p0.ne', ENNReal.rpow_one]
  mink mu _ FF bb hF _ h := lp_mink hp mu FF bb hF h
  fatou FF gg bb mF hb ht := by
    have p0 : 0 < pp := by linarith
    rw [lpN_le_iff p0]
    have e : ∀ x, gg x ^ pp = liminf (fun nn => FF nn x ^ pp) atTop := fun x =>
      (((ENNReal.continuous_rpow_const (y := pp)).tendsto _).comp (ht x)).liminf_eq.symm
    simp_rw [e]
    refine (lintegral_liminf_le fun nn => (mF nn).pow_const _).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun nn => (lpN_le_iff p0).1 (hb nn))).trans ?_
    simp

theorem isNorm_four : IsNorm fourN := isNorm_lp (by norm_num)
theorem isNorm_two : IsNorm twoN := isNorm_lp (by norm_num)

end NoFeller.Ray
