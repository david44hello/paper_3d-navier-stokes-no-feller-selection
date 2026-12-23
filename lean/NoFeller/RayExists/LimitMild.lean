-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.SteklovWeak

@[expose] public section

/-!
# The mild formula for almost every pair of times
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

theorem tendsto_inv_nat' : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- A property that holds almost everywhere holds at `x - a z` for almost every `z`. -/
theorem ae_affine {pp : E3 → Prop} (h : ∀ᵐ y, pp y) (xx : E3) {al : ℝ} (ha : al ≠ 0) :
    ∀ᵐ z : E3, pp (xx - al • z) := by
  have q1 : Measure.QuasiMeasurePreserving (fun z : E3 => al • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha
  have q2 : Measure.QuasiMeasurePreserving (fun z : E3 => xx - z) volume volume :=
    (Measure.measurePreserving_sub_left volume xx).quasiMeasurePreserving
  exact (Measure.QuasiMeasurePreserving.comp q2 q1).ae h

/-- The same for the parabolic change of variables. -/
theorem ae_parabolic {pp : ℝ × E3 → Prop} (h : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), pp p)
    (tt : ℝ) (xx : E3) (tau : ℝ) :
    ∀ᵐ q ∂(volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) : Measure (ℝ × E3)),
      pp (tt - q.1, xx - √q.1 • q.2) := by
  set NN := toMeasurable (volume.prod volume) {p | ¬ pp p} with hN
  have mN : MeasurableSet NN := measurableSet_toMeasurable _ _
  have nN : (volume.prod volume) NN = 0 := by rw [hN, measure_toMeasurable]; exact h
  have h1 : ∀ᵐ r : ℝ, volume (Prod.mk r ⁻¹' NN) = 0 := Measure.measure_ae_null_of_prod_null nN
  have h2 : ∀ᵐ c : ℝ, volume (Prod.mk (tt - c) ⁻¹' NN) = 0 :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) tt).quasiMeasurePreserving.ae h1
  have mg : Measurable fun q : ℝ × E3 => ((tt - q.1, xx - √q.1 • q.2) : ℝ × E3) := by fun_prop
  have key : (volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) : Measure (ℝ × E3))
      ((fun q : ℝ × E3 => ((tt - q.1, xx - √q.1 • q.2) : ℝ × E3)) ⁻¹' NN) = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.measure_prod_null (mg mN)]
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ioo] with c hc hc2
    have : ∀ᵐ y : E3, y ∉ Prod.mk (tt - c) ⁻¹' NN := by
      rw [ae_iff]; simp only [not_not]; exact hc
    have h3 := ae_affine this xx (Real.sqrt_pos.2 hc2.1).ne'
    rw [ae_iff] at h3
    simp only [not_not] at h3
    exact h3
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) key
  exact subset_toMeasurable _ _ hq

/-- The averages converge almost everywhere. -/
theorem STL.ae_stk {ff : ℝ → E3 → ℝ} (h : STL ff) {hn : ℕ → ℝ} (h0 : ∀ n, 0 < hn n)
    (hl : Tendsto hn atTop (𝓝 0)) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)),
      Tendsto (fun n => stk (hn n) ff p.1 p.2) atTop (𝓝 (ff p.1 p.2)) := by
  have hl' : Tendsto hn atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall h0⟩
  -- the slices in time are integrable for almost every x
  have h1 : ∀ᵐ x : E3, Integrable fun r => ff r x := by
    have h2 : ∀ N : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) (N + 1))), Integrable fun r => ff r x := by
      intro N
      have hi : Integrable (Function.uncurry ff) (volume.prod (volume.restrict (Metric.ball (0 : E3) (N + 1)))) := by
        refine ⟨h.meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ h.meas.enorm.aemeasurable]
        exact h.int _ (by positivity)
      exact hi.swap.prod_right_ae
    have h3 := ae_all_iff.2 fun N => (ae_restrict_iff' measurableSet_ball).1 (h2 N)
    filter_upwards [h3] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact hx N (by rw [mem_ball_zero_iff]; linarith)
  have h4 : ∀ᵐ x : E3, ∀ᵐ t : ℝ, Tendsto (fun n => stk (hn n) ff t x) atTop (𝓝 (ff t x)) := by
    filter_upwards [h1] with x hx
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hx.locallyIntegrable] with t ht
    have h5 := (ht 0).tendsto_slope_zero_right.comp hl'
    refine h5.congr fun n => ?_
    simp only [Function.comp, stk, smul_eq_mul]
    congr 1
    rw [intervalIntegral.integral_interval_sub_left hx.intervalIntegrable hx.intervalIntegrable,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (h0 n).le]
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := hn n) (fun r => ff r x) t
    rw [add_zero] at this
    exact this.symm
  have ms : MeasurableSet {p : E3 × ℝ | Tendsto (fun n => stk (hn n) ff p.2 p.1) atTop (𝓝 (ff p.2 p.1))} :=
    measurableSet_tendsto_fun (fun n => h.stk_meas.comp measurable_swap) (h.meas.comp measurable_swap)
  have h7 := Measure.ae_prod_mem_iff_ae_ae_mem ms |>.2 h4
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h7

section
variable {uu : Fin 3 → ℝ → E3 → ℝ}

/-- Averages of a function that is bounded on `(s₀, 1)`. -/
theorem stk_abs_le {ff : ℝ → E3 → ℝ} {s0 MM hh t : ℝ} (hM : 0 ≤ MM)
    (hb : ∀ t ∈ Ioo s0 1, ∀ x, |ff t x| ≤ MM) (h0 : 0 < hh) (ht : s0 ≤ t) (ht1 : t + hh ≤ 1) (x : E3) :
    |stk hh ff t x| ≤ MM := by
  rw [stk, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0]
  have h1 : ‖∫ a in Ioo (0 : ℝ) hh, ff (t + a) x‖ ≤ MM * (volume (Ioo (0 : ℝ) hh)).toReal := by
    refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun a ha => ?_
    exact hb _ ⟨by linarith [ha.1], by linarith [ha.2]⟩ x
  rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h0.le] at h1
  rw [mul_comm]; exact h1

/-- The mild formula holds for almost every pair of times if the solution is bounded after `s₀`. -/
theorem PhysWeak.ae_mild (h : PhysWeak uu) {s0 MM : ℝ} (hs0 : 0 ≤ s0) (hM : 0 ≤ MM)
    (hb : ∀ i, ∀ t ∈ Ioo s0 1, ∀ x, |uu i t x| ≤ MM) :
    ∀ᵐ s ∂(volume.restrict (Ioo s0 1)), ∀ᵐ t ∂(volume.restrict (Ioo s 1)), ∀ i, ∀ᵐ x,
      uu i t x = ht (t - s) (uu i s) x - ptn (fun r x j k => prd uu j k r x) i (t - s) t x := by
  let hn : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have h0 : ∀ n, 0 < hn n := fun n => by simp only [hn]; positivity
  have hl : Tendsto hn atTop (𝓝 0) := tendsto_inv_nat'
  have good : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)),
      (∀ i, Tendsto (fun n => stk (hn n) (uu i) p.1 p.2) atTop (𝓝 (uu i p.1 p.2))) ∧
      ∀ j k, Tendsto (fun n => stk (hn n) (prd uu j k) p.1 p.2) atTop (𝓝 (prd uu j k p.1 p.2)) :=
    (ae_all_iff.2 fun i => (h.stl i).ae_stk h0 hl).and
      (ae_all_iff.2 fun j => ae_all_iff.2 fun k => (h.prd_stl j k).ae_stk h0 hl)
  have hbp : ∀ j k, ∀ t ∈ Ioo s0 1, ∀ x, |prd uu j k t x| ≤ MM * MM := fun j k t ht x => by
    rw [prd, abs_mul]; exact mul_le_mul (hb j t ht x) (hb k t ht x) (abs_nonneg _) hM
  have g1 := Measure.ae_ae_of_ae_prod good
  filter_upwards [ae_restrict_of_ae g1, ae_restrict_mem measurableSet_Ioo] with s hs hs1
  filter_upwards [ae_restrict_of_ae g1, ae_restrict_mem measurableSet_Ioo] with t hgt ht1 i
  have hts : 0 < t - s := sub_pos.2 ht1.1
  -- the formula for the averages
  have ev : ∀ᶠ n in atTop, t + hn n < 1 := by
    have : Tendsto (fun n => t + hn n) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add hl
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds ht1.2)
  have fm : ∀ n, t + hn n < 1 → ∀ᵐ x, stk (hn n) (uu i) t x = ht (t - s) (stk (hn n) (uu i) s) x
      - ptn (fun t x j k => stk (hn n) (prd uu j k) t x) i (t - s) t x := by
    intro n hn1
    have hsn : s + hn n < 1 := by linarith [ht1.1]
    obtain ⟨C0, AA, hC, hA, hw⟩ := h.steklov (ss := s) (hs0.trans hs1.1.le) (h0 n) hsn
    exact hw.mild (hs0.trans hs1.1.le) (by linarith) hC hA t ⟨ht1.1.le, by linarith⟩ i
  have fm2 : ∀ᵐ x, ∀ n, t + hn n < 1 → stk (hn n) (uu i) t x = ht (t - s) (stk (hn n) (uu i) s) x
      - ptn (fun t x j k => stk (hn n) (prd uu j k) t x) i (t - s) t x := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn1 : t + hn n < 1
    · filter_upwards [fm n hn1] with x hx _ using hx
    · exact Eventually.of_forall fun x h' => absurd h' hn1
  filter_upwards [fm2, hgt] with x hx hxt
  -- the limits of the two sides
  have l1 := hxt.1 i
  have l2 : Tendsto (fun n => ht (t - s) (stk (hn n) (uu i) s) x) atTop (𝓝 (ht (t - s) (uu i s) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => gs z * MM) ?_ ?_
      (integrable_gs.mul_const MM) ?_
    · refine Eventually.of_forall fun n => ?_
      have m1 : Measurable (stk (hn n) (uu i) s) := ((h.stl i).stk_meas (hh := hn n)).comp measurable_prodMk_left
      have cg := continuous_gs.measurable
      exact (by fun_prop : Measurable fun z => gs z • stk (hn n) (uu i) s (x - √(t - s) • z)).aestronglyMeasurable
    · filter_upwards [ev] with n hn1
      refine Eventually.of_forall fun z => ?_
      rw [norm_smul, Real.norm_of_nonneg (gs_pos z).le]
      exact mul_le_mul_of_nonneg_left (stk_abs_le hM (hb i) (h0 n) hs1.1.le (by linarith [ht1.1]) _) (gs_pos z).le
    · filter_upwards [ae_affine hs x (Real.sqrt_pos.2 hts).ne'] with z hz
      exact tendsto_const_nhds.smul (hz.1 i)
  have l3 : Tendsto (fun n => ptn (fun t x j k => stk (hn n) (prd uu j k) t x) i (t - s) t x) atTop
      (𝓝 (ptn (fun r x j k => prd uu j k r x) i (t - s) t x)) := by
    refine tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ => ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun pp => (√pp.1)⁻¹ * (|kker i j k pp.2| * (MM * MM))) ?_ ?_
      (integrableOn_weight hts.le ((integrable_kker i j k).abs.mul_const _)) ?_
    · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
      have m1 := (sm_kker i j k).measurable
      have m2 := ((h.prd_stl j k).stk_meas (hh := hn n)).comp
        (by fun_prop : Measurable fun pp : ℝ × E3 => (t - pp.1, x - √pp.1 • pp.2))
      exact (by fun_prop : Measurable fun pp : ℝ × E3 => (√pp.1)⁻¹).smul ((m1.comp measurable_snd).mul m2)
    · filter_upwards [ev] with n hn1
      refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun pp hp => ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
      exact stk_abs_le (mul_nonneg hM hM) (hbp j k) (h0 n) (by linarith [hp.1.2, hs1.1])
        (by linarith [hp.1.1]) _
    · filter_upwards [ae_parabolic good t x (t - s)] with pp hp
      exact tendsto_const_nhds.smul (tendsto_const_nhds.mul (hp.2 j k))
  exact tendsto_nhds_unique l1 ((l2.sub l3).congr' (ev.mono fun n hn1 => (hx n hn1).symm))

end

end NoFeller.Ray
