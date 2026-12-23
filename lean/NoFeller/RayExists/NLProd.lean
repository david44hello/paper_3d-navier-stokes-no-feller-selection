-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Mollify

@[expose] public section

/-!
# The product rule for a weakly divergence-free field and a function with a weak gradient
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {per : ℝ}

theorem perMeas_eq (per : ℝ) : perMeas per = (volume : Measure (ℝ × E3)).restrict (Ioc 0 per ×ˢ univ) := by
  rw [perMeas, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- A shift does not change the integral of a periodic function over a period. -/
theorem per_shift (hP : 0 < per) {ff : ℝ × E3 → ℝ} (pf : ∀ t y, ff (t + per, y) = ff (t, y))
    (i1 : Integrable ff (perMeas per)) (z : ℝ × E3) (i2 : Integrable (fun p => ff (p - z)) (perMeas per)) :
    ∫ p, ff (p - z) ∂perMeas per = ∫ p, ff p ∂perMeas per := by
  rw [integral_prod _ i1, integral_prod _ i2]
  have e1 : ∀ t, ∫ y, ff ((t, y) - z) = ∫ y, ff (t - z.1, y) := fun t => by
    have : ∀ y, ff ((t, y) - z) = (fun y => ff (t - z.1, y)) (y - z.2) := fun y => rfl
    simp only [this]
    exact integral_sub_right_eq_self (fun y => ff (t - z.1, y)) z.2
  simp only [e1]
  rw [← intervalIntegral.integral_of_le hP.le, ← intervalIntegral.integral_of_le hP.le,
    intervalIntegral.integral_comp_sub_right (fun t => ∫ y, ff (t, y)) z.1]
  have hper : Function.Periodic (fun t => ∫ y, ff (t, y)) per := fun t => by simp only [pf]
  have := hper.intervalIntegral_add_eq (0 - z.1) 0
  rw [zero_add] at this
  rw [← this]
  congr 1
  ring

/-- The mollifier moves to the other factor. -/
theorem mol_swap (hP : 0 < per) {HH GG rr : ℝ × E3 → ℝ} (mH : Measurable HH) {C r : ℝ} (hC : ∀ q, |HH q| ≤ C)
    (hr : ∀ q, HH q ≠ 0 → ‖q.2‖ ≤ r) (pH : ∀ t y, HH (t + per, y) = HH (t, y)) (mG : Measurable GG)
    (pG : ∀ t y, GG (t + per, y) = GG (t, y)) (lG : LocallyIntegrable GG) (hrr : Cc rr) (hev : ∀ z, rr (-z) = rr z)
    (hs : ∀ z, rr z ≠ 0 → ‖z‖ ≤ 1) :
    ∫ p, HH p * mol rr GG p ∂perMeas per = ∫ p, mol rr HH p * GG p ∂perMeas per := by
  have mr : Measurable rr := hrr.smooth.continuous.measurable
  have ir : Integrable rr := hrr.smooth.continuous.integrable_of_hasCompactSupport hrr.compact
  set K : Set (ℝ × E3) := Icc (-1) (per + 1) ×ˢ Metric.closedBall 0 (r + 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have mK : MeasurableSet K := hK.isClosed.measurableSet
  set G1 : ℝ × E3 → ℝ := K.indicator GG
  have mG1 : Measurable G1 := mG.indicator mK
  have iG1 : Integrable G1 := (integrable_indicator_iff mK).2 (lG.integrableOn_isCompact hK)
  have ht : ∀ᵐ q ∂(perMeas per).prod (volume : Measure (ℝ × E3)), q.1.1 ∈ Ioc 0 per :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have le1 : (perMeas per).prod (volume : Measure (ℝ × E3)) ≤ (volume : Measure (ℝ × E3)).prod volume := by
    rw [perMeas_eq]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have nz : ∀ z : ℝ × E3, ‖z‖ ≤ 1 → |z.1| ≤ 1 ∧ ‖z.2‖ ≤ 1 := fun z hz => by
    rw [Prod.norm_def, max_le_iff] at hz; exact hz
  -- the first integrand
  have I1 : Integrable (fun q : (ℝ × E3) × (ℝ × E3) => HH q.1 * (GG (q.1 - q.2) * rr q.2)) ((perMeas per).prod volume) := by
    have a1 := (Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) ir iG1).mono_measure le1
    have a2 := a1.bdd_mul (c := C) (f := fun q : (ℝ × E3) × (ℝ × E3) => HH q.1)
      (mH.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun q => hC _)
    refine a2.congr ?_
    filter_upwards [ht] with q hq
    simp only [ContinuousLinearMap.mul_apply']
    by_cases h1 : HH q.1 = 0
    · simp [h1]
    by_cases h2 : rr q.2 = 0
    · simp [h2]
    have h3 := hr _ h1
    have h4 := nz _ (hs _ h2)
    have h5 := abs_le.1 h4.1
    have : q.1 - q.2 ∈ K := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Prod.fst_sub]; linarith [hq.1]
      · simp only [Prod.fst_sub]; linarith [hq.2]
      · rw [mem_closedBall_zero_iff, Prod.snd_sub]
        exact (norm_sub_le _ _).trans (add_le_add h3 h4.2)
    simp only [G1, indicator_of_mem this]
    ring
  -- the second integrand
  have I2 : Integrable (fun q : (ℝ × E3) × (ℝ × E3) => HH (q.1 + q.2) * (GG q.1 * rr q.2)) ((perMeas per).prod volume) := by
    have a1 := (Integrable.mul_prod iG1 ir).mono_measure le1
    have a2 := a1.bdd_mul (c := C) (f := fun q : (ℝ × E3) × (ℝ × E3) => HH (q.1 + q.2))
      (mH.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun q => hC _)
    refine a2.congr ?_
    filter_upwards [ht] with q hq
    by_cases h1 : HH (q.1 + q.2) = 0
    · simp [h1]
    by_cases h2 : rr q.2 = 0
    · simp [h2]
    have h3 := hr _ h1
    have h4 := nz _ (hs _ h2)
    have : q.1 ∈ K := by
      refine ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
      rw [mem_closedBall_zero_iff]
      have h6 : q.1.2 = (q.1 + q.2).2 - q.2.2 := by simp
      rw [h6]
      exact (norm_sub_le _ _).trans (add_le_add h3 h4.2)
    simp only [G1, indicator_of_mem this]
  have s1 : ∫ p, HH p * mol rr GG p ∂perMeas per = ∫ p, (∫ z, HH p * (GG (p - z) * rr z)) ∂perMeas per := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [mol_eq_sub, integral_const_mul]
  have s2 : ∫ p, mol rr HH p * GG p ∂perMeas per = ∫ p, (∫ z, HH (p + z) * (GG p * rr z)) ∂perMeas per := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [mol_eq_sub, ← integral_neg_eq_self, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [sub_neg_eq_add, hev]; ring
  have t1 := integral_integral_swap (f := fun p z => HH p * (GG (p - z) * rr z)) I1
  have t2 := integral_integral_swap (f := fun p z => HH (p + z) * (GG p * rr z)) I2
  rw [s1, s2, t1, t2]
  refine integral_congr_ae ?_
  filter_upwards [I1.prod_left_ae, I2.prod_left_ae] with z h1 h2
  beta_reduce
  have key := per_shift hP (ff := fun p => HH (p + z) * (GG p * rr z)) (fun t y => by
    have e1 : ((t + per, y) : ℝ × E3) + z = (t + z.1 + per, y + z.2) := by
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_add]; ring
    have e2 : ((t, y) : ℝ × E3) + z = (t + z.1, y + z.2) := rfl
    beta_reduce
    rw [e1, pH, pG, e2]) h2 z (by simpa using h1)
  simpa using key

/-- A sequence of kernels that shrinks to a point. -/
noncomputable def bmp (n : ℕ) : ContDiffBump (0 : ℝ × E3) where
  rIn := 1 / (n + 2)
  rOut := 2 / (n + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

/-- The normalized kernel. -/
noncomputable def bk (n : ℕ) : ℝ × E3 → ℝ := (bmp n).normed volume

theorem bk_cc (n : ℕ) : Cc (bk n) := ⟨(bmp n).contDiff_normed, (bmp n).hasCompactSupport_normed⟩
theorem bk_even (n : ℕ) (z : ℝ × E3) : bk n (-z) = bk n z := (bmp n).normed_neg z
theorem bk_nonneg (n : ℕ) (z : ℝ × E3) : 0 ≤ bk n z := (bmp n).nonneg_normed z
theorem bk_support (n : ℕ) (z : ℝ × E3) (h : bk n z ≠ 0) : ‖z‖ ≤ 1 := by
  have h1 : z ∈ Metric.ball (0 : ℝ × E3) (bmp n).rOut := by
    rw [← (bmp n).support_normed_eq (μ := volume)]; exact h
  rw [mem_ball_zero_iff] at h1
  refine h1.le.trans ?_
  change 2 / ((n : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem mol_ae {FF : ℝ × E3 → ℝ} (lF : LocallyIntegrable FF) :
    ∀ᵐ p, Tendsto (fun n => mol (bk n) FF p) atTop (𝓝 (FF p)) := by
  have h1 : Tendsto (fun n => (bmp n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ n in atTop, (bmp n).rOut ≤ 2 * (bmp n).rIn := by
    refine Eventually.of_forall fun n => ?_
    change 2 / ((n : ℝ) + 2) ≤ 2 * (1 / (n + 2))
    rw [mul_one_div]
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable h1 h2 lF] with p hp
  refine hp.congr fun n => ?_
  rw [mol_eq_sub, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, bk]; ring

theorem mol_le {FF : ℝ × E3 → ℝ} {C : ℝ} (hC : ∀ q, |FF q| ≤ C) (n : ℕ) (p : ℝ × E3) : |mol (bk n) FF p| ≤ C := by
  rw [mol_eq_sub, ← Real.norm_eq_abs]
  have h1 : ∫ z, C * bk n z = C := by
    rw [integral_const_mul]
    have : ∫ z, bk n z = 1 := (bmp n).integral_normed
    rw [this, mul_one]
  have h2 : Integrable (bk n) := (bmp n).integrable_normed
  refine (norm_integral_le_of_norm_le (h2.const_mul C) (Eventually.of_forall fun z => ?_)).trans h1.le
  rw [norm_mul, Real.norm_of_nonneg (bk_nonneg n z)]
  exact mul_le_mul_of_nonneg_right (hC _) (bk_nonneg n z)

theorem mol_zero {FF : ℝ × E3 → ℝ} {r : ℝ} (hr : ∀ q, FF q ≠ 0 → ‖q.2‖ ≤ r) (n : ℕ) (p : ℝ × E3)
    (hp : mol (bk n) FF p ≠ 0) : ‖p.2‖ ≤ r + 1 := by
  by_contra hc
  push Not at hc
  refine hp ?_
  rw [mol_eq_sub]
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
  beta_reduce
  by_contra h1
  have h2 := hr _ (left_ne_zero_of_mul h1)
  have h3 := bk_support n z (right_ne_zero_of_mul h1)
  rw [Prod.norm_def, max_le_iff] at h3
  have h4 : p.2 = (p - z).2 + z.2 := by simp
  have h5 : ‖p.2‖ ≤ r + 1 := by rw [h4]; exact (norm_add_le _ _).trans (add_le_add h2 h3.2)
  linarith

/-- **The product rule.** The field `Wk` is bounded and weakly divergence free, `ff` is bounded with the
weak gradient `gg`. -/
theorem nl_prod (hP : 0 < per) {Wk gg : Fin 3 → ℝ × E3 → ℝ} {ff : ℝ × E3 → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (mW : ∀ k, Measurable (Wk k)) (pW : ∀ k t y, Wk k (t + per, y) = Wk k (t, y)) (bW : ∀ k q, |Wk k q| ≤ C)
    (dW : ∀ th, PT per th → ZI per fun q => ∑ k, Wk k q * dX k th q)
    (mf : Measurable ff) (pf : ∀ t y, ff (t + per, y) = ff (t, y)) (bf : ∀ q, |ff q| ≤ C)
    (mg : ∀ k, Measurable (gg k)) (pg : ∀ k t y, gg k (t + per, y) = gg k (t, y)) (lg : ∀ k, LocallyIntegrable (gg k))
    (hg : ∀ k, WD per k ff (gg k)) {th : ℝ × E3 → ℝ} (h : PT per th) :
    ∫ q, (∑ k, Wk k q * gg k q) * th q ∂perMeas per = -∫ q, ∑ k, Wk k q * ff q * dX k th q ∂perMeas per := by
  have lf : LocallyIntegrable ff := by
    refine loc_int_per hP pf fun r => ?_
    have fin : IsFiniteMeasure ((perMeas per).restrict (univ ×ˢ Metric.closedBall (0 : E3) r)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, perMeas, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top
    exact Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall fun q => bf q)
  obtain ⟨Ct, hCt0, hCt⟩ := h.bounded hP
  obtain ⟨r, hr⟩ := h.support
  -- the products `W_k θ`
  have mH : ∀ k, Measurable fun q => Wk k q * th q := fun k => (mW k).mul h.measurable
  have bH : ∀ k q, |Wk k q * th q| ≤ C * Ct := fun k q => by
    rw [abs_mul]; exact mul_le_mul (bW k q) (hCt q) (abs_nonneg _) hC0
  have sH : ∀ k q, Wk k q * th q ≠ 0 → ‖q.2‖ ≤ r := fun k q hq => hr q (right_ne_zero_of_mul hq)
  have pH : ∀ k t y, Wk k (t + per, y) * th (t + per, y) = Wk k (t, y) * th (t, y) := fun k t y => by
    rw [pW, h.periodic (t, y)]
  have lH : ∀ k, LocallyIntegrable fun q => Wk k q * th q := fun k => by
    refine loc_int_per hP (pH k) fun r' => (int_bdd (mH k).aestronglyMeasurable (bH k) (sH k)).integrableOn
  have acv : ∀ {pp : ℝ × E3 → Prop}, (∀ᵐ q, pp q) → ∀ᵐ q ∂perMeas per, pp q := fun hp => by
    rw [perMeas_eq]; exact ae_restrict_of_ae hp
  have ibg : ∀ k (R : ℝ), IntegrableOn (gg k) (univ ×ˢ Metric.closedBall (0 : E3) R) (perMeas per) := fun k R => by
    have hK : IsCompact (Icc (0 : ℝ) per ×ˢ Metric.closedBall (0 : E3) R) := isCompact_Icc.prod (isCompact_closedBall _ _)
    have h1 := (lg k).integrableOn_isCompact hK
    rw [IntegrableOn, perMeas_eq, Measure.restrict_restrict (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)]
    refine h1.mono_set ?_
    rintro q ⟨⟨_, b⟩, ⟨c, _⟩⟩
    exact ⟨Ioc_subset_Icc_self c, b⟩
  -- the identity for the mollified function
  have key : ∀ n, ∑ k, ∫ q, mol (bk n) (fun q => Wk k q * th q) q * gg k q ∂perMeas per
      + ∑ k, ∫ q, Wk k q * mol (bk n) ff q * dX k th q ∂perMeas per = 0 := by
    intro n
    have sf := mol_sp (per := per) (bk_cc n) lf pf
    have sg := fun k => mol_sp (per := per) (bk_cc n) (lg k) (pg k)
    have hT := h.smul_sp sf
    have w := dW _ hT
    have e1 : ∀ q, ∑ k, Wk k q * dX k (fun q => mol (bk n) ff q * th q) q
        = ∑ k, (Wk k q * th q * mol (bk n) (gg k) q + Wk k q * mol (bk n) ff q * dX k th q) := fun q => by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dX_mulS sf.smooth h.smooth, dX_mol hP (hg k) pf (pg k) lf (lg k) (bk_cc n)]
      ring
    unfold ZI at w
    simp only [e1] at w
    have i1 : ∀ k, Integrable (fun q => Wk k q * th q * mol (bk n) (gg k) q) (perMeas per) := fun k => by
      have := ((h.smul_sp (sg k)).integrable hP).bdd_mul (c := C) (mW k).aestronglyMeasurable
        (Eventually.of_forall fun q => bW k q)
      exact this.congr (Eventually.of_forall fun q => by ring)
    have i2 : ∀ k, Integrable (fun q => Wk k q * mol (bk n) ff q * dX k th q) (perMeas per) := fun k => by
      have := (((h.dX k).smul_sp sf).integrable hP).bdd_mul (c := C) (mW k).aestronglyMeasurable
        (Eventually.of_forall fun q => bW k q)
      exact this.congr (Eventually.of_forall fun q => by ring)
    have i3 : Integrable (fun q => ∑ k, (Wk k q * th q * mol (bk n) (gg k) q + Wk k q * mol (bk n) ff q * dX k th q))
        (perMeas per) := integrable_finsetSum _ fun k _ => (i1 k).add (i2 k)
    have i12 : ∀ k, Integrable (fun q => Wk k q * th q * mol (bk n) (gg k) q + Wk k q * mol (bk n) ff q * dX k th q)
        (perMeas per) := fun k => (i1 k).add (i2 k)
    rw [← integral_prod _ i3, integral_finset_sum _ fun k _ => i12 k] at w
    rw [← w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := integral_add (i1 k) (i2 k)
    rw [this, mol_swap hP (mH k) (bH k) (sH k) (pH k) (mg k) (pg k) (lg k) (bk_cc n) (bk_even n) (bk_support n)]
  -- the limits
  have L1 : ∀ k, Tendsto (fun n => ∫ q, mol (bk n) (fun q => Wk k q * th q) q * gg k q ∂perMeas per) atTop
      (𝓝 (∫ q, Wk k q * th q * gg k q ∂perMeas per)) := by
    intro k
    refine tendsto_integral_of_dominated_convergence
      (fun q => (C * Ct) * ‖(univ ×ˢ Metric.closedBall (0 : E3) (r + 1)).indicator (gg k) q‖) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact ((mol_sp (per := per) (bk_cc n) (lH k) (pH k)).smooth.continuous.measurable.mul (mg k)).aestronglyMeasurable
    · exact (((integrable_indicator_iff (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)).2
        (ibg k (r + 1))).norm).const_mul _
    · refine Eventually.of_forall fun q => ?_
      by_cases h1 : mol (bk n) (fun q => Wk k q * th q) q = 0
      · rw [h1, zero_mul, norm_zero]; positivity
      · have h2 := mol_zero (sH k) n q h1
        rw [indicator_of_mem (show q ∈ univ ×ˢ Metric.closedBall (0 : E3) (r + 1) from ⟨mem_univ _, by simpa using h2⟩), norm_mul]
        exact mul_le_mul_of_nonneg_right (mol_le (bH k) n q) (norm_nonneg _)
    · exact (acv (mol_ae (lH k))).mono fun q hq => hq.mul_const _
  have L2 : ∀ k, Tendsto (fun n => ∫ q, Wk k q * mol (bk n) ff q * dX k th q ∂perMeas per) atTop
      (𝓝 (∫ q, Wk k q * ff q * dX k th q ∂perMeas per)) := by
    intro k
    refine tendsto_integral_of_dominated_convergence (fun q => (C * C) * ‖dX k th q‖) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (((mW k).mul (mol_sp (per := per) (bk_cc n) lf pf).smooth.continuous.measurable).mul
        (h.dX k).measurable).aestronglyMeasurable
    · exact ((h.dX k).integrable hP).norm.const_mul _
    · refine Eventually.of_forall fun q => ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (bW k q) (mol_le bf n q) (norm_nonneg _) hC0) (norm_nonneg _)
    · exact (acv (mol_ae lf)).mono fun q hq => (hq.const_mul _).mul_const _
  have L3 := (tendsto_finsetSum Finset.univ fun k _ => L1 k).add (tendsto_finsetSum Finset.univ fun k _ => L2 k)
  simp only [key] at L3
  have L4 := tendsto_nhds_unique L3 tendsto_const_nhds
  have j1 : ∀ k, Integrable (fun q => Wk k q * th q * gg k q) (perMeas per) := fun k => by
    have a1 : Integrable (fun q => (Wk k q * th q) * (univ ×ˢ Metric.closedBall (0 : E3) r).indicator (gg k) q) (perMeas per) :=
      ((integrable_indicator_iff (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)).2 (ibg k r)).bdd_mul
        (c := C * Ct) (mH k).aestronglyMeasurable (Eventually.of_forall fun q => bH k q)
    refine a1.congr (Eventually.of_forall fun q => ?_)
    beta_reduce
    by_cases h1 : Wk k q * th q = 0
    · rw [h1, zero_mul, zero_mul]
    · rw [indicator_of_mem (show q ∈ univ ×ˢ Metric.closedBall (0 : E3) r from ⟨mem_univ _, by simpa using sH k q h1⟩)]
  have j2 : ∀ k, Integrable (fun q => Wk k q * ff q * dX k th q) (perMeas per) := fun k => by
    have := ((h.dX k).integrable hP).bdd_mul (c := C * C) (f := fun q => Wk k q * ff q) ((mW k).mul mf).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [norm_mul]; exact mul_le_mul (bW k q) (bf q) (norm_nonneg _) hC0)
    exact this
  rw [integral_finset_sum _ fun k _ => j2 k]
  have e3 : ∫ q, (∑ k, Wk k q * gg k q) * th q ∂perMeas per = ∑ k, ∫ q, Wk k q * th q * gg k q ∂perMeas per := by
    rw [← integral_finset_sum _ fun k _ => j1 k]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e3]
  linarith

end

end NoFeller.Ray
