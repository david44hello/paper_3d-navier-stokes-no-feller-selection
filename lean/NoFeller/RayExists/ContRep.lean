-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.LimitMild
public import NoFeller.RayExists.Smooth

@[expose] public section

/-!
# The continuous representative
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

theorem negInv_st : (volume : Measure (ℝ × E3)).IsNegInvariant := by
  refine ⟨?_⟩
  change Measure.map Neg.neg ((volume : Measure ℝ).prod (volume : Measure E3)) = _
  have h := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure E3) measurable_neg measurable_neg
  rw [Measure.map_neg_eq_self, Measure.map_neg_eq_self] at h
  exact h.symm

/-- The convolution of an integrable and a bounded measurable function is continuous. -/
theorem continuous_conv {kk gg : ℝ × E3 → ℝ} (hk : Integrable kk) (mg : Measurable gg) {CC : ℝ}
    (hg : ∀ p, |gg p| ≤ CC) : Continuous fun p => ∫ q, kk q * gg (p - q) := by
  have hC : 0 ≤ CC := (abs_nonneg _).trans (hg 0)
  have lg : LocallyIntegrable gg := by
    refine (locallyIntegrable_const CC).mono mg.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]; exact hg p
  refine continuous_of_uniform_approx_of_continuous fun uu hu => ?_
  obtain ⟨ep, he, hsub⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨k1, hs, hd, hc, hi⟩ := hk.exists_hasCompactSupport_integral_sub_le (ε := ep / (2 * (CC + 1)))
    (by positivity)
  refine ⟨fun p => ∫ q, k1 q * gg (p - q), ?_, fun p => hsub ?_⟩
  · have inv : (volume : Measure (ℝ × E3)).IsAddLeftInvariant :=
      inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure E3)).IsAddLeftInvariant
    have inv2 := negInv_st
    have := hs.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hc lg (μ := volume)
    exact this
  · have b1 : ∀ {k2 : ℝ × E3 → ℝ}, Integrable k2 → Integrable fun q => k2 q * gg (p - q) := fun h2 =>
      h2.mul_bdd (c := CC) (mg.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => hg _)
    rw [Real.dist_eq, ← integral_sub (b1 hk) (b1 hi)]
    have e : ∀ q, kk q * gg (p - q) - k1 q * gg (p - q) = (kk q - k1 q) * gg (p - q) := fun q => by ring
    simp only [e]
    have b2 : ‖∫ q, (kk q - k1 q) * gg (p - q)‖ ≤ ∫ q, ‖kk q - k1 q‖ * CC := by
      refine norm_integral_le_of_norm_le ((hk.sub hi).norm.mul_const CC) (Eventually.of_forall fun q => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, integral_mul_const] at b2
    refine b2.trans_lt ?_
    calc (∫ q, ‖kk q - k1 q‖) * CC ≤ ep / (2 * (CC + 1)) * CC := by gcongr
      _ < ep := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

theorem lintegral_comp_smul3 {ff : E3 → ℝ≥0∞} (hf : Measurable ff) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z, ff (R • z) = ENNReal.ofReal ((R ^ 3)⁻¹) * ∫⁻ z, ff z := by
  rw [← lintegral_map hf (measurable_const_smul R), Measure.map_addHaar_smul volume hR.ne',
    lintegral_smul_measure]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_pos (by positivity)]

/-- The parabolic kernel `k(c, w) = 1_{(0,1)}(c) c^{-2} κ(w/√c)`. -/
noncomputable def pker (ka : E3 → ℝ) (qq : ℝ × E3) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun c => (√c)⁻¹ * ((√c)⁻¹ ^ 3 * ka ((√c)⁻¹ • qq.2))) qq.1

theorem integrable_pker {ka : E3 → ℝ} (hk : Integrable ka) (mk : Measurable ka) : Integrable (pker ka) := by
  have mm : Measurable (pker ka) := by
    have : pker ka = (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator fun qq : ℝ × E3 =>
        (√qq.1)⁻¹ * ((√qq.1)⁻¹ ^ 3 * ka ((√qq.1)⁻¹ • qq.2)) := by
      funext qq
      by_cases h : qq.1 ∈ Ioo (0 : ℝ) 1
      · rw [pker, indicator_of_mem h, indicator_of_mem (show qq ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3) from
          ⟨h, mem_univ _⟩)]
      · rw [pker, indicator_of_notMem h, indicator_of_notMem fun h' => h h'.1]
    rw [this]
    exact (by fun_prop : Measurable fun qq : ℝ × E3 =>
      (√qq.1)⁻¹ * ((√qq.1)⁻¹ ^ 3 * ka ((√qq.1)⁻¹ • qq.2))).indicator
        (measurableSet_Ioo.prod MeasurableSet.univ)
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, Measure.volume_eq_prod, lintegral_prod _ mm.enorm.aemeasurable]
  have key : ∀ c, ∫⁻ w, ‖pker ka (c, w)‖ₑ
      ≤ (Ioo (0 : ℝ) 1).indicator (fun c => ENNReal.ofReal (√c)⁻¹ * ∫⁻ z, ‖ka z‖ₑ) c := by
    intro c
    by_cases hc : c ∈ Ioo (0 : ℝ) 1
    · have s0 : 0 < (√c)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hc.1)
      rw [indicator_of_mem hc]
      simp only [pker, indicator_of_mem hc]
      have e : ∀ w, ‖(√c)⁻¹ * ((√c)⁻¹ ^ 3 * ka ((√c)⁻¹ • w))‖ₑ
          = ENNReal.ofReal (√c)⁻¹ * (ENNReal.ofReal ((√c)⁻¹ ^ 3) * ‖ka ((√c)⁻¹ • w)‖ₑ) := fun w => by
        rw [enorm_mul, enorm_mul, Real.enorm_of_nonneg s0.le, Real.enorm_of_nonneg (by positivity)]
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_comp_smul3 (ff := fun z => ‖ka z‖ₑ) mk.enorm s0]
      refine mul_le_mul_right (le_of_eq ?_) _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem hc]
      simp only [pker, indicator_of_notMem hc]; simp
  refine (lintegral_mono key).trans_lt ?_
  rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const' _ _ hk.2.ne, lintegral_inv_sqrt zero_le_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.2

/-- The function cut off at the initial time and at the time one. -/
noncomputable def cutg (s1 : ℝ) (gg : ℝ → E3 → ℝ) (pp : ℝ × E3) : ℝ :=
  (Ioo s1 1).indicator (fun r => gg r pp.2) pp.1

theorem measurable_cutg {gg : ℝ → E3 → ℝ} (mg : Measurable (Function.uncurry gg)) (s1 : ℝ) :
    Measurable (cutg s1 gg) := by
  have : cutg s1 gg = (Ioo s1 1 ×ˢ (univ : Set E3)).indicator (Function.uncurry gg) := by
    funext pp
    by_cases h : pp.1 ∈ Ioo s1 1
    · rw [cutg, indicator_of_mem h, indicator_of_mem (show pp ∈ Ioo s1 1 ×ˢ (univ : Set E3) from
        ⟨h, mem_univ _⟩)]; rfl
    · rw [cutg, indicator_of_notMem h, indicator_of_notMem fun h' => h h'.1]
  rw [this]
  exact mg.indicator (measurableSet_Ioo.prod MeasurableSet.univ)

/-- The potential with a fixed initial time as a space-time convolution. -/
theorem pot_eq_conv {ka : E3 → ℝ} (hk : Integrable ka) (mk : Measurable ka) {gg : ℝ → E3 → ℝ}
    (mg : Measurable (Function.uncurry gg)) {s1 t CC : ℝ} (hC : 0 ≤ CC)
    (hg : ∀ r ∈ Ioo s1 1, ∀ x, |gg r x| ≤ CC) (h1 : 0 ≤ s1) (hst : s1 < t) (ht1 : t < 1) (x : E3) :
    pot (fun z r x => ka z * gg r x) (t - s1) t x
      = ∫ q : ℝ × E3, pker ka q * cutg s1 gg ((t, x) - q) := by
  have bc : ∀ p, |cutg s1 gg p| ≤ CC := fun p => by
    by_cases h : p.1 ∈ Ioo s1 1
    · rw [cutg, indicator_of_mem h]; exact hg _ h _
    · rw [cutg, indicator_of_notMem h, abs_zero]; exact hC
  have mc := measurable_cutg mg s1
  have hdom : Dom1 s1 1 (fun z r x => ka z * gg r x) fun z => |ka z| * CC :=
    ⟨((mk.comp measurable_fst).mul (mg.comp measurable_snd)).stronglyMeasurable, hk.abs.mul_const _,
      mk.abs.mul_const _, fun z r hr x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg r hr x) (norm_nonneg _)⟩
  have i1 := hdom.integrableOn (tau := t - s1) (tt := t) (by linarith) (by linarith) ht1.le x
  have i2 : Integrable fun q : ℝ × E3 => pker ka q * cutg s1 gg ((t, x) - q) :=
    (integrable_pker hk mk).mul_bdd (c := CC) (mc.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun q => bc _)
  rw [Measure.volume_eq_prod] at i2 ⊢
  rw [integral_prod _ i2, pot]
  have hR : (volume.restrict (Ioo (0 : ℝ) (t - s1) ×ˢ (univ : Set E3)) : Measure (ℝ × E3))
      = (volume.restrict (Ioo (0 : ℝ) (t - s1))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hR] at i1
  rw [hR, integral_prod _ i1, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  by_cases hc : c ∈ Ioo (0 : ℝ) (t - s1)
  · have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, by linarith [hc.2]⟩
    have hr : t - c ∈ Ioo s1 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
    have s0 : 0 < (√c)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hc.1)
    rw [indicator_of_mem hc]
    simp only [pker, indicator_of_mem hc1, cutg, Prod.mk_sub_mk, indicator_of_mem hr, smul_eq_mul]
    have := Measure.integral_comp_smul volume (fun z : E3 => (√c)⁻¹ * (ka z * gg (t - c) (x - √c • z))) (√c)⁻¹
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    rw [abs_of_pos (by positivity), inv_mul_eq_div, eq_div_iff (by positivity)] at this
    rw [← this, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [smul_inv_smul₀ (Real.sqrt_pos.2 hc.1).ne']; ring
  · rw [indicator_of_notMem hc]
    refine ((integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero E3 ℝ)).symm
    by_cases hc1 : c ∈ Ioo (0 : ℝ) 1
    · have hr : t - c ∉ Ioo s1 1 := fun h' => hc ⟨hc1.1, by linarith [h'.1]⟩
      simp only [cutg, Prod.mk_sub_mk, indicator_of_notMem hr, mul_zero]
    · simp only [pker, indicator_of_notMem hc1, zero_mul]

/-- Continuity of the potential of a bounded measurable function. -/
theorem continuousOn_pot {ka : E3 → ℝ} (hk : Integrable ka) (mk : Measurable ka) {gg : ℝ → E3 → ℝ}
    (mg : Measurable (Function.uncurry gg)) {s1 CC : ℝ} (hC : 0 ≤ CC)
    (hg : ∀ r ∈ Ioo s1 1, ∀ x, |gg r x| ≤ CC) (h1 : 0 ≤ s1) :
    ContinuousOn (fun p : ℝ × E3 => pot (fun z r x => ka z * gg r x) (p.1 - s1) p.1 p.2)
      (Ioo s1 1 ×ˢ univ) := by
  have bc : ∀ p, |cutg s1 gg p| ≤ CC := fun p => by
    by_cases h : p.1 ∈ Ioo s1 1
    · rw [cutg, indicator_of_mem h]; exact hg _ h _
    · rw [cutg, indicator_of_notMem h, abs_zero]; exact hC
  refine (continuous_conv (integrable_pker hk mk) (measurable_cutg mg s1) bc).continuousOn.congr
    fun p hp => ?_
  exact pot_eq_conv hk mk mg hC hg h1 hp.1.1 hp.1.2 p.2

/-- Continuity of the heat flow of a bounded measurable function at positive times. -/
theorem continuousOn_ht {ff : E3 → ℝ} (mf : Measurable ff) {CC : ℝ} (hf : ∀ x, |ff x| ≤ CC) :
    ContinuousOn (fun p : ℝ × E3 => ht p.1 ff p.2) (Ioi 0 ×ˢ univ) := by
  have hC : 0 ≤ CC := (abs_nonneg _).trans (hf 0)
  -- the kernel form
  have e : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E3), ht p.1 ff p.2
      = ∫ y, (√p.1)⁻¹ ^ 3 * gs ((√p.1)⁻¹ • (p.2 - y)) * ff y := by
    intro p hp
    have s0 : 0 < (√p.1)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp.1)
    have := Measure.integral_comp_smul volume (fun z : E3 => gs z * ff (p.2 - √p.1 • z)) (√p.1)⁻¹
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    rw [abs_of_pos (by positivity), inv_mul_eq_div, eq_div_iff (by positivity)] at this
    rw [ht_real, ← this, ← integral_mul_const, ← integral_sub_left_eq_self _ volume p.2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [smul_inv_smul₀ (Real.sqrt_pos.2 hp.1).ne', sub_sub_cancel]; ring
  refine ContinuousOn.congr ?_ e
  intro p0 hp0
  refine ContinuousAt.continuousWithinAt ?_
  have r0 : 0 < (√p0.1)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp0.1)
  set rr := (√p0.1)⁻¹ with hrr
  have crho : ContinuousAt (fun p : ℝ × E3 => (√p.1)⁻¹) p0 :=
    (Real.continuous_sqrt.comp continuous_fst).continuousAt.inv₀ (Real.sqrt_pos.2 hp0.1).ne'
  have n1 : ∀ᶠ p in 𝓝 p0, rr / 2 < (√p.1)⁻¹ := crho.eventually (lt_mem_nhds (by linarith))
  have n2 : ∀ᶠ p in 𝓝 p0, (√p.1)⁻¹ < 2 * rr := crho.eventually (gt_mem_nhds (by linarith))
  have n3 : ∀ᶠ p in 𝓝 p0, ‖p.2 - p0.2‖ < 1 := by
    have : ContinuousAt (fun p : ℝ × E3 => ‖p.2 - p0.2‖) p0 := by fun_prop
    have h2 := this.eventually (gt_mem_nhds (show ‖p0.2 - p0.2‖ < 1 by simp))
    exact h2
  set K0 := (2 * rr) ^ 3 * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (rr ^ 2 / 16)) * CC
  refine continuousAt_of_dominated (bound := fun y => K0 * Real.exp (-(rr ^ 2 / 32) * ‖y - p0.2‖ ^ 2))
    (Eventually.of_forall fun p => ?_) ?_ ?_ (Eventually.of_forall fun y => ?_)
  · have cg := continuous_gs.measurable
    exact (by fun_prop : Measurable fun y => (√p.1)⁻¹ ^ 3 * gs ((√p.1)⁻¹ • (p.2 - y)) * ff y).aestronglyMeasurable
  · filter_upwards [n1, n2, n3] with p h1 h2 h3
    refine Eventually.of_forall fun y => ?_
    have p1 : 0 < (√p.1)⁻¹ := by linarith
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (gs_pos _).le]
    have g1 : gs ((√p.1)⁻¹ • (p.2 - y)) ≤ (4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (rr ^ 2 / 16)
        * Real.exp (-(rr ^ 2 / 32) * ‖y - p0.2‖ ^ 2) := by
      rw [gs, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [norm_smul, Real.norm_of_nonneg p1.le, mul_pow]
      have t1 : ‖y - p0.2‖ ≤ ‖p.2 - y‖ + 1 := by
        calc ‖y - p0.2‖ = ‖(p.2 - p0.2) - (p.2 - y)‖ := by congr 1; abel
          _ ≤ ‖p.2 - p0.2‖ + ‖p.2 - y‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      have t2 : ‖y - p0.2‖ ^ 2 ≤ 2 * ‖p.2 - y‖ ^ 2 + 2 := by
        have := norm_nonneg (y - p0.2)
        nlinarith [sq_nonneg (‖p.2 - y‖ - 1), norm_nonneg (p.2 - y)]
      have t3 : (rr / 2) ^ 2 ≤ (√p.1)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
      have t4 : (rr / 2) ^ 2 * ‖p.2 - y‖ ^ 2 ≤ (√p.1)⁻¹ ^ 2 * ‖p.2 - y‖ ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left t2 (sq_nonneg rr)]
    calc (√p.1)⁻¹ ^ 3 * gs ((√p.1)⁻¹ • (p.2 - y)) * ‖ff y‖
        ≤ (2 * rr) ^ 3 * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (rr ^ 2 / 16)
          * Real.exp (-(rr ^ 2 / 32) * ‖y - p0.2‖ ^ 2)) * CC := by
          have := gs_pos ((√p.1)⁻¹ • (p.2 - y))
          gcongr
          exact hf y
      _ = _ := by ring
  · have := (integrable_gauss (bb := rr ^ 2 / 32) (by positivity)).comp_sub_right p0.2
    exact this.const_mul K0
  · have cg := continuous_gs
    refine ContinuousAt.mul ((crho.pow 3).mul (cg.continuousAt.comp (crho.smul ?_))) continuousAt_const
    fun_prop

end NoFeller.Ray
