-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhaseSolve

@[expose] public section

/-!
# Translations in the phase
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The translation of a function in the phase. -/
def trs (sg : ℝ) (FF : ℝ × E3 → ℝ) (q : ℝ × E3) : ℝ := FF (q.1 + sg, q.2)

/-- The norm in `L^p` over one period of the phase. -/
noncomputable abbrev nrm (FF : ℝ × E3 → ℝ) : ℝ≥0∞ := eLpNorm FF pX (perMeas 1)

/-- The `p`-th power of the norm. -/
theorem nrm_pow {FF : ℝ × E3 → ℝ} (mF : Measurable FF) :
    nrm FF ^ (11 / 4 : ℝ) = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ‖FF (t, y)‖ₑ ^ (11 / 4 : ℝ) := by
  rw [nrm, eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top, pX_toReal, ← ENNReal.rpow_mul,
    lintegral_prod _ (mF.enorm.pow_const _).aemeasurable]
  · norm_num
  · exact mF.aestronglyMeasurable

theorem nrm_trs {FF : ℝ × E3 → ℝ} (mF : Measurable FF) (pF : ∀ t y, FF (t + 1, y) = FF (t, y)) (sg : ℝ) :
    nrm (trs sg FF) = nrm FF := by
  have m1 : Measurable (trs sg FF) := mF.comp ((measurable_fst.add_const sg).prodMk measurable_snd)
  have h : nrm (trs sg FF) ^ (11 / 4 : ℝ) = nrm FF ^ (11 / 4 : ℝ) := by
    rw [nrm_pow m1, nrm_pow mF]
    set mm : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ‖FF (t, y)‖ₑ ^ (11 / 4 : ℝ)
    have e1 : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ‖trs sg FF (t, y)‖ₑ ^ (11 / 4 : ℝ) = ∫⁻ t in Ioc (0 : ℝ) 1, mm (t + sg) := rfl
    have e2 : ∫⁻ t in Ioc (0 : ℝ) 1, mm (t + sg) = ∫⁻ t in Ioc sg (sg + 1), mm t := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_right_eq_self (fun t => (Ioc sg (sg + 1)).indicator mm t) sg]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem ht, indicator_of_mem (show t + sg ∈ Ioc sg (sg + 1) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      · rw [indicator_of_notMem ht, indicator_of_notMem]
        rintro ⟨a, b⟩; exact ht ⟨by linarith, by linarith⟩
    have hper : ∀ t, mm (t + 1) = mm t := fun t => by simp only [mm, pF]
    have := lintegral_period one_pos hper sg 0
    rw [zero_add] at this
    rw [e1, e2, this]
  exact (ENNReal.rpow_left_injective (by norm_num : (11 / 4 : ℝ) ≠ 0)) h

/-- **Translations are continuous in `L^p`.** -/
theorem trs_cont {FF : ℝ × E3 → ℝ} (mF : Measurable FF) (pF : ∀ t y, FF (t + 1, y) = FF (t, y))
    (hF : MemLp FF pX (perMeas 1)) :
    Tendsto (fun sg => nrm (fun q => trs sg FF q - FF q)) (𝓝[>] 0) (𝓝 0) := by
  -- a cutoff to two periods
  set S : Set (ℝ × E3) := Ioc 0 2 ×ˢ univ
  have mS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  set F1 : ℝ × E3 → ℝ := S.indicator FF
  have mF1 : Measurable F1 := mF.indicator mS
  have h1 : MemLp F1 pX (volume : Measure (ℝ × E3)) := by
    change eLpNorm _ _ _ < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top mF1.aestronglyMeasurable, pX_toReal]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have e : ∀ q, ‖F1 q‖ₑ ^ (11 / 4 : ℝ) = S.indicator (fun q => ‖FF q‖ₑ ^ (11 / 4 : ℝ)) q := fun q => by
      by_cases hq : q ∈ S
      · simp only [F1, indicator_of_mem hq]
      · simp only [F1, indicator_of_notMem hq, enorm_zero]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    simp only [e]
    rw [lintegral_indicator mS, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ (mF.enorm.pow_const _).aemeasurable]
    set mm : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ‖FF (t, y)‖ₑ ^ (11 / 4 : ℝ)
    have hper : ∀ t, mm (t + 1) = mm t := fun t => by simp only [mm, pF]
    have q1 := nrm_pow mF
    have q2 : nrm FF ^ (11 / 4 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF.eLpNorm_ne_top
    have q3 := lintegral_period one_pos hper 1 0
    rw [zero_add] at q3
    have q4 : Ioc (0 : ℝ) 2 = Ioc 0 1 ∪ Ioc 1 (1 + 1) := by
      rw [Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]; norm_num
    rw [q4]
    refine (lintegral_union_le _ _ _).trans_lt ?_
    change (∫⁻ t in Ioc (0 : ℝ) 1, mm t) + ∫⁻ t in Ioc (1 : ℝ) (1 + 1), mm t < ⊤
    rw [q3]
    rw [q1] at q2
    exact ENNReal.add_lt_top.2 ⟨q2, q2⟩
  -- the continuous family of translations
  let gg : ℝ → C(ℝ × E3, ℝ × E3) := fun sg => ⟨fun q => q + (sg, 0), by fun_prop⟩
  have cg : Continuous gg := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : ℝ × (ℝ × E3) => p.2 + (p.1, 0)
    fun_prop
  have hm : ∀ sg, MeasurePreserving (gg sg) (volume : Measure (ℝ × E3)) volume := fun sg =>
    measurePreserving_add_right volume _
  haveI : Fact (pX ≠ ⊤) := ⟨pX_ne_top⟩
  have T := (tendsto_const_nhds (x := h1.toLp F1) (f := 𝓝 (0 : ℝ))).compMeasurePreservingLp (cg.tendsto 0) hm (hm 0) pX_ne_top
  have T2 := tendsto_iff_edist_tendsto_0.1 T
  have T3 : Tendsto (fun sg => nrm (fun q => trs sg FF q - FF q)) (𝓝[Ioo 0 1] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (T2.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with sg hsg
    rw [Lp.edist_def]
    have e1 : (fun q => trs sg FF q - FF q) =ᵐ[perMeas 1]
        (⇑(Lp.compMeasurePreserving (gg sg) (hm sg) (h1.toLp F1)) - ⇑(Lp.compMeasurePreserving (gg 0) (hm 0) (h1.toLp F1))) := by
      have a1 := Lp.coeFn_compMeasurePreserving (h1.toLp F1) (hm sg)
      have a2 := Lp.coeFn_compMeasurePreserving (h1.toLp F1) (hm 0)
      have a3 := (hm sg).quasiMeasurePreserving.ae h1.coeFn_toLp
      have a4 := (hm 0).quasiMeasurePreserving.ae h1.coeFn_toLp
      have a5 : ∀ᵐ q ∂(volume : Measure (ℝ × E3)), q.1 ∈ Ioc (0 : ℝ) 1 → trs sg FF q - FF q
          = (⇑(Lp.compMeasurePreserving (gg sg) (hm sg) (h1.toLp F1)) - ⇑(Lp.compMeasurePreserving (gg 0) (hm 0) (h1.toLp F1))) q := by
        filter_upwards [a1, a2, a3, a4] with q b1 b2 b3 b4 hq
        rw [Pi.sub_apply, b1, b2]
        simp only [Function.comp_apply]
        rw [b3, b4]
        have c1 : gg sg q = (q.1 + sg, q.2) := by ext <;> simp [gg]
        have c2 : gg 0 q = q := by ext <;> simp [gg]
        have d1 : gg sg q ∈ S := by rw [c1]; exact ⟨⟨by linarith [hq.1, hsg.1], by linarith [hq.2, hsg.2]⟩, mem_univ _⟩
        have d2 : gg 0 q ∈ S := by rw [c2]; exact ⟨⟨hq.1, by linarith [hq.2]⟩, mem_univ _⟩
        simp only [F1, indicator_of_mem d1, indicator_of_mem d2]
        rw [c1, c2]; rfl
      rw [perMeas_eq]
      filter_upwards [ae_restrict_of_ae a5, ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q b1 b2 using b1 b2.1
    rw [nrm, eLpNorm_congr_ae e1]
    refine eLpNorm_mono_measure _ ?_ |>.trans le_rfl
    rw [perMeas_eq]; exact Measure.restrict_le_self
  refine T3.mono_left ?_
  rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]

end NoFeller.Ray
