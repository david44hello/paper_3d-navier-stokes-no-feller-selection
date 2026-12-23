-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.WeakTime

@[expose] public section

/-!
# The potential solves the weak equation with its source, and its pairings are continuous
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

theorem LG.indicator {ff : E3 → ℝ} {CC : ℝ} (hf : LG ff CC) (pp : Prop) [Decidable pp] :
    LG (fun x => if pp then ff x else 0) CC := by
  refine ⟨by split_ifs; exacts [hf.sm, measurable_const], fun rho h0 => le_trans ?_ (hf.bd rho h0)⟩
  refine lintegral_mono fun x => ?_
  split_ifs
  · exact le_rfl
  · simp

/-- The integral of `θ` along the heat flow, started at the time `r`. -/
theorem heat_test_set {th : ℝ × E3 → ℝ} (h : Cc th) {rr SS : ℝ} (hr : rr ≤ SS) (h0 : ∀ x, th (SS, x) = 0)
    (y : E3) : ∫ t in Ioo rr SS, ht (t - rr) (fun x => adjH th (t, x)) y = -th (rr, y) := by
  have sh := intervalIntegral.integral_comp_add_left (a := 0) (b := SS - rr)
    (fun t => ht (t - rr) (fun x => adjH th (t, x)) y) rr
  simp only [add_sub_cancel_left, add_zero, add_sub_cancel] at sh
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, ← sh]
  exact heat_test h hr h0 y

section
variable {gg : ℝ → E3 → ℝ} {AA aa bb : ℝ}

/-- One component of the weak equation for the potential. -/
theorem pot_single (hg : L2F gg AA) (hA : 0 ≤ AA) (hab : aa < bb) {th : ℝ × E3 → ℝ} (h : Cc th)
    (h1 : ∀ x, th (bb, x) = 0) :
    IntegrableOn (fun t => ∫ r in Ioo aa t, ∫ y, gg r y * ht (t - r) (fun x => adjH th (t, x)) y)
      (Ioo aa bb) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo aa bb)), IntegrableOn
      (fun r => ∫ y, gg r y * ht (t - r) (fun x => adjH th (t, x)) y) (Ioo aa t)) ∧
    ∫ t in Ioo aa bb, ∫ r in Ioo aa t, ∫ y, gg r y * ht (t - r) (fun x => adjH th (t, x)) y
      = -∫ r in Ioo aa bb, ∫ y, gg r y * th (r, y) := by
  classical
  obtain ⟨rho, MM, r0, hz⟩ := h.adjH.tb_slices
  have cad := h.adjH.smooth.continuous
  let m1 : Measure ℝ := volume.restrict (Ioo aa bb)
  set CC := AA * (volume (Metric.ball (0 : E3) 1)).toReal ^ (1 / 2 : ℝ)
  have hLG : ∀ r, LG (gg r) CC := fun r => lg_of_two hA (hg.slice r) (hg.bd r)
  have mF : Measurable (Function.uncurry fun (pp : ℝ × ℝ) (y : E3) => if pp.2 < pp.1 then gg pp.2 y else 0) := by
    refine Measurable.ite ?_ (hg.sm.comp (by fun_prop : Measurable fun qq : (ℝ × ℝ) × E3 =>
      (qq.1.2, qq.2))) measurable_const
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hfub := fubini_family (mu := m1.prod m1) (FF := fun (pp : ℝ × ℝ) y => if pp.2 < pp.1 then gg pp.2 y else 0)
    (ZZ := fun pp x => adjH th (pp.1, x)) mF (fun pp => (hLG pp.2).indicator _)
    (cad.measurable.comp (by fun_prop : Measurable fun qq : (ℝ × ℝ) × E3 => (qq.1.1, qq.2)))
    r0 (fun pp => hz pp.1) (tau := fun pp => min (pp.1 - pp.2) (bb - aa)) (AA := bb - aa) (by fun_prop)
    (fun pp => min_le_right _ _)
  set WW : ℝ → ℝ → E3 → ℝ := fun t r y => (if r < t then gg r y else 0) *
    ht (min (t - r) (bb - aa)) (fun x => adjH th (t, x)) y with hWW
  have hI1 : Integrable (fun qq : (ℝ × ℝ) × E3 => WW qq.1.1 qq.1.2 qq.2) ((m1.prod m1).prod volume) := hfub
  have hI2 : Integrable (fun qq : ℝ × (ℝ × E3) => WW qq.1 qq.2.1 qq.2.2) (m1.prod (m1.prod volume)) :=
    (measurePreserving_prodAssoc _ _ _).symm.integrable_comp_emb
      (MeasurableEquiv.prodAssoc.symm.measurableEmbedding) |>.2 hI1
  -- the inner integral over the earlier times
  have inner : ∀ t ∈ Ioo aa bb, ∀ r ∈ Ioo aa bb, ∫ y, WW t r y
      = (Ioo aa t).indicator (fun r => ∫ y, gg r y * ht (t - r) (fun x => adjH th (t, x)) y) r := by
    intro t ht' r hr
    by_cases hrt : r < t
    · rw [indicator_of_mem (show r ∈ Ioo aa t from ⟨hr.1, hrt⟩)]
      simp only [hWW, ite_eq_left hrt]
      rw [min_eq_left (by linarith [ht'.2, hr.1])]
    · rw [indicator_of_notMem fun h' => hrt h'.2]
      simp only [hWW, ite_eq_right hrt, zero_mul, integral_zero]
  have cut : ∀ t ∈ Ioo aa bb, ∫ r in Ioo aa bb, ∫ y, WW t r y
      = ∫ r in Ioo aa t, ∫ y, gg r y * ht (t - r) (fun x => adjH th (t, x)) y := by
    intro t ht'
    rw [setIntegral_congr_fun measurableSet_Ioo (inner t ht'), setIntegral_indicator measurableSet_Ioo]
    congr 2
    ext r; exact ⟨fun h' => h'.2, fun h' => ⟨⟨h'.1, h'.2.trans ht'.2⟩, h'⟩⟩
  have q1 := hI1.integral_prod_left
  refine ⟨?_, ?_, ?_⟩
  · refine (q1.integral_prod_left).congr ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht' => cut t ht'
  · filter_upwards [q1.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with t h2 ht'
    have h3 : IntegrableOn ((Ioo aa t).indicator fun r =>
        ∫ y, gg r y * ht (t - r) (fun x => adjH th (t, x)) y) (Ioo aa bb) :=
      h2.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => inner t ht' r hr)
    have h4 := (integrable_indicator_iff measurableSet_Ioo).1 h3
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] at h4
    have : Ioo aa t ∩ Ioo aa bb = Ioo aa t :=
      inter_eq_left.2 (Ioo_subset_Ioo_right ht'.2.le)
    rwa [this] at h4
  · rw [← setIntegral_congr_fun measurableSet_Ioo cut]
    have e1 : ∫ t in Ioo aa bb, ∫ r in Ioo aa bb, ∫ y, WW t r y
        = ∫ t in Ioo aa bb, ∫ qq : ℝ × E3, WW t qq.1 qq.2 ∂(m1.prod volume) := by
      refine integral_congr_ae ?_
      filter_upwards [hI2.prod_right_ae] with t h2
      exact (integral_prod _ h2).symm
    rw [e1, integral_integral_swap (f := fun t (qq : ℝ × E3) => WW t qq.1 qq.2) hI2, integral_prod]
    · rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      have e2 : ∀ t ∈ Ioo aa bb, WW t r y = (Ioo r bb).indicator
          (fun t => gg r y * ht (t - r) (fun x => adjH th (t, x)) y) t := by
        intro t ht'
        by_cases hrt : r < t
        · rw [indicator_of_mem (show t ∈ Ioo r bb from ⟨hrt, ht'.2⟩)]
          simp only [hWW, ite_eq_left hrt]
          rw [min_eq_left (by linarith [ht'.2, hr.1])]
        · rw [indicator_of_notMem fun h' => hrt h'.1]
          simp only [hWW, ite_eq_right hrt, zero_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo e2, setIntegral_indicator measurableSet_Ioo]
      have : Ioo aa bb ∩ Ioo r bb = Ioo r bb := inter_eq_right.2 (Ioo_subset_Ioo_left hr.1.le)
      rw [this, integral_const_mul, heat_test_set h hr.2.le h1 y]; ring
    · exact hI2.integral_prod_right

/-- The pairing of one component with the heat flow of a test is continuous in time. -/
theorem pot_single_cont (hg : L2F gg AA) (hA : 0 ≤ AA) (hab : aa < bb) {psi : E3 → ℝ} (h : Cc psi) :
    ContinuousOn (fun t => ∫ c in Ioo (0 : ℝ) (t - aa), ∫ y, gg (t - c) y * ht c psi y) (Icc aa bb) := by
  obtain ⟨rho, MM, r0, hz⟩ := h.tb
  set CC := AA * (volume (Metric.ball (0 : E3) 1)).toReal ^ (1 / 2 : ℝ)
  have hLG : ∀ r, LG (gg r) CC := fun r => lg_of_two hA (hg.slice r) (hg.bd r)
  let MW : ℝ → ℝ → ℝ := fun r c => ∫ y, gg r y * ht c psi y
  have cc : ∀ r, Continuous (MW r) := fun r => (hLG r).continuous_pair r0 hz
  have mh : Continuous fun pp : ℝ × E3 => ht pp.1 psi pp.2 := by
    obtain ⟨C0, hC0, hb⟩ := h.bounded
    exact continuous_ht (ff := psi) ⟨h.smooth.continuous, hb⟩
  set Zn := (ENNReal.ofReal AA * twoN (fun x => ‖psi x‖ₑ)).toReal
  have fin : ENNReal.ofReal AA * twoN (fun x => ‖psi x‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.two_lt.ne
  have bd : ∀ r c, ‖MW r c‖ ≤ Zn := by
    intro r c
    have h1 : ‖MW r c‖ₑ ≤ ENNReal.ofReal AA * twoN (fun x => ‖psi x‖ₑ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simp only [enorm_mul]
      refine (holder_two (hg.slice r) (mh.comp (Continuous.prodMk_right c)).measurable).trans
        (mul_le_mul' (hg.twoN_le r) (isNorm_two.ht_le h.smooth.continuous c))
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal fin).1 h1
  have e1 : ∀ t ∈ Icc aa bb, ∫ c in Ioo (0 : ℝ) (t - aa), ∫ y, gg (t - c) y * ht c psi y
      = ∫ r in Ioo aa bb, (Ioo aa t).indicator (fun r => MW r (t - r)) r := by
    intro t ht'
    rw [setIntegral_indicator measurableSet_Ioo]
    have : Ioo aa bb ∩ Ioo aa t = Ioo aa t := inter_eq_right.2 (Ioo_subset_Ioo_right ht'.2)
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [ht'.1]), ← intervalIntegral.integral_of_le ht'.1]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t - aa) (fun r => MW r (t - r)) t
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  refine ContinuousOn.congr ?_ e1
  intro t0 ht0
  refine continuousWithinAt_of_dominated (bound := fun _ => Zn) (Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => Eventually.of_forall fun r => ?_)
    (integrableOn_const (by simp)) ?_
  · refine StronglyMeasurable.aestronglyMeasurable (StronglyMeasurable.indicator ?_ measurableSet_Ioo)
    refine StronglyMeasurable.integral_prod_right (f := fun r y => gg r y * ht (t - r) psi y) ?_
    exact (hg.sm.mul (mh.measurable.comp (by fun_prop : Measurable fun pp : ℝ × E3 =>
      (t - pp.1, pp.2)))).stronglyMeasurable
  · by_cases hr : r ∈ Ioo aa t
    · rw [indicator_of_mem hr]; exact bd _ _
    · rw [indicator_of_notMem hr, norm_zero]; exact (norm_nonneg _).trans (bd 0 0)
  · have hne : ∀ᵐ r ∂(volume.restrict (Ioo aa bb)), r ≠ t0 :=
      ae_restrict_of_ae (Measure.ae_ne volume t0)
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with r hr hr2
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne hr with h' | h'
    · have : (fun t => (Ioo aa t).indicator (fun r => MW r (t - r)) r) =ᶠ[𝓝 t0] fun t => MW r (t - r) := by
        filter_upwards [lt_mem_nhds h'] with t ht'
        rw [indicator_of_mem (show r ∈ Ioo aa t from ⟨hr2.1, ht'⟩)]
      exact (((cc r).comp (by fun_prop : Continuous fun t : ℝ => t - r)).continuousAt).congr this.symm
    · have : (fun t => (Ioo aa t).indicator (fun r => MW r (t - r)) r) =ᶠ[𝓝 t0] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h'] with t ht'
        rw [indicator_of_notMem fun h'' => absurd h''.2 (not_lt.2 ht'.le)]
      exact continuousAt_const.congr this.symm

end

end NoFeller.Ray
