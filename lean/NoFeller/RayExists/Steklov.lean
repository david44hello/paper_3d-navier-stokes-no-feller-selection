-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Duhamel

@[expose] public section

/-!
# Averages in time

`stk h f (t, x) = h⁻¹ ∫_0^h f(t + a, x) da` makes a space-time integrable function good at every time.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The average over the times `t + a`, `0 < a < h`. -/
noncomputable def stk (hh : ℝ) (ff : ℝ → E3 → ℝ) (tt : ℝ) (xx : E3) : ℝ :=
  hh⁻¹ * ∫ a in Ioo (0 : ℝ) hh, ff (tt + a) xx

/-- Measurable and integrable on every ball, over all times. -/
structure STL (ff : ℝ → E3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry ff)
  int : ∀ R, 0 < R → ∫⁻ t, ∫⁻ x in Metric.ball (0 : E3) R, ‖ff t x‖ₑ < ⊤

/-! ### Hölder's inequality on the strip -/

/-- The integral over `(0, 1) × B_R` against the integral of the square. -/
theorem strip_holder {gg : ℝ → E3 → ℝ≥0∞} (mg : Measurable (Function.uncurry gg))
    (h0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ x, gg t x = 0) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t, ∫⁻ x in Metric.ball (0 : E3) R, gg t x
      ≤ (∫⁻ t, ∫⁻ x, gg t x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (R ^ (3 / 2 : ℝ) * vb ^ (1 / 2 : ℝ)) := by
  let mu : Measure (ℝ × E3) := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : E3) R))
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have e1 : ∫⁻ t, ∫⁻ x in Metric.ball (0 : E3) R, gg t x = ∫⁻ pp, Function.uncurry gg pp ∂mu := by
    rw [lintegral_prod _ mg.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]; rfl
    · rw [indicator_of_notMem ht]; simp [h0 t ht]
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq mu hc mg.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at key
  rw [e1]
  refine key.trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) (le_of_eq ?_))
  · rw [lintegral_prod _ (mg.pow_const _).aemeasurable]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_)
    exact setLIntegral_le_lintegral _ _
  · rw [lintegral_const, one_mul]
    have : mu univ = ENNReal.ofReal (R ^ 3 * vb) := by
      have v := Measure.addHaar_ball volume (0 : E3) hR.le
      rw [Measure.prod_apply MeasurableSet.univ]
      simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, lintegral_const,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      rw [v, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_mul (by positivity), vb,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hV : 0 ≤ vb := ENNReal.toReal_nonneg
    rw [this, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) hV]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num

section
variable {ff : ℝ → E3 → ℝ} {hh : ℝ}

/-- A function with square integrable values is good. -/
theorem STL.of_two (mf : Measurable (Function.uncurry ff)) (h0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ x, ff t x = 0)
    (h2 : ∫⁻ t, ∫⁻ x, ‖ff t x‖ₑ ^ (2 : ℝ) < ⊤) : STL ff :=
  ⟨mf, fun R hR => (strip_holder (gg := fun t x => ‖ff t x‖ₑ) mf.enorm (fun t ht x => by
    simp [h0 t ht x]) hR).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2.ne)
      ENNReal.ofReal_lt_top)⟩

theorem strip_two_of_four (mf : Measurable (Function.uncurry ff))
    (h0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ x, ff t x = 0) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t, ∫⁻ x in Metric.ball (0 : E3) R, ‖ff t x‖ₑ ^ (2 : ℝ)
      ≤ (∫⁻ t, ∫⁻ x, ‖ff t x‖ₑ ^ (4 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (R ^ (3 / 2 : ℝ) * vb ^ (1 / 2 : ℝ)) := by
  refine (strip_holder (gg := fun t x => ‖ff t x‖ₑ ^ (2 : ℝ)) (mf.enorm.pow_const _) (fun t ht x => by
    simp [h0 t ht x]) hR).trans (le_of_eq ?_)
  simp only [← ENNReal.rpow_mul]
  norm_num

/-! ### Pairings of averages -/

theorem STL.stk_meas (h : STL ff) : Measurable (Function.uncurry (stk hh ff)) := by
  refine Measurable.const_mul ?_ _
  refine (StronglyMeasurable.integral_prod_right (f := fun (pp : ℝ × E3) (a : ℝ) =>
    ff (pp.1 + a) pp.2) ?_).measurable
  exact (h.meas.comp (by fun_prop : Measurable fun qq : (ℝ × E3) × ℝ =>
    (qq.1.1 + qq.2, qq.1.2))).stronglyMeasurable

/-- A family of bounded tests with common bounded support makes an integrable product. -/
theorem STL.integrable_fam (h : STL ff) {SS : Type} [MeasurableSpace SS] {mu : Measure SS}
    [IsFiniteMeasure mu] {ZZ : SS → ℝ × E3 → ℝ} (hZ : Measurable (Function.uncurry ZZ)) {rho MM : ℝ}
    (r0 : 0 < rho) (hb : ∀ s p, |ZZ s p| ≤ MM) (hs : ∀ s t x, rho ≤ ‖x‖ → ZZ s (t, x) = 0) :
    Integrable (fun qq : SS × (ℝ × E3) => ff qq.2.1 qq.2.2 * ZZ qq.1 qq.2) (mu.prod (volume.prod volume)) := by
  have mm : Measurable fun qq : SS × (ℝ × E3) => ff qq.2.1 qq.2.2 * ZZ qq.1 qq.2 :=
    (h.meas.comp measurable_snd).mul hZ
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ mm.enorm.aemeasurable]
  have key : ∀ s, ∫⁻ pp : ℝ × E3, ‖ff pp.1 pp.2 * ZZ s pp‖ₑ ∂(volume.prod volume)
      ≤ ENNReal.ofReal MM * ∫⁻ t, ∫⁻ x in Metric.ball (0 : E3) rho, ‖ff t x‖ₑ := by
    intro s
    have ms : Measurable fun pp : ℝ × E3 => ff pp.1 pp.2 * ZZ s pp :=
      mm.comp (measurable_prodMk_left (x := s))
    rw [lintegral_prod _ ms.enorm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : E3) rho
    · rw [indicator_of_mem hx, enorm_mul, mul_comm]
      gcongr
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb s (t, x))
    · rw [mem_ball_zero_iff, not_lt] at hx
      rw [hs s t x hx, mul_zero, enorm_zero]; exact zero_le
  refine (lintegral_mono key).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.int rho r0)) (measure_lt_top _ _)

/-- A single bounded test. -/
theorem STL.integrable_mul (h : STL ff) {ZZ : ℝ × E3 → ℝ} (hZ : Measurable ZZ) {rho MM : ℝ}
    (r0 : 0 < rho) (hb : ∀ p, |ZZ p| ≤ MM) (hs : ∀ t x, rho ≤ ‖x‖ → ZZ (t, x) = 0) :
    Integrable (fun pp : ℝ × E3 => ff pp.1 pp.2 * ZZ pp) (volume.prod volume) := by
  have := h.integrable_fam (mu := (Measure.dirac () : Measure Unit)) (ZZ := fun _ => ZZ)
    (hZ.comp measurable_snd) r0 (fun _ => hb) (fun _ => hs)
  have h2 := this.prod_right_ae
  rw [ae_dirac_eq] at h2
  exact h2

/-- The time pairing of an average. -/
theorem STL.stk_time (h : STL ff) {ZZ : ℝ × E3 → ℝ} (hZ : Measurable ZZ) {rho MM : ℝ}
    (r0 : 0 < rho) (hb : ∀ p, |ZZ p| ≤ MM) (hs : ∀ t x, rho ≤ ‖x‖ → ZZ (t, x) = 0) :
    Integrable (fun pp : ℝ × E3 => stk hh ff pp.1 pp.2 * ZZ pp) (volume.prod volume) ∧
    IntegrableOn (fun a => ∫ r, ∫ x, ff r x * ZZ (r - a, x)) (Ioo (0 : ℝ) hh) ∧
    ∫ t, ∫ x, stk hh ff t x * ZZ (t, x)
      = hh⁻¹ * ∫ a in Ioo (0 : ℝ) hh, ∫ r, ∫ x, ff r x * ZZ (r - a, x) := by
  let mu : Measure ℝ := volume.restrict (Ioo (0 : ℝ) hh)
  have hI := h.integrable_fam (mu := mu) (ZZ := fun a p => ZZ (p.1 - a, p.2))
    (hZ.comp (by fun_prop : Measurable fun qq : ℝ × (ℝ × E3) => (qq.2.1 - qq.1, qq.2.2)))
    r0 (fun _ _ => hb _) (fun s t x hx => hs _ x hx)
  -- shift the time
  have sh : MeasurePreserving (fun qq : ℝ × (ℝ × E3) => (qq.1, (qq.2.1 + qq.1, qq.2.2)))
      (mu.prod (volume.prod volume)) (mu.prod (volume.prod volume)) :=
    (MeasurePreserving.id mu).skew_product (g := fun (a : ℝ) (p : ℝ × E3) => (p.1 + a, p.2))
      (by fun_prop) (Eventually.of_forall fun a =>
        ((measurePreserving_add_right volume a).prod (MeasurePreserving.id volume)).map_eq)
  have hJ : Integrable (fun qq : ℝ × (ℝ × E3) => ff (qq.2.1 + qq.1) qq.2.2 * ZZ qq.2)
      (mu.prod (volume.prod volume)) := by
    refine (sh.integrable_comp_of_integrable hI).congr (Eventually.of_forall fun qq => ?_)
    simp only [Function.comp, add_sub_cancel_right]
  have hr := hI.prod_right_ae
  have hJ2 : Integrable (fun qq : (ℝ × E3) × ℝ => ff (qq.1.1 + qq.2) qq.1.2 * ZZ qq.1)
      ((volume.prod volume).prod mu) := hJ.swap
  refine ⟨?_, hI.integral_prod_left.congr ?_, ?_⟩
  · refine (hJ2.integral_prod_left.const_mul hh⁻¹).congr (Eventually.of_forall fun pp => ?_)
    simp only [stk, mu]; rw [integral_mul_const]; ring
  · filter_upwards [hr] with a ha
    exact integral_prod _ ha
  have e1 : ∀ t, ∫ x, stk hh ff t x * ZZ (t, x)
      = hh⁻¹ * ∫ x, ∫ a in Ioo (0 : ℝ) hh, ff (t + a) x * ZZ (t, x) := fun t => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [stk]; rw [integral_mul_const]; ring
  simp only [e1]
  rw [integral_const_mul]
  congr 1
  calc ∫ t, ∫ x, ∫ a in Ioo (0 : ℝ) hh, ff (t + a) x * ZZ (t, x)
      = ∫ pp : ℝ × E3, (∫ a in Ioo (0 : ℝ) hh, ff (pp.1 + a) pp.2 * ZZ pp) ∂(volume.prod volume) :=
        (integral_prod _ hJ2.integral_prod_left).symm
    _ = ∫ a in Ioo (0 : ℝ) hh, ∫ pp : ℝ × E3, ff (pp.1 + a) pp.2 * ZZ pp ∂(volume.prod volume) :=
        integral_integral_swap hJ2
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hr] with a ha
        rw [← integral_prod (f := fun pp : ℝ × E3 => ff pp.1 pp.2 * ZZ (pp.1 - a, pp.2)) ha]
        have emb : MeasurableEmbedding (Prod.map (fun r : ℝ => r + a) (id : E3 → E3)) :=
          (MeasurableEquiv.prodCongr (MeasurableEquiv.addRight a) (MeasurableEquiv.refl E3)).measurableEmbedding
        have mp : MeasurePreserving (Prod.map (fun r : ℝ => r + a) (id : E3 → E3))
            (volume.prod volume) (volume.prod volume) :=
          (measurePreserving_add_right volume a).prod (MeasurePreserving.id volume)
        have := mp.integral_comp emb (fun pp : ℝ × E3 => ff pp.1 pp.2 * ZZ (pp.1 - a, pp.2))
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun pp => ?_)
        simp [Prod.map]

/-- The pairing of an average at one time. -/
theorem STL.stk_pair (h : STL ff) {psi : E3 → ℝ} {rho MM : ℝ} (r0 : 0 < rho) (hp : TB psi rho MM) (tt : ℝ) :
    Integrable (fun r => ∫ x, ff r x * psi x) ∧
    ∫ x, stk hh ff tt x * psi x = hh⁻¹ * ∫ a in Ioo (0 : ℝ) hh, ∫ x, ff (tt + a) x * psi x := by
  have hI := h.integrable_mul (ZZ := fun p => psi p.2) (hp.cont.measurable.comp measurable_snd) r0
    (fun p => hp.bd _) (fun t x hx => hp.supp x hx)
  refine ⟨hI.integral_prod_left, ?_⟩
  have hJ : Integrable (fun pp : ℝ × E3 => ff (tt + pp.1) pp.2 * psi pp.2)
      ((volume.restrict (Ioo (0 : ℝ) hh)).prod volume) := by
    have h1 := ((measurePreserving_add_left (volume : Measure ℝ) tt).prod
      (MeasurePreserving.id (volume : Measure E3))).integrable_comp_of_integrable hI
    have h2 : Integrable (fun pp : ℝ × E3 => ff (tt + pp.1) pp.2 * psi pp.2) (volume.prod volume) := h1
    refine h2.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc ∫ x, stk hh ff tt x * psi x
      = ∫ x, hh⁻¹ * ∫ a in Ioo (0 : ℝ) hh, ff (tt + a) x * psi x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [stk]; rw [integral_mul_const]; ring
    _ = hh⁻¹ * ∫ x, ∫ a in Ioo (0 : ℝ) hh, ff (tt + a) x * psi x := integral_const_mul _ _
    _ = _ := by rw [integral_integral_swap (f := fun x a => ff (tt + a) x * psi x) hJ.swap]

/-- The square of an average. -/
theorem stk_sq_le (mf : Measurable (Function.uncurry ff)) (h0 : 0 < hh) (tt : ℝ) (AA : Set E3) :
    ∫⁻ x in AA, ‖stk hh ff tt x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal hh⁻¹ * ∫⁻ r, ∫⁻ x in AA, ‖ff r x‖ₑ ^ (2 : ℝ) := by
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have ms : ∀ x, Measurable fun a => ‖ff (tt + a) x‖ₑ := fun x =>
    (mf.comp (by fun_prop : Measurable fun a : ℝ => (tt + a, x))).enorm
  have pt : ∀ x, ‖stk hh ff tt x‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal hh⁻¹ * ∫⁻ a in Ioo (0 : ℝ) hh, ‖ff (tt + a) x‖ₑ ^ (2 : ℝ) := fun x => by
    have h1 : ‖stk hh ff tt x‖ₑ ≤ ENNReal.ofReal hh⁻¹ *
        ((∫⁻ a in Ioo (0 : ℝ) hh, ‖ff (tt + a) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal hh ^ (1 / 2 : ℝ)) := by
      rw [stk, enorm_mul, Real.enorm_of_nonneg (by positivity)]
      gcongr
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) hh)) hc
        (ms x).aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
      simpa using key
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    have h3 : ENNReal.ofReal hh⁻¹ * ENNReal.ofReal hh = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
    calc ENNReal.ofReal hh⁻¹ ^ 2 * ((∫⁻ a in Ioo (0 : ℝ) hh, ‖ff (tt + a) x‖ₑ ^ 2) * ENNReal.ofReal hh)
        = (ENNReal.ofReal hh⁻¹ * ENNReal.ofReal hh) * (ENNReal.ofReal hh⁻¹
          * ∫⁻ a in Ioo (0 : ℝ) hh, ‖ff (tt + a) x‖ₑ ^ 2) := by ring
      _ = _ := by rw [h3, one_mul]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  have mj : Measurable fun pp : E3 × ℝ => ‖ff (tt + pp.2) pp.1‖ₑ ^ (2 : ℝ) :=
    (mf.comp (by fun_prop : Measurable fun pp : E3 × ℝ => (tt + pp.2, pp.1))).enorm.pow_const _
  rw [lintegral_lintegral_swap mj.aemeasurable]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  exact lintegral_add_left_eq_self (fun r => ∫⁻ x in AA, ‖ff r x‖ₑ ^ (2 : ℝ)) tt

end

end NoFeller.Ray
