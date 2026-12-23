-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhaseShift

@[expose] public section

/-!
# Averages in the phase, and the change of the period
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Bounded measurable, periodic, with bounded support in space. -/
structure BP (C r : ℝ) (ps : ℝ × E3 → ℝ) : Prop where
  meas : Measurable ps
  per : ∀ t y, ps (t + 1, y) = ps (t, y)
  bd : ∀ q, |ps q| ≤ C
  supp : ∀ q, ps q ≠ 0 → ‖q.2‖ ≤ r

theorem PT.bp {ps : ℝ × E3 → ℝ} (h : PT 1 ps) : ∃ C r, BP C r ps := by
  obtain ⟨C, _, hC⟩ := h.bounded one_pos
  obtain ⟨r, hr⟩ := h.support
  exact ⟨C, r, h.measurable, fun t y => h.periodic (t, y), hC, hr⟩

/-- Measurable, periodic, in `L^p` over a period. -/
structure LP1 (FF : ℝ × E3 → ℝ) : Prop where
  meas : Measurable FF
  per : ∀ t y, FF (t + 1, y) = FF (t, y)
  mem : MemLp FF pX (perMeas 1)

section
variable {C r : ℝ} {ps FF : ℝ × E3 → ℝ}

theorem LP1.int (hF : LP1 FF) (hp : BP C r ps) : Integrable (fun q => FF q * ps q) (perMeas 1) :=
  int_lp hF.mem hp.meas.aestronglyMeasurable hp.bd hp.supp

theorem LP1.trs (hF : LP1 FF) (sg : ℝ) : LP1 (trs sg FF) := by
  have m1 : Measurable (Ray.trs sg FF) := hF.meas.comp ((measurable_fst.add_const sg).prodMk measurable_snd)
  refine ⟨m1, fun t y => ?_, ?_⟩
  · simp only [Ray.trs]
    rw [show t + 1 + sg = t + sg + 1 by ring, hF.per]
  · change nrm _ < ⊤
    rw [nrm_trs hF.meas hF.per]; exact hF.mem.eLpNorm_lt_top

theorem BP.tsh (hp : BP C r ps) (sg : ℝ) : BP C r (tsh sg ps) := by
  refine ⟨hp.meas.comp ((measurable_fst.sub_const sg).prodMk measurable_snd), fun t y => ?_, fun q => hp.bd _,
    fun q hq => hp.supp (q.1 - sg, q.2) hq⟩
  simp only [Ray.tsh]
  rw [show t + 1 - sg = t - sg + 1 by ring, hp.per]

/-- A translation moves to the test. -/
theorem shift_pair (hF : LP1 FF) (hp : BP C r ps) (sg : ℝ) :
    ∫ q, Ray.trs sg FF q * ps q ∂perMeas 1 = ∫ q, FF q * Ray.tsh sg ps q ∂perMeas 1 := by
  have i1 := hF.int (hp.tsh sg)
  have i2 := (hF.trs sg).int hp
  have e : ∀ p : ℝ × E3, (fun q => FF q * Ray.tsh sg ps q) (p - (-sg, 0)) = Ray.trs sg FF p * ps p := by
    intro p
    have e1 : p - ((-sg, 0) : ℝ × E3) = (p.1 + sg, p.2) := by ext <;> simp
    simp only [e1, Ray.trs, Ray.tsh, add_sub_cancel_right]
  have := per_shift one_pos (ff := fun q => FF q * Ray.tsh sg ps q)
    (fun t y => by rw [hF.per, (hp.tsh sg).per]) i1 (-sg, 0) (by simpa only [e] using i2)
  simpa only [e] using this

/-- The uniform probability measure on `(0, h]`. -/
noncomputable def kap (h : ℝ) : Measure ℝ := (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)

theorem kap_prob {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (kap h) := by
  refine ⟨?_⟩
  rw [kap, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hh) ENNReal.ofReal_ne_top

theorem kap_mem (h : ℝ) : ∀ᵐ sg ∂kap h, sg ∈ Ioc 0 h :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

theorem kap_int {h : ℝ} (hh : 0 < h) (gg : ℝ → ℝ) : ∫ sg, gg sg ∂kap h = h⁻¹ * ∫ sg in (0 : ℝ)..h, gg sg := by
  rw [kap, integral_smul_measure, intervalIntegral.integral_of_le hh.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le,
    smul_eq_mul]

/-- The average over the phases in `(θ, θ + h]`. -/
noncomputable def avg (h : ℝ) (FF : ℝ × E3 → ℝ) (q : ℝ × E3) : ℝ := ∫ sg, FF (q.1 + sg, q.2) ∂kap h

theorem meas_shift (hF : Measurable FF) : Measurable fun z : (ℝ × E3) × ℝ => FF (z.1.1 + z.2, z.1.2) :=
  hF.comp (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk (measurable_snd.comp measurable_fst))

theorem fub_trs (hF : LP1 FF) (hp : BP C r ps) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : (ℝ × E3) × ℝ => FF (z.1.1 + z.2, z.1.2) * ps z.1) ((perMeas 1).prod (kap h)) := by
  haveI := kap_prob hh
  have m1 : Measurable fun z : (ℝ × E3) × ℝ => FF (z.1.1 + z.2, z.1.2) * ps z.1 :=
    (meas_shift hF.meas).mul (hp.meas.comp measurable_fst)
  rw [integrable_prod_iff' m1.aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall fun sg => (hF.trs sg).int hp
  · have hF' : LP1 fun q => |FF q| := ⟨hF.meas.abs, fun t y => by rw [hF.per], hF.mem.norm⟩
    have hp' : BP C r fun q => |ps q| := ⟨hp.meas.abs, fun t y => by rw [hp.per], fun q => by rw [abs_abs]; exact hp.bd q,
      fun q hq => hp.supp q (abs_ne_zero.1 hq)⟩
    set ball1 : ℝ × E3 → ℝ := (univ ×ˢ Metric.closedBall (0 : E3) r).indicator fun _ => |C|
    have mS : MeasurableSet (univ ×ˢ Metric.closedBall (0 : E3) r : Set (ℝ × E3)) :=
      MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
    have hb : BP |C| r ball1 := by
      refine ⟨measurable_const.indicator mS, fun t y => ?_, fun q => ?_, fun q hq => ?_⟩
      · by_cases hy : y ∈ Metric.closedBall (0 : E3) r
        · simp only [ball1]
          rw [indicator_of_mem (show ((t + 1, y) : ℝ × E3) ∈ univ ×ˢ Metric.closedBall (0 : E3) r from ⟨mem_univ _, hy⟩),
            indicator_of_mem (show ((t, y) : ℝ × E3) ∈ univ ×ˢ Metric.closedBall (0 : E3) r from ⟨mem_univ _, hy⟩)]
        · simp only [ball1]
          rw [indicator_of_notMem (fun h' => hy h'.2), indicator_of_notMem (fun h' => hy h'.2)]
      · simp only [ball1, indicator]
        split_ifs
        · rw [abs_abs]
        · rw [abs_zero]; exact abs_nonneg _
      · by_contra hc
        refine hq (indicator_of_notMem (fun h' => hc ?_) _)
        simpa using h'.2
    refine Integrable.of_bound (C := ∫ q, |FF q| * ball1 q ∂perMeas 1) ?_ (Eventually.of_forall fun sg => ?_)
    · exact m1.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
      have e : ∫ q, ‖FF (q.1 + sg, q.2) * ps q‖ ∂perMeas 1 = ∫ q, Ray.trs sg (fun q => |FF q|) q * |ps q| ∂perMeas 1 := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [norm_mul, Real.norm_eq_abs, Ray.trs]
      change ∫ q, ‖FF (q.1 + sg, q.2) * ps q‖ ∂perMeas 1 ≤ _
      rw [e, shift_pair hF' hp' sg]
      refine integral_mono (hF'.int (hp'.tsh sg)) (hF'.int hb) fun q => ?_
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases h1 : Ray.tsh sg (fun q => |ps q|) q = 0
      · rw [h1]
        exact indicator_nonneg (fun _ _ => abs_nonneg _) _
      · have h2 := (hp'.tsh sg).supp q h1
        simp only [ball1]
        rw [indicator_of_mem (show q ∈ univ ×ˢ Metric.closedBall (0 : E3) r from ⟨mem_univ _, by simpa using h2⟩)]
        exact (hp.bd _).trans (le_abs_self _)

/-- The pairing of an average. -/
theorem avg_pair (hF : LP1 FF) (hp : BP C r ps) {h : ℝ} (hh : 0 < h) :
    ∫ q, avg h FF q * ps q ∂perMeas 1 = ∫ sg, (∫ q, trs sg FF q * ps q ∂perMeas 1) ∂kap h := by
  haveI := kap_prob hh
  have := integral_integral_swap (f := fun q sg => FF (q.1 + sg, q.2) * ps q) (fub_trs hF hp hh)
  refine Eq.trans ?_ this
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [integral_mul_const]; rfl

theorem avg_meas (hF : Measurable FF) {h : ℝ} (hh : 0 < h) : Measurable (avg h FF) := by
  haveI := kap_prob hh
  exact ((meas_shift hF).stronglyMeasurable.integral_prod_right').measurable

/-- The norm of the difference between an average and the function. -/
theorem avg_sub_le (hF : LP1 FF) {h : ℝ} (hh : 0 < h) {om : ℝ≥0∞}
    (ho : ∀ sg ∈ Ioc 0 h, nrm (fun q => trs sg FF q - FF q) ≤ om) : nrm (fun q => avg h FF q - FF q) ≤ om := by
  haveI := kap_prob hh
  have mA : Measurable fun q => avg h FF q - FF q := (avg_meas hF.meas hh).sub hF.meas
  have mD : Measurable fun z : (ℝ × E3) × ℝ => FF (z.1.1 + z.2, z.1.2) - FF z.1 :=
    (meas_shift hF.meas).sub (hF.meas.comp measurable_fst)
  have key : ∀ᵐ q ∂perMeas 1, ‖avg h FF q - FF q‖ₑ ^ (11 / 4 : ℝ)
      ≤ ∫⁻ sg, ‖FF (q.1 + sg, q.2) - FF q‖ₑ ^ (11 / 4 : ℝ) ∂kap h := by
    -- almost every slice is integrable
    have fin : ∫⁻ q, ∫⁻ sg, ‖FF (q.1 + sg, q.2)‖ₑ ^ (11 / 4 : ℝ) ∂kap h ∂perMeas 1 < ⊤ := by
      have mm : Measurable fun z : (ℝ × E3) × ℝ => ‖FF (z.1.1 + z.2, z.1.2)‖ₑ ^ (11 / 4 : ℝ) :=
        (meas_shift hF.meas).enorm.pow_const _
      rw [lintegral_lintegral_swap mm.aemeasurable]
      have : ∀ sg, ∫⁻ q, ‖FF (q.1 + sg, q.2)‖ₑ ^ (11 / 4 : ℝ) ∂perMeas 1 = nrm FF ^ (11 / 4 : ℝ) := fun sg => by
        rw [← nrm_trs hF.meas hF.per sg, nrm_pow (hF.trs sg).meas]
        exact lintegral_prod _ ((hF.trs sg).meas.enorm.pow_const _).aemeasurable
      simp only [this]
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF.mem.eLpNorm_ne_top
    have mm2 : Measurable fun q : ℝ × E3 => ∫⁻ sg, ‖FF (q.1 + sg, q.2)‖ₑ ^ (11 / 4 : ℝ) ∂kap h :=
      ((meas_shift hF.meas).enorm.pow_const _).lintegral_prod_right'
    filter_upwards [ae_lt_top mm2 fin.ne] with q hq
    have m1 : Measurable fun sg : ℝ => FF (q.1 + sg, q.2) := hF.meas.comp (by fun_prop)
    have h1 : MemLp (fun sg => FF (q.1 + sg, q.2)) pX (kap h) := by
      change eLpNorm _ _ _ < ⊤
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top m1.aestronglyMeasurable, pX_toReal]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hq.ne
    have i1 : Integrable (fun sg => FF (q.1 + sg, q.2)) (kap h) := memLp_one_iff_integrable.1 (h1.mono_exponent Fact.out)
    have e1 : avg h FF q - FF q = ∫ sg, (FF (q.1 + sg, q.2) - FF q) ∂kap h := by
      rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
    have m2 : Measurable fun sg : ℝ => FF (q.1 + sg, q.2) - FF q := m1.sub_const _
    have e2 : ‖avg h FF q - FF q‖ₑ ≤ eLpNorm (fun sg => FF (q.1 + sg, q.2) - FF q) pX (kap h) := by
      rw [e1]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm m2.aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le Fact.out
    refine (ENNReal.rpow_le_rpow e2 (by norm_num)).trans (le_of_eq ?_)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top m2.aestronglyMeasurable, pX_toReal, ← ENNReal.rpow_mul]
    norm_num
  have h2 : nrm (fun q => avg h FF q - FF q) ^ (11 / 4 : ℝ) ≤ om ^ (11 / 4 : ℝ) := by
    have e3 := nrm_pow mA
    rw [← lintegral_prod _ (mA.enorm.pow_const _).aemeasurable] at e3
    rw [e3]
    refine (lintegral_mono_ae key).trans ?_
    have mm : Measurable fun z : (ℝ × E3) × ℝ => ‖FF (z.1.1 + z.2, z.1.2) - FF z.1‖ₑ ^ (11 / 4 : ℝ) := mD.enorm.pow_const _
    rw [lintegral_lintegral_swap mm.aemeasurable]
    have : ∀ᵐ sg ∂kap h, ∫⁻ q, ‖FF (q.1 + sg, q.2) - FF q‖ₑ ^ (11 / 4 : ℝ) ∂perMeas 1 ≤ om ^ (11 / 4 : ℝ) := by
      filter_upwards [kap_mem h] with sg hsg
      have mt : Measurable fun q => trs sg FF q - FF q := (hF.trs sg).meas.sub hF.meas
      have e4 := nrm_pow mt
      rw [← lintegral_prod _ (mt.enorm.pow_const _).aemeasurable] at e4
      refine le_trans (le_of_eq e4.symm) (ENNReal.rpow_le_rpow (ho sg hsg) (by norm_num))
    refine (lintegral_mono_ae this).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 11 / 4)).1 h2

theorem LP1.avg (hF : LP1 FF) {h : ℝ} (hh : 0 < h) : LP1 (avg h FF) := by
  refine ⟨avg_meas hF.meas hh, fun t y => ?_, ?_⟩
  · simp only [Ray.avg]
    refine integral_congr_ae (Eventually.of_forall fun sg => ?_)
    beta_reduce
    rw [show t + 1 + sg = t + sg + 1 by ring, hF.per]
  · have h1 : nrm (fun q => Ray.avg h FF q - FF q) ≤ nrm FF + nrm FF := by
      refine avg_sub_le hF hh fun sg _ => ?_
      refine (eLpNorm_sub_le Fact.out).trans (add_le_add_left (le_of_eq ?_) _)
      exact nrm_trs hF.meas hF.per sg
    have h2 : MemLp (fun q => Ray.avg h FF q - FF q) pX (perMeas 1) :=
      h1.trans_lt (ENNReal.add_lt_top.2 ⟨hF.mem.eLpNorm_lt_top, hF.mem.eLpNorm_lt_top⟩)
    have := h2.add hF.mem
    refine this.ae_eq (Eventually.of_forall fun q => ?_)
    simp

/-- The difference quotient in the phase. -/
noncomputable def dqt (h : ℝ) (FF : ℝ × E3 → ℝ) (q : ℝ × E3) : ℝ := h⁻¹ * (trs h FF q - FF q)

theorem LP1.dqt (hF : LP1 FF) (h : ℝ) : LP1 (dqt h FF) := by
  refine ⟨((hF.trs h).meas.sub hF.meas).const_mul _, fun t y => ?_, ((hF.trs h).mem.sub hF.mem).const_mul _⟩
  simp only [Ray.dqt]
  rw [(hF.trs h).per, hF.per]

/-- The derivative of an average is the difference quotient. -/
theorem avg_dT (hF : LP1 FF) (hp : PT 1 ps) {h : ℝ} (hh : 0 < h) :
    ∫ q, avg h FF q * dT ps q ∂perMeas 1 = -∫ q, dqt h FF q * ps q ∂perMeas 1 := by
  haveI := kap_prob hh
  obtain ⟨C1, r1, b1⟩ := hp.dT.bp
  obtain ⟨C0, r0, b0⟩ := hp.bp
  rw [avg_pair hF b1 hh]
  simp only [shift_pair hF b1]
  -- Fubini
  have mS : MeasurableSet (univ ×ˢ Metric.closedBall (0 : E3) r1 : Set (ℝ × E3)) :=
    MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have i1 : Integrable (fun z : (ℝ × E3) × ℝ => FF z.1 * tsh z.2 (dT ps) z.1) ((perMeas 1).prod (kap h)) := by
    have hb : BP 1 r1 ((univ ×ˢ Metric.closedBall (0 : E3) r1).indicator fun _ => (1 : ℝ)) := by
      refine ⟨measurable_const.indicator mS, fun t y => ?_, fun q => ?_, fun q hq => ?_⟩
      · by_cases hy : y ∈ Metric.closedBall (0 : E3) r1
        · rw [indicator_of_mem (show ((t + 1, y) : ℝ × E3) ∈ univ ×ˢ Metric.closedBall (0 : E3) r1 from ⟨mem_univ _, hy⟩),
            indicator_of_mem (show ((t, y) : ℝ × E3) ∈ univ ×ˢ Metric.closedBall (0 : E3) r1 from ⟨mem_univ _, hy⟩)]
        · rw [indicator_of_notMem (fun h' => hy h'.2), indicator_of_notMem (fun h' => hy h'.2)]
      · simp only [indicator]
        split_ifs <;> simp
      · by_contra hc
        refine hq (indicator_of_notMem (fun h' => hc ?_) _)
        simpa using h'.2
    have a1 := (hF.int hb).mul_prod (ν := kap h) (integrable_const (1 : ℝ))
    have mz : Measurable fun z : (ℝ × E3) × ℝ => tsh z.2 (dT ps) z.1 :=
      b1.meas.comp (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    have a2 := a1.bdd_mul (c := C1) mz.aestronglyMeasurable (Eventually.of_forall fun z => b1.bd _)
    refine a2.congr (Eventually.of_forall fun z => ?_)
    beta_reduce
    by_cases h1 : tsh z.2 (dT ps) z.1 = 0
    · rw [h1, zero_mul, mul_zero]
    · have h2 := (b1.tsh z.2).supp z.1 h1
      rw [indicator_of_mem (show z.1 ∈ univ ×ˢ Metric.closedBall (0 : E3) r1 from ⟨mem_univ _, by simpa using h2⟩)]
      ring
  have sw := integral_integral_swap (f := fun q sg => FF q * tsh sg (dT ps) q) i1
  rw [← sw]
  have e1 : ∀ q : ℝ × E3, ∫ sg, FF q * tsh sg (dT ps) q ∂kap h = h⁻¹ * (FF q * ps q - FF q * tsh h ps q) := by
    intro q
    rw [integral_const_mul, kap_int hh]
    have hd : ∀ sg : ℝ, HasDerivAt (fun sg => -tsh sg ps q) (tsh sg (dT ps) q) sg := by
      intro sg
      have h1 : HasDerivAt (fun sg : ℝ => ((q.1 - sg, q.2) : ℝ × E3)) (-1, 0) sg :=
        ((hasDerivAt_id sg).const_sub q.1).prodMk (hasDerivAt_const _ _)
      have h2 := ((hp.smooth.differentiable (by simp) (q.1 - sg, q.2)).hasFDerivAt.comp_hasDerivAt sg h1).neg
      refine h2.congr_deriv ?_
      have e : ((-1, 0) : ℝ × E3) = -((1, 0) : ℝ × E3) := by simp
      rw [e, map_neg, neg_neg]; rfl
    have hc : Continuous fun sg : ℝ => tsh sg (dT ps) q :=
      (contDiff_dT hp.smooth).continuous.comp (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun sg _ => hd sg) (hc.intervalIntegrable _ _)]
    have e0 : tsh 0 ps q = ps q := by simp [tsh]
    rw [e0]; ring
  simp only [e1]
  have j1 := hF.int b0
  have j2 := hF.int (b0.tsh h)
  have j3 := (hF.trs h).int b0
  rw [integral_const_mul, integral_sub j1 j2, ← shift_pair hF b0 h]
  have e2 : ∀ q, dqt h FF q * ps q = h⁻¹ * (trs h FF q * ps q - FF q * ps q) := fun q => by simp only [dqt]; ring
  simp only [e2]
  rw [integral_const_mul, integral_sub j3 j1]
  ring

end

end NoFeller.Ray
