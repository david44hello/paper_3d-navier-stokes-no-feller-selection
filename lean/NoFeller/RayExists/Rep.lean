-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Heat

@[expose] public section

/-!
# Heat potentials with an integrable kernel, and a singular Grönwall lemma
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-! ### The singular time weight -/

theorem lintegral_inv_sqrt {tau : ℝ} (h : 0 ≤ tau) :
    ∫⁻ c in Ioo (0 : ℝ) tau, ENNReal.ofReal (√c)⁻¹ = ENNReal.ofReal (2 * √tau) := by
  have e : ∀ c ∈ Ioo (0 : ℝ) tau, (√c)⁻¹ = c ^ (-(1 / 2) : ℝ) := fun c hc => by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hc.1.le]
  have i1 : IntervalIntegrable (fun c : ℝ => c ^ (-(1 / 2) : ℝ)) volume 0 tau :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [setLIntegral_congr_fun measurableSet_Ioo fun c hc => by rw [e c hc],
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).1 i1)
      ((ae_restrict_mem measurableSet_Ioo).mono fun c hc => Real.rpow_nonneg hc.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    integral_rpow (Or.inl (by norm_num))]
  congr 1
  rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num
  ring

theorem lintegral_beta {tau : ℝ} (h : 0 < tau) :
    ∫⁻ c in Ioo (0 : ℝ) tau, ENNReal.ofReal (√c)⁻¹ * ENNReal.ofReal (√(tau - c))⁻¹ ≤ 6 := by
  have hs : 0 < √tau := Real.sqrt_pos.2 h
  have h1 : ∀ c ∈ Ioo (0 : ℝ) tau, ENNReal.ofReal (√c)⁻¹ * ENNReal.ofReal (√(tau - c))⁻¹
      ≤ ENNReal.ofReal (3 / 2 * (√tau)⁻¹) *
        (ENNReal.ofReal (√c)⁻¹ + ENNReal.ofReal (√(tau - c))⁻¹) := by
    intro c hc
    have h0 : 0 < √c := Real.sqrt_pos.2 hc.1
    have h0' : 0 < √(tau - c) := Real.sqrt_pos.2 (by linarith [hc.2])
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q1 : √c ^ 2 = c := Real.sq_sqrt hc.1.le
    have q2 : √(tau - c) ^ 2 = tau - c := Real.sq_sqrt (by linarith [hc.2])
    have q3 : √tau ^ 2 = tau := Real.sq_sqrt h.le
    have k1 : √tau ≤ √c + √(tau - c) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [mul_pos h0 h0']
    have k2 : (√c)⁻¹ * (√(tau - c))⁻¹ * √tau ≤ (√c)⁻¹ + (√(tau - c))⁻¹ := by
      have : (√c)⁻¹ + (√(tau - c))⁻¹ = (√c)⁻¹ * (√(tau - c))⁻¹ * (√c + √(tau - c)) := by
        field_simp; ring
      rw [this]; gcongr
    calc (√c)⁻¹ * (√(tau - c))⁻¹ = (√tau)⁻¹ * ((√c)⁻¹ * (√(tau - c))⁻¹ * √tau) := by
          field_simp
      _ ≤ (√tau)⁻¹ * ((√c)⁻¹ + (√(tau - c))⁻¹) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (√tau)⁻¹ * ((√c)⁻¹ + (√(tau - c))⁻¹) := by positivity
          linarith
  have r : ∫⁻ c in Ioo (0 : ℝ) tau, ENNReal.ofReal (√(tau - c))⁻¹ = ENNReal.ofReal (2 * √tau) := by
    rw [← lintegral_inv_sqrt h.le, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self (fun c => (Ioo (0 : ℝ) tau).indicator
        (fun c => ENNReal.ofReal (√c)⁻¹) c) tau]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ Ioo (0 : ℝ) tau
    · have hc' : tau - c ∈ Ioo (0 : ℝ) tau := ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [indicator_of_mem hc, indicator_of_mem hc']
    · have hc' : tau - c ∉ Ioo (0 : ℝ) tau := fun h' => hc ⟨by linarith [h'.2], by linarith [h'.1]⟩
      rw [indicator_of_notMem hc, indicator_of_notMem hc']
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    lintegral_inv_sqrt h.le, r, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  have : 3 / 2 * (√tau)⁻¹ * (2 * √tau + 2 * √tau) = 6 := by field_simp; norm_num
  rw [this]; norm_num

/-- The singular Grönwall lemma for a norm of a function of time and space. -/
theorem gronwall {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} {DD : ℝ → E3 → VV} {ss bb : ℝ} {AA cc BB : ℝ≥0∞}
    (hB : BB ≠ ⊤) (hD : ∀ t ∈ Ioo ss bb, NN (fun x => ‖DD t x‖ₑ) ≤ BB)
    (h : ∀ beta : ℝ → ℝ≥0∞, Measurable beta →
      (∀ r ∈ Ioo ss bb, NN (fun x => ‖DD r x‖ₑ) ≤ beta r) → ∀ t ∈ Ioo ss bb,
        NN (fun x => ‖DD t x‖ₑ) ≤ AA * ENNReal.ofReal (√(t - ss))⁻¹
          + cc * ∫⁻ c in Ioo (0 : ℝ) (t - ss), ENNReal.ofReal (√c)⁻¹ * beta (t - c))
    (hT : cc * 6 * ENNReal.ofReal √(bb - ss) ≤ 1 / 2) :
    ∀ t ∈ Ioo ss bb, NN (fun x => ‖DD t x‖ₑ) ≤ 2 * AA * ENNReal.ofReal (√(t - ss))⁻¹ := by
  set Sig : ℝ≥0∞ := ⨆ t ∈ Ioo ss bb, ENNReal.ofReal √(t - ss) * NN (fun x => ‖DD t x‖ₑ) with hS
  have inv : ∀ t ∈ Ioo ss bb, ENNReal.ofReal (√(t - ss))⁻¹ * ENNReal.ofReal √(t - ss) = 1 := by
    intro t ht
    have : 0 < √(t - ss) := Real.sqrt_pos.2 (by linarith [ht.1])
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ this.ne', ENNReal.ofReal_one]
  have hfin : Sig ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := √(bb - ss))) hB)
      (iSup₂_le fun t ht => mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) (hD t ht))
    linarith [ht.2]
  have hle : ∀ r ∈ Ioo ss bb, NN (fun x => ‖DD r x‖ₑ) ≤ Sig * ENNReal.ofReal (√(r - ss))⁻¹ := by
    intro r hr
    have h1 : ENNReal.ofReal √(r - ss) * NN (fun x => ‖DD r x‖ₑ) ≤ Sig :=
      le_iSup₂ (f := fun t (_ : t ∈ Ioo ss bb) =>
        ENNReal.ofReal √(t - ss) * NN (fun x => ‖DD t x‖ₑ)) r hr
    calc NN (fun x => ‖DD r x‖ₑ)
        = (ENNReal.ofReal (√(r - ss))⁻¹ * ENNReal.ofReal √(r - ss)) * NN (fun x => ‖DD r x‖ₑ) := by
          rw [inv r hr, one_mul]
      _ = (ENNReal.ofReal √(r - ss) * NN (fun x => ‖DD r x‖ₑ)) * ENNReal.ofReal (√(r - ss))⁻¹ := by
          ring
      _ ≤ _ := by gcongr
  have key := h (fun r => Sig * ENNReal.ofReal (√(r - ss))⁻¹) (by fun_prop) hle
  have hS2 : Sig ≤ AA + Sig / 2 := by
    refine iSup₂_le fun t ht => ?_
    have ht0 : 0 < t - ss := by linarith [ht.1]
    have i1 : ∫⁻ c in Ioo (0 : ℝ) (t - ss), ENNReal.ofReal (√c)⁻¹ *
        (Sig * ENNReal.ofReal (√(t - c - ss))⁻¹) ≤ Sig * 6 := by
      calc _ = ∫⁻ c in Ioo (0 : ℝ) (t - ss), Sig * (ENNReal.ofReal (√c)⁻¹ *
              ENNReal.ofReal (√(t - ss - c))⁻¹) := by
            refine lintegral_congr fun c => ?_
            rw [show t - c - ss = t - ss - c by ring]; ring
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ hfin]
            gcongr; exact lintegral_beta ht0
    calc ENNReal.ofReal √(t - ss) * NN (fun x => ‖DD t x‖ₑ)
        ≤ ENNReal.ofReal √(t - ss) * (AA * ENNReal.ofReal (√(t - ss))⁻¹ + cc * (Sig * 6)) := by
          gcongr; exact (key t ht).trans (by gcongr)
      _ = AA * (ENNReal.ofReal (√(t - ss))⁻¹ * ENNReal.ofReal √(t - ss))
          + (cc * 6 * ENNReal.ofReal √(t - ss)) * Sig := by ring
      _ ≤ AA * 1 + (cc * 6 * ENNReal.ofReal √(bb - ss)) * Sig := by
          rw [inv t ht]
          gcongr
          exact ht.2.le
      _ ≤ AA * 1 + (1 / 2) * Sig := by gcongr
      _ = _ := by rw [mul_one, one_div, ENNReal.div_eq_inv_mul]
  have hS3 : Sig ≤ 2 * AA := by
    have h2 : Sig / 2 + Sig / 2 ≤ AA + Sig / 2 := by rw [ENNReal.add_halves]; exact hS2
    have h3 : Sig / 2 ≤ AA :=
      (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hfin (by norm_num))).1 h2
    calc Sig = 2 * (Sig / 2) := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ _ := by gcongr
  intro t ht
  exact (hle t ht).trans (by gcongr)

/-! ### Heat potentials -/

/-- The potential `∫_0^τ ∫ c^{-1/2} H_z(t - c, x - √c z) dz dc`. -/
noncomputable def pot (HH : E3 → ℝ → E3 → VV) (tau tt : ℝ) (xx : E3) : VV :=
  ∫ pp in Ioo (0 : ℝ) tau ×ˢ (univ : Set E3),
    (√pp.1)⁻¹ • HH pp.2 (tt - pp.1) (xx - √pp.1 • pp.2)

/-- A source that is measurable and dominated by an integrable function of `z`, for times in
`(a, b)`. -/
structure Dom1 (aa bb : ℝ) (HH : E3 → ℝ → E3 → VV) (kk : E3 → ℝ) : Prop where
  sm : StronglyMeasurable fun qq : E3 × ℝ × E3 => HH qq.1 qq.2.1 qq.2.2
  int : Integrable kk
  meas : Measurable kk
  le : ∀ z, ∀ r ∈ Ioo aa bb, ∀ x, ‖HH z r x‖ ≤ kk z

theorem integrableOn_weight {tau : ℝ} (htau : 0 ≤ tau) {kk : E3 → ℝ} (hk : Integrable kk) :
    IntegrableOn (fun pp : ℝ × E3 => (√pp.1)⁻¹ * kk pp.2) (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) := by
  have h1 : IntegrableOn (fun c : ℝ => (√c)⁻¹) (Ioo (0 : ℝ) tau) := by
    refine ⟨(by fun_prop : Measurable fun c : ℝ => (√c)⁻¹).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono fun c => ?_)
      (by rw [lintegral_inv_sqrt htau]; exact ENNReal.ofReal_lt_top : ∫⁻ c in Ioo (0 : ℝ) tau,
        ENNReal.ofReal (√c)⁻¹ < ⊤)
    rw [Real.enorm_of_nonneg (by positivity)]
  have h2 := h1.mul_prod (hk.integrableOn (s := univ))
  rwa [Measure.prod_restrict] at h2

theorem Dom1.integrableOn {aa bb : ℝ} {HH : E3 → ℝ → E3 → VV} {kk : E3 → ℝ}
    (h : Dom1 aa bb HH kk) {tau tt : ℝ} (h0 : 0 ≤ tau) (h1 : aa ≤ tt - tau) (h2 : tt ≤ bb)
    (xx : E3) :
    IntegrableOn (fun pp : ℝ × E3 => (√pp.1)⁻¹ • HH pp.2 (tt - pp.1) (xx - √pp.1 • pp.2))
      (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) := by
  refine (integrableOn_weight h0 h.int).mono' ?_ ?_
  · refine StronglyMeasurable.aestronglyMeasurable ?_
    refine (by fun_prop : Measurable fun pp : ℝ × E3 => (√pp.1)⁻¹).stronglyMeasurable.smul ?_
    exact h.sm.comp_measurable (g := fun pp : ℝ × E3 => (pp.2, tt - pp.1, xx - √pp.1 • pp.2))
      (by fun_prop)
  · refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun pp hp => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hp1 := hp.1
    gcongr
    exact h.le _ _ ⟨by linarith [hp1.2], by linarith [hp1.1]⟩ _

/-- The norm of a potential. -/
theorem IsNorm.pot_le {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {HH : E3 → ℝ → E3 → VV}
    (hH : StronglyMeasurable fun qq : E3 × ℝ × E3 => HH qq.1 qq.2.1 qq.2.2)
    {AA : Set ℝ} (hA : MeasurableSet AA) {kk : E3 → ℝ≥0∞} (hk : Measurable kk)
    {beta : ℝ → ℝ≥0∞} (hb : Measurable beta) {tt : ℝ}
    (h : ∀ z, ∀ c ∈ AA, NN (fun x => ‖HH z (tt - c) x‖ₑ) ≤ kk z * beta (tt - c)) :
    NN (fun x => ‖∫ pp in AA ×ˢ (univ : Set E3),
        (√pp.1)⁻¹ • HH pp.2 (tt - pp.1) (x - √pp.1 • pp.2)‖ₑ)
      ≤ (∫⁻ z, kk z) * ∫⁻ c in AA, ENNReal.ofReal (√c)⁻¹ * beta (tt - c) := by
  classical
  let FF : ℝ × E3 → E3 → ℝ≥0∞ := fun pp x => (AA ×ˢ (univ : Set E3)).indicator
    (fun pp => ‖(√pp.1)⁻¹ • HH pp.2 (tt - pp.1) (x - √pp.1 • pp.2)‖ₑ) pp
  let bb : ℝ × E3 → ℝ≥0∞ := (AA ×ˢ (univ : Set E3)).indicator
    fun pp => ENNReal.ofReal (√pp.1)⁻¹ * beta (tt - pp.1) * kk pp.2
  have hAu : MeasurableSet (AA ×ˢ (univ : Set E3)) := hA.prod MeasurableSet.univ
  have m0 : StronglyMeasurable fun qq : (ℝ × E3) × E3 =>
      (√qq.1.1)⁻¹ • HH qq.1.2 (tt - qq.1.1) (qq.2 - √qq.1.1 • qq.1.2) := by
    refine (by fun_prop : Measurable fun qq : (ℝ × E3) × E3 => (√qq.1.1)⁻¹).stronglyMeasurable.smul ?_
    exact hH.comp_measurable (g := fun qq : (ℝ × E3) × E3 =>
      (qq.1.2, tt - qq.1.1, qq.2 - √qq.1.1 • qq.1.2)) (by fun_prop)
  have mF : Measurable (Function.uncurry FF) :=
    m0.enorm.indicator (hAu.preimage measurable_fst)
  have mb : Measurable bb := (by fun_prop : Measurable fun pp : ℝ × E3 =>
    ENNReal.ofReal (√pp.1)⁻¹ * beta (tt - pp.1) * kk pp.2).indicator hAu
  have h1 : ∀ x, ‖∫ pp in AA ×ˢ (univ : Set E3),
      (√pp.1)⁻¹ • HH pp.2 (tt - pp.1) (x - √pp.1 • pp.2)‖ₑ ≤ ∫⁻ pp, FF pp x := fun x => by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    rw [← lintegral_indicator hAu]
  refine (hN.mono h1).trans ((hN.mink volume FF bb mF mb fun pp => ?_).trans (le_of_eq ?_))
  · by_cases hp : pp ∈ AA ×ˢ (univ : Set E3)
    · have e : FF pp = fun x => ENNReal.ofReal (√pp.1)⁻¹ *
          ‖HH pp.2 (tt - pp.1) (x - √pp.1 • pp.2)‖ₑ := by
        funext x
        simp only [FF, indicator_of_mem hp]
        rw [enorm_smul, Real.enorm_of_nonneg (by positivity)]
      have mm : Measurable fun x => ‖HH pp.2 (tt - pp.1) x‖ₑ :=
        (hH.comp_measurable (g := fun x : E3 => (pp.2, tt - pp.1, x)) (by fun_prop)).enorm
      rw [e, hN.smul _ (ff := fun x => ‖HH pp.2 (tt - pp.1) (x - √pp.1 • pp.2)‖ₑ)
        (mm.comp (measurable_id.sub_const _)),
        hN.shift (fun x => ‖HH pp.2 (tt - pp.1) x‖ₑ) (√pp.1 • pp.2)]
      simp only [bb, indicator_of_mem hp]
      rw [mul_assoc, mul_comm (beta _)]
      gcongr
      exact h _ _ hp.1
    · have e : FF pp = fun x => 0 * (0 : ℝ≥0∞) := by
        funext x; simp only [FF, indicator_of_notMem hp, mul_zero]
      rw [e, hN.smul 0 (ff := fun _ => 0) measurable_const, zero_mul]
      exact zero_le
  · simp only [bb]
    rw [lintegral_indicator hAu, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_mul (f := fun c => ENNReal.ofReal (√c)⁻¹ * beta (tt - c)) (g := kk)
        (by fun_prop) hk.aemeasurable, mul_comm]

end NoFeller.Ray
