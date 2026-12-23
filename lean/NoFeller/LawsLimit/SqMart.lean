-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Mom4
public import NoFeller.Stopped.FinalMeas

@[expose] public section

/-!
# Continuous martingales with a square integrable bracket density
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

/-! ### Integrals over time -/

theorem timeLInt_add (s t : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    timeLInt (s + t) g = timeLInt s g + timeLInt t fun r => g (s + r) := by
  unfold timeLInt
  have h1 : Icc (0 : ℝ) ((s + t : ℝ≥0) : ℝ) = Icc (0 : ℝ) s ∪ Ioc (s : ℝ) (s + t) := by
    rw [NNReal.coe_add, Icc_union_Ioc_eq_Icc s.coe_nonneg (by linarith [t.coe_nonneg])]
  have h2 : Disjoint (Icc (0 : ℝ) s) (Ioc (s : ℝ) (s + t)) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_le.2 hx'.1)
  rw [h1, lintegral_union measurableSet_Ioc h2]
  congr 1
  have h3 : ∫⁻ r in Icc (0 : ℝ) t, g (s + r.toNNReal) = ∫⁻ r in Ioc (0 : ℝ) t, g ((s : ℝ) + r).toNNReal := by
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [Real.toNNReal_add s.coe_nonneg hr.1.le, Real.toNNReal_coe]
  have h4 := (measurePreserving_add_left (volume : Measure ℝ) (s : ℝ)).setLIntegral_comp_preimage
    (s := Ioc (s : ℝ) (s + t)) measurableSet_Ioc (f := fun r => g r.toNNReal)
    (hg.comp measurable_real_toNNReal)
  have h5 : (fun x => (s : ℝ) + x) ⁻¹' Ioc (s : ℝ) (s + t) = Ioc (0 : ℝ) t := by
    ext x; simp
  rw [h3, ← h4, h5]

theorem timeLInt_sq_le (T : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    timeLInt T g ^ 2 ≤ T * timeLInt T fun r => g r ^ 2 := by
  have h := cs_sq (volume.restrict (Icc (0 : ℝ) T)) (a := fun _ => 1) (b := fun r => g r.toNNReal)
    aemeasurable_const (hg.comp measurable_real_toNNReal).aemeasurable
  simpa [timeLInt] using h

theorem timeLInt_mono_fun {T : ℝ≥0} {g g' : ℝ≥0 → ℝ≥0∞} (h : ∀ r ≤ T, g r ≤ g' r) :
    timeLInt T g ≤ timeLInt T g' :=
  setLIntegral_mono' measurableSet_Icc fun r hr => h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)

theorem timeLInt_const (T : ℝ≥0) (c : ℝ≥0∞) : timeLInt T (fun _ => c) = c * T := by
  simp [timeLInt]

/-- A function with finite integrals is integrable on bounded time intervals. -/
theorem integrableOn_of_timeLInt {g : ℝ≥0 → ℝ} (hg : Measurable g) {T : ℝ≥0}
    (h : timeLInt T (fun r => ‖g r‖ₑ) < ⊤) : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 T) :=
  ⟨(hg.comp measurable_real_toNNReal).aestronglyMeasurable, h⟩

theorem timeInt_eq_interval (t : ℝ≥0) (g : ℝ≥0 → ℝ) :
    timeInt t g = ∫ r in (0 : ℝ)..t, g r.toNNReal := by
  rw [timeInt, intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc]

theorem continuous_timeInt {g : ℝ≥0 → ℝ} (hg : Measurable g) (h : ∀ T, timeLInt T (fun r => ‖g r‖ₑ) < ⊤) :
    Continuous fun t => timeInt t g := by
  -- extend by zero to negative times
  have hi : ∀ a b : ℝ, IntervalIntegrable ((Ici (0 : ℝ)).indicator fun r => g r.toNNReal) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have h1 : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 ((max a b).toNNReal : ℝ)) :=
      integrableOn_of_timeLInt hg (h _)
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici]
    have h3 : Ici (0 : ℝ) ∩ uIoc a b ⊆ Icc 0 ((max a b).toNNReal : ℝ) := fun x hx =>
      ⟨hx.1, hx.2.2.trans (Real.le_coe_toNNReal _)⟩
    exact h1.mono_set h3
  have h2 := (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  refine h2.congr fun t => ?_
  rw [timeInt_eq_interval]
  simp only [Function.comp]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  exact indicator_of_mem (show r ∈ Ici (0 : ℝ) from hr.1.le) _

/-! ### The class of martingales -/

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {N f Y : ℝ≥0 → Ω → ℝ}

/-- A martingale with continuous paths from zero and bracket `∫ f`, with `E ∫₀ᵀ f² < ∞`. -/
structure Sq (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Y f : ℝ≥0 → Ω → ℝ) : Prop where
  mart : Martingale Y ℱ P
  cont : ∀ᵐ ω ∂P, Continuous fun t => Y t ω
  zero : ∀ᵐ ω ∂P, Y 0 ω = 0
  nonneg : ∀ r ω, 0 ≤ f r ω
  prog : IsProgressive ℱ f
  sq : Martingale (fun t ω => Y t ω ^ 2 - timeInt t fun r => f r ω) ℱ P
  fin : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P < ⊤

theorem meas_path {g : ℝ≥0 → Ω → ℝ} (hg : Measurable (Function.uncurry g)) (ω : Ω) : Measurable fun r => g r ω :=
  hg.comp (measurable_id.prodMk measurable_const)

/-- The mean of the square of the bracket. -/
theorem bracket_sq_le (hfm : Measurable (Function.uncurry f)) (T : ℝ≥0) :
    ∫⁻ ω, (timeLInt T fun r => ENNReal.ofReal (f r ω)) ^ 2 ∂P
      ≤ T * ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun ω => timeLInt_sq_le T (meas_path hfm ω).ennreal_ofReal

theorem Sq.meas (h : Sq ℱ P Y f) : Measurable (Function.uncurry f) := prog_measurable h.prog

theorem Sq.adapted (h : Sq ℱ P Y f) (t : ℝ≥0) : Measurable[ℱ t] (Y t) := (h.mart.1 t).measurable

theorem Sq.measurable (h : Sq ℱ P Y f) (t : ℝ≥0) : Measurable (Y t) := (h.adapted t).mono (ℱ.le t) le_rfl

theorem fin_ae [SFinite P] (hfm : Measurable (Function.uncurry f))
    (hfin : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P < ⊤) :
    ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => ENNReal.ofReal (f r ω)) < ⊤ := by
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, timeLInt (n : ℝ≥0) (fun r => ENNReal.ofReal (f r ω) ^ 2) < ⊤ :=
    ae_all_iff.2 fun n => ae_lt_top (measurable_timeLInt_joint (f := fun r ω => ENNReal.ofReal (f r ω) ^ 2)
      (hfm.ennreal_ofReal.pow_const 2) |>.comp (measurable_const.prodMk measurable_id)) (hfin n).ne
  filter_upwards [h1] with ω hω T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  refine (timeLInt_mono_time hn).trans_lt ?_
  have h2 := timeLInt_sq_le (n : ℝ≥0) (meas_path hfm ω).ennreal_ofReal
  have h3 : (timeLInt (n : ℝ≥0) fun r => ENNReal.ofReal (f r ω)) ^ 2 < ⊤ :=
    h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hω n))
  exact (ENNReal.pow_lt_top_iff.1 h3).resolve_right two_ne_zero

theorem enorm_eq_ofReal {x : ℝ} (hx : 0 ≤ x) : ‖x‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg hx]

theorem cont_bracket [SFinite P] (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hfin : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P < ⊤) :
    ∀ᵐ ω ∂P, Continuous fun t => timeInt t fun r => f r ω := by
  filter_upwards [fin_ae hfm hfin] with ω hω
  refine continuous_timeInt (meas_path hfm ω) fun T => ?_
  simpa only [enorm_eq_ofReal (hf0 _ ω)] using hω T

theorem Sq.isLoc (h : Sq ℱ P Y f) : IsContLocalMart ℱ P Y := ⟨h.cont, Locally.of_prop h.mart⟩

theorem Sq.isLocSq [SFinite P] (h : Sq ℱ P Y f) :
    IsContLocalMart ℱ P fun t ω => Y t ω ^ 2 - timeInt t fun r => f r ω := by
  refine ⟨?_, Locally.of_prop h.sq⟩
  filter_upwards [h.cont, cont_bracket h.nonneg h.meas h.fin] with ω h1 h2 using (h1.pow 2).sub h2

/-- The fourth moment of the running maximum. -/
theorem Sq.max_le [IsProbabilityMeasure P] (h : Sq ℱ P Y f) (T : ℝ≥0) :
    ∫⁻ ω, runMax Y T ω ^ 4 ∂P ≤ 4096 * (T * ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P) := by
  have h1 := bracket_sq_le (P := P) h.meas T
  refine (four_moment h.isLoc h.zero h.isLocSq h.nonneg h.meas h.adapted
    (Eventually.of_forall fun ω t => rfl) (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (h.fin T)))).trans ?_
  gcongr

theorem Sq.pt_le [IsProbabilityMeasure P] (h : Sq ℱ P Y f) (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖Y t ω‖ₑ ^ 4 ∂P ≤ 4096 * (T * ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P) := by
  refine (lintegral_mono_ae ?_).trans (h.max_le T)
  filter_upwards [h.cont] with ω hω
  gcongr
  exact le_runMax hω ht

theorem lintegral_sq_le_of_four [IsProbabilityMeasure P] {g : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∫⁻ ω, g ω ^ 4 ∂P ≤ c) : ∫⁻ ω, g ω ^ 2 ∂P ≤ 1 + c := by
  have h1 : ∀ x : ℝ≥0∞, x ^ 2 ≤ 1 + x ^ 4 := fun x => by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ zero_le' h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  refine (lintegral_mono fun ω => h1 (g ω)).trans ?_
  rw [lintegral_add_left measurable_const]
  gcongr
  simp

theorem Sq.memLp [IsProbabilityMeasure P] (h : Sq ℱ P Y f) (t : ℝ≥0) : MemLp (Y t) 2 P := by
  refine memLp_of_sq (h.measurable t).aestronglyMeasurable ?_
  refine (lintegral_sq_le_of_four (h.pt_le t le_rfl)).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (h.fin t))⟩

/-! ### Shift of time -/

/-- The filtration after time `s`. -/
def shiftF (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq r := ℱ (s + r)
  mono' _ _ h := ℱ.mono (by gcongr)
  le' _ := ℱ.le _

theorem prog_shift {g : ℝ≥0 → Ω → ℝ} (hg : IsProgressive ℱ g) (s : ℝ≥0) :
    IsProgressive (shiftF ℱ s) fun r ω => g (s + r) ω := by
  intro i
  have h1 : @Measurable _ _ (Subtype.instMeasurableSpace.prod ((shiftF ℱ s) i))
      (Subtype.instMeasurableSpace.prod (ℱ (s + i)))
      fun p : Iic i × Ω => ((⟨s + p.1, by have := p.1.2; simp only [mem_Iic] at *; gcongr⟩ : Iic (s + i)), p.2) := by
    refine @Measurable.prodMk _ _ _ (_) (_) (_) _ _ ?_ ?_
    · exact Measurable.subtype_mk (measurable_const.add
        (measurable_subtype_coe.comp (@measurable_fst _ _ (_) (_))))
    · exact @measurable_snd _ _ (_) (_)
  exact @Measurable.comp _ _ _ (_) (_) (_) _ _ (hg (s + i)) h1

theorem adapted_timeInt {g : ℝ≥0 → Ω → ℝ} (hg0 : ∀ r ω, 0 ≤ g r ω) (hg : IsProgressive ℱ g) (t : ℝ≥0) :
    Measurable[ℱ t] fun ω => timeInt t fun r => g r ω := by
  have h1 := adapted_timeLInt hg (H := fun _ x => ENNReal.ofReal x) (by fun_prop) t
  have h2 : (fun ω => timeInt t fun r => g r ω)
      = fun ω => (timeLInt t fun r => ENNReal.ofReal (g r ω)).toReal :=
    funext fun ω => timeInt_eq_toReal hg0 (prog_measurable hg) t ω
  rw [h2]
  exact h1.ennreal_toReal

theorem timeInt_shift {g : ℝ≥0 → ℝ} (hg0 : ∀ r, 0 ≤ g r) (hg : Measurable g)
    (h : ∀ T, timeLInt T (fun r => ENNReal.ofReal (g r)) < ⊤) (s t : ℝ≥0) :
    timeInt t (fun r => g (s + r)) = timeInt (s + t) g - timeInt s g := by
  have e : ∀ (t : ℝ≥0) {g : ℝ≥0 → ℝ}, (∀ r, 0 ≤ g r) → Measurable g →
      timeInt t g = (timeLInt t fun r => ENNReal.ofReal (g r)).toReal := fun t g h0 hm => by
    have := timeInt_eq_toReal (Ω := Unit) (mΩ := ⊤) (f := fun r _ => g r) (fun r _ => h0 r) (hm.comp (@measurable_fst _ _ _ ⊤)) t ()
    exact this
  have h1 := timeLInt_add s t (g := fun r => ENNReal.ofReal (g r)) hg.ennreal_ofReal
  have h2 := h (s + t)
  rw [h1] at h2
  have hgs : Measurable fun r => g (s + r) := hg.comp (measurable_const.add measurable_id)
  rw [e t (fun r => hg0 _) hgs, e (s + t) hg0 hg, e s hg0 hg, h1,
    ENNReal.toReal_add (ENNReal.add_lt_top.1 h2).1.ne (ENNReal.add_lt_top.1 h2).2.ne]
  ring

theorem timeLInt_shift_le (s t : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    timeLInt t (fun r => g (s + r)) ≤ timeLInt (s + t) g := by
  rw [timeLInt_add s t hg]; exact le_add_self

/-- The increments after time `s` are in the class. -/
theorem Sq.shift [IsProbabilityMeasure P] (h : Sq ℱ P Y f) (s : ℝ≥0) :
    Sq (shiftF ℱ s) P (fun r ω => Y (s + r) ω - Y s ω) fun r ω => f (s + r) ω := by
  have hsm : ∀ r, StronglyMeasurable[(shiftF ℱ s) r] (Y s) := fun r =>
    (h.mart.1 s).mono (ℱ.mono le_self_add)
  have hY' : Martingale (fun r ω => Y (s + r) ω - Y s ω) (shiftF ℱ s) P := by
    refine ⟨fun r => (h.mart.1 (s + r)).sub (hsm r), fun r r' hr => ?_⟩
    have h1 := condExp_sub (h.mart.integrable (s + r')) (h.mart.integrable s) (m := (shiftF ℱ s) r)
    refine h1.trans ?_
    have h2 := h.mart.2 (s + r) (s + r') (by gcongr)
    rw [condExp_of_stronglyMeasurable ((shiftF ℱ s).le r) (hsm r) (h.mart.integrable s)]
    filter_upwards [h2] with ω hω
    simp only [Pi.sub_apply]
    exact congrArg (· - Y s ω) hω
  refine ⟨hY', ?_, ?_, fun r ω => h.nonneg _ _, prog_shift h.prog s, ?_, fun T => ?_⟩
  · filter_upwards [h.cont] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  · exact Eventually.of_forall fun ω => by simp
  · -- the square
    set Z : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω ^ 2 - timeInt t fun r => f r ω with hZ
    have hd2 : ∀ r, MemLp (fun ω => Y (s + r) ω - Y s ω) 2 P := fun r => (h.memLp _).sub (h.memLp _)
    have hprod : Martingale (fun r ω => Y s ω * (Y (s + r) ω - Y s ω)) (shiftF ℱ s) P := by
      refine ⟨fun r => (hsm r).mul (hY'.1 r), fun r r' hr => ?_⟩
      have h1 := condExp_mul_of_stronglyMeasurable_left (hsm r) (μ := P)
        (g := fun ω => Y (s + r') ω - Y s ω) ((h.memLp s).integrable_mul (hd2 r')) (hY'.integrable r')
      refine h1.trans ?_
      filter_upwards [hY'.2 r r' hr] with ω hω
      simp only [Pi.mul_apply]
      rw [hω]
    have hZ' : Martingale (fun r ω => Z (s + r) ω - Z s ω) (shiftF ℱ s) P := by
      have hZsm : ∀ r, StronglyMeasurable[(shiftF ℱ s) r] (Z s) := fun r =>
        (h.sq.1 s).mono (ℱ.mono le_self_add)
      refine ⟨fun r => (h.sq.1 (s + r)).sub (hZsm r), fun r r' hr => ?_⟩
      have h1 := condExp_sub (h.sq.integrable (s + r')) (h.sq.integrable s) (m := (shiftF ℱ s) r)
      refine h1.trans ?_
      have h2 := h.sq.2 (s + r) (s + r') (by gcongr)
      rw [condExp_of_stronglyMeasurable ((shiftF ℱ s).le r) (hZsm r) (h.sq.integrable s)]
      filter_upwards [h2] with ω hω
      simp only [Pi.sub_apply]
      exact congrArg (· - Z s ω) hω
    refine (hZ'.sub (hprod.smul 2)).congr (fun r => ?_) fun r => ?_
    · refine StronglyMeasurable.sub ((hY'.1 r).pow 2) (Measurable.stronglyMeasurable ?_)
      exact adapted_timeInt (fun r ω => h.nonneg _ _) (prog_shift h.prog s) r
    · filter_upwards [fin_ae h.meas h.fin] with ω hω
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hZ]
      rw [timeInt_shift (fun r => h.nonneg r ω) (meas_path h.meas ω) hω]
      ring
  · refine (lintegral_mono fun ω => ?_).trans_lt (h.fin (s + T))
    exact timeLInt_shift_le s T (g := fun r => ENNReal.ofReal (f r ω) ^ 2)
      ((meas_path h.meas ω).ennreal_ofReal.pow_const 2)

/-- **The oscillation.** -/
theorem Sq.osc [IsProbabilityMeasure P] (h : Sq ℱ P Y f) (δ : ℝ≥0) (J : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | ∃ j < J, ∃ r ≤ δ, (ε : ℝ) < |Y (j * δ + r) ω - Y (j * δ) ω|}
      ≤ 4096 * (δ * ∫⁻ ω, timeLInt (J * δ) (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P) / (ε : ℝ≥0∞) ^ 4 := by
  have hε4 : (ε : ℝ≥0∞) ^ 4 ≠ 0 := by simp [hε.ne']
  have hε4' : (ε : ℝ≥0∞) ^ 4 ≠ ⊤ := by simp
  -- one interval
  have h1 : ∀ s : ℝ≥0, P {ω | ∃ r ≤ δ, (ε : ℝ) < |Y (s + r) ω - Y s ω|}
      ≤ 4096 * (δ * ∫⁻ ω, timeLInt δ (fun r => ENNReal.ofReal (f (s + r) ω) ^ 2) ∂P) / (ε : ℝ≥0∞) ^ 4 := by
    intro s
    have hs := h.shift s
    rw [ENNReal.le_div_iff_mul_le (Or.inl hε4) (Or.inl hε4'), mul_comm]
    refine le_trans ?_ (hs.max_le δ)
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀
      ((measurable_runMax hs.measurable δ).pow_const 4).aemeasurable ((ε : ℝ≥0∞) ^ 4))
    gcongr 1
    refine measure_mono_ae ?_
    filter_upwards [hs.cont] with ω h2
    rintro ⟨r, hr, h3⟩
    refine pow_le_pow_left₀ zero_le' (le_trans ?_ (le_runMax h2 hr)) 4
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h3.le
  -- the sum
  have h2 : ∀ J : ℕ, ∑ j ∈ Finset.range J, ∫⁻ ω, timeLInt δ (fun r => ENNReal.ofReal (f (j * δ + r) ω) ^ 2) ∂P
      = ∫⁻ ω, timeLInt (J * δ) (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P := by
    intro J
    induction J with
    | zero => simp [timeLInt]
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, ← lintegral_add_left]
      · refine lintegral_congr fun ω => ?_
        have : ((J + 1 : ℕ) : ℝ≥0) * δ = J * δ + δ := by push_cast; ring
        rw [this, timeLInt_add _ _ (g := fun r => ENNReal.ofReal (f r ω) ^ 2)
          ((meas_path h.meas ω).ennreal_ofReal.pow_const 2)]
      · exact measurable_timeLInt_joint (f := fun r ω => ENNReal.ofReal (f r ω) ^ 2)
          (h.meas.ennreal_ofReal.pow_const 2) |>.comp (measurable_const.prodMk measurable_id)
  calc P {ω | ∃ j < J, ∃ r ≤ δ, (ε : ℝ) < |Y (j * δ + r) ω - Y (j * δ) ω|}
      ≤ P (⋃ j ∈ Finset.range J, {ω | ∃ r ≤ δ, (ε : ℝ) < |Y (j * δ + r) ω - Y (j * δ) ω|}) := by
        refine measure_mono fun ω ⟨j, hj, hr⟩ => ?_
        exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) hr
    _ ≤ ∑ j ∈ Finset.range J, P {ω | ∃ r ≤ δ, (ε : ℝ) < |Y (j * δ + r) ω - Y (j * δ) ω|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range J, 4096 * (δ * ∫⁻ ω, timeLInt δ
          (fun r => ENNReal.ofReal (f (j * δ + r) ω) ^ 2) ∂P) / (ε : ℝ≥0∞) ^ 4 :=
        Finset.sum_le_sum fun j _ => h1 _
    _ = _ := by
        rw [← h2 J]
        simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]

end NoFeller.Lim
