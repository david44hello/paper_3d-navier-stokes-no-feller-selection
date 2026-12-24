-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Maximal
public import NoFeller.Stopped.PathEqCurve
public import NoFeller.Stopped.DomGrad
public import NoFeller.Stopped.FinalMeas
public import NoFeller.Stopped.StopEnergyMom
public import NoFeller.Center.Shift

@[expose] public section

/-!
# The global energy inequality on one path, and a Gronwall lemma
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

theorem enorm_sq {F : Type*} [SeminormedAddCommGroup F] (x : F) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### Gronwall -/

theorem lintegral_exp_le {b : ℝ} (hb : 0 < b) (t : ℝ≥0) :
    ∫⁻ r in Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp (2 * b * r))
      ≤ ENNReal.ofReal (Real.exp (2 * b * t) / (2 * b)) := by
  have hc : Continuous fun r : ℝ => Real.exp (2 * b * r) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc
    (ae_of_all _ fun r => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]
  have hd : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r => Real.exp (2 * b * r) / (2 * b))
      (Real.exp (2 * b * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => 2 * b * r) (2 * b) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * b)
    have h2 := (h1.exp).div_const (2 * b)
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have : 0 ≤ Real.exp (2 * b * 0) / (2 * b) := by positivity
  linarith

/-- Gronwall's lemma for a bounded function; no measurability is needed. -/
theorem gronwall {y : ℝ≥0 → ℝ≥0∞} {T : ℝ≥0} {K a : ℝ≥0∞} {b : ℝ≥0} (hb : 0 < b) (hK : K ≠ ⊤)
    (hy : ∀ t ≤ T, y t ≤ K) (h : ∀ t ≤ T, y t ≤ a + b * timeLInt t y) {t : ℝ≥0} (ht : t ≤ T) :
    y t ≤ ENNReal.ofReal (Real.exp (2 * b * t)) * (2 * a) := by
  have hb' : (0 : ℝ) < b := hb
  have key : ∀ n : ℕ, ∀ t ≤ T, y t ≤ ENNReal.ofReal (Real.exp (2 * b * t)) * (2 * a + K / 2 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 * b * t)) := by
        rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp (by positivity)
      calc y t ≤ 1 * K := by rw [one_mul]; exact hy t ht
        _ ≤ ENNReal.ofReal (Real.exp (2 * b * t)) * (2 * a + K / 2 ^ 0) := by
          gcongr
          rw [pow_zero, div_one]
          exact le_add_self
    | succ n ih =>
      intro t ht
      set c : ℝ≥0∞ := 2 * a + K / 2 ^ n with hc
      set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * b * t)) with he
      have h1 : (1 : ℝ≥0∞) ≤ e := by
        rw [he, ENNReal.one_le_ofReal]; exact Real.one_le_exp (by positivity)
      have h2 : timeLInt t y ≤ ENNReal.ofReal (Real.exp (2 * b * t) / (2 * b)) * c := by
        calc timeLInt t y ≤ ∫⁻ r in Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp (2 * b * r)) * c := by
              refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
              have h3 := ih r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht)
              rwa [Real.coe_toNNReal _ hr.1] at h3
          _ = (∫⁻ r in Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp (2 * b * r))) * c :=
              lintegral_mul_const _ (by fun_prop)
          _ ≤ _ := by gcongr; exact lintegral_exp_le hb' t
      have h3 : (b : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * b * t) / (2 * b)) * c) = e * (c / 2) := by
        have h4 : (b : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * b * t) / (2 * b)) = e / 2 := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hb'.le, he,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
          congr 1
          field_simp
        rw [← mul_assoc, h4, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring
      have h5 : c / 2 = a + K / 2 ^ (n + 1) := by
        rw [hc, ENNReal.add_div, mul_comm 2 a, ENNReal.mul_div_cancel_right (by simp) (by simp), pow_succ,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]
        ring
      calc y t ≤ a + b * timeLInt t y := h t ht
        _ ≤ e * a + e * (c / 2) := by
          refine add_le_add ?_ ?_
          · calc a = 1 * a := (one_mul a).symm
              _ ≤ e * a := by gcongr
          · rw [← h3]; gcongr
        _ = e * (2 * a + K / 2 ^ (n + 1)) := by rw [h5]; ring
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (2 * b * t)) * (2 * a + K / 2 ^ n)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (2 * b * t)) * (2 * a + 0))) := by
    refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add ?_) (Or.inr ENNReal.ofReal_ne_top)
    have h6 : Tendsto (fun n : ℕ => K * (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 (K * 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) (Or.inr hK)
    rw [mul_zero] at h6
    refine h6.congr fun n => ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow, mul_comm]
  rw [add_zero] at hl
  exact ge_of_tendsto' hl fun n => key n t ht

/-! ### The noise coefficient along a path -/

variable {D : Dom} {ι : Type}

theorem measurable_path {u : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v) :
    Measurable fun r : ℝ => u r.toNNReal :=
  weakCurve_measurable fun v => (hw v).comp continuous_real_toNNReal

/-- The integral of `|G(u)|²` along a weakly continuous path is finite and continuous. -/
theorem normG_path (Φ : Diffusion D ι) {u : ℝ≥0 → D.H}
    (hw : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v) :
    (∀ t, timeLInt t (fun r => ‖Φ.G (u r)‖ₑ ^ 2) < ⊤) ∧
      Continuous fun t => (timeLInt t fun r => ‖Φ.G (u r)‖ₑ ^ 2).toReal := by
  haveI := completeSpace_H D
  have hm : Measurable fun r : ℝ => ‖Φ.G (u r.toNNReal)‖ₑ ^ 2 :=
    (measurable_normG Φ).comp (measurable_path hw)
  have hb : ∀ t : ℝ, ∃ C : ℝ, ∀ r ∈ Icc (0 : ℝ) t, ‖Φ.G (u r.toNNReal)‖ ^ 2 ≤ C := by
    intro t
    obtain ⟨C, hC0, hC⟩ := weakCurve_bounded (u := fun r : ℝ => u r.toNNReal)
      (fun v => (hw v).comp continuous_real_toNNReal) (isCompact_Icc (a := (0 : ℝ)) (b := t))
    obtain ⟨L, hL⟩ := Φ.lipschitz
    refine ⟨(‖Φ.G 0‖ + L * C) ^ 2, fun r hr => ?_⟩
    have h1 : ‖Φ.G (u r.toNNReal) - Φ.G 0‖ ≤ L * ‖u r.toNNReal - 0‖ := hL.norm_sub_le _ _
    rw [sub_zero] at h1
    have h2 : ‖Φ.G (u r.toNNReal)‖ ≤ ‖Φ.G 0‖ + ‖Φ.G (u r.toNNReal) - Φ.G 0‖ := by
      simpa using norm_add_le (Φ.G 0) (Φ.G (u r.toNNReal) - Φ.G 0)
    have h3 : (L : ℝ) * ‖u r.toNNReal‖ ≤ L * C := by gcongr; exact hC r hr
    gcongr
    linarith
  have hfin : ∀ t, timeLInt t (fun r => ‖Φ.G (u r)‖ₑ ^ 2) < ⊤ := by
    intro t
    obtain ⟨C, hC⟩ := hb t
    calc timeLInt t (fun r => ‖Φ.G (u r)‖ₑ ^ 2) ≤ ∫⁻ _ in Icc (0 : ℝ) t, ENNReal.ofReal C :=
          setLIntegral_mono' measurableSet_Icc fun r hr => by
            simp only [enorm_sq]; exact ENNReal.ofReal_le_ofReal (hC r hr)
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  have hI : ∀ t : ℝ≥0, IntegrableOn (fun r : ℝ => ‖Φ.G (u r.toNNReal)‖ ^ 2) (Icc 0 t) := by
    intro t
    have h1 := integrable_toReal_of_lintegral_ne_top (μ := volume.restrict (Icc (0 : ℝ) t)) hm.aemeasurable
      (hfin t).ne
    refine h1.congr (ae_of_all _ fun r => ?_)
    simp [ENNReal.toReal_pow]
  set f : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun r => ‖Φ.G (u r.toNNReal)‖ ^ 2 with hf
  have hf0 : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    have h1 : IntegrableOn f (uIcc a b) := by
      rw [hf]
      refine (integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet).2 ?_
      refine (hI (max (max a b) 0).toNNReal).mono_set ?_
      rintro r ⟨h2, h3⟩
      refine ⟨h2, h3.2.trans ?_⟩
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact le_max_left _ _
    exact intervalIntegrable_iff.2 (h1.mono_set uIoc_subset_uIcc)
  have h2 : (fun t : ℝ≥0 => (timeLInt t fun r => ‖Φ.G (u r)‖ₑ ^ 2).toReal)
      = fun t : ℝ≥0 => ∫ r in (0 : ℝ)..t, f r := by
    funext t
    rw [intervalIntegral.integral_of_le t.coe_nonneg, ← integral_Icc_eq_integral_Ioc, timeLInt,
      ← integral_toReal hm.aemeasurable (ae_of_all _ fun r => by simp)]
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp [hf, indicator, hr.1, ENNReal.toReal_pow]
  rw [h2]
  exact (intervalIntegral.continuous_primitive hf0 0).comp NNReal.continuous_coe

/-! ### The global energy inequality -/

theorem energyOn_one (v : D.H) : D.energyOn (fun _ => 1) v = ‖v‖ ^ 2 / 2 := by
  unfold Dom.energyOn
  simp only [one_mul]
  rw [integral_div, integral_norm_sq]
  rfl

theorem fluxOn_one (v : D.H) (p : E3 → ℝ) : D.fluxOn (fun _ => 1) v p = 0 := by
  unfold Dom.fluxOn lapS
  simp

theorem sum_energyOn_one (Φ : Diffusion D ι) (v : D.H) :
    ∑' k, D.energyOn (fun _ => 1) (Φ.G v k) = ‖Φ.G v‖ ^ 2 / 2 := by
  have hs : HasSum (fun k => ‖Φ.G v k‖ ^ 2) (‖Φ.G v‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) (Φ.G v)
    simpa using this
  simp only [energyOn_one]
  exact (hs.div_const 2).tsum_eq

theorem dissipOn_one {v : D.H} (h : D.dissip v < ⊤) :
    D.dissipOn (fun _ => 1) v = (D.dissip v).toReal := by
  obtain ⟨g, hg, he⟩ := exists_weakGrad h
  unfold Dom.dissipOn
  rw [Dom.wgrad_eq hg, he, ENNReal.toReal_sum fun i _ => by simp]
  simp only [one_mul]
  rw [integral_finsetSum _ fun i _ => integrable_norm_sq (g i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_norm_sq, enorm_sq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The energy inequality with the weight one, in terms of norms. -/
theorem energy_path (Φ : Diffusion D ι) {u : ℝ≥0 → D.H}
    (hw : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v)
    (hg : ∀ T, timeLInt T (fun r => D.dissip (u r)) < ⊤) {p : ℝ≥0 → E3 → ℝ} {N : ℝ≥0 → ℝ} {t : ℝ≥0}
    (h : EnergyIneq Φ (fun _ => 1) u p N 0 t) :
    ‖u t‖ ^ 2 / 2 + (timeLInt t fun r => D.dissip (u r)).toReal
      ≤ ‖u 0‖ ^ 2 / 2 + (timeLInt t fun r => ‖Φ.G (u r)‖ₑ ^ 2).toReal / 2 + (N t - N 0) := by
  have hum := measurable_path hw
  have h1 : timeIntFrom 0 t (fun r => D.dissipOn (fun _ => 1) (u r))
      = (timeLInt t fun r => D.dissip (u r)).toReal := by
    have hm : Measurable fun r : ℝ => D.dissip (u r.toNNReal) := (measurable_dissip D).comp hum
    have hfin := ae_lt_top hm (hg t).ne
    rw [timeIntFrom, NNReal.coe_zero, ← integral_Icc_eq_integral_Ioc, timeLInt,
      ← integral_toReal hm.aemeasurable hfin]
    refine integral_congr_ae ?_
    filter_upwards [hfin] with r hr using dissipOn_one hr
  have h2 : timeIntFrom 0 t (fun r => D.fluxOn (fun _ => 1) (u r) (p r)
      + ∑' k, D.energyOn (fun _ => 1) (Φ.G (u r) k))
      = (timeLInt t fun r => ‖Φ.G (u r)‖ₑ ^ 2).toReal / 2 := by
    have hm : Measurable fun r : ℝ => ‖Φ.G (u r.toNNReal)‖ₑ ^ 2 := (measurable_normG Φ).comp hum
    simp only [fluxOn_one, sum_energyOn_one, zero_add]
    rw [timeIntFrom, NNReal.coe_zero, ← integral_Icc_eq_integral_Ioc, integral_div, timeLInt,
      ← integral_toReal hm.aemeasurable (ae_of_all _ fun r => by simp)]
    simp [ENNReal.toReal_pow]
  unfold EnergyIneq at h
  rw [h1, h2, energyOn_one, energyOn_one] at h
  linarith

end NoFeller.Evt
