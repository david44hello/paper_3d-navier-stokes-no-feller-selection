-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Cyl

@[expose] public section

/-!
# The norm of the lift (BCL (7.3))
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {ν ε : ℝ}

/-- The weight `s^{-9/8} / c` of the chart. -/
noncomputable def wgt (ν : ℝ) (x : Pt) : ℝ≥0∞ := ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell ν)

theorem measurable_wgt (ν : ℝ) : Measurable (wgt ν) := by unfold wgt; fun_prop

theorem ae_age (ν : ℝ) : ∀ᵐ x ∂volume.restrict (chartDomain ν), 0 < x.2.2 := by
  filter_upwards [ae_restrict_mem (measurableSet_chartDomain ν)] with x hx using hx.2

/-- A property that holds almost everywhere in the chart holds for almost every chart point of space. -/
theorem ae_cyl (hν : 0 < ν) (hε : 0 < ε) {p : Pt → Prop} (h : ∀ᵐ x ∂chartMeasure ν, p x) :
    ∀ᵐ z ∂phase (period ν ε), p (cyl ν ε z).2 := by
  refine (measurePreserving_cyl hν hε).quasiMeasurePreserving.ae (p := fun w => p w.2) ?_
  have h1 : ∀ᵐ x ∂volume.restrict (chartDomain ν), p x := by
    have := (ae_withDensity_iff (measurable_wgt ν)).1 h
    filter_upwards [this, ae_age ν] with x hx hs
    exact hx (by simpa [wgt] using div_pos (Real.rpow_pos_of_pos hs _) (cell_pos hν))
  exact Measure.quasiMeasurePreserving_snd.ae
    (withDensity_absolutelyContinuous _ _ |>.ae_le h1)

theorem lift_congr (hν : 0 < ν) (hε : 0 < ε) {b b' : Pt → V2} (h : b =ᵐ[chartMeasure ν] b') :
    ∀ᵐ z ∂phase (period ν ε), lift ν ε b z.1 z.2 = lift ν ε b' z.1 z.2 := by
  filter_upwards [ae_cyl hν hε h, ae_axis (period ν ε)] with z hz hy
  rw [lift_eq hε b z.1 hy, lift_eq hε b' z.1 hy]
  exact congrArg (fun v => √(cyl ν ε z).2.2.2 • fr (cyl ν ε z).1 v) hz

theorem measurable_lift {b : Pt → V2} (hb : Measurable b) :
    Measurable (Function.uncurry (lift ν ε b)) := by
  have hc := hb.comp (measurable_chartOf ν ε)
  have hr : Measurable fun z : ℝ × E3 => cylRad z.2 := measurable_cylRad.comp measurable_snd
  have h0 : Measurable fun z : ℝ × E3 => b (chartOf ν ε z.1 z.2) 0 := by
    exact (by fun_prop : Measurable fun v : V2 => v 0).comp hc
  have h1 : Measurable fun z : ℝ × E3 => b (chartOf ν ε z.1 z.2) 1 := by
    exact (by fun_prop : Measurable fun v : V2 => v 1).comp hc
  refine (hr.const_mul ε).inv.smul ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_))
  fin_cases i
  · exact h0.mul (Measurable.div (by fun_prop) hr)
  · exact h0.mul (Measurable.div (by fun_prop) hr)
  · exact h1

theorem lift_aesm (hν : 0 < ν) (hε : 0 < ε) {b : Pt → V2} (hb : AEStronglyMeasurable b (chartMeasure ν)) :
    AEStronglyMeasurable (Function.uncurry (lift ν ε b)) (phase (period ν ε)) := by
  refine ⟨_, (measurable_lift (ν := ν) (ε := ε) hb.stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
  exact lift_congr hν hε hb.ae_eq_mk

/-- `p = 11/4` as a real number. -/
theorem pX_toReal : pX.toReal = 11 / 4 := by
  rw [pX, ENNReal.toReal_ofReal (by norm_num)]

theorem pX_ne_zero : pX ≠ 0 := by simp [pX]

theorem pX_ne_top : pX ≠ ⊤ := by simp [pX]

/-- The `p`-th power of the norm of the lift. -/
theorem lint_lift (hν : 0 < ν) (hε : 0 < ε) {b : Pt → V2} (hb : AEStronglyMeasurable b (chartMeasure ν)) :
    ∫⁻ z, ‖lift ν ε b z.1 z.2‖ₑ ^ (11 / 4 : ℝ) ∂phase (period ν ε)
      = ENNReal.ofReal (period ν ε * (π / ε ^ 2)) * ∫⁻ x, ‖b x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure ν := by
  wlog hm : Measurable b generalizing b
  · have h := this (b := hb.mk b) hb.stronglyMeasurable_mk.aestronglyMeasurable
      hb.stronglyMeasurable_mk.measurable
    have e1 : ∫⁻ z, ‖lift ν ε b z.1 z.2‖ₑ ^ (11 / 4 : ℝ) ∂phase (period ν ε)
        = ∫⁻ z, ‖lift ν ε (hb.mk b) z.1 z.2‖ₑ ^ (11 / 4 : ℝ) ∂phase (period ν ε) := by
      refine lintegral_congr_ae ?_
      filter_upwards [lift_congr hν hε hb.ae_eq_mk] with z hz
      rw [hz]
    have e2 : ∫⁻ x, ‖b x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure ν
        = ∫⁻ x, ‖hb.mk b x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hb.ae_eq_mk] with x hx
      rw [hx]
    rw [e1, e2, h]
  have hc := cell_pos hν
  have mb : Measurable fun x => ‖b x‖ₑ ^ (11 / 4 : ℝ) := hm.enorm.pow_const _
  have mH : Measurable fun w : ℝ × Pt => (ENNReal.ofReal (√w.2.2.2) * ‖b w.2‖ₑ) ^ (11 / 4 : ℝ) := by
    have m1 : Measurable fun w : ℝ × Pt => ENNReal.ofReal (√w.2.2.2) := by fun_prop
    exact (m1.mul (hm.enorm.comp measurable_snd)).pow_const _
  have e : ∫⁻ z, ‖lift ν ε b z.1 z.2‖ₑ ^ (11 / 4 : ℝ) ∂phase (period ν ε)
      = ∫⁻ w, (ENNReal.ofReal (√w.2.2.2) * ‖b w.2‖ₑ) ^ (11 / 4 : ℝ) ∂cylMeasure ν ε := by
    rw [← lint_cyl hν hε mH]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_axis (period ν ε)] with z hy
    rw [lift_eq hε b z.1 hy, enorm_smul, ← ofReal_norm (fr _ _), norm_fr, ofReal_norm,
      Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
  rw [e, cylMeasure, lintegral_prod _ mH.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_dens ε) (g := fun x => (ENNReal.ofReal (√x.2.2) * ‖b x‖ₑ) ^ (11 / 4 : ℝ))
      (((by fun_prop : Measurable fun x : Pt => ENNReal.ofReal (√x.2.2)).mul hm.enorm).pow_const _),
    show chartMeasure ν = (volume.restrict (chartDomain ν)).withDensity (wgt ν) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_wgt ν) mb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_age ν] with x hs
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
    dens, wgt]
  have a1 : ENNReal.ofReal (ε⁻¹ * x.2.2 ^ (-(5 / 2) : ℝ))
        * (ENNReal.ofReal (√x.2.2 ^ (11 / 4 : ℝ)) * ‖b x‖ₑ ^ (11 / 4 : ℝ)) * ENNReal.ofReal (π - -π)
      = (ENNReal.ofReal (ε⁻¹ * x.2.2 ^ (-(5 / 2) : ℝ)) * ENNReal.ofReal (√x.2.2 ^ (11 / 4 : ℝ))
        * ENNReal.ofReal (π - -π)) * ‖b x‖ₑ ^ (11 / 4 : ℝ) := by ring
  rw [a1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by have := period_pos hν hε; positivity)]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
  have a2 : x.2.2 ^ (-(9 / 8) : ℝ) = x.2.2 ^ (-(5 / 2) : ℝ) * x.2.2 ^ (1 / 2 * (11 / 4) : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  rw [a2, period]
  field_simp
  ring

/-- **The norm of the lift.** -/
theorem eLpNorm_lift (hν : 0 < ν) (hε : 0 < ε) {b : Pt → V2} (hb : AEStronglyMeasurable b (chartMeasure ν)) :
    eLpNorm (Function.uncurry (lift ν ε b)) pX (phase (period ν ε))
      = ENNReal.ofReal ((period ν ε * (π / ε ^ 2)) ^ (4 / 11 : ℝ)) * eLpNorm b pX (chartMeasure ν) := by
  have hP := period_pos hν hε
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top (lift_aesm hν hε hb),
    eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top hb, pX_toReal]
  have h := lint_lift hν hε hb
  have h' : ∫⁻ z, ‖Function.uncurry (lift ν ε b) z‖ₑ ^ (11 / 4 : ℝ) ∂phase (period ν ε)
      = ∫⁻ z, ‖lift ν ε b z.1 z.2‖ₑ ^ (11 / 4 : ℝ) ∂phase (period ν ε) := rfl
  rw [h', h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos (by positivity)]
  norm_num

theorem physNorm_eq (hν : 0 < ν) (hε : 0 < ε) {b : Pt → V2} (hb : AEStronglyMeasurable b (chartMeasure ν)) :
    physNorm (period ν ε) (lift ν ε b)
      = ENNReal.ofReal ((π / ε ^ 2) ^ (4 / 11 : ℝ)) * eLpNorm b pX (chartMeasure ν) := by
  have hP := period_pos hν hε
  have h := eLpNorm_lift hν hε hb
  unfold phase at h
  rw [physNorm, h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.mul_rpow hP.le (by positivity), ← mul_assoc, ← Real.rpow_add hP]
  norm_num

theorem physNorm_lift (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) :
    physNorm (period ν ε) (lift ν ε F) = ENNReal.ofReal ((π / ε ^ 2) ^ (4 / 11 : ℝ)) * ‖F‖ₑ := by
  rw [physNorm_eq hν hε (Lp.aestronglyMeasurable F), Lp.enorm_def]

theorem memLp_lift (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) :
    MemLp (Function.uncurry (lift ν ε F)) pX (phase (period ν ε)) := by
  show eLpNorm _ _ _ < ⊤
  rw [eLpNorm_lift hν hε (Lp.aestronglyMeasurable F)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top F)

theorem chartOf_period (hν : 0 < ν) (hε : 0 < ε) (τ : ℝ) (y : E3) :
    chartOf ν ε (τ + period ν ε) y = chartOf ν ε τ y := by
  have hc := cell_pos hν
  unfold chartOf
  congr 1
  have : Real.log (ε * cylRad y) / ε + (τ + period ν ε) / (2 * ε)
      = ((1 : ℤ) : ℝ) * cell ν + (Real.log (ε * cylRad y) / ε + τ / (2 * ε)) := by
    unfold period; push_cast; field_simp; ring
  rw [this, wrap_add _ _ hc.ne']

theorem lift_periodic (hν : 0 < ν) (hε : 0 < ε) (b : Pt → V2) (τ : ℝ) :
    lift ν ε b (τ + period ν ε) = lift ν ε b τ := by
  funext y
  unfold lift
  rw [chartOf_period hν hε]

theorem lift_sub (b b' : Pt → V2) (τ : ℝ) (y : E3) :
    lift ν ε (fun x => b x - b' x) τ y = lift ν ε b τ y - lift ν ε b' τ y := by
  unfold lift
  rw [← smul_sub]
  congr 1
  ext i
  fin_cases i
  · exact sub_mul _ _ _
  · exact sub_mul _ _ _
  · rfl

theorem lift_sub_ae (hν : 0 < ν) (hε : 0 < ε) (F G : Src ν) :
    ∀ᵐ z ∂phase (period ν ε), lift ν ε (F - G : Src ν) z.1 z.2 = lift ν ε F z.1 z.2 - lift ν ε G z.1 z.2 := by
  filter_upwards [lift_congr hν hε (Lp.coeFn_sub F G)] with z hz
  rw [hz]
  exact lift_sub F G z.1 z.2

/-- The lift determines the element of the source space. -/
theorem congr_of_lift (hν : 0 < ν) (hε : 0 < ε) {F G : Src ν}
    (h : ∀ᵐ z ∂phase (period ν ε), lift ν ε F z.1 z.2 = lift ν ε G z.1 z.2) : F = G := by
  have h0 : eLpNorm (Function.uncurry (lift ν ε (F - G : Src ν))) pX (phase (period ν ε)) = 0 := by
    rw [eLpNorm_eq_zero_iff pX_ne_zero]
    filter_upwards [h, lift_sub_ae hν hε F G] with z h1 h2
    show lift ν ε (F - G : Src ν) z.1 z.2 = 0
    rw [h2, h1, sub_self]
  rw [eLpNorm_lift hν hε (Lp.aestronglyMeasurable _), mul_eq_zero] at h0
  have hP := period_pos hν hε
  rcases h0 with h0 | h0
  · exact absurd h0 (by rw [ENNReal.ofReal_eq_zero, not_le]; positivity)
  · rw [← Lp.enorm_def, enorm_eq_zero, sub_eq_zero] at h0
    exact h0

end NoFeller.RayC
