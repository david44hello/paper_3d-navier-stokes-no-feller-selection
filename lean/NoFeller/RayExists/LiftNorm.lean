-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Polar
public import NoFeller.Defs.Background

@[expose] public section

/-!
# The norm of a lifted pair
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

@[simp] theorem cyl_zero (rr aa zz : ℝ) : cyl rr aa zz 0 = rr * Real.cos aa := rfl
@[simp] theorem cyl_one (rr aa zz : ℝ) : cyl rr aa zz 1 = rr * Real.sin aa := rfl
@[simp] theorem cyl_two (rr aa zz : ℝ) : cyl rr aa zz 2 = zz := rfl

theorem cylRad_cyl {rr : ℝ} (hr : 0 ≤ rr) (aa zz : ℝ) : cylRad (cyl rr aa zz) = rr := by
  have : (rr * Real.cos aa) ^ 2 + (rr * Real.sin aa) ^ 2 = rr ^ 2 := by
    linear_combination rr ^ 2 * Real.cos_sq_add_sin_sq aa
  rw [cylRad, cyl_zero, cyl_one, this, Real.sqrt_sq hr]

theorem wrap_of_mem {cc q : ℝ} (hc : 0 < cc) (h : q ∈ Ico 0 cc) : wrap cc q = q := by
  have : Int.fract (q / cc) = q / cc :=
    Int.fract_eq_self.2 ⟨div_nonneg h.1 hc.le, (div_lt_one hc).2 h.2⟩
  rw [wrap, this]; field_simp

theorem cell_pos {nu : ℝ} (hn : 0 < nu) : 0 < cell nu := by unfold cell; positivity

/-- The unwrapped phase over `Psi`. -/
theorem phase_Psi {ep : ℝ} (he : 0 < ep) {x : Pt} (hx : 0 < x.2.2) (aa : ℝ) :
    Real.log (ep * cylRad (Psi ep aa x).2) / ep + (Psi ep aa x).1 / (2 * ep) = x.1 := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  simp only [Psi]
  rw [cylRad_cyl (by positivity)]
  have : ep * (ep * √x.2.2)⁻¹ = (√x.2.2)⁻¹ := by field_simp
  rw [this, Real.log_inv, Real.log_sqrt hx.le]
  field_simp
  ring

/-- The chart point over `Psi`. -/
theorem chartOf_Psi {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {x : Pt} (hx : x ∈ chartDomain nu) (aa : ℝ) :
    chartOf nu ep (Psi ep aa x).1 (Psi ep aa x).2 = x := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx.2
  have h1 := phase_Psi he hx.2 aa
  have h2 : ep * cylRad (Psi ep aa x).2 = (√x.2.2)⁻¹ := by
    simp only [Psi]
    rw [cylRad_cyl (by positivity)]; field_simp
  unfold chartOf
  rw [h1, h2, wrap_of_mem (cell_pos hn) hx.1]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [Psi, cyl_two]
    field_simp
  · simp only
    rw [inv_pow, inv_inv, Real.sq_sqrt hx.2.le]

theorem measurable_cylRad : Measurable cylRad := by
  unfold cylRad
  fun_prop

theorem measurable_wrap (cc : ℝ) : Measurable (wrap cc) := by
  unfold wrap
  exact (measurable_fract.comp (measurable_id.div_const cc)).const_mul cc

theorem measurable_chartOf (nu ep : ℝ) : Measurable fun q : ℝ × E3 => chartOf nu ep q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × E3 => cylRad q.2 := measurable_cylRad.comp measurable_snd
  have h2 : Measurable fun q : ℝ × E3 => q.2 2 := by fun_prop
  unfold chartOf
  refine Measurable.prodMk ((measurable_wrap _).comp ?_) (Measurable.prodMk ?_ ?_)
  · exact ((Real.measurable_log.comp (h1.const_mul ep)).div_const _).add (measurable_fst.div_const _)
  · exact h2.div (h1.const_mul ep)
  · exact ((h1.const_mul ep).pow_const 2).inv

theorem measurable_lift {nu ep : ℝ} {bb : Pt → V2} (hb : Measurable bb) :
    Measurable (Function.uncurry (lift nu ep bb)) := by
  have h1 : Measurable fun q : ℝ × E3 => cylRad q.2 := measurable_cylRad.comp measurable_snd
  have h3 : Measurable fun q : ℝ × E3 => bb (chartOf nu ep q.1 q.2) := hb.comp (measurable_chartOf nu ep)
  have h4 : ∀ i : Fin 2, Measurable fun q : ℝ × E3 => bb (chartOf nu ep q.1 q.2) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h3
  have h5 : ∀ i : Fin 3, Measurable fun q : ℝ × E3 => q.2 i := fun i => by fun_prop
  refine Measurable.smul (h1.const_mul ep).inv ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i => ?_))
  fin_cases i
  · exact (h4 0).mul ((h5 0).div h1)
  · exact (h4 0).mul ((h5 1).div h1)
  · exact h4 1

theorem wrap_add (cc q : ℝ) (hc : cc ≠ 0) : wrap cc (q + cc) = wrap cc q := by
  unfold wrap
  rw [add_div, div_self hc, Int.fract_add_one]

theorem chartOf_period {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) (tau : ℝ) (y : E3) :
    chartOf nu ep (tau + period nu ep) y = chartOf nu ep tau y := by
  have hc := cell_pos hn
  unfold chartOf period
  have : Real.log (ep * cylRad y) / ep + (tau + 2 * ep * cell nu) / (2 * ep)
      = Real.log (ep * cylRad y) / ep + tau / (2 * ep) + cell nu := by field_simp; ring
  rw [this, wrap_add _ _ hc.ne']

theorem lift_period {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) (bb : Pt → V2) (tau : ℝ) :
    lift nu ep bb (tau + period nu ep) = lift nu ep bb tau := by
  funext y
  simp only [lift, chartOf_period hn he]

/-- The norm of a lifted pair, off the axis. -/
theorem norm_lift {nu ep : ℝ} (he : 0 < ep) (bb : Pt → V2) (tau : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    ‖lift nu ep bb tau y‖ = (ep * cylRad y)⁻¹ * ‖bb (chartOf nu ep tau y)‖ := by
  have h0 : 0 < cylRad y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)
  have h1 : cylRad y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [lift, norm_smul, Real.norm_of_nonneg (by positivity)]
  congr 1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize bb (chartOf nu ep tau y) = v
  field_simp
  rw [h1]; ring

theorem norm_lift_Psi {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) (bb : Pt → V2) {x : Pt} (hx : x ∈ chartDomain nu)
    (aa : ℝ) : ‖lift nu ep bb (Psi ep aa x).1 (Psi ep aa x).2‖ = √x.2.2 * ‖bb x‖ := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx.2
  have h2 : cylRad (Psi ep aa x).2 = (ep * √x.2.2)⁻¹ := by
    simp only [Psi]; rw [cylRad_cyl (by positivity)]
  rw [norm_lift he, chartOf_Psi hn he hx, h2]
  · congr 1; field_simp
  · rw [h2]; positivity

theorem measurableSet_chartDomain (nu : ℝ) : MeasurableSet (chartDomain nu) :=
  (measurableSet_Ico.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd.snd)

/-- The integral of the `p`-th power of a lifted pair over one period. -/
theorem lintegral_lift {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {bb : Pt → V2} (hb : Measurable bb) :
    ∫⁻ t in Ioc 0 (period nu ep), ∫⁻ y, ‖lift nu ep bb t y‖ₑ ^ (11 / 4 : ℝ)
      = ENNReal.ofReal (2 * Real.pi * cell nu / ep) * ∫⁻ x, ‖bb x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu := by
  have hc := cell_pos hn
  have mG : Measurable fun q : ℝ × E3 => ‖lift nu ep bb q.1 q.2‖ₑ ^ (11 / 4 : ℝ) :=
    (measurable_lift hb).enorm.pow_const _
  rw [lintegral_Psi hn he mG fun t y => by simp only [lift_period hn he]]
  have mw : Measurable fun x : Pt => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell nu) := by fun_prop
  have h1 : ∀ aa, ∫⁻ x in chartDomain nu, ENNReal.ofReal (wPsi ep x)
      * ‖lift nu ep bb (Psi ep aa x).1 (Psi ep aa x).2‖ₑ ^ (11 / 4 : ℝ)
      = ENNReal.ofReal (cell nu / ep) * ∫⁻ x, ‖bb x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu := by
    intro aa
    rw [chartMeasure, lintegral_withDensity_eq_lintegral_mul _ mw (hb.enorm.pow_const _),
      ← lintegral_const_mul _ (mw.mul (hb.enorm.pow_const _))]
    refine setLIntegral_congr_fun (measurableSet_chartDomain nu) fun x hx => ?_
    have hs : 0 < x.2.2 := hx.2
    simp only [Pi.mul_apply]
    rw [← ofReal_norm, norm_lift_Psi hn he bb hx, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by unfold wPsi; positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e1 : √x.2.2 ^ (11 / 4 : ℝ) = x.2.2 ^ (11 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num
    have e2 : x.2.2 ^ (-(5 / 2) : ℝ) * x.2.2 ^ (11 / 8 : ℝ) = x.2.2 ^ (-(9 / 8) : ℝ) := by
      rw [← Real.rpow_add hs]; norm_num
    rw [wPsi, e1, mul_assoc, e2]
    field_simp
  simp only [h1]
  rw [setLIntegral_const, Real.volume_Ioo, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
  congr 2
  ring

/-- The measure of one period in `(τ, y)`. -/
noncomputable abbrev perMeas (per : ℝ) : Measure (ℝ × E3) := (volume.restrict (Ioc 0 per)).prod volume

theorem pX_ne_zero : pX ≠ 0 := by
  rw [pX, ENNReal.ofReal_ne_zero_iff]; norm_num

theorem pX_ne_top : pX ≠ ⊤ := ENNReal.ofReal_ne_top

theorem pX_toReal : pX.toReal = 11 / 4 := ENNReal.toReal_ofReal (by norm_num)

/-- The `L^p` norm of a lifted pair over one period. -/
theorem eLpNorm_lift {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {bb : Pt → V2} (hb : Measurable bb) :
    eLpNorm (Function.uncurry (lift nu ep bb)) pX (perMeas (period nu ep))
      = ENNReal.ofReal ((2 * Real.pi * cell nu / ep) ^ (4 / 11 : ℝ)) * eLpNorm bb pX (chartMeasure nu) := by
  have hc := cell_pos hn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top, pX_toReal,
    lintegral_prod _ ((measurable_lift hb).enorm.pow_const _).aemeasurable]
  simp only [Function.uncurry_apply_pair]
  rw [lintegral_lift hn he hb, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  · norm_num
  · exact hb.aestronglyMeasurable
  · exact (measurable_lift hb).aestronglyMeasurable

/-- The normalized norm of a lifted pair: the factor `(π / ε²)^{1/p}` of BCL (7.3). -/
theorem physNorm_lift {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {bb : Pt → V2} (hb : Measurable bb) :
    physNorm (period nu ep) (lift nu ep bb)
      = ENNReal.ofReal ((Real.pi / ep ^ 2) ^ (4 / 11 : ℝ)) * eLpNorm bb pX (chartMeasure nu) := by
  have hc := cell_pos hn
  have hP : 0 < period nu ep := by unfold period; positivity
  rw [physNorm, eLpNorm_lift hn he hb, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.rpow_neg hP.le, ← Real.inv_rpow hP.le, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  unfold period
  field_simp

/-- The chart measure and Lebesgue measure on one period have the same null sets. -/
theorem ae_chart_iff {nu : ℝ} (hn : 0 < nu) {pp : Pt → Prop} :
    (∀ᵐ x ∂chartMeasure nu, pp x) ↔ ∀ᵐ x ∂volume.restrict (chartDomain nu), pp x := by
  have mw : Measurable fun x : Pt => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell nu) := by fun_prop
  have hc := cell_pos hn
  rw [chartMeasure, ae_withDensity_iff mw]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem (measurableSet_chartDomain nu)] with x hx h2
    have hs : 0 < x.2.2 := h2.2
    exact hx (by rw [ENNReal.ofReal_ne_zero_iff]; positivity)
  · intro h
    filter_upwards [h] with x hx _ using hx

/-- A property that holds almost everywhere in the chart holds almost everywhere at the chart points. -/
theorem ae_chartOf {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {pp : Pt → Prop} (h : ∀ᵐ x ∂chartMeasure nu, pp x) :
    ∀ᵐ q ∂perMeas (period nu ep), pp (chartOf nu ep q.1 q.2) := by
  rw [ae_chart_iff hn] at h
  obtain ⟨S, hS, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mS : Measurable fun q : ℝ × E3 => S.indicator (fun _ => (1 : ℝ≥0∞)) (chartOf nu ep q.1 q.2) :=
    (measurable_const.indicator hm).comp (measurable_chartOf nu ep)
  have key : ∫⁻ q, S.indicator (fun _ => (1 : ℝ≥0∞)) (chartOf nu ep q.1 q.2) ∂perMeas (period nu ep) = 0 := by
    rw [lintegral_prod _ mS.aemeasurable]
    have := lintegral_Psi hn he mS fun t y => by simp only [chartOf_period hn he]
    rw [this]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun aa => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, ae_restrict_mem (measurableSet_chartDomain nu)] with x h1 h2
    rw [chartOf_Psi hn he h2, indicator_of_notMem h1]
    simp
  filter_upwards [(lintegral_eq_zero_iff mS).1 key] with q hq
  by_contra hc
  have : chartOf nu ep q.1 q.2 ∈ S := hS hc
  simp only [Pi.zero_apply] at hq
  rw [indicator_of_mem this] at hq
  exact one_ne_zero hq

/-- The lift does not see null sets of the chart. -/
theorem lift_congr {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {bb bb' : Pt → V2} (h : bb =ᵐ[chartMeasure nu] bb') :
    ∀ᵐ q ∂perMeas (period nu ep), lift nu ep bb q.1 q.2 = lift nu ep bb' q.1 q.2 := by
  filter_upwards [ae_chartOf hn he h] with q hq
  simp only [lift, hq]

end NoFeller.Ray
