-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Background

@[expose] public section

/-!
# The change of variables between space and the ring chart

The map `(τ, y) ↦ (angle, chart point)` carries Lebesgue measure on one period to an explicit measure.
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

/-- One period in similarity time, times space. -/
noncomputable def phase (P : ℝ) : Measure (ℝ × E3) := (volume.restrict (Ioc 0 P)).prod volume

instance (P : ℝ) : SFinite (phase P) := by unfold phase; infer_instance

/-- The angle around the axis. -/
noncomputable def ang (y : E3) : ℝ := (polarCoord (y 0, y 1)).2

/-- The angle and the chart point of `(τ, y)`. -/
noncomputable def cyl (ν ε : ℝ) (z : ℝ × E3) : ℝ × Pt := (ang z.2, chartOf ν ε z.1 z.2)

/-- The density of the chart: `dτ dy = ε⁻¹ s^{-5/2} dϕ dq dη ds`. -/
noncomputable def dens (ε : ℝ) (x : Pt) : ℝ≥0∞ := ENNReal.ofReal (ε⁻¹ * x.2.2 ^ (-(5 / 2) : ℝ))

/-- The measure on angle and chart point. -/
noncomputable def cylMeasure (ν ε : ℝ) : Measure (ℝ × Pt) :=
  (volume.restrict (Ioo (-π) π)).prod ((volume.restrict (chartDomain ν)).withDensity (dens ε))

/-! ### One-dimensional substitutions -/

theorem lint_scale {b : ℝ} (hb : 0 < b) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t, F (t / b) = ENNReal.ofReal b * ∫⁻ η, F η := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun η => b * η)
    (f' := fun _ => b) MeasurableSet.univ
    (fun x _ => (((hasDerivAt_id x).const_mul b).congr_deriv (mul_one b)).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hb.ne' h) fun t => F (t / b)
  have e : (fun η => b * η) '' univ = univ := by
    rw [image_univ]; exact (mul_left_surjective₀ hb.ne').range_eq
  rw [e, setLIntegral_univ, setLIntegral_univ] at h
  rw [h, abs_of_pos hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun η => ?_
  rw [mul_div_cancel_left₀ _ hb.ne']

theorem wrap_add (c q : ℝ) (hc : c ≠ 0) (n : ℤ) : wrap c (n * c + q) = wrap c q := by
  unfold wrap
  rw [add_div, mul_div_cancel_right₀ _ hc, Int.fract_intCast_add]

theorem wrap_of_mem {c q : ℝ} (hc : 0 < c) (hq : q ∈ Ico 0 c) : wrap c q = q := by
  unfold wrap
  rw [Int.fract_eq_self.2 ⟨div_nonneg hq.1 hc.le, (div_lt_one hc).2 hq.2⟩, mul_div_cancel₀ _ hc.ne']

theorem lint_wrap {c : ℝ} (hc : 0 < c) (a : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ q in Ioc a (a + c), F (wrap c q) = ∫⁻ q in Ico 0 c, F q := by
  have h := (isAddFundamentalDomain_Ioc hc a).setLIntegral_eq (isAddFundamentalDomain_Ioc hc 0)
    (fun q => F (wrap c q)) (by
      rintro ⟨g, n, rfl⟩ x
      change F (wrap c (n • c + x)) = _
      rw [zsmul_eq_mul, wrap_add c x hc.ne'])
  rw [h, zero_add, setLIntegral_congr (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := c)).symm]
  exact setLIntegral_congr_fun measurableSet_Ico fun q hq => by rw [wrap_of_mem hc hq]

theorem lint_time {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (a : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ in Ioc 0 (2 * ε * c), F (wrap c (a + τ / (2 * ε)))
      = ENNReal.ofReal (2 * ε) * ∫⁻ q in Ico 0 c, F q := by
  have h2 : (0 : ℝ) < 2 * ε := by positivity
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioc a (a + c))
    (f := fun q => 2 * ε * (q - a)) (f' := fun _ => 2 * ε) measurableSet_Ioc
    (fun x _ => ((((hasDerivAt_id x).sub_const a).const_mul (2 * ε)).congr_deriv (mul_one _)).hasDerivWithinAt)
    (fun x _ y _ h => by have := mul_left_cancel₀ h2.ne' h; linarith)
    fun τ => F (wrap c (a + τ / (2 * ε)))
  have e : (fun q => 2 * ε * (q - a)) '' Ioc a (a + c) = Ioc 0 (2 * ε * c) := by
    ext τ
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mul_pos h2 (by linarith [hq.1]), by
        show 2 * ε * (q - a) ≤ _
        gcongr; linarith [hq.2]⟩
    · intro hτ
      refine ⟨a + τ / (2 * ε), ⟨by have := div_pos hτ.1 h2; linarith, ?_⟩, ?_⟩
      · have := (div_le_iff₀ h2).2 (hτ.2.trans_eq (mul_comm _ _)); linarith
      · show 2 * ε * (a + τ / (2 * ε) - a) = τ
        field_simp; ring
  rw [e] at h
  rw [h, abs_of_pos h2, ← lint_wrap hc a F, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  rw [mul_div_cancel_left₀ _ h2.ne', add_sub_cancel]

theorem lint_rad {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioi 0, F (((ε * ρ) ^ 2)⁻¹)
      = ∫⁻ s in Ioi 0, ENNReal.ofReal ((2 * ε)⁻¹ * s ^ (-(3 / 2) : ℝ)) * F s := by
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s => ε⁻¹ * s ^ (-(1 / 2) : ℝ))
      (-((2 * ε)⁻¹ * s ^ (-(3 / 2) : ℝ))) (Ioi 0) s := fun s hs => by
    have := ((Real.hasDerivAt_rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl (ne_of_gt hs))).const_mul
      ε⁻¹).hasDerivWithinAt (s := Ioi 0)
    refine this.congr_deriv ?_
    rw [show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num, mul_inv]; ring
  have key : ∀ s : ℝ, 0 < s → ((ε * (ε⁻¹ * s ^ (-(1 / 2) : ℝ))) ^ 2)⁻¹ = s := fun s hs => by
    rw [mul_inv_cancel_left₀ hε.ne', ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd
    (fun x hx y hy h => by rw [← key x hx, ← key y hy]; exact congrArg (fun t => ((ε * t) ^ 2)⁻¹) h)
    fun ρ => F (((ε * ρ) ^ 2)⁻¹)
  have e : (fun s : ℝ => ε⁻¹ * s ^ (-(1 / 2) : ℝ)) '' Ioi 0 = Ioi 0 := by
    ext ρ
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact mul_pos (inv_pos.2 hε) (Real.rpow_pos_of_pos hs _)
    · intro hρ
      have hp : 0 < ε * ρ := mul_pos hε hρ
      refine ⟨((ε * ρ) ^ 2)⁻¹, by show (0 : ℝ) < _; positivity, ?_⟩
      show ε⁻¹ * (((ε * ρ) ^ 2)⁻¹) ^ (-(1 / 2) : ℝ) = ρ
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hp.le, inv_mul_cancel_left₀ hε.ne']
  rw [e] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  simp only [key s hs']
  rw [abs_neg, abs_of_nonneg (by positivity)]

/-! ### Coordinates on `ℝ³` -/

/-- The point with the coordinates `(p₁, p₂, t)`. -/
noncomputable def pt3 (t : ℝ) (p : ℝ × ℝ) : E3 := WithLp.toLp 2 ![p.1, p.2, t]

@[fun_prop]
theorem measurable_pt3 : Measurable fun z : ℝ × (ℝ × ℝ) => pt3 z.1 z.2 := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact measurable_snd.fst
  · exact measurable_snd.snd
  · exact measurable_fst

theorem measurePreserving_pt3 : MeasurePreserving (fun z : ℝ × (ℝ × ℝ) => pt3 z.1 z.2)
    (volume.prod (volume.prod volume)) volume := by
  have h1 := ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ).symm)
  have h2 := (PiLp.volume_preserving_toLp (Fin 3)).comp h1
  refine h2.congr measurable_pt3 (Eventually.of_forall fun z => ?_)
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem lint_e3 {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y = ∫⁻ t, ∫⁻ p : ℝ × ℝ, g (pt3 t p) := by
  rw [← measurePreserving_pt3.lintegral_comp hg]
  exact lintegral_prod _ (hg.comp measurable_pt3).aemeasurable

theorem cylRad_polar {ρ ϕ t : ℝ} (hρ : 0 < ρ) (hϕ : ϕ ∈ Ioo (-π) π) :
    cylRad (pt3 t (polarCoord.symm (ρ, ϕ))) = ρ ∧ ang (pt3 t (polarCoord.symm (ρ, ϕ))) = ϕ := by
  have h := polarCoord.right_inv (show (ρ, ϕ) ∈ polarCoord.target from ⟨hρ, hϕ⟩)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem measurable_ang : Measurable ang := by
  have : Measurable fun y : E3 => (y 0, y 1) := by fun_prop
  exact (Complex.measurable_arg.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp this))

theorem measurable_wrap (c : ℝ) : Measurable (wrap c) := by
  unfold wrap; exact (measurable_fract.comp (measurable_id.div_const c)).const_mul c

theorem measurable_cylRad : Measurable cylRad := by unfold cylRad; fun_prop

theorem measurable_chartOf (ν ε : ℝ) : Measurable fun z : ℝ × E3 => chartOf ν ε z.1 z.2 := by
  have h' : Measurable fun z : ℝ × E3 => cylRad z.2 := measurable_cylRad.comp measurable_snd
  unfold chartOf
  refine Measurable.prodMk ((measurable_wrap _).comp ?_) (Measurable.prodMk ?_ ?_)
  · exact ((Real.measurable_log.comp (h'.const_mul ε)).div_const ε).add (measurable_fst.div_const _)
  · exact Measurable.div (by fun_prop) (h'.const_mul ε)
  · exact ((h'.const_mul ε).pow_const 2).inv

theorem measurable_cyl (ν ε : ℝ) : Measurable (cyl ν ε) :=
  (measurable_ang.comp measurable_snd).prodMk (measurable_chartOf ν ε)

theorem measurable_dens (ε : ℝ) : Measurable (dens ε) := by unfold dens; fun_prop

theorem measurableSet_chartDomain (ν : ℝ) : MeasurableSet (chartDomain ν) := by
  unfold chartDomain
  exact (measurableSet_Ico.preimage measurable_fst).inter
    (measurableSet_Ioi.preimage measurable_snd.snd)

theorem chartDomain_eq (ν : ℝ) : chartDomain ν = Ico 0 (cell ν) ×ˢ (univ ×ˢ Ioi 0) := by
  ext x; simp [chartDomain]

theorem cell_pos {ν : ℝ} (hν : 0 < ν) : 0 < cell ν := by unfold cell; positivity

theorem period_pos {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) : 0 < period ν ε := by
  have := cell_pos hν; unfold period; positivity

theorem lint_cyl {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) {H : ℝ × Pt → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H (cyl ν ε z) ∂phase (period ν ε) = ∫⁻ p, H p ∂cylMeasure ν ε := by
  have hc := cell_pos hν
  -- one angle
  have key : ∀ ϕ : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ t : ℝ, ∫⁻ τ in Ioc 0 (period ν ε),
        H (ϕ, (wrap (cell ν) (Real.log (ε * ρ) / ε + τ / (2 * ε)), t / (ε * ρ), ((ε * ρ) ^ 2)⁻¹))
      = ∫⁻ x in chartDomain ν, dens ε x * H (ϕ, x) := by
    intro ϕ
    have m1 : Measurable fun x : Pt => dens ε x * H (ϕ, x) := (measurable_dens ε).mul (by fun_prop)
    have e1 : ∫⁻ x in chartDomain ν, dens ε x * H (ϕ, x)
        = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ε⁻¹ * s ^ (-(5 / 2) : ℝ))
          * ∫⁻ η : ℝ, ∫⁻ q in Ico 0 (cell ν), H (ϕ, (q, η, s)) := by
      rw [chartDomain_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ m1.aemeasurable,
        Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm _ (Measurable.lintegral_prod_left' m1).aemeasurable]
      refine lintegral_congr fun s => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun η => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    rw [e1]
    have e2 : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ t : ℝ, ∫⁻ τ in Ioc 0 (period ν ε),
        H (ϕ, (wrap (cell ν) (Real.log (ε * ρ) / ε + τ / (2 * ε)), t / (ε * ρ), ((ε * ρ) ^ 2)⁻¹))
        = (fun s => ENNReal.ofReal (2 * s⁻¹) * ∫⁻ η : ℝ, ∫⁻ q in Ico 0 (cell ν), H (ϕ, (q, η, s)))
          (((ε * ρ) ^ 2)⁻¹) := by
      intro ρ hρ
      have hρ' : 0 < ρ := hρ
      have hp : 0 < ε * ρ := mul_pos hε hρ
      have a1 : ∀ t : ℝ, ∫⁻ τ in Ioc 0 (period ν ε),
          H (ϕ, (wrap (cell ν) (Real.log (ε * ρ) / ε + τ / (2 * ε)), t / (ε * ρ), ((ε * ρ) ^ 2)⁻¹))
          = (fun η => ENNReal.ofReal (2 * ε) * ∫⁻ q in Ico 0 (cell ν), H (ϕ, (q, η, ((ε * ρ) ^ 2)⁻¹)))
            (t / (ε * ρ)) := fun t =>
        lint_time hc hε (Real.log (ε * ρ) / ε) fun q => H (ϕ, (q, t / (ε * ρ), ((ε * ρ) ^ 2)⁻¹))
      simp only [a1]
      rw [lint_scale hp fun η => ENNReal.ofReal (2 * ε) * ∫⁻ q in Ico 0 (cell ν), H (ϕ, (q, η, ((ε * ρ) ^ 2)⁻¹)),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul hρ'.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [inv_inv]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi e2, lint_rad hε fun s => ENNReal.ofReal (2 * s⁻¹)
      * ∫⁻ η : ℝ, ∫⁻ q in Ico 0 (cell ν), H (ϕ, (q, η, s))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [show (-(5 / 2) : ℝ) = -(3 / 2) + -1 by norm_num, Real.rpow_add hs', Real.rpow_neg_one, mul_inv]
    ring
  have mH : Measurable fun z => H (cyl ν ε z) := hH.comp (measurable_cyl ν ε)
  calc ∫⁻ z, H (cyl ν ε z) ∂phase (period ν ε)
      = ∫⁻ y : E3, ∫⁻ τ in Ioc 0 (period ν ε), H (cyl ν ε (τ, y)) := lintegral_prod_symm _ mH.aemeasurable
    _ = ∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, ∫⁻ τ in Ioc 0 (period ν ε), H (cyl ν ε (τ, pt3 t p)) :=
        lint_e3 mH.lintegral_prod_left'
    _ = ∫⁻ t : ℝ, ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ∫⁻ τ in Ioc 0 (period ν ε),
          H (p.2, (wrap (cell ν) (Real.log (ε * p.1) / ε + τ / (2 * ε)), t / (ε * p.1), ((ε * p.1) ^ 2)⁻¹)) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_comp_polarCoord_symm]
        refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
        obtain ⟨h1, h2⟩ := cylRad_polar (t := t) hp.1 hp.2
        have a : ∀ τ, cyl ν ε (τ, pt3 t (polarCoord.symm p)) = (p.2, (wrap (cell ν)
            (Real.log (ε * p.1) / ε + τ / (2 * ε)), t / (ε * p.1), ((ε * p.1) ^ 2)⁻¹)) := fun τ => by
          show (ang _, chartOf ν ε τ _) = _
          rw [chartOf, show ang (pt3 t (polarCoord.symm p)) = p.2 from h2,
            show cylRad (pt3 t (polarCoord.symm p)) = p.1 from h1]
          rfl
        rw [smul_eq_mul]
        exact congrArg _ (lintegral_congr fun τ => congrArg H (a τ))
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ∫⁻ t : ℝ, ∫⁻ τ in Ioc 0 (period ν ε),
          H (p.2, (wrap (cell ν) (Real.log (ε * p.1) / ε + τ / (2 * ε)), t / (ε * p.1), ((ε * p.1) ^ 2)⁻¹)) := by
        have m : Measurable fun w : (ℝ × (ℝ × ℝ)) × ℝ => H (w.1.2.2, (wrap (cell ν)
            (Real.log (ε * w.1.2.1) / ε + w.2 / (2 * ε)), w.1.1 / (ε * w.1.2.1), ((ε * w.1.2.1) ^ 2)⁻¹)) := by
          refine hH.comp (Measurable.prodMk (by fun_prop) (Measurable.prodMk ((measurable_wrap _).comp ?_)
            (Measurable.prodMk (by fun_prop) (by fun_prop))))
          exact ((Real.measurable_log.comp (by fun_prop)).div_const ε).add (by fun_prop)
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun p => ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · exact ((by fun_prop : Measurable fun w : ℝ × (ℝ × ℝ) => ENNReal.ofReal w.2.1).mul
            m.lintegral_prod_right').aemeasurable
    _ = ∫⁻ ϕ in Ioo (-π) π, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ t : ℝ, ∫⁻ τ in Ioc 0 (period ν ε),
          H (ϕ, (wrap (cell ν) (Real.log (ε * ρ) / ε + τ / (2 * ε)), t / (ε * ρ), ((ε * ρ) ^ 2)⁻¹)) := by
        have m : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ => H (w.1.1.2, (wrap (cell ν)
            (Real.log (ε * w.1.1.1) / ε + w.2 / (2 * ε)), w.1.2 / (ε * w.1.1.1), ((ε * w.1.1.1) ^ 2)⁻¹)) := by
          refine hH.comp (Measurable.prodMk (by fun_prop) (Measurable.prodMk ((measurable_wrap _).comp ?_)
            (Measurable.prodMk (by fun_prop) (by fun_prop))))
          exact ((Real.measurable_log.comp (by fun_prop)).div_const ε).add (by fun_prop)
        rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
          ← Measure.prod_restrict]
        refine lintegral_prod_symm _ (Measurable.aemeasurable ?_)
        exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
          m.lintegral_prod_right'.lintegral_prod_right'
    _ = ∫⁻ ϕ in Ioo (-π) π, ∫⁻ x in chartDomain ν, dens ε x * H (ϕ, x) := lintegral_congr fun ϕ => key ϕ
    _ = ∫⁻ p, H p ∂cylMeasure ν ε := by
        rw [cylMeasure, lintegral_prod _ hH.aemeasurable]
        refine lintegral_congr fun ϕ => ?_
        exact (lintegral_withDensity_eq_lintegral_mul _ (measurable_dens ε)
          (g := fun x => H (ϕ, x)) (by fun_prop)).symm

/-- **The change of variables.** -/
theorem measurePreserving_cyl {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    MeasurePreserving (cyl ν ε) (phase (period ν ε)) (cylMeasure ν ε) := by
  refine ⟨measurable_cyl ν ε, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (measurable_cyl ν ε) hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one ((measurable_cyl ν ε) hA), ← lint_cyl hν hε (measurable_one.indicator hA)]
  rfl

/-! ### The lift in these variables -/

/-- The vector with radial component `v₀` and axial component `v₁` at the angle `ϕ`. -/
noncomputable def fr (ϕ : ℝ) (v : V2) : E3 := WithLp.toLp 2 ![v 0 * Real.cos ϕ, v 0 * Real.sin ϕ, v 1]

theorem norm_fr (ϕ : ℝ) (v : V2) : ‖fr ϕ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [fr, Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change (v 0 * Real.cos ϕ) ^ 2 + (v 0 * Real.sin ϕ) ^ 2 + v 1 ^ 2 = _
  linear_combination v 0 ^ 2 * Real.sin_sq_add_cos_sq ϕ

theorem cylRad_nonneg (y : E3) : 0 ≤ cylRad y := Real.sqrt_nonneg _

theorem cylRad_cos {y : E3} (hy : cylRad y ≠ 0) :
    y 0 / cylRad y = Real.cos (ang y) ∧ y 1 / cylRad y = Real.sin (ang y) := by
  have hz : Complex.equivRealProd.symm (y 0, y 1) ≠ 0 := by
    intro h
    have h' := congrArg Complex.equivRealProd h
    rw [Equiv.apply_symm_apply] at h'
    have h0 : y 0 = 0 := congrArg Prod.fst h'
    have h1 : y 1 = 0 := congrArg Prod.snd h'
    exact hy (by simp [cylRad, h0, h1])
  have hn : ‖Complex.equivRealProd.symm (y 0, y 1)‖ = cylRad y := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [cylRad]
    congr 1
    show y 0 * y 0 + y 1 * y 1 = _
    ring
  constructor
  · show _ = Real.cos (Complex.arg _)
    rw [Complex.cos_arg hz, hn]; rfl
  · show _ = Real.sin (Complex.arg _)
    rw [Complex.sin_arg, hn]; rfl

/-- The lift at the point with angle `ϕ` and chart point `x` is `√s` times the pair in the frame. -/
theorem lift_eq {ν ε : ℝ} (hε : 0 < ε) (b : Pt → V2) (τ : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    lift ν ε b τ y = √(cyl ν ε (τ, y)).2.2.2 • fr (cyl ν ε (τ, y)).1 (b (cyl ν ε (τ, y)).2) := by
  obtain ⟨h0, h1⟩ := cylRad_cos hy
  have hp : 0 < ε * cylRad y := mul_pos hε ((cylRad_nonneg y).lt_of_ne' hy)
  have e : √(cyl ν ε (τ, y)).2.2.2 = (ε * cylRad y)⁻¹ := by
    show √(((ε * cylRad y) ^ 2)⁻¹) = _
    rw [Real.sqrt_inv, Real.sqrt_sq hp.le]
  rw [e, lift, h0, h1]
  rfl

/-- The axis is a null set. -/
theorem ae_axis (P : ℝ) : ∀ᵐ z ∂phase P, cylRad z.2 ≠ 0 := by
  have h : ∀ᵐ y : E3, cylRad y ≠ 0 := by
    have m : MeasurableSet {y : E3 | cylRad y = 0} := measurable_cylRad (measurableSet_singleton 0)
    have e := lint_e3 (g := {y : E3 | cylRad y = 0}.indicator 1) (measurable_one.indicator m)
    rw [lintegral_indicator_one m] at e
    refine ae_iff.2 ?_
    simp only [ne_eq, not_not]
    rw [e]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h0 : ∀ᵐ p : ℝ × ℝ, p ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with p hp
    refine indicator_of_notMem (fun h => hp ?_) _
    have h2 : √(p.1 ^ 2 + p.2 ^ 2) = 0 := h
    rw [Real.sqrt_eq_zero (by positivity)] at h2
    have a1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have a2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext a1 a2
  exact Measure.quasiMeasurePreserving_snd.ae h

end NoFeller.RayC
