-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Chart
public import NoFeller.Flat.Operators

@[expose] public section

/-!
# The change of variables between `(τ, y)` and the angle with the chart point
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The point of `ℝ³` with cylindrical coordinates `(r, a, z)`. -/
noncomputable def cyl (rr aa zz : ℝ) : E3 := WithLp.toLp 2 ![rr * Real.cos aa, rr * Real.sin aa, zz]

theorem measurable_cyl {Al : Type} [MeasurableSpace Al] {f1 f2 f3 : Al → ℝ} (h1 : Measurable f1)
    (h2 : Measurable f2) (h3 : Measurable f3) : Measurable fun a => cyl (f1 a) (f2 a) (f3 a) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact h1.mul (Real.measurable_cos.comp h2)
  · exact h1.mul (Real.measurable_sin.comp h2)
  · exact h3

/-- Integration over `ℝ³` in cylindrical coordinates. -/
theorem lintegral_cyl {gg : E3 → ℝ≥0∞} (hg : Measurable gg) :
    ∫⁻ y, gg y = ∫⁻ zz : ℝ, ∫⁻ aa in Ioo (-Real.pi) Real.pi, ∫⁻ rr in Ioi (0 : ℝ),
      ENNReal.ofReal rr * gg (cyl rr aa zz) := by
  -- the coordinates of `ℝ³`
  have h1 : ∫⁻ y, gg y = ∫⁻ v : Fin 3 → ℝ, gg (WithLp.toLp 2 v) :=
    ((PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hg).symm
  have mg : Measurable fun v : Fin 3 → ℝ => gg (WithLp.toLp 2 v) :=
    hg.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.lintegral_comp mg
  have h3 : ∀ q : ℝ × (Fin 2 → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm q
      = ![q.2 0, q.2 1, q.1] := by
    intro q; funext i; fin_cases i <;> rfl
  rw [h1, ← h2]
  simp only [h3]
  have m2 : Measurable fun q : ℝ × (Fin 2 → ℝ) => gg (WithLp.toLp 2 ![q.2 0, q.2 1, q.1]) := by
    refine hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => ?_))
    fin_cases i
    · change Measurable fun q : ℝ × (Fin 2 → ℝ) => q.2 0
      fun_prop
    · change Measurable fun q : ℝ × (Fin 2 → ℝ) => q.2 1
      fun_prop
    · exact measurable_fst
  rw [Measure.volume_eq_prod, lintegral_prod _ m2.aemeasurable]
  refine lintegral_congr fun zz => ?_
  have m3 : Measurable fun v : Fin 2 → ℝ => gg (WithLp.toLp 2 ![v 0, v 1, zz]) := m2.comp measurable_prodMk_left
  have h4 := (volume_preserving_finTwoArrow ℝ).symm.lintegral_comp m3
  rw [← h4]
  have h5 : ∀ q : ℝ × ℝ, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q = ![q.1, q.2] := fun q => rfl
  simp only [h5, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- polar coordinates
  rw [← lintegral_comp_polarCoord_symm fun q : ℝ × ℝ => gg (WithLp.toLp 2 ![q.1, q.2, zz])]
  have e : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 • gg (WithLp.toLp 2 ![(polarCoord.symm p).1, (polarCoord.symm p).2, zz])
      = ENNReal.ofReal p.1 * gg (cyl p.1 p.2 zz) := fun p => by
    rw [polarCoord_symm_apply, smul_eq_mul]; rfl
  simp only [e]
  have m4 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * gg (cyl p.1 p.2 zz) :=
    measurable_fst.ennreal_ofReal.mul (hg.comp (measurable_cyl measurable_fst measurable_snd measurable_const))
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ m4.aemeasurable]

/-! ### Substitutions in one variable -/

theorem hasDerivAt_rad {ep s : ℝ} (he : 0 < ep) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => (ep * √s)⁻¹) (-((2 * ep)⁻¹ * s ^ (-(3 / 2) : ℝ))) s := by
  have h0 : 0 < √s := Real.sqrt_pos.2 hs
  have := ((Real.hasDerivAt_sqrt hs.ne').const_mul ep).inv (by positivity : ep * √s ≠ 0)
  refine this.congr_deriv ?_
  have e : s ^ (-(3 / 2) : ℝ) = (√s ^ 3)⁻¹ := by
    rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  rw [e]; field_simp

/-- The substitution `r = (ε √s)⁻¹`. -/
theorem lintegral_rad {ep : ℝ} (he : 0 < ep) (ff : ℝ → ℝ≥0∞) :
    ∫⁻ rr in Ioi (0 : ℝ), ff rr
      = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((2 * ep)⁻¹ * s ^ (-(3 / 2) : ℝ)) * ff (ep * √s)⁻¹ := by
  have im : (fun s : ℝ => (ep * √s)⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : 0 < √s := Real.sqrt_pos.2 hs
      simp only [mem_Ioi]; positivity
    · intro hr
      have hr' : 0 < r := hr
      refine ⟨((ep * r)⁻¹) ^ 2, by simp only [mem_Ioi]; positivity, ?_⟩
      simp only
      rw [Real.sqrt_sq (by positivity)]; field_simp
  have inj : InjOn (fun s : ℝ => (ep * √s)⁻¹) (Ioi (0 : ℝ)) := by
    intro s hs t ht hst
    have h1 : ep * √s = ep * √t := inv_injective hst
    have h2 := mul_left_cancel₀ he.ne' h1
    exact (Real.sqrt_inj (le_of_lt hs) (le_of_lt ht)).1 h2
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun s hs => (hasDerivAt_rad he hs).hasDerivWithinAt) inj ff
  rw [im] at key
  rw [key]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  rw [abs_neg, abs_of_pos (by positivity)]

/-- Scaling on the line. -/
theorem lintegral_scale {ff : ℝ → ℝ≥0∞} (hf : Measurable ff) {cc : ℝ} (hc : 0 < cc) :
    ∫⁻ z, ff z = ENNReal.ofReal cc * ∫⁻ e, ff (cc * e) := by
  have h := Real.map_volume_mul_left hc.ne'
  have h1 : ∫⁻ e, ff (cc * e) = ∫⁻ z, ff z ∂(Measure.map (cc * ·) volume) :=
    (lintegral_map hf (measurable_const_mul cc)).symm
  rw [h1, h, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 hc), ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- The integral of a periodic function over a period. -/
theorem lintegral_period {per : ℝ} (hP : 0 < per) {ff : ℝ → ℝ≥0∞} (hf : ∀ t, ff (t + per) = ff t) (aa bb : ℝ) :
    ∫⁻ t in Ioc aa (aa + per), ff t = ∫⁻ t in Ioc bb (bb + per), ff t := by
  have h1 := isAddFundamentalDomain_Ioc hP aa (μ := volume)
  have h2 := isAddFundamentalDomain_Ioc hP bb (μ := volume)
  refine h1.setLIntegral_eq h2 ff fun g x => ?_
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.2
  have h3 := Function.Periodic.zsmul (f := ff) (c := per) hf n x
  have : g +ᵥ x = x + n • per := by
    change (g : ℝ) + x = _
    rw [← hn, add_comm]
  rw [this, h3]

/-- The substitution `τ = 2 ε q + b` for a periodic function. -/
theorem lintegral_phase {ep cc : ℝ} (he : 0 < ep) (hc : 0 < cc) {ff : ℝ → ℝ≥0∞} (mf : Measurable ff)
    (hf : ∀ t, ff (t + 2 * ep * cc) = ff t) (bb : ℝ) :
    ∫⁻ t in Ioc 0 (2 * ep * cc), ff t = ENNReal.ofReal (2 * ep) * ∫⁻ q in Ico 0 cc, ff (2 * ep * q + bb) := by
  have hP : 0 < 2 * ep * cc := by positivity
  have h1 := lintegral_period hP hf 0 bb
  rw [zero_add] at h1
  rw [h1, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ico]
  have m1 : Measurable ((Ioc bb (bb + 2 * ep * cc)).indicator ff) := mf.indicator measurableSet_Ioc
  have m2 : Measurable fun t => (Ioc bb (bb + 2 * ep * cc)).indicator ff (t + bb) :=
    m1.comp (measurable_id.add_const bb)
  rw [← lintegral_add_right_eq_self _ bb, lintegral_scale m2 (by positivity : 0 < 2 * ep)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0, Measure.ae_ne (volume : Measure ℝ) cc] with q h0 h2
  by_cases hq : q ∈ Ico 0 cc
  · have q0 : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm h0)
    rw [indicator_of_mem hq, indicator_of_mem]
    exact ⟨by nlinarith, by nlinarith [hq.2]⟩
  · rw [indicator_of_notMem hq, indicator_of_notMem]
    rintro ⟨h3, h4⟩
    refine hq ⟨?_, ?_⟩
    · have : 0 < 2 * ep * q := by linarith
      by_contra h5; push Not at h5; nlinarith [mul_pos (mul_pos two_pos he) (neg_pos.2 h5)]
    · have : 2 * ep * q ≤ 2 * ep * cc := by linarith
      exact lt_of_le_of_ne (le_of_mul_le_mul_left this (by positivity)) h2

/-! ### The full change of variables -/

/-- The time and the point of `ℝ³` over a chart point, for the angle `a`. -/
noncomputable def Psi (ep aa : ℝ) (x : Pt) : ℝ × E3 :=
  (2 * ep * x.1 + Real.log x.2.2, cyl (ep * √x.2.2)⁻¹ aa (x.2.1 / √x.2.2))

/-- The weight of the change of variables. -/
noncomputable def wPsi (ep : ℝ) (x : Pt) : ℝ := ep⁻¹ * x.2.2 ^ (-(5 / 2) : ℝ)

theorem measurable_Psi (ep : ℝ) : Measurable fun q : ℝ × Pt => Psi ep q.1 q.2 := by
  refine Measurable.prodMk (by fun_prop) (measurable_cyl (by fun_prop) (by fun_prop) (by fun_prop))

/-- Integration over `ℝ³` at one time in the variables angle, `s`, `η`. -/
theorem lintegral_ring {ep : ℝ} (he : 0 < ep) {GG : ℝ × E3 → ℝ≥0∞} (mG : Measurable GG) (t : ℝ) :
    ∫⁻ y, GG (t, y) = ∫⁻ aa in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ e : ℝ,
      ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * s ^ (-(5 / 2) : ℝ)) * GG (t, cyl (ep * √s)⁻¹ aa (e / √s)) := by
  have mt : Measurable fun y => GG (t, y) := mG.comp measurable_prodMk_left
  rw [lintegral_cyl mt]
  have m1 : Measurable fun q : ℝ × ℝ => ∫⁻ rr in Ioi (0 : ℝ), ENNReal.ofReal rr * GG (t, cyl rr q.2 q.1) := by
    refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal q.2 * GG (t, cyl q.2 q.1.2 q.1.1)) ?_
    exact measurable_snd.ennreal_ofReal.mul (mG.comp (measurable_const.prodMk
      (measurable_cyl (by fun_prop) (by fun_prop) (by fun_prop))))
  rw [lintegral_lintegral_swap m1.aemeasurable]
  refine lintegral_congr fun aa => ?_
  have h7 : ∀ z : ℝ, ∫⁻ rr in Ioi (0 : ℝ), ENNReal.ofReal rr * GG (t, cyl rr aa z)
      = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((2 * ep)⁻¹ * s ^ (-(3 / 2) : ℝ))
        * (ENNReal.ofReal (ep * √s)⁻¹ * GG (t, cyl (ep * √s)⁻¹ aa z)) := fun z =>
    lintegral_rad he fun rr => ENNReal.ofReal rr * GG (t, cyl rr aa z)
  refine (lintegral_congr h7).trans ?_
  have m2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal ((2 * ep)⁻¹ * q.2 ^ (-(3 / 2) : ℝ))
      * (ENNReal.ofReal (ep * √q.2)⁻¹ * GG (t, cyl (ep * √q.2)⁻¹ aa q.1)) := by
    refine Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (mG.comp (measurable_const.prodMk
      (measurable_cyl (by fun_prop) (by fun_prop) (by fun_prop)))))
  rw [lintegral_lintegral_swap m2.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have h0 : 0 < √s := Real.sqrt_pos.2 hs'
  have m3 : Measurable fun z : ℝ => ENNReal.ofReal ((2 * ep)⁻¹ * s ^ (-(3 / 2) : ℝ))
      * (ENNReal.ofReal (ep * √s)⁻¹ * GG (t, cyl (ep * √s)⁻¹ aa z)) :=
    m2.comp (measurable_id.prodMk measurable_const)
  have m3' : Measurable fun e : ℝ => ENNReal.ofReal ((2 * ep)⁻¹ * s ^ (-(3 / 2) : ℝ))
      * (ENNReal.ofReal (ep * √s)⁻¹ * GG (t, cyl (ep * √s)⁻¹ aa ((√s)⁻¹ * e))) :=
    m3.comp (measurable_const_mul _)
  rw [lintegral_scale m3 (inv_pos.2 h0), ← lintegral_const_mul _ m3']
  refine lintegral_congr fun e => ?_
  beta_reduce
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show (√s)⁻¹ * e = e / √s by rw [div_eq_inv_mul]]
  congr 2
  have e1 : s ^ (-(3 / 2) : ℝ) = (√s ^ 3)⁻¹ := by
    rw [Real.rpow_neg hs'.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs'.le]; norm_num
  have e2 : s ^ (-(5 / 2) : ℝ) = (√s ^ 5)⁻¹ := by
    rw [Real.rpow_neg hs'.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs'.le]; norm_num
  rw [e1, e2]
  field_simp

set_option maxHeartbeats 1000000 in
/-- The change of variables for periodic functions. -/
theorem lintegral_Psi {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {GG : ℝ × E3 → ℝ≥0∞} (mG : Measurable GG)
    (hG : ∀ t y, GG (t + period nu ep, y) = GG (t, y)) :
    ∫⁻ t in Ioc 0 (period nu ep), ∫⁻ y, GG (t, y)
      = ∫⁻ aa in Ioo (-Real.pi) Real.pi, ∫⁻ x in chartDomain nu, ENNReal.ofReal (wPsi ep x) * GG (Psi ep aa x) := by
  have hc : 0 < cell nu := by unfold cell; positivity
  have hP : 0 < period nu ep := by unfold period; positivity
  simp only [lintegral_ring he mG]
  -- step 2: the time variable inside
  have mD : Measurable fun q : ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * q.2.2.1 ^ (-(5 / 2) : ℝ))
      * GG (q.1, cyl (ep * √q.2.2.1)⁻¹ q.2.1 (q.2.2.2 / √q.2.2.1)) :=
    Measurable.mul (by fun_prop) (mG.comp (measurable_fst.prodMk
      (measurable_cyl (by fun_prop) (by fun_prop) (by fun_prop))))
  have mD1 : Measurable fun q : ℝ × ℝ × ℝ => ∫⁻ e : ℝ, ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * q.2.2 ^ (-(5 / 2) : ℝ))
      * GG (q.1, cyl (ep * √q.2.2)⁻¹ q.2.1 (e / √q.2.2)) :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * q.1.2.2 ^ (-(5 / 2) : ℝ))
      * GG (q.1.1, cyl (ep * √q.1.2.2)⁻¹ q.1.2.1 (q.2 / √q.1.2.2)))
      (mD.comp (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1, q.1.2.2, q.2)))
  have mD2 : Measurable fun q : ℝ × ℝ => ∫⁻ s in Ioi (0 : ℝ), ∫⁻ e : ℝ,
      ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * s ^ (-(5 / 2) : ℝ)) * GG (q.1, cyl (ep * √s)⁻¹ q.2 (e / √s)) :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => ∫⁻ e : ℝ,
      ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * q.2 ^ (-(5 / 2) : ℝ)) * GG (q.1.1, cyl (ep * √q.2)⁻¹ q.1.2 (e / √q.2)))
      (mD1.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)))
  rw [lintegral_lintegral_swap mD2.aemeasurable]
  refine lintegral_congr fun aa => ?_
  have mE : Measurable fun q : ℝ × ℝ => ∫⁻ e : ℝ, ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * q.2 ^ (-(5 / 2) : ℝ))
      * GG (q.1, cyl (ep * √q.2)⁻¹ aa (e / √q.2)) :=
    mD1.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, aa, q.2))
  rw [lintegral_lintegral_swap mE.aemeasurable]
  -- step 3: the right side as an iterated integral
  have dom : chartDomain nu = Ico 0 (cell nu) ×ˢ (univ ×ˢ Ioi (0 : ℝ)) := by
    ext x; simp [chartDomain]
  have mR : Measurable fun x : Pt => ENNReal.ofReal (wPsi ep x) * GG (Psi ep aa x) :=
    Measurable.mul (by unfold wPsi; fun_prop) (mG.comp ((measurable_Psi ep).comp measurable_prodMk_left))
  have mR1 : Measurable fun w : ℝ × ℝ => ∫⁻ q in Ico 0 (cell nu),
      ENNReal.ofReal (wPsi ep (q, w)) * GG (Psi ep aa (q, w)) := mR.lintegral_prod_left'
  rw [dom, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ mR.aemeasurable,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ mR1.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  beta_reduce
  have mF : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * s ^ (-(5 / 2) : ℝ))
      * GG (q.1, cyl (ep * √s)⁻¹ aa (q.2 / √s)) :=
    mD.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, aa, s, q.2))
  rw [lintegral_lintegral_swap mF.aemeasurable]
  refine lintegral_congr fun e => ?_
  have m5 : Measurable fun t => ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * s ^ (-(5 / 2) : ℝ)) * GG (t, cyl (ep * √s)⁻¹ aa (e / √s)) :=
    mD.comp (by fun_prop : Measurable fun t : ℝ => (t, aa, s, e))
  have key := lintegral_phase he hc m5 (fun t => by
    have := hG t (cyl (ep * √s)⁻¹ aa (e / √s))
    unfold period at this
    rw [← this]) (Real.log s)
  change ∫⁻ t in Ioc 0 (2 * ep * cell nu), _ = _
  have m6 : Measurable fun q => ENNReal.ofReal (2⁻¹ * ep⁻¹ ^ 2 * s ^ (-(5 / 2) : ℝ))
      * GG (2 * ep * q + Real.log s, cyl (ep * √s)⁻¹ aa (e / √s)) := m5.comp (by fun_prop)
  rw [key, ← lintegral_const_mul _ m6]
  refine lintegral_congr fun q => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  change _ = ENNReal.ofReal (ep⁻¹ * s ^ (-(5 / 2) : ℝ)) * GG (2 * ep * q + Real.log s, cyl (ep * √s)⁻¹ aa (e / √s))
  congr 2
  field_simp

end NoFeller.Ray
