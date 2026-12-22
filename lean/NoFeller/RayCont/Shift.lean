-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Cont

@[expose] public section

/-!
# Lifts at two radii differ by a substitution
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε ε' : ℝ}

/-- The horizontal dilation. -/
noncomputable def scl (a : ℝ) (y : E3) : E3 := WithLp.toLp 2 ![a * y 0, a * y 1, y 2]

theorem cylRad_scl {a : ℝ} (ha : 0 < a) (y : E3) : cylRad (scl a y) = a * cylRad y := by
  show √((a * y 0) ^ 2 + (a * y 1) ^ 2) = a * √(y 0 ^ 2 + y 1 ^ 2)
  rw [show (a * y 0) ^ 2 + (a * y 1) ^ 2 = a ^ 2 * (y 0 ^ 2 + y 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le]

theorem measurable_scl (a : ℝ) : Measurable (scl a) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Measurable fun y : E3 => a * y 0)
  · exact (by fun_prop : Measurable fun y : E3 => a * y 1)
  · exact (by fun_prop : Measurable fun y : E3 => y 2)

theorem mp_scl {a : ℝ} (ha : 0 < a) : MeasurePreserving (scl a) volume (ENNReal.ofReal (a ^ 2)⁻¹ • volume) := by
  set D : Fin 3 → ℝ := ![a, a, 1] with hD
  have hdet : (Matrix.diagonal D).det = a ^ 2 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three, hD]
    simp; ring
  have h1 := Real.smul_map_diagonal_volume_pi (D := D) (by rw [hdet]; positivity)
  rw [hdet, abs_of_pos (by positivity)] at h1
  have m : Measurable fun v : Fin 3 → ℝ => Matrix.toLin' (Matrix.diagonal D) v :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have h2 : MeasurePreserving (fun v : Fin 3 → ℝ => Matrix.toLin' (Matrix.diagonal D) v) volume
      (ENNReal.ofReal (a ^ 2)⁻¹ • volume) := by
    refine ⟨m, ?_⟩
    conv_rhs => rw [← h1]
    rw [smul_smul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  have h3 := ((PiLp.volume_preserving_toLp (Fin 3)).smul_measure (ENNReal.ofReal (a ^ 2)⁻¹)).comp
    (h2.comp (PiLp.volume_preserving_ofLp (Fin 3)))
  refine h3.congr (measurable_scl a) (Eventually.of_forall fun y => ?_)
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  simp only [Function.comp, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  fin_cases i
  · rfl
  · rfl
  · exact one_mul _

/-- The shift of the phase between the two radii. -/
noncomputable def tw (ν ε ε' : ℝ) (y : E3) : ℝ := (ε'⁻¹ - ε⁻¹) * Real.log (ε' * cylRad y) / cell ν

theorem measurable_tw (ν ε ε' : ℝ) : Measurable (tw ν ε ε') :=
  ((Real.measurable_log.comp (measurable_cylRad.const_mul ε')).const_mul _).div_const _

/-- The substitution between the lifts at the radii `1/ε'` and `1/ε`. -/
noncomputable def sub2 (ν ε ε' : ℝ) (c : Cir) : Cir := (c.1 + (tw ν ε ε' c.2 : UnitAddCircle), scl (ε' / ε) c.2)

theorem measurable_mk : Measurable fun θ : ℝ => (θ : UnitAddCircle) := mp_mk.measurable

theorem mp_sub2 (hε : 0 < ε) (hε' : 0 < ε') :
    MeasurePreserving (sub2 ν ε ε') volume (ENNReal.ofReal ((ε' / ε) ^ 2)⁻¹ • volume) := by
  have ha : 0 < ε' / ε := div_pos hε' hε
  have m : Measurable (Function.uncurry fun (y : E3) (t : UnitAddCircle) => t + (tw ν ε ε' y : UnitAddCircle)) :=
    measurable_snd.add (measurable_mk.comp ((measurable_tw ν ε ε').comp measurable_fst))
  have h1 := (mp_scl ha).skew_product (μc := (volume : Measure UnitAddCircle)) (μd := volume) m
    (Eventually.of_forall fun y => (measurePreserving_add_right (volume : Measure UnitAddCircle) _).map_eq)
  have h2 := (Measure.measurePreserving_swap (μ := (ENNReal.ofReal ((ε' / ε) ^ 2)⁻¹ • volume : Measure E3))
    (ν := (volume : Measure UnitAddCircle))).comp (h1.comp Measure.measurePreserving_swap)
  rw [Measure.prod_smul_right] at h2
  exact h2

theorem chart_sub2 (hν : 0 < ν) (hε : 0 < ε) (hε' : 0 < ε') (c : Cir) :
    chartOf ν ε (bck (period ν ε) (sub2 ν ε ε' c)).1 (bck (period ν ε) (sub2 ν ε ε' c)).2
      = chartOf ν ε' (bck (period ν ε') c).1 (bck (period ν ε') c).2 := by
  have hc := cell_pos hν
  have ha : 0 < ε' / ε := div_pos hε' hε
  have e1 : ε * cylRad (scl (ε' / ε) c.2) = ε' * cylRad c.2 := by rw [cylRad_scl ha]; field_simp
  obtain ⟨n, hn⟩ := rep_shift (rep c.1 + tw ν ε ε' c.2)
  have e2 : rep (c.1 + (tw ν ε ε' c.2 : UnitAddCircle)) = rep c.1 + tw ν ε ε' c.2 + n * 1 := by
    rw [← hn, AddCircle.coe_add, coe_rep]
  show (wrap (cell ν) (Real.log (ε * cylRad (scl (ε' / ε) c.2)) / ε
      + rep (c.1 + (tw ν ε ε' c.2 : UnitAddCircle)) * period ν ε / (2 * ε)), c.2 2 / (ε * cylRad (scl (ε' / ε) c.2)),
      ((ε * cylRad (scl (ε' / ε) c.2)) ^ 2)⁻¹)
    = (wrap (cell ν) (Real.log (ε' * cylRad c.2) / ε' + rep c.1 * period ν ε' / (2 * ε')), c.2 2 / (ε' * cylRad c.2),
      ((ε' * cylRad c.2) ^ 2)⁻¹)
  rw [e1, e2]
  congr 1
  rw [← wrap_add (cell ν) (Real.log (ε' * cylRad c.2) / ε' + rep c.1 * period ν ε' / (2 * ε')) hc.ne' n]
  congr 1
  rw [tw, period, period]
  field_simp
  ring

theorem lift_sub2 (hν : 0 < ν) (hε : 0 < ε) (hε' : 0 < ε') (b : Pt → V2) (c : Cir) :
    lift ν ε b (bck (period ν ε) (sub2 ν ε ε' c)).1 (bck (period ν ε) (sub2 ν ε ε' c)).2
      = lift ν ε' b (bck (period ν ε') c).1 (bck (period ν ε') c).2 := by
  have ha : 0 < ε' / ε := div_pos hε' hε
  have e1 : ε * cylRad (scl (ε' / ε) c.2) = ε' * cylRad c.2 := by rw [cylRad_scl ha]; field_simp
  have h := chart_sub2 hν hε hε' c
  unfold lift
  rw [h]
  have r1 : (bck (period ν ε) (sub2 ν ε ε' c)).2 = scl (ε' / ε) c.2 := rfl
  have r2 : (bck (period ν ε') c).2 = c.2 := rfl
  rw [r1, r2, e1, cylRad_scl ha]
  have q0 : scl (ε' / ε) c.2 0 / (ε' / ε * cylRad c.2) = c.2 0 / cylRad c.2 := mul_div_mul_left _ _ ha.ne'
  have q1 : scl (ε' / ε) c.2 1 / (ε' / ε * cylRad c.2) = c.2 1 / cylRad c.2 := mul_div_mul_left _ _ ha.ne'
  rw [q0, q1]

/-! ### The lift as an element of the space on the circle -/

/-- The lift of an element of the source space, with normalized phase. -/
noncomputable def nl (ν ε : ℝ) (F : Src ν) : XX := toC (period ν ε) (lift ν ε F)

/-- The norm factor. -/
noncomputable def nn (ε : ℝ) : ℝ := (π / ε ^ 2) ^ (4 / 11 : ℝ)

theorem nn_pos (hε : 0 < ε) : 0 < nn ε := by unfold nn; positivity

theorem nl_coe (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) :
    ∀ᵐ c : Cir, nl ν ε F c = lift ν ε F (bck (period ν ε) c).1 (bck (period ν ε) c).2 :=
  toC_coe (period_pos hν hε) (memLp_lift hν hε F)

theorem nl_cir (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) :
    ∀ᵐ z ∂phase (period ν ε), lift ν ε F z.1 z.2 = nl ν ε F (cir (period ν ε) z) :=
  toC_cir (period_pos hν hε) (memLp_lift hν hε F)

theorem norm_nl (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) : ‖nl ν ε F‖ = nn ε * ‖F‖ := by
  have h := enorm_toC (period_pos hν hε) (memLp_lift hν hε F)
  rw [physNorm_lift hν hε F] at h
  have := congrArg ENNReal.toReal h
  rw [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at this
  exact this.trans (congrArg (· * ‖F‖) (ENNReal.toReal_ofReal (nn_pos hε).le))

theorem nl_sub (hν : 0 < ν) (hε : 0 < ε) (F G : Src ν) : nl ν ε (F - G) = nl ν ε F - nl ν ε G := by
  refine Lp.ext ?_
  filter_upwards [nl_coe hν hε (F - G), nl_coe hν hε F, nl_coe hν hε G, Lp.coeFn_sub (nl ν ε F) (nl ν ε G),
    ae_bck (period_pos hν hε) (lift_sub_ae hν hε F G)] with c h1 h2 h3 h4 h5
  rw [h1, h4, Pi.sub_apply, h2, h3, h5]

theorem nl_sub2 (hν : 0 < ν) (hε : 0 < ε) (hε' : 0 < ε') (F : Src ν) :
    ∀ᵐ c : Cir, nl ν ε F (sub2 ν ε ε' c) = nl ν ε' F c := by
  have q := (mp_sub2 (ν := ν) hε hε').quasiMeasurePreserving
  have h : ∀ᵐ c : Cir, nl ν ε F (sub2 ν ε ε' c)
      = lift ν ε F (bck (period ν ε) (sub2 ν ε ε' c)).1 (bck (period ν ε) (sub2 ν ε ε' c)).2 :=
    q.ae (Measure.smul_absolutelyContinuous.ae_le (nl_coe hν hε F))
  filter_upwards [h, nl_coe hν hε' F] with c h1 h2
  rw [h1, h2, lift_sub2 hν hε hε']

/-- **The lift is strongly continuous in the radius.** -/
theorem nl_tendsto (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) :
    Tendsto (fun ε' => nl ν ε' F) (𝓝 ε) (𝓝 (nl ν ε F)) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have pos : ∀ᶠ ε' in 𝓝 ε, 0 < ε' := eventually_gt_nhds hε
  have half : ∀ᶠ ε' in 𝓝 ε, 1 / 2 < ε' / ε := by
    have : Tendsto (fun ε' => ε' / ε) (𝓝 ε) (𝓝 1) := by
      have := (continuous_id.div_const ε).tendsto ε
      simpa [div_self hε.ne'] using this
    exact this.eventually_const_lt (by norm_num)
  have t := comp_tendsto (l := 𝓝 ε) (Ψ := fun ε' => sub2 ν ε ε') (C := 4) (U := nl ν ε F)
    (pos.mono fun ε' h => (mp_sub2 hε h).measurable) (by norm_num)
    (by
      filter_upwards [pos, half] with ε' h1 h2
      rw [(mp_sub2 hε h1).map_eq]
      gcongr
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith)
    (by
      have ax : ∀ᵐ c : Cir, cylRad c.2 ≠ 0 := by
        have := ae_bck one_pos (ae_axis 1)
        exact this
      filter_upwards [ax] with c hc
      have hρ : 0 < cylRad c.2 := (cylRad_nonneg _).lt_of_ne' hc
      have c1 : ContinuousAt (fun ε' => tw ν ε ε' c.2) ε := by
        unfold tw
        have l : ContinuousAt (fun ε' : ℝ => Real.log (ε' * cylRad c.2)) ε :=
          (continuousAt_id.mul continuousAt_const).log (mul_pos hε hρ).ne'
        exact (((continuousAt_inv₀ hε.ne').sub continuousAt_const).mul l).div_const _
      have c2 : ContinuousAt (fun ε' => scl (ε' / ε) c.2) ε := by
        have : Continuous fun ε' : ℝ => scl (ε' / ε) c.2 := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact (continuous_id.div_const ε).mul continuous_const
          · exact (continuous_id.div_const ε).mul continuous_const
          · exact continuous_const
        exact this.continuousAt
      have c3 : ContinuousAt (fun ε' => sub2 ν ε ε' c) ε :=
        (continuousAt_const.add (ContinuousAt.comp (g := fun θ : ℝ => (θ : UnitAddCircle))
          (AddCircle.continuous_mk' 1).continuousAt c1)).prodMk c2
      have v : sub2 ν ε ε c = c := by
        refine Prod.ext ?_ ?_
        · show c.1 + (tw ν ε ε c.2 : UnitAddCircle) = c.1
          rw [tw, sub_self, zero_mul, zero_div, AddCircle.coe_zero, add_zero]
        · show scl (ε / ε) c.2 = c.2
          rw [div_self hε.ne']
          ext i
          fin_cases i
          · exact one_mul _
          · exact one_mul _
          · rfl
      have := c3.tendsto
      rwa [v] at this)
    (fun R => ⟨2 * R, half.mono fun ε' h c hc => ?_⟩) (Lp.memLp _)
  · refine t.congr' ?_
    filter_upwards [pos] with ε' h
    refine eLpNorm_congr_ae ?_
    filter_upwards [nl_sub2 hν hε h F] with c hc
    rw [Pi.sub_apply, hc]
  · have hc' : ‖scl (ε' / ε) c.2‖ ≤ R := hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc' (by norm_num))
    rw [← abs_of_pos (show (0 : ℝ) < 2 by norm_num), ← Real.norm_eq_abs, ← norm_smul, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    have k : (1 : ℝ) ≤ (2 * (ε' / ε)) ^ 2 := by nlinarith
    fin_cases i
    · show c.2 0 ^ 2 ≤ (2 * (ε' / ε * c.2 0)) ^ 2
      nlinarith [sq_nonneg (c.2 0)]
    · show c.2 1 ^ 2 ≤ (2 * (ε' / ε * c.2 1)) ^ 2
      nlinarith [sq_nonneg (c.2 1)]
    · show c.2 2 ^ 2 ≤ (2 * c.2 2) ^ 2
      nlinarith [sq_nonneg (c.2 2)]

end NoFeller.RayC
