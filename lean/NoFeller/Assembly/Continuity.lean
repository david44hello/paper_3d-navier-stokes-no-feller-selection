-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Translate

@[expose] public section

/-!
# Translations are continuous, and the Sobolev norm is a quasinorm
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem wrap3_eq (x : E3) : ∃ k, wrap3 x = x + latt k :=
  ⟨fun i => -⌊x i + 1 / 2⌋, by ext i; simp [wrap3, latt, sub_eq_add_neg]⟩

theorem Dom.shift_shift (D : Dom) (y z x : E3) : D.shift z (D.shift y x) = D.shift (y + z) x := by
  cases D
  · simp [Dom.shift, add_assoc]
  all_goals
    change wrap3 (wrap3 (x + y) + z) = wrap3 (x + (y + z))
    obtain ⟨k, hk⟩ := wrap3_eq (x + y)
    rw [hk, show x + y + latt k + z = x + (y + z) + latt k by abel, wrap3_add_latt]

theorem Dom.tr_tr (D : Dom) (y z : E3) (u : D.L2) : D.tr y (D.tr z u) = D.tr (y + z) u := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (D.tr z u) (D.measurePreserving_shift y)
  have h2 := (D.measurePreserving_shift y).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving u (D.measurePreserving_shift z))
  have h3 := Lp.coeFn_compMeasurePreserving u (D.measurePreserving_shift (y + z))
  filter_upwards [h1, h2, h3] with x a b c
  exact a.trans (b.trans ((congrArg u (D.shift_shift y z x)).trans c.symm))

theorem Dom.tr_zero (D : Dom) (u : D.L2) : D.tr 0 u = u := by
  apply Lp.ext
  filter_upwards [D.tr_ae 0 u, D.ext_ae u] with x h1 h2
  rw [h1, add_zero, h2]

theorem ae_interior_cube : ∀ᵐ x ∂(volume.restrict cube : Measure E3), ∀ i, x i ≠ -(1 / 2) := by
  refine ae_restrict_of_ae (ae_all_iff.2 fun i => ?_)
  have h : ∀ᵐ z ∂(volume : Measure (Fin 3 → ℝ)), z i ≠ -(1 / 2) :=
    Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) i (-(1 / 2) : ℝ)
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae h

/-- For almost every point, small translations move it a little. -/
theorem Dom.tendsto_shift (D : Dom) :
    ∀ᵐ x ∂D.vol, Tendsto (fun y => D.shift y x) (𝓝 0) (𝓝 x) := by
  have base : ∀ x : E3, Tendsto (fun y => x + y) (𝓝 0) (𝓝 x) := fun x => by
    have h : Tendsto (fun y => x + y) (𝓝 0) (𝓝 (x + 0)) :=
      (by fun_prop : Continuous fun y : E3 => x + y).tendsto 0
    rwa [add_zero] at h
  cases D
  · exact Eventually.of_forall base
  all_goals
    filter_upwards [ae_interior_cube, ae_restrict_mem measurableSet_cube] with x h1 h2
    refine (base x).congr' ?_
    have h3 : ∀ᶠ z in 𝓝 x, ∀ i, z i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
      refine eventually_all.2 fun i => ?_
      have c : Continuous fun z : E3 => z i := by fun_prop
      exact c.continuousAt.eventually (Ioo_mem_nhds (lt_of_le_of_ne (h2 i).1 (Ne.symm (h1 i)))
        (h2 i).2)
    filter_upwards [(base x).eventually h3] with y hy
    exact (wrap3_of_mem fun i => Ioo_subset_Ico_self (hy i)).symm

theorem Dom.enorm_sq (D : Dom) (u : D.L2) : ‖u‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂D.vol := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
    (Lp.aestronglyMeasurable u), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem isFiniteMeasure_cube : IsFiniteMeasure (volume.restrict cube : Measure E3) := ⟨by
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 1) fun x hx => ?_)
    (isCompact_closedBall _ _).measure_lt_top
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_
  have : ∀ i, ‖x i‖ ^ 2 ≤ 1 / 4 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]
  rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]⟩

/-- Translation is continuous at zero on the cube, first for continuous fields. -/
theorem tendsto_wrap_of_continuous {f : E3 → E3} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun y => ∫⁻ x in cube, ‖f (wrap3 (x + y)) - f x‖ₑ ^ 2) (𝓝 0) (𝓝 0) := by
  have := isFiniteMeasure_cube
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict cube)
    (l := 𝓝 (0 : E3)) (F := fun y x => ‖f (wrap3 (x + y)) - f x‖ₑ ^ 2) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal (2 * M) ^ 2)
    (Eventually.of_forall fun y => (((hf.measurable.comp
      (measurable_wrap3.comp (measurable_add_const y))).sub hf.measurable).enorm.pow_const 2))
    (Eventually.of_forall fun y => Eventually.of_forall fun x => by
      gcongr
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith [hM (wrap3 (x + y)), hM x])))
    (by
      rw [lintegral_const]
      exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _)).ne)
    (by
      filter_upwards [Dom.tendsto_shift .torus] with x hx
      have h1 : Tendsto (fun y => f (wrap3 (x + y)) - f x) (𝓝 0) (𝓝 (f x - f x)) :=
        ((hf.tendsto x).comp hx).sub_const _
      have h2 := ENNReal.Tendsto.pow (n := 2) h1.enorm
      simpa using h2)
  simpa using h

theorem tendsto_tr_zero_torus (D : Dom) (hD : D.vol = volume.restrict cube)
    (hs : ∀ y x, D.shift y x = wrap3 (x + y)) (u : D.L2) :
    Tendsto (fun y => D.tr y u) (𝓝 0) (𝓝 u) := by
  have : IsFiniteMeasure D.vol := by rw [hD]; exact isFiniteMeasure_cube
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨f, f1, f2, f3, f4⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ε := ENNReal.ofReal (r / 4)) (by simpa using hr)
  obtain ⟨M, hM⟩ := f3.bounded_above_of_compact_support f1
  set v : D.L2 := f4.toLp f with hv
  have near : ‖u - v‖ ≤ r / 4 := by
    have h : u - v = ((Lp.memLp u).sub f4).toLp _ := by
      rw [MemLp.toLp_sub (Lp.memLp u) f4, Lp.toLp_coeFn]
    rw [h, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) f2
  have lim : Tendsto (fun y => ‖D.tr y v - v‖ₑ ^ 2) (𝓝 0) (𝓝 0) := by
    refine (tendsto_wrap_of_continuous f3 hM).congr fun y => ?_
    rw [D.enorm_sq, ← hD]
    refine lintegral_congr_ae ?_
    have h2 := (D.measurePreserving_shift y).quasiMeasurePreserving.ae f4.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (D.tr y v) v, f4.coeFn_toLp,
      Lp.coeFn_compMeasurePreserving v (D.measurePreserving_shift y), h2] with x a b c d
    have e : D.tr y v x = f (wrap3 (x + y)) := by
      rw [← hs]; exact c.trans d
    rw [a, Pi.sub_apply, e, hv, b]
  have ev : ∀ᶠ y in 𝓝 (0 : E3), ‖D.tr y v - v‖ₑ ^ 2 < ENNReal.ofReal (r / 4) ^ 2 :=
    lim.eventually (gt_mem_nhds (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) 2))
  filter_upwards [ev] with y hy
  have h1 : ‖D.tr y v - v‖ < r / 4 := by
    have := (ENNReal.pow_lt_pow_left_iff two_ne_zero).1 hy
    rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
  have h2 : ‖D.tr y (u - v)‖ ≤ r / 4 := by rw [(D.tr y).norm_map]; exact near
  rw [dist_eq_norm]
  have e : D.tr y u - u = D.tr y (u - v) + (D.tr y v - v) - (u - v) := by rw [map_sub]; abel
  rw [e]
  calc _ ≤ ‖D.tr y (u - v) + (D.tr y v - v)‖ + ‖u - v‖ := norm_sub_le _ _
    _ ≤ ‖D.tr y (u - v)‖ + ‖D.tr y v - v‖ + ‖u - v‖ := by gcongr; exact norm_add_le _ _
    _ < r := by linarith

theorem Dom.tendsto_tr_zero (D : Dom) (u : D.L2) : Tendsto (fun y => D.tr y u) (𝓝 0) (𝓝 u) := by
  cases D
  · have key : Tendsto (fun y : E3 => (⟨fun x => x + y, continuous_add_const y⟩ : C(E3, E3))) (𝓝 0)
        (𝓝 ⟨fun x => x + 0, continuous_add_const 0⟩) := by
      have c : Continuous fun p : E3 × E3 => p.2 + p.1 := by fun_prop
      exact (ContinuousMap.curry ⟨_, c⟩).continuous.tendsto 0
    have h := Filter.Tendsto.compMeasurePreservingLp (μ := volume) (ν := volume) (p := 2)
      (f := fun _ : E3 => u) (tendsto_const_nhds (x := u)) key
      (fun y => measurePreserving_add_right volume y) (measurePreserving_add_right volume 0)
      (by simp)
    have e : Dom.space.tr 0 u = u := Dom.space.tr_zero u
    exact (e ▸ h : _)
  · exact tendsto_tr_zero_torus .torus rfl (fun _ _ => rfl) u
  · exact tendsto_tr_zero_torus .torusZero rfl (fun _ _ => rfl) u

/-- Translation is continuous. -/
theorem Dom.continuous_tr (D : Dom) (u : D.L2) : Continuous fun y => D.tr y u := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h : Tendsto (fun z => D.tr (z - y) u) (𝓝 y) (𝓝 u) :=
    (D.tendsto_tr_zero u).comp (by
      have h : Tendsto (fun z => z - y) (𝓝 y) (𝓝 (y - y)) :=
        (by fun_prop : Continuous fun z : E3 => z - y).tendsto y
      rwa [sub_self] at h)
  have h2 := ((D.tr y).continuous.tendsto u).comp h
  refine h2.congr fun z => ?_
  simp only [Function.comp_apply, D.tr_tr, add_sub_cancel]

/-! ### The Sobolev norm -/

/-- The square of the Sobolev norm. -/
noncomputable def Dom.sobSq (D : Dom) (s : ℝ) (u : D.L2) : ℝ≥0∞ := ‖u‖ₑ ^ 2 + D.sobSemi s u

theorem Dom.sobNorm_eq (D : Dom) (s : ℝ) (u : D.H) : D.sobNorm s u = D.sobSq s u.1 ^ (1 / 2 : ℝ) := by
  rfl

/-- The weight in the Sobolev seminorm. -/
noncomputable def sobWeight (s : ℝ) (y : E3) : ℝ≥0∞ :=
  ENNReal.ofReal s * ENNReal.ofReal (‖y‖ ^ (-(3 + 2 * s)))

theorem measurable_sobWeight (s : ℝ) : Measurable (sobWeight s) := by
  unfold sobWeight; fun_prop

theorem Dom.sobSemi_eq' (D : Dom) (s : ℝ) (u : D.L2) :
    D.sobSemi s u = ∫⁻ y in Metric.ball (0 : E3) 1, sobWeight s y * ‖D.tr y u - u‖ₑ ^ 2 := by
  rw [D.sobSemi_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [sobWeight, mul_assoc]

theorem Dom.measurable_tr_sub (D : Dom) (s : ℝ) (u : D.L2) :
    Measurable fun y => sobWeight s y * ‖D.tr y u - u‖ₑ ^ 2 :=
  (measurable_sobWeight s).mul
    (((D.continuous_tr u).sub continuous_const).enorm.measurable.pow_const 2)

theorem enorm_add_sq_le {G : Type*} [NormedAddCommGroup G] (a b : G) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
      sq_nonneg (‖a‖ - ‖b‖)]
  simp only [← ofReal_norm_eq_enorm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

theorem Dom.sobSq_add_le (D : Dom) (s : ℝ) (u v : D.L2) :
    D.sobSq s (u + v) ≤ 2 * D.sobSq s u + 2 * D.sobSq s v := by
  have h : D.sobSemi s ⇑(u + v) ≤ 2 * D.sobSemi s u + 2 * D.sobSemi s v := by
    rw [D.sobSemi_eq', D.sobSemi_eq', D.sobSemi_eq', ← lintegral_const_mul _ (D.measurable_tr_sub s u),
      ← lintegral_const_mul _ (D.measurable_tr_sub s v),
      ← lintegral_add_left ((D.measurable_tr_sub s u).const_mul _)]
    refine lintegral_mono fun y => ?_
    have e : D.tr y (u + v) - (u + v) = (D.tr y u - u) + (D.tr y v - v) := by rw [map_add]; abel
    rw [e]
    calc _ ≤ sobWeight s y * (2 * ‖D.tr y u - u‖ₑ ^ 2 + 2 * ‖D.tr y v - v‖ₑ ^ 2) := by
          gcongr; exact enorm_add_sq_le _ _
      _ = _ := by ring
  unfold Dom.sobSq
  calc _ ≤ (2 * ‖u‖ₑ ^ 2 + 2 * ‖v‖ₑ ^ 2) + (2 * D.sobSemi s u + 2 * D.sobSemi s v) :=
        add_le_add (enorm_add_sq_le _ _) h
    _ = _ := by ring

theorem Dom.sobNorm_sq (D : Dom) (s : ℝ) (u : D.H) : D.sobNorm s u ^ 2 = D.sobSq s u.1 := by
  rw [D.sobNorm_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp

/-- The norm of `H^s` is a quasinorm. (It is a norm, but this is not needed.) -/
theorem Dom.sobNorm_add_le (D : Dom) (s : ℝ) (u v : D.H) :
    D.sobNorm s (u + v) ≤ 2 * (D.sobNorm s u + D.sobNorm s v) := by
  have h : D.sobNorm s (u + v) ^ 2 ≤ (2 * (D.sobNorm s u + D.sobNorm s v)) ^ 2 := by
    rw [D.sobNorm_sq]
    refine (D.sobSq_add_le s u.1 v.1).trans ?_
    rw [← D.sobNorm_sq, ← D.sobNorm_sq]
    generalize D.sobNorm s u = a
    generalize D.sobNorm s v = b
    calc 2 * a ^ 2 + 2 * b ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 8 * (a * b) := by
          refine le_add_right (add_le_add ?_ ?_) <;> gcongr <;> norm_num
      _ = _ := by ring
  exact le_of_sq_le_sq h
where
  le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

end NoFeller
