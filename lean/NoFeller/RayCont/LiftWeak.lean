-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Tests

@[expose] public section

/-!
# Pairings of a lift with a test, as integrals over the chart
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε P : ℝ}

/-- Continuous periodic fields with bounded support that vanish near the axis. -/
structure Nice (P : ℝ) (Φ : ℝ → E3 → E3) : Prop where
  cont : Continuous (Function.uncurry Φ)
  periodic : ∀ τ, Φ (τ + P) = Φ τ
  support : ∃ r, ∀ τ y, Φ τ y ≠ 0 → ‖y‖ ≤ r
  off : ∃ r > 0, ∀ τ y, Φ τ y ≠ 0 → r ≤ cylRad y

theorem OffAxis.nice {Φ : ℝ → E3 → E3} (h : OffAxis P Φ) : Nice P Φ :=
  ⟨h.test.smooth.continuous, h.test.periodic, h.test.support, h.off⟩

theorem Nice.int {Φ : ℝ → E3 → E3} (h : Nice P Φ) (n : ℤ) (τ : ℝ) : Φ (τ + n * P) = Φ τ :=
  Function.Periodic.int_mul (f := Φ) h.periodic n τ

theorem Nice.bounded (hP : 0 < P) {Φ : ℝ → E3 → E3} (h : Nice P Φ) : ∃ C, 0 ≤ C ∧ ∀ τ y, ‖Φ τ y‖ ≤ C := by
  obtain ⟨R, hR⟩ := h.support
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3) R)).exists_bound_of_continuousOn
    (f := Function.uncurry Φ) (s := Icc 0 P ×ˢ Metric.closedBall 0 R) h.cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun τ y => ?_⟩
  by_cases h0 : Φ τ y = 0
  · rw [h0, norm_zero]; exact le_max_right _ _
  · have e : Φ τ y = Φ (wrap P τ) y := by
      have h1 := h.int (-⌊τ / P⌋) τ
      have h2 : τ + ((-⌊τ / P⌋ : ℤ) : ℝ) * P = wrap P τ := by
        unfold wrap; rw [Int.fract]; push_cast; field_simp; ring
      rw [h2] at h1; rw [h1]
    have hw : wrap P τ ∈ Icc 0 P := by
      unfold wrap
      exact ⟨mul_nonneg hP.le (Int.fract_nonneg _), by
        nlinarith [(Int.fract_lt_one (τ / P)).le]⟩
    rw [e]
    exact (hC (wrap P τ, y) ⟨hw, by simpa using hR τ y h0⟩).trans (le_max_left _ _)

theorem Nice.add {Φ Ψ : ℝ → E3 → E3} (h : Nice P Φ) (h' : Nice P Ψ) : Nice P fun τ y => Φ τ y + Ψ τ y := by
  obtain ⟨R, hR⟩ := h.support
  obtain ⟨R', hR'⟩ := h'.support
  obtain ⟨r, hr, h1⟩ := h.off
  obtain ⟨r', hr', h1'⟩ := h'.off
  have key : ∀ τ y, Φ τ y + Ψ τ y ≠ 0 → Φ τ y ≠ 0 ∨ Ψ τ y ≠ 0 := fun τ y hne => by
    by_contra hc
    push Not at hc
    exact hne (by rw [hc.1, hc.2, add_zero])
  refine ⟨h.cont.add h'.cont, fun τ => ?_, ⟨max R R', fun τ y hne => ?_⟩, ⟨min r r', lt_min hr hr', fun τ y hne => ?_⟩⟩
  · funext y; simp only [h.periodic τ, h'.periodic τ]
  · rcases key τ y hne with h2 | h2
    · exact (hR τ y h2).trans (le_max_left _ _)
    · exact (hR' τ y h2).trans (le_max_right _ _)
  · rcases key τ y hne with h2 | h2
    · exact (min_le_left _ _).trans (h1 τ y h2)
    · exact (min_le_right _ _).trans (h1' τ y h2)

theorem Nice.radial {Φ : ℝ → E3 → E3} (h : Nice P Φ) (m : ℕ) : Nice P fun τ y => cylRad y ^ m • Φ τ y := by
  obtain ⟨R, hR⟩ := h.support
  obtain ⟨r, hr, h1⟩ := h.off
  refine ⟨((continuous_cylRad.comp continuous_snd).pow m).smul h.cont, fun τ => ?_,
    ⟨R, fun τ y hne => hR τ y (right_ne_zero_of_smul hne)⟩, ⟨r, hr, fun τ y hne => h1 τ y (right_ne_zero_of_smul hne)⟩⟩
  funext y; simp only [h.periodic τ]

/-! ### Points of space with given angle and chart point -/

/-- The point of space with angle `ϕ` and chart point `x`. -/
noncomputable def pnt (ε ϕ : ℝ) (x : Pt) : ℝ × E3 :=
  (2 * ε * x.1 + Real.log x.2.2, WithLp.toLp 2 ![(ε * √x.2.2)⁻¹ * Real.cos ϕ, (ε * √x.2.2)⁻¹ * Real.sin ϕ,
    x.2.1 * (√x.2.2)⁻¹])

theorem measurable_pnt (ε : ℝ) : Measurable fun w : ℝ × Pt => pnt ε w.1 w.2 := by
  unfold pnt
  refine Measurable.prodMk (by fun_prop) ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_))
  fin_cases i
  · exact (by fun_prop : Measurable fun w : ℝ × Pt => (ε * √w.2.2.2)⁻¹ * Real.cos w.1)
  · exact (by fun_prop : Measurable fun w : ℝ × Pt => (ε * √w.2.2.2)⁻¹ * Real.sin w.1)
  · exact (by fun_prop : Measurable fun w : ℝ × Pt => w.2.2.1 * (√w.2.2.2)⁻¹)

theorem cylRad_pnt (hε : 0 < ε) (ϕ : ℝ) (x : Pt) : cylRad (pnt ε ϕ x).2 = (ε * √x.2.2)⁻¹ := by
  have h : 0 ≤ (ε * √x.2.2)⁻¹ := by positivity
  show √(((ε * √x.2.2)⁻¹ * Real.cos ϕ) ^ 2 + ((ε * √x.2.2)⁻¹ * Real.sin ϕ) ^ 2) = _
  rw [show ((ε * √x.2.2)⁻¹ * Real.cos ϕ) ^ 2 + ((ε * √x.2.2)⁻¹ * Real.sin ϕ) ^ 2 = (ε * √x.2.2)⁻¹ ^ 2 by
    linear_combination (ε * √x.2.2)⁻¹ ^ 2 * Real.sin_sq_add_cos_sq ϕ, Real.sqrt_sq h]

/-- The chart determines the point up to a multiple of the period. -/
theorem pnt_cyl (hν : 0 < ν) (hε : 0 < ε) (τ : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    ∃ n : ℤ, pnt ε (cyl ν ε (τ, y)).1 (cyl ν ε (τ, y)).2 = (τ + n * period ν ε, y) := by
  have hc := cell_pos hν
  have hρ : 0 < cylRad y := (cylRad_nonneg y).lt_of_ne' hy
  have hp : 0 < ε * cylRad y := mul_pos hε hρ
  obtain ⟨h0, h1⟩ := cylRad_cos hy
  set q := Real.log (ε * cylRad y) / ε + τ / (2 * ε) with hq
  have hu : √(((ε * cylRad y) ^ 2)⁻¹) = (ε * cylRad y)⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hp.le]
  refine ⟨-⌊q / cell ν⌋, Prod.ext ?_ ?_⟩
  · show 2 * ε * wrap (cell ν) q + Real.log (((ε * cylRad y) ^ 2)⁻¹) = _
    rw [Real.log_inv, Real.log_pow, wrap, Int.fract, period]
    push_cast
    rw [hq]
    field_simp
    ring
  · show (WithLp.toLp 2 ![(ε * √(((ε * cylRad y) ^ 2)⁻¹))⁻¹ * Real.cos (ang y),
      (ε * √(((ε * cylRad y) ^ 2)⁻¹))⁻¹ * Real.sin (ang y),
      y 2 / (ε * cylRad y) * (√(((ε * cylRad y) ^ 2)⁻¹))⁻¹] : E3) = y
    have e : (ε * (ε * cylRad y)⁻¹)⁻¹ = cylRad y := by field_simp
    rw [hu, ← h0, ← h1, e]
    ext i
    fin_cases i
    · exact mul_div_cancel₀ _ hy
    · exact mul_div_cancel₀ _ hy
    · show y 2 / (ε * cylRad y) * ((ε * cylRad y)⁻¹)⁻¹ = y 2
      rw [inv_inv, div_mul_cancel₀ _ hp.ne']

/-! ### The components in the frame -/

/-- The component `i` of a vector in the frame at the angle `ϕ`. -/
noncomputable def cmp (ϕ : ℝ) (i : Fin 2) : E3 →L[ℝ] ℝ := innerSL ℝ (fr ϕ (EuclideanSpace.single i 1))

theorem inner_fr (ϕ : ℝ) (v : V2) (w : E3) : inner ℝ (fr ϕ v) w = ∑ i, v i * cmp ϕ i w := by
  simp only [cmp, innerSL_apply_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_three, fr]
  simp [PiLp.single_apply]
  ring

theorem cmp_le (ϕ : ℝ) (i : Fin 2) (w : E3) : |cmp ϕ i w| ≤ ‖w‖ := by
  have := abs_real_inner_le_norm (fr ϕ (EuclideanSpace.single i 1)) w
  rwa [norm_fr, PiLp.norm_single, norm_one, one_mul] at this

theorem cmp_zero (ϕ : ℝ) (w : E3) : cmp ϕ 0 w = w 0 * Real.cos ϕ + w 1 * Real.sin ϕ := by
  simp [cmp, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three, fr, PiLp.single_apply]

theorem cmp_one (ϕ : ℝ) (w : E3) : cmp ϕ 1 w = w 2 := by
  simp [cmp, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three, fr, PiLp.single_apply]

theorem measurable_cmp {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → E3} (hf : Measurable f)
    (hg : Measurable g) (i : Fin 2) : Measurable fun a => cmp (f a) i (g a) := by
  have h : ∀ j : Fin 3, Measurable fun a => g a j := fun j => by fun_prop
  fin_cases i
  · have e : (fun a => cmp (f a) 0 (g a)) = fun a => g a 0 * Real.cos (f a) + g a 1 * Real.sin (f a) :=
      funext fun a => cmp_zero (f a) (g a)
    exact e ▸ ((h 0).mul (Real.measurable_cos.comp hf)).add ((h 1).mul (Real.measurable_sin.comp hf))
  · have e : (fun a => cmp (f a) 1 (g a)) = fun a => g a 2 := funext fun a => cmp_one (f a) (g a)
    exact e ▸ h 2

/-- The support of a nice field in the chart, for all angles at once. -/
theorem Nice.box (hε : 0 < ε) {Φ : ℝ → E3 → E3} (h : Nice P Φ) : ∃ r > 0, ∀ ϕ x,
    Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2 ≠ 0 → |x.2.1| ≤ r ∧ r⁻¹ ≤ x.2.2 ∧ x.2.2 ≤ r := by
  obtain ⟨R, hR⟩ := h.support
  obtain ⟨r, hr, h1⟩ := h.off
  set T := max R 1 with hT
  have hT0 : 0 < T := lt_max_of_lt_right one_pos
  set a := (ε * r)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  refine ⟨max (max (a ^ 2) ((ε * T) ^ 2)) (T * a), by positivity, fun ϕ x hne => ?_⟩
  have h2 := h1 _ _ hne
  rw [cylRad_pnt hε] at h2
  have hu0 : 0 < (ε * √x.2.2)⁻¹ := hr.trans_le h2
  have hu : 0 < √x.2.2 := by
    have := inv_pos.1 hu0
    exact (pos_iff_pos_of_mul_pos this).1 hε
  have hs : 0 < x.2.2 := Real.sqrt_pos.1 hu
  have h3 : √x.2.2 ≤ a := by
    rw [le_inv_comm₀ hr (by positivity)] at h2
    rw [ha, mul_inv, ← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]; exact h2
  have hy : ‖(pnt ε ϕ x).2‖ ≤ T := (hR _ _ hne).trans (le_max_left _ _)
  have c0 : cylRad (pnt ε ϕ x).2 ≤ ‖(pnt ε ϕ x).2‖ := by
    rw [EuclideanSpace.norm_eq, cylRad]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ((pnt ε ϕ x).2 2)]
  have h4 : (ε * T)⁻¹ ≤ √x.2.2 := by
    rw [cylRad_pnt hε] at c0
    have := c0.trans hy
    rw [inv_le_comm₀ (by positivity) hT0] at this
    rw [mul_inv, ← div_eq_inv_mul, div_le_iff₀ hε, mul_comm]; exact this
  have h5 : |x.2.1| * (√x.2.2)⁻¹ ≤ T := by
    have := (PiLp.norm_apply_le (pnt ε ϕ x).2 2).trans hy
    have e : (pnt ε ϕ x).2 2 = x.2.1 * (√x.2.2)⁻¹ := rfl
    rwa [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hu)] at this
  have e : x.2.2 = √x.2.2 ^ 2 := (Real.sq_sqrt hs.le).symm
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (le_max_right _ _)
    rw [← div_eq_mul_inv, div_le_iff₀ hu] at h5
    exact h5.trans (by gcongr)
  · rw [inv_le_comm₀ (by positivity) hs]
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    rw [e, ← inv_pow]
    have := (inv_le_comm₀ (by positivity) hu).1 h4
    gcongr
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    rw [e]; gcongr

/-! ### Local integrability in the chart -/

/-- A component of an element of the source space times a bounded function with support in a box. -/
theorem chart_int (hν : 0 < ν) (F : Src ν) (i : Fin 2) {ψ : Pt → ℝ} (hm : Measurable ψ) {C r : ℝ} (hr : 0 < r)
    (hC : ∀ x, |ψ x| ≤ C) (hs : ∀ x, ψ x ≠ 0 → |x.2.1| ≤ r ∧ r⁻¹ ≤ x.2.2 ∧ x.2.2 ≤ r) :
    Integrable (fun x => F x i * ψ x) (volume.restrict (chartDomain ν)) := by
  have hc := cell_pos hν
  set B : Set Pt := chartDomain ν ∩ (univ ×ˢ (Icc (-r) r ×ˢ Icc r⁻¹ r)) with hB
  have mB : MeasurableSet B := (measurableSet_chartDomain ν).inter
    (MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc))
  have fin : volume B < ⊤ := by
    have : B ⊆ Icc 0 (cell ν) ×ˢ (Icc (-r) r ×ˢ Icc r⁻¹ r) := fun x hx =>
      ⟨Ico_subset_Icc_self hx.1.1, hx.2.2⟩
    exact (measure_mono this).trans_lt (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
  set K : ℝ≥0∞ := ENNReal.ofReal (cell ν * r ^ (9 / 8 : ℝ)) with hK
  have hle : volume.restrict B ≤ K • chartMeasure ν := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.smul_apply, smul_eq_mul, show chartMeasure ν = (volume.restrict (chartDomain ν)).withDensity
      (wgt ν) from rfl, withDensity_apply _ hA, Measure.restrict_restrict hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_apply hA]
    calc volume (A ∩ B) = ∫⁻ x in A ∩ B, 1 := by rw [setLIntegral_one]
      _ ≤ ∫⁻ x in A ∩ B, K * wgt ν x := by
          refine setLIntegral_mono' (hA.inter mB) fun x hx => ?_
          have h1 : 0 < x.2.2 := hx.2.1.2
          have h2 : x.2.2 ≤ r := hx.2.2.2.2.2
          rw [hK, wgt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_neg h1.le]
          have : x.2.2 ^ (9 / 8 : ℝ) ≤ r ^ (9 / 8 : ℝ) := Real.rpow_le_rpow h1.le h2 (by norm_num)
          have h3 : 0 < x.2.2 ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos h1 _
          rw [show cell ν * r ^ (9 / 8 : ℝ) * ((x.2.2 ^ (9 / 8 : ℝ))⁻¹ / cell ν)
            = r ^ (9 / 8 : ℝ) / x.2.2 ^ (9 / 8 : ℝ) by field_simp]
          exact (one_le_div h3).2 this
      _ ≤ ∫⁻ x in A ∩ chartDomain ν, K * wgt ν x :=
          lintegral_mono_set (inter_subset_inter_right _ inter_subset_left)
  have hF : MemLp F pX (volume.restrict B) := by
    exact ((Lp.memLp F).smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : IntegrableOn (fun x => F x i) B := by
    have h2 : Integrable F (volume.restrict B) := hF.integrable Fact.out
    exact (EuclideanSpace.proj i : V2 →L[ℝ] ℝ).integrable_comp h2
  have h2 : IntegrableOn (fun x => F x i * ψ x) B :=
    h1.mul_bdd hm.aestronglyMeasurable (Eventually.of_forall fun x => hC x)
  have e : (chartDomain ν).indicator (fun x => F x i * ψ x) = B.indicator fun x => F x i * ψ x := by
    funext x
    by_cases hx : x ∈ chartDomain ν
    · by_cases h0 : ψ x = 0
      · simp only [indicator, h0, mul_zero, ite_self]
      · obtain ⟨a1, a2, a3⟩ := hs x h0
        have : x ∈ B := ⟨hx, mem_univ _, abs_le.1 a1, a2, a3⟩
        rw [indicator_of_mem hx, indicator_of_mem this]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h' => hx h'.1]
  exact (integrable_indicator_iff (measurableSet_chartDomain ν)).1 (e ▸ (integrable_indicator_iff mB).2 h2)

end NoFeller.RayC
