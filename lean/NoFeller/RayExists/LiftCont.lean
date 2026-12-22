-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhaseCont

@[expose] public section

/-!
# The lift is strongly continuous in the lifting radius
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The lift on the unit phase, by components. -/
noncomputable def ulf (nu ep : ℝ) (bb : Pt → V2) (i : Fin 3) (q : ℝ × E3) : ℝ := cpP (period nu ep) (lift nu ep bb) i q

/-- The compact box in the chart. -/
def bxK (n : ℕ) : Set Pt := {x | x.1 ∈ Icc (-(n : ℝ)) n ∧ x.2.1 ∈ Icc (-(n : ℝ)) n ∧ x.2.2 ∈ Icc ((n : ℝ) + 1)⁻¹ n}

theorem bxK_compact (n : ℕ) : IsCompact (bxK n) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem bxK_meas (n : ℕ) : MeasurableSet (bxK n) := (bxK_compact n).isClosed.measurableSet

section
variable {nu : ℝ}

theorem chart_bxK_lt_top (hn : 0 < nu) (n : ℕ) : chartMeasure nu (bxK n) < ⊤ := by
  have hc := cell_pos hn
  rw [chartMeasure, withDensity_apply _ (bxK_meas n), Measure.restrict_restrict (bxK_meas n)]
  have hv : volume (bxK n ∩ chartDomain nu) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (bxK_compact n).measure_lt_top
  have hb : ∀ x ∈ bxK n ∩ chartDomain nu, ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell nu)
      ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ (-(9 / 8) : ℝ) / cell nu) := by
    rintro x ⟨⟨_, _, hx⟩, _⟩
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hc.le)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by norm_num)
  refine (setLIntegral_mono_ae' ((bxK_meas n).inter (measurableSet_chartDomain nu)) (Eventually.of_forall hb)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv

/-- Approximation by continuous functions on boxes. -/
theorem approx_box (hn : 0 < nu) (FF : Src nu) {et : ℝ≥0∞} (het : et ≠ 0) :
    ∃ (n : ℕ) (g : Pt → V2), Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (fun x => FF x - (bxK n).indicator g x) pX (chartMeasure nu) ≤ et := by
  have mF : Measurable FF := (Lp.stronglyMeasurable FF).measurable
  have hF := Lp.memLp FF
  -- the tails
  have T : Tendsto (fun n : ℕ => eLpNorm (fun x => FF x - (bxK n).indicator FF x) pX (chartMeasure nu)) atTop (𝓝 0) := by
    have hm : ∀ n, Measurable fun x => FF x - (bxK n).indicator FF x := fun n => mF.sub (mF.indicator (bxK_meas n))
    have e : ∀ n, eLpNorm (fun x => FF x - (bxK n).indicator FF x) pX (chartMeasure nu)
        = (∫⁻ x, ‖FF x - (bxK n).indicator FF x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu) ^ (1 / (11 / 4) : ℝ) := fun n => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top (hm n).aestronglyMeasurable, pX_toReal]
    have fin : ∫⁻ x, ‖FF x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu ≠ ⊤ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top pX_ne_zero pX_ne_top hF.eLpNorm_lt_top
      rw [pX_toReal] at this
      exact this.ne
    have L : Tendsto (fun n => ∫⁻ x, ‖FF x - (bxK n).indicator FF x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu) atTop
        (𝓝 (∫⁻ _, 0 ∂chartMeasure nu)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun x => ‖FF x‖ₑ ^ (11 / 4 : ℝ))
        (fun n => (hm n).enorm.pow_const _) (fun n => Eventually.of_forall fun x => ?_) fin ?_
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        by_cases hx : x ∈ bxK n
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx]
      · filter_upwards [ae_ages nu] with x hx
        have hx' : 0 < x.2.2 := hx
        obtain ⟨N, hN⟩ := exists_nat_gt (|x.1| + |x.2.1| + x.2.2 + x.2.2⁻¹)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hNn
        have h1 : (N : ℝ) ≤ n := by exact_mod_cast hNn
        have p0 := abs_nonneg x.1
        have p1 := abs_nonneg x.2.1
        have p2 : 0 < x.2.2⁻¹ := inv_pos.2 hx'
        have : x ∈ bxK n := by
          refine ⟨abs_le.1 (by linarith), abs_le.1 (by linarith), ?_, by linarith⟩
          rw [inv_le_comm₀ (by positivity) hx']; linarith
        rw [indicator_of_mem this, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    simp only [e]
    rw [lintegral_zero] at L
    have := L.ennrpow_const (1 / (11 / 4) : ℝ)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have h2 : et / 2 ≠ 0 := by simp [het]
  obtain ⟨n, hnn⟩ := (T.eventually_le_const (pos_iff_ne_zero.2 h2)).exists
  haveI : IsFiniteMeasure ((chartMeasure nu).restrict (bxK n)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact chart_bxK_lt_top hn n⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := (hF.restrict (bxK n)).exists_hasCompactSupport_eLpNorm_sub_le pX_ne_top h2
  refine ⟨n, g, g3, g1, ?_⟩
  have e : (fun x => FF x - (bxK n).indicator g x) = (fun x => FF x - (bxK n).indicator FF x)
      + (bxK n).indicator (fun x => FF x - g x) := by
    funext x
    by_cases hx : x ∈ bxK n
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [e]
  refine (eLpNorm_add_le Fact.out).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (bxK_meas n).nullMeasurableSet]
  exact (add_le_add hnn g2).trans (ENNReal.add_halves et).le

/-! ### The lift of a box function -/

/-- The conditions on a chart point where the lift of a box function is continuous in `ε`. -/
def Good (n : ℕ) (x : Pt) : Prop :=
  x.1 ≠ 0 ∧ x.1 ≠ -(n : ℝ) ∧ x.1 ≠ n ∧ x.2.1 ≠ -(n : ℝ) ∧ x.2.1 ≠ n ∧ x.2.2 ≠ ((n : ℝ) + 1)⁻¹ ∧ x.2.2 ≠ n

theorem ae_good (hn : 0 < nu) (n : ℕ) : ∀ᵐ x ∂chartMeasure nu, Good n x := by
  rw [ae_chart_iff hn]
  refine ae_restrict_of_ae ?_
  have a1 : ∀ c : ℝ, ∀ᵐ x : Pt, x.1 ≠ c := fun c => Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c)
  have a2 : ∀ c : ℝ, ∀ᵐ x : Pt, x.2.1 ≠ c := fun c =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c))
  have a3 : ∀ c : ℝ, ∀ᵐ x : Pt, x.2.2 ≠ c := fun c =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume c))
  filter_upwards [a1 0, a1 (-(n : ℝ)), a1 n, a2 (-(n : ℝ)), a2 n, a3 ((n : ℝ) + 1)⁻¹, a3 n] with x b1 b2 b3 b4 b5 b6 b7
  exact ⟨b1, b2, b3, b4, b5, b6, b7⟩

theorem contAt_box {n : ℕ} {g : Pt → V2} (hg : Continuous g) {x : Pt} (hx : Good n x) :
    ContinuousAt ((bxK n).indicator g) x := by
  obtain ⟨_, b2, b3, b4, b5, b6, b7⟩ := hx
  -- each interval condition is locally constant
  have loc : ∀ {a b : ℝ} {f : Pt → ℝ}, Continuous f → f x ≠ a → f x ≠ b → ∀ᶠ z in 𝓝 x, (f z ∈ Icc a b ↔ f x ∈ Icc a b) := by
    intro a b f hf h1 h2
    have e1 : ∀ᶠ z in 𝓝 x, (a ≤ f z ↔ a ≤ f x) := by
      rcases lt_or_gt_of_ne h1 with h | h
      · filter_upwards [hf.continuousAt.eventually_lt_const h] with z hz
        exact ⟨fun h3 => absurd h3 (not_le.2 hz), fun h3 => absurd h3 (not_le.2 h)⟩
      · filter_upwards [hf.continuousAt.eventually_const_lt h] with z hz
        exact ⟨fun _ => le_of_lt h, fun _ => hz.le⟩
    have e2 : ∀ᶠ z in 𝓝 x, (f z ≤ b ↔ f x ≤ b) := by
      rcases lt_or_gt_of_ne h2 with h | h
      · filter_upwards [hf.continuousAt.eventually_lt_const h] with z hz
        exact ⟨fun _ => h.le, fun _ => hz.le⟩
      · filter_upwards [hf.continuousAt.eventually_const_lt h] with z hz
        exact ⟨fun h3 => absurd h3 (not_le.2 hz), fun h3 => absurd h3 (not_le.2 h)⟩
    filter_upwards [e1, e2] with z z1 z2
    simp only [mem_Icc, z1, z2]
  have key : ∀ᶠ z in 𝓝 x, (z ∈ bxK n ↔ x ∈ bxK n) := by
    filter_upwards [loc continuous_fst b2 b3, loc (continuous_fst.comp continuous_snd) b4 b5,
      loc (continuous_snd.comp continuous_snd) b6 b7] with z z1 z2 z3
    simp only [Function.comp] at z2 z3
    simp only [bxK, mem_setOf_eq, z1, z2, z3]
  by_cases hm : x ∈ bxK n
  · refine hg.continuousAt.congr ?_
    filter_upwards [key] with z hz
    rw [indicator_of_mem (hz.2 hm)]
  · refine (continuousAt_const (y := (0 : V2))).congr ?_
    filter_upwards [key] with z hz
    rw [indicator_of_notMem (fun h => hm (hz.1 h))]

theorem ulf_chart {ep : ℝ} (he : 0 < ep) (q : ℝ × E3) :
    chartOf nu ep (period nu ep * q.1) q.2 = (wrap (cell nu) (Real.log (ep * cylRad q.2) / ep + cell nu * q.1),
      q.2 2 / (ep * cylRad q.2), ((ep * cylRad q.2) ^ 2)⁻¹) := by
  refine Prod.ext ?_ rfl
  simp only [chartOf, period]
  congr 2
  field_simp

theorem ulf_tendsto (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) {n : ℕ} {g : Pt → V2} (hg : Continuous g) {q : ℝ × E3}
    (hq : q ∈ OffAx) (hx : Good n (chartOf nu e0 (period nu e0 * q.1) q.2)) (i : Fin 3) :
    Tendsto (fun ep => ulf nu ep ((bxK n).indicator g) i q) (𝓝 e0) (𝓝 (ulf nu e0 ((bxK n).indicator g) i q)) := by
  have hr := cylRad_pos hq
  have hc := cell_pos hn
  have c1 : ContinuousAt (fun ep : ℝ => ep * cylRad q.2) e0 := by fun_prop
  have n1 : e0 * cylRad q.2 ≠ 0 := by positivity
  have c2 : ContinuousAt (fun ep : ℝ => Real.log (ep * cylRad q.2) / ep + cell nu * q.1) e0 :=
    ((c1.log n1).div continuousAt_id he.ne').add continuousAt_const
  have hw : wrap (cell nu) (Real.log (e0 * cylRad q.2) / e0 + cell nu * q.1) ≠ 0 := by
    have := hx.1
    rw [ulf_chart he] at this
    exact this
  have c3 : ContinuousAt (fun ep : ℝ => wrap (cell nu) (Real.log (ep * cylRad q.2) / ep + cell nu * q.1)) e0 := by
    set u0 := (Real.log (e0 * cylRad q.2) / e0 + cell nu * q.1) / cell nu
    have hf : u0 ≠ ⌊u0⌋ := by
      intro h
      refine hw ?_
      have : Int.fract u0 = 0 := by rw [Int.fract, sub_eq_zero]; exact h
      simp only [wrap]
      rw [show (Real.log (e0 * cylRad q.2) / e0 + cell nu * q.1) / cell nu = u0 from rfl, this, mul_zero]
    have c4 : ContinuousAt (fun u : ℝ => Int.fract u) u0 := continuousAt_fract hf
    have c5 : ContinuousAt (fun ep : ℝ => (Real.log (ep * cylRad q.2) / ep + cell nu * q.1) / cell nu) e0 := c2.div_const _
    exact (ContinuousAt.comp (f := fun ep : ℝ => (Real.log (ep * cylRad q.2) / ep + cell nu * q.1) / cell nu)
      (x := e0) c4 c5).const_mul (cell nu)
  have c6 : Tendsto (fun ep : ℝ => chartOf nu ep (period nu ep * q.1) q.2) (𝓝 e0) (𝓝 (chartOf nu e0 (period nu e0 * q.1) q.2)) := by
    rw [ulf_chart he]
    have : ContinuousAt (fun ep : ℝ => ((wrap (cell nu) (Real.log (ep * cylRad q.2) / ep + cell nu * q.1),
        q.2 2 / (ep * cylRad q.2), ((ep * cylRad q.2) ^ 2)⁻¹) : Pt)) e0 :=
      c3.prodMk ((continuousAt_const.div c1 n1).prodMk ((c1.pow 2).inv₀ (pow_ne_zero 2 n1)))
    refine Tendsto.congr' ?_ this
    filter_upwards [eventually_gt_nhds he] with ep hep
    rw [ulf_chart hep]
  have c7 := (contAt_box hg hx).tendsto.comp c6
  have c8 : ∀ l : Fin 2, Tendsto (fun ep : ℝ => (bxK n).indicator g (chartOf nu ep (period nu ep * q.1) q.2) l) (𝓝 e0)
      (𝓝 ((bxK n).indicator g (chartOf nu e0 (period nu e0 * q.1) q.2) l)) := fun l =>
    ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.tendsto _).comp c7
  have c9 : Tendsto (fun ep : ℝ => (ep * cylRad q.2)⁻¹) (𝓝 e0) (𝓝 (e0 * cylRad q.2)⁻¹) := c1.inv₀ n1
  simp only [ulf, cpP, lift, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · exact c9.mul ((c8 0).mul_const _)
  · exact c9.mul ((c8 0).mul_const _)
  · exact c9.mul (c8 1)

/-- The bound for the lift of a box function. -/
theorem ulf_bound (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) {n : ℕ} {g : Pt → V2} {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {ep : ℝ}
    (hep : e0 / 2 < ep) (i : Fin 3) (q : ℝ × E3) : |ulf nu ep ((bxK n).indicator g) i q| ≤ ((n : ℝ) + 1) * B ∧
      (ulf nu ep ((bxK n).indicator g) i q ≠ 0 → ‖q.2‖ ≤ 2 * ((n : ℝ) + 1) / e0 + n * ((n : ℝ) + 1)) := by
  have he' : 0 < ep := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : |ulf nu ep ((bxK n).indicator g) i q| ≤ ‖lift nu ep ((bxK n).indicator g) (period nu ep * q.1) q.2‖ :=
    PiLp.norm_apply_le (lift nu ep ((bxK n).indicator g) (period nu ep * q.1) q.2) i
  by_cases hq : cylRad q.2 = 0
  · have : lift nu ep ((bxK n).indicator g) (period nu ep * q.1) q.2 = 0 := by simp [lift, hq]
    rw [this, norm_zero] at hle
    have h0 : ulf nu ep ((bxK n).indicator g) i q = 0 := abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
    exact ⟨by rw [h0, abs_zero]; positivity, fun h => absurd h0 h⟩
  · have hr := cylRad_pos hq
    rw [norm_lift he' _ _ hq] at hle
    set x := chartOf nu ep (period nu ep * q.1) q.2
    have hx2 : x.2.2 = ((ep * cylRad q.2) ^ 2)⁻¹ := rfl
    have hx1 : x.2.1 = q.2 2 / (ep * cylRad q.2) := rfl
    by_cases hx : x ∈ bxK n
    · obtain ⟨_, ⟨k1, k2⟩, ⟨k3, k4⟩⟩ := hx
      rw [hx2] at k3 k4
      have p1 : 0 < ep * cylRad q.2 := by positivity
      have b1 : (ep * cylRad q.2)⁻¹ ≤ (n : ℝ) + 1 := by
        rw [← inv_pow] at k4
        nlinarith [inv_pos.2 p1]
      have b2 : ep * cylRad q.2 ≤ (n : ℝ) + 1 := by
        have : (ep * cylRad q.2) ^ 2 ≤ (n : ℝ) + 1 := by
          rwa [inv_le_inv₀ (by positivity) (by positivity)] at k3
        nlinarith
      constructor
      · refine hle.trans (mul_le_mul b1 ?_ (norm_nonneg _) (by positivity))
        exact (norm_indicator_le_norm_self _ _).trans (hB _)
      · intro _
        have b3 : cylRad q.2 ≤ 2 * ((n : ℝ) + 1) / e0 := by
          rw [le_div_iff₀ he]; nlinarith
        have b4 : |q.2 2| ≤ n * (ep * cylRad q.2) := by
          have : |x.2.1| ≤ n := abs_le.2 ⟨k1, k2⟩
          rwa [hx1, abs_div, abs_of_pos p1, div_le_iff₀ p1] at this
        have b5 : ‖q.2‖ ≤ cylRad q.2 + |q.2 2| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          simp only [Real.norm_eq_abs, sq_abs]
          have := cylRad_sq q.2
          nlinarith [abs_nonneg (q.2 2), sq_abs (q.2 2)]
        exact b5.trans (add_le_add b3 (b4.trans (mul_le_mul_of_nonneg_left b2 n0)))
    · have h0 : (bxK n).indicator g x = 0 := indicator_of_notMem hx _
      rw [h0, norm_zero, mul_zero] at hle
      have h0' : ulf nu ep ((bxK n).indicator g) i q = 0 := abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
      exact ⟨by rw [h0', abs_zero]; positivity, fun h => absurd h0' h⟩

/-- The components of the lift on the unit phase. -/
theorem ulf_lp (hn : 0 < nu) {ep : ℝ} (he : 0 < ep) (FF : Src nu) (i : Fin 3) : LP1 (ulf nu ep FF i) := by
  have hP := period_pos hn he
  have mF : Measurable FF := (Lp.stronglyMeasurable FF).measurable
  refine ⟨?_, fun t y => ?_, cpP_memLp hP (memLp_lift hn he FF) i⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ((measurable_lift mF).comp (scT_emb hP).measurable)
  · simp only [ulf, cpP, mul_add, mul_one, lift_period hn he]

/-- The norm of the lift on the unit phase. -/
theorem ulf_nrm_le (hn : 0 < nu) {ep : ℝ} (he : 0 < ep) {bb : Pt → V2} (hb : Measurable bb) (i : Fin 3) :
    nrm (ulf nu ep bb i) ≤ ENNReal.ofReal ((Real.pi / ep ^ 2) ^ (4 / 11 : ℝ)) * eLpNorm bb pX (chartMeasure nu) := by
  have hP := period_pos hn he
  have ml := measurable_lift (nu := nu) (ep := ep) hb
  rw [← physNorm_lift hn he hb, physNorm_eq hP ml.aestronglyMeasurable]
  refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun q => ?_)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (ml.comp (scT_emb hP).measurable)).aestronglyMeasurable
  · exact PiLp.norm_apply_le (Function.uncurry (lift nu ep bb) (scT (period nu ep) q)) i

theorem ulf_sub (ep : ℝ) (b1 b2 : Pt → V2) (i : Fin 3) (q : ℝ × E3) :
    ulf nu ep (fun x => b1 x - b2 x) i q = ulf nu ep b1 i q - ulf nu ep b2 i q := by
  simp only [ulf, cpP, lift, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  fin_cases i
  · simp; ring
  · simp; ring
  · simp; ring

/-- The lift of a box function is continuous in `ε` in the norm. -/
theorem box_cont (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) (n : ℕ) {g : Pt → V2} (hg : Continuous g) (hs : HasCompactSupport g)
    (i : Fin 3) : Tendsto (fun ep => nrm (fun q => ulf nu ep ((bxK n).indicator g) i q - ulf nu e0 ((bxK n).indicator g) i q))
      (𝓝 e0) (𝓝 0) := by
  have hP := period_pos hn he
  have mg : Measurable ((bxK n).indicator g) := hg.measurable.indicator (bxK_meas n)
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have mu : ∀ ep, 0 < ep → Measurable (ulf nu ep ((bxK n).indicator g) i) := fun ep hep =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ((measurable_lift mg).comp (scT_emb (period_pos hn hep)).measurable)
  have hhalf : ∀ᶠ ep in 𝓝 e0, e0 / 2 < ep := eventually_gt_nhds (by linarith)
  have good : ∀ᵐ q ∂perMeas 1, Good n (chartOf nu e0 (period nu e0 * q.1) q.2) :=
    ae_scT hP (ae_chartOf hn he (ae_good hn n))
  set R := 2 * ((n : ℝ) + 1) / e0 + n * ((n : ℝ) + 1)
  set M := ((n : ℝ) + 1) * B
  have L : Tendsto (fun ep => ∫⁻ q, ‖ulf nu ep ((bxK n).indicator g) i q - ulf nu e0 ((bxK n).indicator g) i q‖ₑ ^ (11 / 4 : ℝ)
      ∂perMeas 1) (𝓝 e0) (𝓝 (∫⁻ _, 0 ∂perMeas 1)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun q => (univ ×ˢ Metric.closedBall (0 : E3) R).indicator (fun _ => ENNReal.ofReal (2 * M) ^ (11 / 4 : ℝ)) q) ?_ ?_ ?_ ?_
    · filter_upwards [hhalf] with ep hep
      exact ((mu ep (by linarith)).sub (mu e0 he)).enorm.pow_const _
    · filter_upwards [hhalf] with ep hep
      refine Eventually.of_forall fun q => ?_
      obtain ⟨a1, a2⟩ := ulf_bound hn he hB hep i q
      obtain ⟨a3, a4⟩ := ulf_bound hn he hB (show e0 / 2 < e0 by linarith) i q
      by_cases hz : ulf nu ep ((bxK n).indicator g) i q - ulf nu e0 ((bxK n).indicator g) i q = 0
      · rw [hz, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]; exact zero_le
      · have hq : ‖q.2‖ ≤ R := by
          by_cases h1 : ulf nu ep ((bxK n).indicator g) i q = 0
          · refine a4 fun h2 => hz (by rw [h1, h2, sub_zero])
          · exact a2 h1
        rw [indicator_of_mem (show q ∈ univ ×ˢ Metric.closedBall (0 : E3) R from ⟨mem_univ _, by simpa using hq⟩)]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    · rw [lintegral_indicator (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet), setLIntegral_const]
      refine (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ?_).ne
      rw [perMeas, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top
    · filter_upwards [good, ae_offAx 1] with q h1 h2
      have t := (ulf_tendsto hn he hg h2 h1 i).sub_const (ulf nu e0 ((bxK n).indicator g) i q)
      rw [sub_self] at t
      have t2 := (t.enorm).ennrpow_const (11 / 4 : ℝ)
      rwa [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at t2
  rw [lintegral_zero] at L
  have L2 := L.ennrpow_const (4 / 11 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at L2
  refine L2.congr' ?_
  filter_upwards [hhalf] with ep hep
  have mD := (mu ep (by linarith)).sub (mu e0 he)
  have e1 := nrm_pow mD
  rw [← lintegral_prod _ (mD.enorm.pow_const _).aemeasurable] at e1
  rw [show (∫⁻ q, ‖ulf nu ep ((bxK n).indicator g) i q - ulf nu e0 ((bxK n).indicator g) i q‖ₑ ^ (11 / 4 : ℝ) ∂perMeas 1) = _ from e1.symm,
    ← ENNReal.rpow_mul]
  norm_num
  rfl

/-- **The lift is strongly continuous in `ε`.** -/
theorem lift_cont (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) (FF : Src nu) (i : Fin 3) :
    Tendsto (fun ep => nrm (fun q => ulf nu ep FF i q - ulf nu e0 FF i q)) (𝓝 e0) (𝓝 0) := by
  have mF : Measurable FF := (Lp.stronglyMeasurable FF).measurable
  set c0 := ENNReal.ofReal ((Real.pi / (e0 / 2) ^ 2) ^ (4 / 11 : ℝ))
  have hc0 : c0 ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.tendsto_nhds_zero]
  intro et het
  -- the approximation
  have h3 : et / (3 * (c0 + 1)) ≠ 0 :=
    (ENNReal.div_pos het.ne' (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hc0, ENNReal.one_ne_top⟩))).ne'
  obtain ⟨n, g, g1, g2, g3⟩ := approx_box hn FF h3
  have mg : Measurable ((bxK n).indicator g) := g1.measurable.indicator (bxK_meas n)
  have mD : Measurable fun x => FF x - (bxK n).indicator g x := mF.sub mg
  have small : ∀ ep, e0 / 2 < ep → nrm (fun q => ulf nu ep FF i q - ulf nu ep ((bxK n).indicator g) i q) ≤ et / 3 := by
    intro ep hep
    have he' : 0 < ep := by linarith
    have h1 := ulf_nrm_le hn he' mD i
    have e1 : ulf nu ep (fun x => FF x - (bxK n).indicator g x) i
        = fun q => ulf nu ep FF i q - ulf nu ep ((bxK n).indicator g) i q := funext fun q => ulf_sub ep _ _ i q
    rw [e1] at h1
    refine h1.trans ?_
    have h2 : ENNReal.ofReal ((Real.pi / ep ^ 2) ^ (4 / 11 : ℝ)) ≤ c0 + 1 := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (pow_le_pow_left₀ (by linarith) hep.le 2)
    refine (mul_le_mul' h2 g3).trans ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.div_eq_inv_mul]
    calc (c0 + 1) * (3⁻¹ * (c0 + 1)⁻¹ * et) = ((c0 + 1) * (c0 + 1)⁻¹) * (3⁻¹ * et) := by ring
      _ ≤ 1 * (3⁻¹ * et) := by gcongr; exact ENNReal.mul_inv_le_one _
      _ = 3⁻¹ * et := one_mul _
  have e3 : et / 3 ≠ 0 := (ENNReal.div_pos het.ne' (by simp)).ne'
  filter_upwards [(box_cont hn he n g1 g2 i).eventually_le_const (pos_iff_ne_zero.2 e3),
    eventually_gt_nhds (show e0 / 2 < e0 by linarith)] with ep h1 h2
  have e : (fun q => ulf nu ep FF i q - ulf nu e0 FF i q)
      = ((fun q => ulf nu ep FF i q - ulf nu ep ((bxK n).indicator g) i q)
        + fun q => ulf nu ep ((bxK n).indicator g) i q - ulf nu e0 ((bxK n).indicator g) i q)
        - fun q => ulf nu e0 FF i q - ulf nu e0 ((bxK n).indicator g) i q := by
    funext q; simp
  rw [nrm, e]
  refine (eLpNorm_sub_le Fact.out).trans ?_
  refine (add_le_add ((eLpNorm_add_le Fact.out).trans (add_le_add (small ep h2) h1)) (small e0 (by linarith))).trans ?_
  exact (ENNReal.add_thirds et).le

end

end NoFeller.Ray
