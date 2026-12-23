-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.HeatTest

@[expose] public section

/-!
# The heat flow of functions of polynomial growth against tests
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Measurable, with polynomial growth of the local `L¹` norm. -/
structure LG (ff : E3 → ℝ) (CC : ℝ) : Prop where
  sm : Measurable ff
  bd : ∀ rho, 0 < rho → ∫⁻ x in Metric.ball (0 : E3) rho, ‖ff x‖ₑ ≤ ENNReal.ofReal (CC * (1 + rho) ^ 3)

/-- Continuous, bounded by `M`, zero outside of the ball of radius `ρ`. -/
structure TB (psi : E3 → ℝ) (rho MM : ℝ) : Prop where
  cont : Continuous psi
  bd : ∀ x, |psi x| ≤ MM
  supp : ∀ x, rho ≤ ‖x‖ → psi x = 0

theorem TB.nonneg {psi : E3 → ℝ} {rho MM : ℝ} (h : TB psi rho MM) : 0 ≤ MM := (abs_nonneg _).trans (h.bd 0)

theorem Cc.tb {psi : E3 → ℝ} (h : Cc psi) : ∃ rho MM : ℝ, 0 < rho ∧ TB psi rho MM := by
  obtain ⟨MM, _, hM⟩ := h.bounded
  obtain ⟨rho, h0, hr⟩ := h.compact.isCompact.isBounded.subset_ball_lt 0 0
  refine ⟨rho, MM, h0, h.smooth.continuous, hM, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun h' => ?_
  have := hr h'
  rw [mem_ball_zero_iff] at this
  linarith

/-- A family of tests from one test in time and space. -/
theorem Cc.tb_slices {th : ℝ × E3 → ℝ} (h : Cc th) :
    ∃ rho MM : ℝ, 0 < rho ∧ ∀ t, TB (fun x => th (t, x)) rho MM := by
  obtain ⟨MM, _, hM⟩ := h.bounded
  obtain ⟨rho, h0, hr⟩ := h.compact.isCompact.isBounded.subset_ball_lt 0 0
  refine ⟨rho, MM, h0, fun t => ⟨h.smooth.continuous.comp (by fun_prop), fun x => hM _, fun x hx => ?_⟩⟩
  refine image_eq_zero_of_notMem_tsupport fun h' => ?_
  have h1 := hr h'
  rw [mem_ball_zero_iff, Prod.norm_def] at h1
  linarith [le_max_right ‖(t, x).1‖ ‖(t, x).2‖]

theorem TB.mono {psi : E3 → ℝ} {rho MM rho' M' : ℝ} (h : TB psi rho MM) (h1 : rho ≤ rho') (h2 : MM ≤ M') :
    TB psi rho' M' := ⟨h.cont, fun x => (h.bd x).trans h2, fun x hx => h.supp x (h1.trans hx)⟩

/-- The integral of `|f(x)| |ψ(x + c)|`. -/
theorem LG.slide {ff psi : E3 → ℝ} {CC rho MM : ℝ} (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM)
    (cc : E3) : ∫⁻ y, ‖ff y‖ₑ * ‖psi (y + cc)‖ₑ ≤ ENNReal.ofReal (MM * (CC * (1 + (rho + ‖cc‖)) ^ 3)) := by
  have hM := h.nonneg
  have h1 : ∀ y, ‖ff y‖ₑ * ‖psi (y + cc)‖ₑ
      ≤ (Metric.ball (0 : E3) (rho + ‖cc‖)).indicator (fun y => ENNReal.ofReal MM * ‖ff y‖ₑ) y := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E3) (rho + ‖cc‖)
    · rw [indicator_of_mem hy, mul_comm]
      gcongr
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h.bd _)
    · rw [mem_ball_zero_iff, not_lt] at hy
      rw [h.supp, enorm_zero, mul_zero]
      · exact zero_le
      · have := norm_sub_norm_le y (-cc)
        rw [sub_neg_eq_add, norm_neg] at this
        linarith
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul hM]
  gcongr
  exact hf.bd _ (by positivity)

theorem LG.slide' {ff psi : E3 → ℝ} {CC rho MM : ℝ} (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM)
    (cc : E3) : ∫⁻ x, ‖ff (x - cc)‖ₑ * ‖psi x‖ₑ ≤ ENNReal.ofReal (MM * (CC * (1 + (rho + ‖cc‖)) ^ 3)) := by
  refine le_trans (le_of_eq ?_) (hf.slide h0 h cc)
  rw [← lintegral_add_right_eq_self (fun x => ‖ff (x - cc)‖ₑ * ‖psi x‖ₑ) cc]
  simp only [add_sub_cancel_right]

theorem LG.nonneg {ff : E3 → ℝ} {CC : ℝ} (hf : LG ff CC) (h : ∫⁻ x in Metric.ball (0 : E3) 1, ‖ff x‖ₑ ≠ 0) :
    0 ≤ CC := by
  by_contra hC
  push Not at hC
  have h1 := hf.bd 1 one_pos
  rw [ENNReal.ofReal_of_nonpos (by nlinarith)] at h1
  exact h (le_antisymm h1 zero_le)

theorem LG.toMax {ff : E3 → ℝ} {CC : ℝ} (hf : LG ff CC) : LG ff (max CC 0) :=
  ⟨hf.sm, fun rho h0 => (hf.bd rho h0).trans (ENNReal.ofReal_le_ofReal (by
    gcongr; exact le_max_left _ _))⟩

/-- The third moment of the Gaussian. -/
noncomputable def momThree : ℝ≥0∞ := ∫⁻ z : E3, ENNReal.ofReal ((1 + ‖z‖) ^ 3 * gs z)

theorem momThree_lt : momThree < ⊤ := by
  obtain ⟨CC, hC, h⟩ := pow_gs_le 3
  exact Integrable.lintegral_lt_top (((integrable_gauss (bb := 1 / 8) (by norm_num)).const_mul CC).mono'
    ((by have := continuous_gs; fun_prop : Continuous fun z : E3 => (1 + ‖z‖) ^ 3 * gs z)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gs_pos z).le)]; exact h z))

theorem moment_le {rho al AA MM CC : ℝ} (h0 : 0 < rho) (hM : 0 ≤ MM) (hC : 0 ≤ CC) (ha : |al| ≤ AA) :
    ∫⁻ z : E3, ENNReal.ofReal (gs z) * ENNReal.ofReal (MM * (CC * (1 + (rho + ‖al • z‖)) ^ 3))
      ≤ ENNReal.ofReal (MM * (CC * (1 + rho + AA) ^ 3)) * momThree := by
  rw [momThree, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have A0 : 0 ≤ AA := (abs_nonneg _).trans ha
  rw [← ENNReal.ofReal_mul (gs_pos z).le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 + (rho + ‖al • z‖) ≤ (1 + rho + AA) * (1 + ‖z‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have : |al| * ‖z‖ ≤ AA * ‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    nlinarith [norm_nonneg z]
  calc gs z * (MM * (CC * (1 + (rho + ‖al • z‖)) ^ 3))
      ≤ gs z * (MM * (CC * ((1 + rho + AA) * (1 + ‖z‖)) ^ 3)) := by
        have := gs_pos z
        gcongr
    _ = _ := by rw [mul_pow]; ring

section Family
variable {SS : Type} [MeasurableSpace SS] {mu : Measure SS} [IsFiniteMeasure mu] {FF ZZ : SS → E3 → ℝ}
  {al : SS → ℝ} {CC rho MM AA : ℝ}

/-- The main integrability statement for families. -/
theorem integrable_family (mF : Measurable (Function.uncurry FF)) (hF : ∀ s, LG (FF s) CC)
    (mZ : Measurable (Function.uncurry ZZ)) (h0 : 0 < rho) (hZ : ∀ s, TB (ZZ s) rho MM)
    (ma : Measurable al) (ha : ∀ s, |al s| ≤ AA) :
    Integrable (fun qq : (SS × E3) × E3 =>
      gs qq.2 * (FF qq.1.1 qq.1.2 * ZZ qq.1.1 (qq.1.2 + al qq.1.1 • qq.2)))
      ((mu.prod volume).prod volume) := by
  rcases isEmpty_or_nonempty SS with hS | ⟨⟨s0⟩⟩
  · have : mu = 0 := Measure.eq_zero_of_isEmpty mu
    rw [this]; simp
  have hF' : ∀ s, LG (FF s) (max CC 0) := fun s => (hF s).toMax
  have hM := (hZ s0).nonneg
  have cg := continuous_gs.measurable
  have mm : Measurable fun qq : (SS × E3) × E3 =>
      gs qq.2 * (FF qq.1.1 qq.1.2 * ZZ qq.1.1 (qq.1.2 + al qq.1.1 • qq.2)) := by
    refine (cg.comp measurable_snd).mul ((mF.comp measurable_fst).mul
      (mZ.comp (g := Function.uncurry ZZ) (f := fun qq : (SS × E3) × E3 =>
        (qq.1.1, qq.1.2 + al qq.1.1 • qq.2)) ?_))
    fun_prop
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ mm.enorm.aemeasurable]
  have mm1 : Measurable fun pp : SS × E3 => ∫⁻ z, ‖gs z * (FF pp.1 pp.2 * ZZ pp.1 (pp.2 + al pp.1 • z))‖ₑ :=
    mm.enorm.lintegral_prod_right'
  rw [lintegral_prod _ mm1.aemeasurable]
  have key : ∀ s, ∫⁻ y, ∫⁻ z, ‖gs z * (FF s y * ZZ s (y + al s • z))‖ₑ
      ≤ ENNReal.ofReal (MM * (max CC 0 * (1 + rho + AA) ^ 3)) * momThree := by
    intro s
    rw [lintegral_lintegral_swap (f := fun y z => ‖gs z * (FF s y * ZZ s (y + al s • z))‖ₑ)
      ((mm.comp (by fun_prop : Measurable fun pp : E3 × E3 => ((s, pp.1), pp.2))).enorm).aemeasurable]
    refine le_trans (lintegral_mono fun z => ?_) (moment_le h0 hM (le_max_right CC 0) (ha s))
    have e : ∀ y, ‖gs z * (FF s y * ZZ s (y + al s • z))‖ₑ
        = ENNReal.ofReal (gs z) * (‖FF s y‖ₑ * ‖ZZ s (y + al s • z)‖ₑ) := fun y => by
      rw [enorm_mul, enorm_mul, Real.enorm_of_nonneg (gs_pos z).le]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact (hF' s).slide h0 (hZ s) _
  refine (lintegral_mono key).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top momThree_lt) (measure_lt_top _ _)

/-- `ψ ↦ ∫ g(z) ψ(y + a z) dz` is the heat flow. -/
theorem ht_eq_add (aa : ℝ) (psi : E3 → ℝ) (y : E3) : ∫ z, gs z * psi (y + √aa • z) = ht aa psi y := by
  rw [ht_real, ← integral_neg_eq_self]
  simp only [gs_neg, smul_neg, ← sub_eq_add_neg]

/-- The family version of Fubini's theorem for `∫ f_s · e^{a(s)Δ} ψ_s`. -/
theorem fubini_family (mF : Measurable (Function.uncurry FF)) (hF : ∀ s, LG (FF s) CC)
    (mZ : Measurable (Function.uncurry ZZ)) (h0 : 0 < rho) (hZ : ∀ s, TB (ZZ s) rho MM)
    {tau : SS → ℝ} (ma : Measurable tau) (ha : ∀ s, tau s ≤ AA) :
    Integrable (fun pp : SS × E3 => FF pp.1 pp.2 * ht (tau pp.1) (ZZ pp.1) pp.2) (mu.prod volume) := by
  have hb : ∀ s, |√(tau s)| ≤ √AA := fun s => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (ha s)
  have := (integrable_family (mu := mu) mF hF mZ h0 hZ (al := fun s => √(tau s)) (by fun_prop) hb).integral_prod_left
  refine this.congr (Eventually.of_forall fun pp => ?_)
  simp only
  rw [← ht_eq_add, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only; ring

end Family

section Single
variable {ff psi : E3 → ℝ} {CC rho MM : ℝ}

theorem LG.integrable_shift (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) (tt : ℝ) :
    Integrable (fun pp : E3 × E3 => gs pp.2 * (ff (pp.1 - √tt • pp.2) * psi pp.1)) := by
  have hM := h.nonneg
  have cg := continuous_gs.measurable
  have mf := hf.sm
  have mp := h.cont.measurable
  have mm : Measurable fun pp : E3 × E3 => gs pp.2 * (ff (pp.1 - √tt • pp.2) * psi pp.1) := by fun_prop
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, Measure.volume_eq_prod, lintegral_prod_symm _ mm.enorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) ((moment_le (al := √tt) h0 hM (le_max_right CC 0)
    le_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top momThree_lt))
  have e : ∀ x, ‖gs z * (ff (x - √tt • z) * psi x)‖ₑ
      = ENNReal.ofReal (gs z) * (‖ff (x - √tt • z)‖ₑ * ‖psi x‖ₑ) := fun y => by
    rw [enorm_mul, enorm_mul, Real.enorm_of_nonneg (gs_pos z).le]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact hf.toMax.slide' h0 h _

theorem LG.integrable_slide (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) (tt : ℝ) :
    Integrable (fun pp : E3 × E3 => gs pp.2 * (ff pp.1 * psi (pp.1 + √tt • pp.2))) := by
  have hM := h.nonneg
  have cg := continuous_gs.measurable
  have mf := hf.sm
  have mp := h.cont.measurable
  have mm : Measurable fun pp : E3 × E3 => gs pp.2 * (ff pp.1 * psi (pp.1 + √tt • pp.2)) := by fun_prop
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, Measure.volume_eq_prod, lintegral_prod_symm _ mm.enorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) ((moment_le (al := √tt) h0 hM (le_max_right CC 0)
    le_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top momThree_lt))
  have e : ∀ x, ‖gs z * (ff x * psi (x + √tt • z))‖ₑ
      = ENNReal.ofReal (gs z) * (‖ff x‖ₑ * ‖psi (x + √tt • z)‖ₑ) := fun y => by
    rw [enorm_mul, enorm_mul, Real.enorm_of_nonneg (gs_pos z).le]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact hf.toMax.slide h0 h _

/-- The heat flow is symmetric. -/
theorem LG.symm (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) (tt : ℝ) :
    ∫ x, ht tt ff x * psi x = ∫ y, ff y * ht tt psi y := by
  have i1 := hf.integrable_shift h0 h tt
  have i3 := hf.integrable_slide h0 h tt
  calc ∫ x, ht tt ff x * psi x = ∫ x, ∫ z, gs z * (ff (x - √tt • z) * psi x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ht_real]; rw [← integral_mul_const]; simp only [mul_assoc]
    _ = ∫ z, ∫ x, gs z * (ff (x - √tt • z) * psi x) := integral_integral_swap i1
    _ = ∫ z, ∫ y, gs z * (ff y * psi (y + √tt • z)) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [← integral_add_right_eq_self _ (√tt • z)]
        simp only [add_sub_cancel_right]
    _ = ∫ y, ∫ z, gs z * (ff y * psi (y + √tt • z)) := (integral_integral_swap i3).symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← ht_eq_add, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only; ring

/-- The pairing with a translated test. -/
noncomputable def qq (ff psi : E3 → ℝ) (cc : E3) : ℝ := ∫ y, ff y * psi (y + cc)

theorem LG.integrable_mul (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) (cc : E3) :
    Integrable fun y => ff y * psi (y + cc) := by
  have mf := hf.sm
  have mp := h.cont.measurable
  refine ⟨(by fun_prop : Measurable fun y => ff y * psi (y + cc)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [enorm_mul]
  exact (hf.slide h0 h cc).trans_lt ENNReal.ofReal_lt_top

theorem LG.abs_qq_le (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) (cc : E3) :
    |qq ff psi cc| ≤ MM * (max CC 0 * (1 + (rho + ‖cc‖)) ^ 3) := by
  have hM := h.nonneg
  have h1 : ‖qq ff psi cc‖ₑ ≤ ENNReal.ofReal (MM * (max CC 0 * (1 + (rho + ‖cc‖)) ^ 3)) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [enorm_mul]
    exact hf.toMax.slide h0 h cc
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

theorem LG.continuous_qq (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) :
    Continuous (qq ff psi) := by
  have hM := h.nonneg
  rw [continuous_iff_continuousAt]
  intro c0
  have mf := hf.sm
  have mp := h.cont.measurable
  have hb : Integrable ((Metric.ball (0 : E3) (rho + ‖c0‖ + 1)).indicator fun y => MM * |ff y|) := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine Integrable.const_mul (Integrable.abs ⟨mf.aestronglyMeasurable, ?_⟩) _
    rw [hasFiniteIntegral_iff_enorm]
    exact (hf.bd _ (by positivity)).trans_lt ENNReal.ofReal_lt_top
  refine continuousAt_of_dominated (bound := (Metric.ball (0 : E3) (rho + ‖c0‖ + 1)).indicator
    fun y => MM * |ff y|) (Eventually.of_forall fun c => ?_) ?_ hb
    (Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Measurable fun y => ff y * psi (y + c)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds c0 one_pos] with c hc
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Metric.ball (0 : E3) (rho + ‖c0‖ + 1)
    · rw [indicator_of_mem hy, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h.bd _) (abs_nonneg _)
    · rw [indicator_of_notMem hy, h.supp, mul_zero, norm_zero]
      rw [mem_ball_zero_iff, not_lt] at hy
      rw [mem_ball_iff_norm] at hc
      have h1 := norm_sub_norm_le y (-c)
      rw [sub_neg_eq_add, norm_neg] at h1
      have h2 := norm_sub_norm_le c c0
      linarith
  · exact (continuous_const.mul (h.cont.comp (by fun_prop))).continuousAt

/-- The pairing of the heat flow through the pairings with translated tests. -/
theorem LG.pair_eq (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) (tt : ℝ) :
    ∫ y, ff y * ht tt psi y = ∫ z, gs z * qq ff psi (√tt • z) := by
  have i3 := hf.integrable_slide h0 h tt
  calc ∫ y, ff y * ht tt psi y = ∫ y, ∫ z, gs z * (ff y * psi (y + √tt • z)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← ht_eq_add, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only; ring
    _ = ∫ z, ∫ y, gs z * (ff y * psi (y + √tt • z)) := integral_integral_swap i3
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only; rw [integral_const_mul]; rfl

/-- The pairing is continuous in time. -/
theorem LG.continuous_pair (hf : LG ff CC) (h0 : 0 < rho) (h : TB psi rho MM) :
    Continuous fun tt : ℝ => ∫ y, ff y * ht tt psi y := by
  have hM := h.nonneg
  simp only [hf.pair_eq h0 h]
  have cq := hf.continuous_qq h0 h
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨C1, hC1, hg⟩ := pow_gs_le 3
  set AA := √(|t0| + 1)
  refine continuousAt_of_dominated (bound := fun z => MM * (max CC 0 * (1 + rho + AA) ^ 3) *
    (C1 * Real.exp (-(1 / 8) * ‖z‖ ^ 2))) (Eventually.of_forall fun c => ?_) ?_
    (((integrable_gauss (bb := 1 / 8) (by norm_num)).const_mul C1).const_mul _)
    (Eventually.of_forall fun z => ?_)
  · exact (continuous_gs.mul (cq.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t0 one_pos] with t ht
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (gs_pos z).le]
    have h1 := hf.abs_qq_le h0 h (√t • z)
    have h2 : √t ≤ AA := by
      refine Real.sqrt_le_sqrt ?_
      rw [mem_ball_iff_norm, Real.norm_eq_abs] at ht
      linarith [le_abs_self t, abs_sub_abs_le_abs_sub t t0]
    have h3 : 1 + (rho + ‖√t • z‖) ≤ (1 + rho + AA) * (1 + ‖z‖) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have : √t * ‖z‖ ≤ AA * ‖z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      nlinarith [norm_nonneg z, Real.sqrt_nonneg (|t0| + 1)]
    have h4 := gs_pos z
    calc gs z * |qq ff psi (√t • z)|
        ≤ gs z * (MM * (max CC 0 * ((1 + rho + AA) * (1 + ‖z‖)) ^ 3)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) h4.le
          gcongr
      _ = MM * (max CC 0 * (1 + rho + AA) ^ 3) * ((1 + ‖z‖) ^ 3 * gs z) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg z) (by positivity)
  · exact (continuous_const.mul (cq.comp (by fun_prop))).continuousAt

end Single

end NoFeller.Ray
