-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.SolEq
import Mathlib

@[expose] public section

/-!
# The equation of the solution for all tests, integrated in time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

theorem lap3_add {φ ψ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (y : E3) :
    lap3 (fun x => φ x + ψ x) y = lap3 φ y + lap3 ψ y := by
  have h0 : ∀ {φ ψ : E3 → E3}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ → ∀ y v, fderiv ℝ (fun x => φ x + ψ x) y v = fderiv ℝ φ y v + fderiv ℝ ψ y v :=
    fun hφ hψ y v => by
      rw [fderiv_fun_add (hφ.differentiable (by simp) y) (hψ.differentiable (by simp) y)]
      rfl
  simp only [lap3, h0 hφ hψ, h0 (contDiff_pd hφ _) (contDiff_pd hψ _), Finset.sum_add_distrib]

theorem Good.add {u : D.H} {p : E3 → ℝ} (h : Good u p) {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : D.IsTest ψ) :
    rhsP D u p (fun x => φ x + ψ x) = rhsP D u p φ + rhsP D u p ψ := by
  have hu := Lp.aestronglyMeasurable u.1
  have hm : ∀ j, MemLp (fun x => u.1 x j • u.1 x + p x • (ej j : E3)) 2 D.vol := fun j => by
    have hc : AEStronglyMeasurable (fun x => u.1 x j) D.vol :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp_aestronglyMeasurable hu
    refine MemLp.add ((sq_memD hu h.four).of_le (hc.smul hu) (Eventually.of_forall fun x => ?_)) (smul_ej h.press.mem j)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u.1 x) j) (norm_nonneg _)
  rw [h.split (isTest_add hφ hψ), h.split hφ, h.split hψ, linF1_add (MemLp.zero' (p := 2) (μ := D.vol)) hm hφ hψ]
  simp only [lap3_add hφ.smooth hψ.smooth, inner_add_right]
  rw [integral_add (integrable_inner_test _ (isTest_lap3 hφ)) (integrable_inner_test _ (isTest_lap3 hψ))]
  ring

/-- What is used of a path of a solution on the domain. -/
structure PathD (D : Dom) (h : D.H) (u M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) : Prop where
  weakCont : ∀ v : D.H, Continuous fun t => (inner ℝ (u t) v : ℝ)
  diss : ∀ t, timeLInt t (fun r => D.dissip (u r)) < ⊤
  p_meas : Measurable (Function.uncurry p)
  pressure : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal)
  M_cont : ∀ v : D.H, Continuous fun t => (inner ℝ (M t) v : ℝ)
  equation : ∀ φ, D.IsSolTest φ → ∀ t, D.pair (u t) φ = D.pair h φ + timeInt t (fun r => D.drift (u r) φ) + D.pair (M t) φ

namespace PathD

variable {h : D.H} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ} (P : PathD D h u M p)
include P

theorem u_meas : Measurable u := by
  have h2c := separable_L2 D
  exact weakCurve_measurable P.weakCont

theorem M_meas : Measurable M := by
  have h2c := separable_L2 D
  exact weakCurve_measurable P.M_cont

theorem U_meas : Measurable fun r : ℝ => u r.toNNReal := P.u_meas.comp measurable_real_toNNReal

/-- The path is bounded on bounded time intervals. -/
theorem u_bound (t : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ t, ‖u s‖ ≤ B := by
  have := completeSpace_H D
  obtain ⟨C, hC, h1⟩ := weakCurve_bounded P.weakCont (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))
  exact ⟨C, hC, fun s hs => h1 s ⟨zero_le, hs⟩⟩

theorem ae_Icc_pos (t : ℝ) : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 t)), r ∈ Ioo 0 t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0 : volume ({0} : Set ℝ) = 0),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton t : volume ({t} : Set ℝ) = 0)] with s h1 h2 hs
  exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h1), lt_of_le_of_ne hs.2 h2⟩

/-- Almost every time is good. -/
theorem good (t : ℝ≥0) : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 (t : ℝ))), Good (u r.toNNReal) (p r.toNNReal) ∧ D.dissip (u r.toNNReal) < ⊤ := by
  have h1 : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 (t : ℝ))), D.dissip (u r.toNNReal) < ⊤ :=
    ae_lt_top ((measurable_dissip D).comp P.U_meas) (P.diss t).ne
  have h2 := (ae_restrict_iff' measurableSet_Ioi).1 P.pressure
  obtain ⟨c, hc, h3⟩ := x4_le D
  filter_upwards [h1, ae_restrict_of_ae h2, P.ae_Icc_pos t] with r h4 h5 h6
  refine ⟨⟨?_, h5 h6.1⟩, h4⟩
  have h7 : x4 D (u r.toNNReal).1 < ⊤ := by
    refine (h3 _ h4).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top)) ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨h4.ne, ENNReal.pow_ne_top enorm_ne_top⟩)
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h7

theorem x4_meas : Measurable fun r : ℝ => x4 D (u r.toNNReal).1 := by
  obtain ⟨v, -, h1, -, h2, -⟩ := exists_versions P.U_meas
  have h3 : (fun r : ℝ => x4 D (u r.toNNReal).1) = fun r => x4 D (v r) := funext fun r => (x4_congr (h2 r)).symm
  rw [h3]
  exact (Measurable.lintegral_prod_right' (ν := D.vol) (h1.enorm.pow_const 4)).pow_const _

theorem x4_fin (t : ℝ≥0) : ∫⁻ r in Icc 0 (t : ℝ), x4 D (u r.toNNReal).1 < ⊤ := by
  obtain ⟨c, hc, h3⟩ := x4_time D
  obtain ⟨B, hB, h4⟩ := P.u_bound t
  have h5 : ∫⁻ r in Ioo 0 (t : ℝ), D.dissip (u r.toNNReal) ≤ ENNReal.ofReal (timeLInt t fun r => D.dissip (u r)).toReal := by
    rw [ENNReal.ofReal_toReal (P.diss t).ne]
    exact lintegral_mono_set Ioo_subset_Icc_self
  have h6 := h3 _ P.U_meas 0 t _ (B ^ 2) t.2 ENNReal.toReal_nonneg (by positivity) (fun s hs => by
    refine pow_le_pow_left₀ (norm_nonneg _) (h4 _ ?_) 2
    exact Real.toNNReal_le_iff_le_coe.2 hs.2.le) h5
  rw [← restrict_Ioo_eq_restrict_Icc] at *
  exact h6.trans_lt ENNReal.ofReal_lt_top

/-- The pressure term is integrable in time. -/
theorem press_int {f : E3 → ℝ} (hf : D.IsTest f) (t : ℝ≥0) :
    Integrable (fun r : ℝ => ∫ x, p r.toNNReal x * f x ∂D.vol) ((volume : Measure ℝ).restrict (Icc 0 (t : ℝ))) := by
  have h1 : Measurable fun q : ℝ × E3 => p q.1.toNNReal q.2 * f q.2 :=
    (P.p_meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).mul (hf.smooth.continuous.measurable.comp measurable_snd)
  have hm : AEStronglyMeasurable (fun r : ℝ => ∫ x, p r.toNNReal x * f x ∂D.vol) ((volume : Measure ℝ).restrict (Icc 0 (t : ℝ))) :=
    (h1.stronglyMeasurable.integral_prod_right' (ν := D.vol)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hft : eLpNorm f 2 D.vol ≠ ⊤ := (hf.memLp 2).eLpNorm_ne_top
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun r : ℝ => 9 * x4 D (u r.toNNReal).1 * eLpNorm f 2 D.vol) ?_) ?_
  · filter_upwards [P.good t] with r hr
    have h2 := pair_l2 hr.1.press.mem (hf.memLp 2)
    have h3 : ∫ x, (inner ℝ (p r.toNNReal x) (f x) : ℝ) ∂D.vol = ∫ x, p r.toNNReal x * f x ∂D.vol := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [h3] at h2
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr.1.press.mem.eLpNorm_ne_top, ENNReal.ofReal_toReal hft]
    exact mul_le_mul_left (press_le hr.1.press hr.1.four) _
  · rw [lintegral_mul_const' _ _ hft, lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (P.x4_fin t)) hft.lt_top

theorem rhs_int {φ : E3 → E3} (hφ : D.IsTest φ) (t : ℝ≥0) :
    Integrable (fun r : ℝ => rhsP D (u r.toNNReal) (p r.toNNReal) φ) ((volume : Measure ℝ).restrict (Icc 0 (t : ℝ))) := by
  have h1 := path_drift_integrable hφ P.weakCont 0 t
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg t)).1 h1
  exact Integrable.add h2 (P.press_int (isTest_div3 hφ) t)

theorem rhs_add {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : D.IsTest ψ) (t : ℝ≥0) : timeInt t (fun r => rhsP D (u r) (p r) fun x => φ x + ψ x)
    = timeInt t (fun r => rhsP D (u r) (p r) φ) + timeInt t fun r => rhsP D (u r) (p r) ψ := by
  simp only [timeInt]
  rw [← integral_add (P.rhs_int hφ t) (P.rhs_int hψ t)]
  refine integral_congr_ae ?_
  filter_upwards [P.good t] with r hr using hr.1.add hφ hψ

/-- **The equation for all tests.** -/
theorem all (t : ℝ≥0) {φ : E3 → E3} (hφ : D.IsTest φ) :
    D.pair (u t) φ = D.pair h φ + timeInt t (fun r => rhsP D (u r) (p r) φ) + D.pair (M t) φ := by
  set L : (E3 → E3) → ℝ := fun φ => D.pair (u t) φ - D.pair h φ - D.pair (M t) φ - timeInt t (fun r => rhsP D (u r) (p r) φ) with hL
  obtain ⟨B, hB, hBu⟩ := P.u_bound t
  -- the bound in time
  set K : ℝ≥0∞ := ∫⁻ r in Icc 0 (t : ℝ), (‖u r.toNNReal‖ₑ + 30 * x4 D (u r.toNNReal).1) with hK
  have hKt : K ≠ ⊤ := by
    have h1 : ∫⁻ r in Icc 0 (t : ℝ), ‖u r.toNNReal‖ₑ < ⊤ := by
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc (g := fun _ => ENNReal.ofReal B) fun r hr => ?_) ?_
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hBu _ (Real.toNNReal_le_iff_le_coe.2 hr.2))
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
    rw [hK, lintegral_add_left P.U_meas.enorm, lintegral_const_mul' _ _ (by norm_num)]
    exact (ENNReal.add_lt_top.2 ⟨h1, ENNReal.mul_lt_top (by norm_num) (P.x4_fin t)⟩).ne
  have tn : ∀ {φ : E3 → E3}, D.IsTest φ → 0 ≤ testN D φ ∧ (eLpNorm φ 2 D.vol).toReal ≤ testN D φ := fun {φ} _ => by
    have h1 : 0 ≤ ∑ i, (eLpNorm (fun x => fderiv ℝ φ x (ej i)) 2 D.vol).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have h2 : 0 ≤ (eLpNorm φ 2 D.vol).toReal := ENNReal.toReal_nonneg
    have h3 : 0 ≤ (eLpNorm (lap3 φ) 2 D.vol).toReal := ENNReal.toReal_nonneg
    rw [testN]
    constructor <;> linarith
  have hpair : ∀ (v : D.H) {φ : E3 → E3}, D.IsTest φ → |D.pair v φ| ≤ ‖v‖ * testN D φ := fun v φ hφ =>
    (pair_l2 (Lp.memLp v.1) (hφ.memLp 2)).trans (mul_le_mul_of_nonneg_left (tn hφ).2 ENNReal.toReal_nonneg)
  have key := deRham D (L := L) (C := ‖u t‖ + ‖h‖ + ‖M t‖ + K.toReal) (fun φ ψ hφ hψ => ?_) (fun φ hφ => ?_) (fun φ hφ => ?_) (fun g hg => ?_) φ hφ
  · simp only [hL] at key
    linarith
  · have e1 : ∀ v : D.H, D.pair v (fun x => φ x + ψ x) = D.pair v φ + D.pair v ψ := fun v => by
      simp only [Dom.pair, inner_add_right]
      exact integral_add (integrable_inner_test v.1 hφ) (integrable_inner_test v.1 hψ)
    have e2 := P.rhs_add hφ hψ t
    simp only [hL, e1, e2]
    ring
  · have h1 : |timeInt t fun r => rhsP D (u r) (p r) φ| ≤ K.toReal * testN D φ := by
      have h2 : ‖∫ r in Icc 0 (t : ℝ), rhsP D (u r.toNNReal) (p r.toNNReal) φ‖ₑ ≤ K * ENNReal.ofReal (testN D φ) := by
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [hK, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [P.good t] with r hr using hr.1.le hφ
      rw [← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (tn hφ).1)] at h2
      exact h2
    have k1 := hpair (u t) hφ
    have k2 := hpair h hφ
    have k3 := hpair (M t) hφ
    simp only [hL]
    rw [abs_le] at h1 k1 k2 k3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  · have h1 := P.equation φ hφ t
    have h2 : timeInt t (fun r => rhsP D (u r) (p r) φ) = timeInt t fun r => D.drift (u r) φ := by
      simp only [timeInt, rhsP, hφ.2, mul_zero, integral_zero, add_zero]
    simp only [hL, h2]
    linarith
  · have h2 : timeInt t (fun r => rhsP D (u r) (p r) (gradient g)) = 0 := by
      rw [timeInt]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [P.good t] with r hr using hr.1.grad hg
    simp only [hL, h2, pair_grad _ hg]
    ring

end PathD

end NoFeller.Pth
