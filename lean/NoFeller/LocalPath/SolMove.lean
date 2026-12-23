-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.MovSol
import Mathlib

@[expose] public section

/-!
# The moving equation of a solution near the center
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- Integrability on the time cylinder from the slices. -/
theorem cyl_int {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {c : ℝ → E3 → F}
    (hc : Measurable (Function.uncurry c)) {a b : ℝ} {K : Set E3} {β : ℝ → ℝ≥0∞}
    (h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc a b)), ∫⁻ y in K, ‖c s y‖ₑ ≤ β s)
    (h2 : ∫⁻ s in Icc a b, β s < ⊤) :
    Integrable (Function.uncurry c) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) := by
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hc.enorm.aemeasurable]
  exact (lintegral_mono_ae h1).trans_lt h2

/-- Cauchy–Schwarz against one on a set. -/
theorem set_cs {F : Type*} [NormedAddCommGroup F] {f : E3 → F} (hf : AEStronglyMeasurable f (volume : Measure E3)) (K : Set E3) :
    ∫⁻ y in K, ‖f y‖ₑ ≤ (∫⁻ y, ‖f y‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ) := by
  have h := hold2' (μ := (volume : Measure E3).restrict K) (f := fun y => ‖f y‖ₑ) (g := fun _ => 1) hf.restrict.enorm aemeasurable_const
    (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)) (b := (volume K) ^ (1 / 2 : ℝ)) (by simp)
  simpa only [mul_one] using h

namespace SolP

variable {a b : ℝ} {u m : ℝ → E3 → E3} {gu : ℝ → Fin 3 → E3 → E3} {p : ℝ → E3 → ℝ} (S : SolP a b u m gu p)
include S

omit S in
theorem ball_fin : (volume (Metric.closedBall (0 : E3) (1 / 4))) ^ (1 / 2 : ℝ) < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne

theorem u_cyl : Integrable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4)))) := by
  obtain ⟨B, hB⟩ := S.u_bd
  refine cyl_int S.u_meas (β := fun _ => ENNReal.ofReal B ^ (1 / 2 : ℝ) * (volume (Metric.closedBall (0 : E3) (1 / 4))) ^ (1 / 2 : ℝ)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (set_cs (S.u_mem s hs).aestronglyMeasurable _).trans (mul_le_mul_left (ENNReal.rpow_le_rpow (hB s hs) (by norm_num)) _)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ball_fin) measure_Icc_lt_top

theorem m_cyl : Integrable (Function.uncurry m) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4)))) := by
  obtain ⟨B, hB⟩ := S.m_bd
  refine cyl_int S.m_meas (β := fun _ => ENNReal.ofReal B ^ (1 / 2 : ℝ) * (volume (Metric.closedBall (0 : E3) (1 / 4))) ^ (1 / 2 : ℝ)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (set_cs (S.m_mem s hs).aestronglyMeasurable _).trans (mul_le_mul_left (ENNReal.rpow_le_rpow (hB s hs) (by norm_num)) _)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ball_fin) measure_Icc_lt_top

omit S in
theorem coord_meas {f : ℝ → E3 → E3} (hf : Measurable (Function.uncurry f)) (i : Fin 3) : Measurable fun q : ℝ × E3 => f q.1 q.2 i :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.comp hf

theorem ten_cyl (i k : Fin 3) : Integrable (Function.uncurry fun τ y => tenP (u τ) (p τ) y i k)
    (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4)))) := by
  obtain ⟨B, hB⟩ := S.u_bd
  have h1 : Integrable (Function.uncurry fun τ y => u τ y i * u τ y k)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4)))) := by
    have hmm : Measurable (Function.uncurry fun τ y => u τ y i * u τ y k) := (coord_meas S.u_meas i).mul (coord_meas S.u_meas k)
    refine cyl_int hmm (β := fun _ => ENNReal.ofReal B) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine le_trans ((lintegral_mono fun y => ?_).trans (setLIntegral_le_lintegral _ fun y => ‖u s y‖ₑ ^ 2)) (hB s hs)
      rw [enorm_mul, sq]
      exact mul_le_mul' (coord_enorm_le _ _) (coord_enorm_le _ _)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have h2 : Integrable (Function.uncurry p) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4)))) := by
    refine cyl_int S.p_meas (β := fun s => (∫⁻ x, ‖p s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (volume (Metric.closedBall (0 : E3) (1 / 4))) ^ (1 / 2 : ℝ)) ?_ ?_
    · exact Eventually.of_forall fun s => set_cs S.p_meas.of_uncurry_left.aestronglyMeasurable _
    · rw [lintegral_mul_const' _ _ ball_fin.ne]
      exact ENNReal.mul_lt_top S.p_fin ball_fin
  have h3 : Integrable (Function.uncurry fun τ y => if i = k then p τ y else 0)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4)))) := by
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte]
      exact h2
    · simp only [hik, ↓reduceIte]
      exact integrable_zero _ _ _
  exact h1.add h3

omit S in
theorem shrink {F : Type*} [NormedAddCommGroup F] {c : ℝ × E3 → F} {K : Set E3} (hK : K ⊆ Metric.closedBall 0 (1 / 4))
    (h : Integrable c (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Metric.closedBall (0 : E3) (1 / 4))))) :
    Integrable c (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) :=
  h.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hK le_rfl))

/-- The drift of a fixed test is integrable in time. -/
theorem heatL_int (hab : a ≤ b) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hs : tsupport φ ⊆ Metric.closedBall 0 (1 / 4)) :
    IntervalIntegrable (fun τ => heatL (tenP (u τ) (p τ)) (u τ) φ) volume a b := by
  have h0 : Dom.space.IsTest φ := isTest_space_vec.2 hφ
  have hl := isTest_lap3 h0
  have sl : tsupport (lap3 φ) ⊆ Metric.closedBall 0 (1 / 4) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    by_contra hy'
    refine hy ?_
    have h3 : φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with x hx using image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    rw [lap3_congr h3]
    simp [lap3]
  have i1 := (JT.const hl.smooth (hl.support rfl)).pair_int hab (subset_univ _) (shrink sl S.u_cyl)
  have i2 : ∀ i k, IntervalIntegrable (fun τ => ∫ y, (inner ℝ (tenP (u τ) (p τ) y i k) (fderiv ℝ φ y (ej k) i) : ℝ)) volume a b := fun i k => by
    have hc : ContDiff ℝ ∞ fun y => fderiv ℝ φ y (ej k) i := contDiff_coord (contDiff_pd hφ.1 (ej k)) i
    have hk : HasCompactSupport fun y => fderiv ℝ φ y (ej k) i := (hφ.2.fderiv_apply ℝ (ej k)).comp_left (g := fun v : E3 => v i) rfl
    refine (JT.const hc hk).pair_int hab (subset_univ _) (shrink ?_ (S.ten_cyl i k))
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    by_contra hy'
    refine hy ?_
    have h3 : φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with x hx using image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    simp only
    rw [h3.fderiv_eq]
    simp
  have h3 : (fun τ => heatL (tenP (u τ) (p τ)) (u τ) φ) = fun τ => (∫ y, (inner ℝ (u τ y) (lap3 φ y) : ℝ))
      + ∑ i, ∑ k, ∫ y, (inner ℝ (tenP (u τ) (p τ) y i k) (fderiv ℝ φ y (ej k) i) : ℝ) := rfl
  rw [h3]
  refine i1.add ?_
  have h4 := IntervalIntegrable.sum Finset.univ fun i _ => IntervalIntegrable.sum Finset.univ fun k _ => i2 i k
  refine h4.congr fun τ _ => ?_
  simp only [Finset.sum_apply]

theorem drift_heat : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc a b)), ∀ ψ, IsSmoothCompactVec ψ → driftP (u r) (p r) ψ = heatL (tenP (u r) (p r)) (u r) ψ := by
  filter_upwards [S.slice] with r hr ψ hψ using driftP_eq_heatL hr.1.mem hr.2.2 hψ

/-- **The equation of the solution tested with a moving field.** -/
theorem moving (hab : a ≤ b) {J : Set ℝ} {K : Set E3} {ζ : ℝ × E3 → E3} (hJ : JT J K ζ) (hI : Icc a b ⊆ J) (hK : K ⊆ Metric.ball 0 (1 / 4)) :
    IntervalIntegrable (fun r => driftP (u r) (p r) fun y => ζ (r, y)) volume a b ∧
    IntervalIntegrable (fun r => ∫ y, (inner ℝ (u r y) (fderiv ℝ ζ (r, y) (1, 0)) : ℝ)) volume a b ∧
    IntervalIntegrable (fun r => ∫ y, (inner ℝ (m r y) (fderiv ℝ ζ (r, y) (1, 0)) : ℝ)) volume a b ∧
    (∫ y, (inner ℝ (u b y) (ζ (b, y)) : ℝ)) = (∫ y, (inner ℝ (u a y) (ζ (a, y)) : ℝ)) + (∫ r in a..b, driftP (u r) (p r) fun y => ζ (r, y))
      + (∫ r in a..b, ∫ y, (inner ℝ (u r y) (fderiv ℝ ζ (r, y) (1, 0)) : ℝ))
      + ((∫ y, (inner ℝ (m b y) (ζ (b, y)) : ℝ)) - ∫ r in a..b, ∫ y, (inner ℝ (m r y) (fderiv ℝ ζ (r, y) (1, 0)) : ℝ)) := by
  have hKb : K ⊆ Metric.closedBall 0 (1 / 4) := hK.trans Metric.ball_subset_closedBall
  have uc := shrink hKb S.u_cyl
  have mc := shrink hKb S.m_cyl
  have j1 := (hJ.dir (1, 0)).pair_int hab hI uc
  have j2 := (hJ.dir (1, 0)).pair_int hab hI mc
  obtain ⟨L, L', hL, e1, e2⟩ := heatL_mov' hJ hI uc fun i k => shrink hKb (S.ten_cyl i k)
  have ct : ∀ {ξ : ℝ × E3 → E3}, JT J K ξ → ∀ q ∈ Icc a b, CTest fun y => ξ (q, y) := fun hξ q hq =>
    ⟨hξ.slice (hI hq), (closure_minimal (fun y hy => by
      by_contra h
      exact hy (hξ.zero q (hI hq) y h)) hJ.compact.isClosed).trans hK⟩
  have ea : ∀ q ∈ Icc a b, ∀ φ, CTest φ → (∫ x, (inner ℝ (u q x - m q x) (φ x) : ℝ))
      = (∫ x, (inner ℝ (u a x - m a x) (φ x) : ℝ)) + ∫ r in a..q, heatL (tenP (u r) (p r)) (u r) φ := fun q hq φ hφ => by
    have ha : a ∈ Icc a b := left_mem_Icc.2 hab
    have i1 := fun (s : ℝ) (hs : s ∈ Icc a b) => integrable_inner_test' (S.u_mem s hs) hφ.1.1.continuous hφ.1.2
    have i2 := fun (s : ℝ) (hs : s ∈ Icc a b) => integrable_inner_test' (S.m_mem s hs) hφ.1.1.continuous hφ.1.2
    have h1 := S.eqn φ hφ q hq
    have h2 := S.m_zero φ hφ
    have h3 : ∫ r in a..q, driftP (u r) (p r) φ = ∫ r in a..q, heatL (tenP (u r) (p r)) (u r) φ := by
      refine intervalIntegral.integral_congr_ae ?_
      have h4 := (ae_restrict_iff' measurableSet_Icc).1 S.drift_heat
      filter_upwards [h4] with r hr hrI
      rw [uIoc_of_le hq.1] at hrI
      exact hr ⟨hrI.1.le, hrI.2.trans hq.2⟩ φ hφ.1
    simp only [inner_sub_left]
    rw [integral_sub (i1 q hq) (i2 q hq), integral_sub (i1 a ha) (i2 a ha), h1, h2, h3]
    ring
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hcK : IntegrableOn (fun y => u a y - m a y) K := by
    have h1 : MemLp (fun y => u a y - m a y) 2 ((volume : Measure E3).restrict K) := ((S.u_mem a ha).sub (S.m_mem a ha)).restrict K
    have h2 : IsFiniteMeasure ((volume : Measure E3).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hJ.compact.measure_lt_top⟩
    exact h1.integrable (by norm_num)
  have key := moving_eq hab (P := fun q q' => ∫ y, (inner ℝ (u q y - m q y) (ζ (q', y)) : ℝ))
    (P' := fun q q' => ∫ y, (inner ℝ (u q y - m q y) (fderiv ℝ ζ (q', y) (1, 0)) : ℝ)) hL
    (fun q hq => (hJ.movTest hI).hasDeriv hcK hq) ((hJ.movTest hI).contOn hcK)
    (by
      rw [ea b hb _ (ct hJ b hb)]
      congr 1
      exact intervalIntegral.integral_congr fun τ _ => (e1 τ b hb).symm)
    (fun q hq => by
      rw [ea q hq _ (ct (hJ.dir (1, 0)) q hq)]
      congr 1
      exact intervalIntegral.integral_congr fun τ _ => (e2 τ q hq).symm)
    ((S.heatL_int hab (ct hJ b hb).1 ((ct hJ b hb).2.trans Metric.ball_subset_closedBall)).congr fun τ _ => (e1 τ b hb).symm)
  obtain ⟨k1, k2, k3⟩ := key
  have hd : ∀ᵐ r, r ∈ uIoc a b → L r r = driftP (u r) (p r) fun y => ζ (r, y) := by
    have h4 := (ae_restrict_iff' measurableSet_Icc).1 S.drift_heat
    filter_upwards [h4] with r hr hrI
    rw [uIoc_of_le hab] at hrI
    have hr' : r ∈ Icc a b := ⟨hrI.1.le, hrI.2⟩
    rw [e1 r r hr', hr hr' _ (ct hJ r hr').1]
  have i3 : IntervalIntegrable (fun r => driftP (u r) (p r) fun y => ζ (r, y)) volume a b := k1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hd)
  refine ⟨i3, j1, j2, ?_⟩
  have h5 : ∀ q ∈ Icc a b, ∀ φ, CTest φ → (∫ y, (inner ℝ (u q y - m q y) (φ y) : ℝ)) = (∫ y, (inner ℝ (u q y) (φ y) : ℝ)) - ∫ y, (inner ℝ (m q y) (φ y) : ℝ) :=
    fun q hq φ hφ => by
      simp only [inner_sub_left]
      exact integral_sub (integrable_inner_test' (S.u_mem q hq) hφ.1.1.continuous hφ.1.2) (integrable_inner_test' (S.m_mem q hq) hφ.1.1.continuous hφ.1.2)
  have h6 : ∫ q in a..b, ∫ y, (inner ℝ (u q y - m q y) (fderiv ℝ ζ (q, y) (1, 0)) : ℝ)
      = (∫ r in a..b, ∫ y, (inner ℝ (u r y) (fderiv ℝ ζ (r, y) (1, 0)) : ℝ)) - ∫ r in a..b, ∫ y, (inner ℝ (m r y) (fderiv ℝ ζ (r, y) (1, 0)) : ℝ) := by
    rw [← intervalIntegral.integral_sub j1 j2]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le hab] at hq
    exact h5 q hq _ (ct (hJ.dir (1, 0)) q hq)
  rw [h6, intervalIntegral.integral_congr_ae hd, h5 b hb _ (ct hJ b hb), h5 a ha _ (ct hJ a ha), S.m_zero _ (ct hJ a ha)] at k3
  linarith

end SolP

end NoFeller.Pth
