-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PointId
import Mathlib

@[expose] public section

/-!
# The equation of the solution near the center, tested with a field that moves in time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem MovPair.congr {a b : ℝ} {L L' M M' : ℝ → ℝ → ℝ} (h : MovPair a b L L')
    (h1 : ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Icc a b)), ∀ q ∈ Icc a b, M τ q = L τ q ∧ M' τ q = L' τ q)
    (hm : AEStronglyMeasurable (Function.uncurry M') (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc a b)))) :
    MovPair a b M M' where
  deriv := by
    filter_upwards [h.deriv, h1] with τ h2 h3 q hq
    rw [(h3 q hq).2]
    exact (h2 q hq).congr_of_mem (fun q hq => (h3 q hq).1) hq
  cont := by
    filter_upwards [h.cont, h1] with τ h2 h3 using h2.congr fun q hq => (h3 q hq).2
  int := by
    refine h.int.congr ?_
    have h4 : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc a b))), ∀ q ∈ Icc a b, M p.1 q = L p.1 q ∧ M' p.1 q = L' p.1 q :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have h5 : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc a b))), p.2 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h4, h5] with p h6 h7 using ((h6 p.2 h7).2).symm

/-- The pairing of a measurable family of fields with a joint test is integrable in time. -/
theorem JT.pair_int [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J) {c : ℝ → E3 → W}
    (hc : Integrable (Function.uncurry c) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K))) :
    IntervalIntegrable (fun τ => ∫ y, (inner ℝ (c τ y) (Z (τ, y)) : ℝ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hKm := h.compact.measurableSet
  have hZc : ContinuousOn Z (Icc a b ×ˢ K) := h.smooth.continuousOn.mono (prod_mono hJ (subset_univ _))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod h.compact).exists_bound_of_continuousOn hZc
  have hZm : AEStronglyMeasurable Z (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hZc.aestronglyMeasurable (measurableSet_Icc.prod hKm)
  have hin : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)), p ∈ Icc a b ×ˢ K := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod hKm)
  have h1 : Integrable (fun p : ℝ × E3 => (inner ℝ (c p.1 p.2) (Z p) : ℝ)) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) := by
    refine Integrable.mono' (hc.norm.mul_const M) (hc.aestronglyMeasurable.inner hZm) ?_
    filter_upwards [hin] with p hp
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _))
  refine (h1.integral_prod_left).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [h.zero τ (hJ hτ) y hy, inner_zero_right]

/-- A fixed test as a joint test. -/
theorem JT.const {φ : E3 → W} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) : JT univ (tsupport φ) fun p => φ p.2 where
  isOpen := isOpen_univ
  compact := h2
  smooth := (h1.comp contDiff_snd).contDiffOn
  zero := fun _ _ _ hy => image_eq_zero_of_notMem_tsupport hy

/-- The tensor `u ⊗ u + p`. -/
noncomputable def tenP (u : E3 → E3) (p : E3 → ℝ) (y : E3) (i k : Fin 3) : ℝ := u y i * u y k + if i = k then p y else 0

theorem driftP_eq_heatL {u : E3 → E3} {p : E3 → ℝ} (hu : MemLp u 2 (volume : Measure E3)) (hp : MemLp p 2 (volume : Measure E3)) {ψ : E3 → E3}
    (hψ : IsSmoothCompactVec ψ) : driftP u p ψ = heatL (tenP u p) u ψ := by
  have h0 : Dom.space.IsTest ψ := isTest_space_vec.2 hψ
  have i1 : Integrable fun x => (inner ℝ (u x) (lap3 ψ x) : ℝ) := int_inner hu ((isTest_lap3 h0).memLp 2)
  have hc : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ ψ x (ej k) i) ∧ HasCompactSupport fun x => fderiv ℝ ψ x (ej k) i := fun i k =>
    ⟨(contDiff_coord (contDiff_pd hψ.1 (ej k)) i).continuous, (hψ.2.fderiv_apply ℝ (ej k)).comp_left (g := fun v : E3 => v i) rfl⟩
  have i2 : ∀ i k, Integrable fun x => (inner ℝ (tenP u p x i k) (fderiv ℝ ψ x (ej k) i) : ℝ) := fun i k => by
    have h1 : Integrable fun x => u x i * (fderiv ℝ ψ x (ej k) i • u x k) := mul_int (coord_mem hu i) (cs_smul (coord_mem hu k) (hc i k).1 (hc i k).2)
    have h2 : Integrable fun x => (if i = k then p x else 0) * fderiv ℝ ψ x (ej k) i := by
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte]
        exact mul_int hp ((hc k k).1.memLp_of_hasCompactSupport (hc k k).2)
      · simp only [hik, ↓reduceIte, zero_mul]
        exact integrable_zero _ _ _
    refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, tenP, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  rw [driftP, heatL]
  have e1 : ∑ i, ∑ k, ∫ y, (inner ℝ (tenP u p y i k) (fderiv ℝ ψ y (ej k) i) : ℝ) = ∫ y, ∑ i, ∑ k, (inner ℝ (tenP u p y i k) (fderiv ℝ ψ y (ej k) i) : ℝ) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => i2 i k).symm
  rw [e1, ← integral_add i1 (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [clm_eq_sum (fderiv ℝ ψ x) (u x), div3_pdv]
  simp only [pdv, tenP, inn3, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- The two sides of the equation for a moving test, for times in `J`. -/
theorem heatL_mov' {J : Set ℝ} {a b : ℝ} {K : Set E3} {ζ : ℝ × E3 → E3} (hJ : JT J K ζ) (hab : Icc a b ⊆ J) {G : ℝ → E3 → Fin 3 → Fin 3 → ℝ}
    {z : ℝ → E3 → E3} (hz : Integrable (Function.uncurry z) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)))
    (hG : ∀ i k, Integrable (Function.uncurry fun τ y => G τ y i k) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K))) :
    ∃ L L' : ℝ → ℝ → ℝ, MovPair a b L L' ∧ (∀ τ, ∀ q ∈ Icc a b, L τ q = heatL (G τ) (z τ) fun y => ζ (q, y)) ∧
      ∀ τ, ∀ q ∈ Icc a b, L' τ q = heatL (G τ) (z τ) fun y => fderiv ℝ ζ (q, y) (1, 0) := by
  have h1 := (hJ.lapJ.movTest hab).pair hz
  have h2 := fun i k => (((hJ.dir (0, ej k)).coord i).movTest hab).pair (hG i k)
  have h3 := h1.add (MovPair.sum Finset.univ fun i _ => MovPair.sum Finset.univ fun k _ => h2 i k)
  refine ⟨_, _, h3, fun τ q hq => ?_, fun τ q hq => ?_⟩
  · have hu := hab hq
    rw [heatL]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← hJ.lapJ_slice hu y]
      rfl
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hJ.fderiv_slice hu y]
  · have hu := hab hq
    rw [heatL]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hJ.lapJ_time hu y, ← (hJ.dir (1, 0)).lapJ_slice hu y]
      rfl
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      have h4 : fderiv ℝ (fun p => fderiv ℝ ζ p (0, ej k) i) (q, y) (1, 0)
          = fderiv ℝ (fun p => fderiv ℝ ζ p (0, ej k)) (q, y) (1, 0) i := by
        have := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp (q, y) ((hJ.dir (0, ej k)).diffAt hu y).hasFDerivAt).fderiv
        exact congrArg (fun L : ℝ × E3 →L[ℝ] ℝ => L (1, 0)) this
      rw [h4, hJ.comm hu y, (hJ.dir (1, 0)).fderiv_slice hu y]

/-- A solution near the center on the time interval `[a, b]`: the velocity `u` with gradient `gu`, the pressure `p` and the
driving path `m`. -/
structure SolP (a b : ℝ) (u m : ℝ → E3 → E3) (gu : ℝ → Fin 3 → E3 → E3) (p : ℝ → E3 → ℝ) : Prop where
  u_meas : Measurable (Function.uncurry u)
  m_meas : Measurable (Function.uncurry m)
  g_meas : ∀ j, Measurable fun q : ℝ × E3 => gu q.1 j q.2
  p_meas : Measurable (Function.uncurry p)
  u_mem : ∀ s ∈ Icc a b, MemLp (u s) 2 (volume : Measure E3)
  m_mem : ∀ s ∈ Icc a b, MemLp (m s) 2 (volume : Measure E3)
  u_bd : ∃ B : ℝ, ∀ s ∈ Icc a b, ∫⁻ x, ‖u s x‖ₑ ^ 2 ≤ ENNReal.ofReal B
  m_bd : ∃ B : ℝ, ∀ s ∈ Icc a b, ∫⁻ x, ‖m s x‖ₑ ^ 2 ≤ ENNReal.ofReal B
  slice : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc a b)), Fld (u s) (gu s) ∧ ∫⁻ x, ‖u s x‖ₑ ^ 4 < ⊤ ∧ MemLp (p s) 2 (volume : Measure E3)
  g_fin : ∫⁻ s in Icc a b, ∑ j, ∫⁻ x, ‖gu s j x‖ₑ ^ 2 < ⊤
  four_fin : ∫⁻ s in Icc a b, (∫⁻ x, ‖u s x‖ₑ ^ 4) ^ (1 / 2 : ℝ) < ⊤
  p_fin : ∫⁻ s in Icc a b, (∫⁻ x, ‖p s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) < ⊤
  m_zero : ∀ φ, CTest φ → ∫ x, (inner ℝ (m a x) (φ x) : ℝ) = 0
  eqn : ∀ φ, CTest φ → ∀ s ∈ Icc a b, ∫ x, inner ℝ (u s x) (φ x)
    = (∫ x, inner ℝ (u a x) (φ x)) + (∫ r in a..s, driftP (u r) (p r) φ) + ∫ x, inner ℝ (m s x) (φ x)

end NoFeller.Pth
