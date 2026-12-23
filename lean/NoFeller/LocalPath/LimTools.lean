-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Extract
import Mathlib

@[expose] public section

/-!
# Tools for the passage to the limit
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- What the compactness theorem gives, along the whole sequence. -/
structure Ext {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} (X : PSeq d d₁ κ C₁ Vv) (σ0 S0 : ℝ) (z : ℝ → E3 → E3) : Prop where
  σ_lim : Tendsto X.σ atTop (𝓝 σ0)
  S_lim : Tendsto X.S atTop (𝓝 S0)
  slice : ∀ s ∈ Icc σ0 S0, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : E3) R))
  joint : ∀ R : ℝ, 0 < R → MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo σ0 S0)).prod (volume.restrict (Metric.ball (0 : E3) R)))
  cont : ∀ η : E3 → E3, IsSmoothCompactVec η → ContinuousOn (fun s : ℝ => ∫ y, inner ℝ (z s y) (η y)) (Icc σ0 S0)
  conv : ∀ η : E3 → E3, IsSmoothCompactVec η → ∀ (s_seq : ℕ → ℝ) (s : ℝ), (∀ j, s_seq j ∈ Icc (X.σ j) (X.S j)) → Tendsto s_seq atTop (𝓝 s) →
    Tendsto (fun j => ∫ y, inner ℝ (X.z j (s_seq j) y) (η y)) atTop (𝓝 (∫ y, inner ℝ (z s y) (η y)))
  strong : ∀ R : ℝ, 0 < R → Tendsto (fun j => ∫ s in Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : E3) R,
    ‖(if s ∈ Icc (X.σ j) (X.S j) then X.z j s y else 0) - (if s ∈ Icc σ0 S0 then z s y else 0)‖ ^ 2) atTop (𝓝 0)

/-- Times of the sequence that converge to a given time of the limit. -/
theorem exists_times {a b : ℕ → ℝ} {a0 b0 s : ℝ} (hab : ∀ n, a n ≤ b n) (ha : Tendsto a atTop (𝓝 a0)) (hb : Tendsto b atTop (𝓝 b0))
    (hs : s ∈ Icc a0 b0) : ∃ t : ℕ → ℝ, (∀ n, t n ∈ Icc (a n) (b n)) ∧ Tendsto t atTop (𝓝 s) := by
  refine ⟨fun n => max (a n) (min (b n) s), fun n => ⟨le_max_left _ _, max_le (hab n) (min_le_left _ _)⟩, ?_⟩
  have hc : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
  have h1 := ha.max (hb.min hc)
  rwa [min_eq_right hs.2, max_eq_right hs.1] at h1

/-- Zero extension in time. -/
theorem ind_mem {f : ℝ → E3 → E3} {σ S : ℝ} {ν : Measure E3} [SFinite ν]
    (h : MemLp (fun p : ℝ × E3 => f p.1 p.2) 2 ((volume.restrict (Ioo σ S)).prod ν)) :
    MemLp (fun p : ℝ × E3 => if p.1 ∈ Icc σ S then f p.1 p.2 else 0) 2 ((volume.restrict (Ioo (0 : ℝ) 1)).prod ν) := by
  set A : Set (ℝ × E3) := Ioo σ S ×ˢ univ with hA
  have hAm : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have h1 : MemLp (A.indicator fun p : ℝ × E3 => f p.1 p.2) 2 ((volume.restrict (Ioo (0 : ℝ) 1)).prod ν) := by
    rw [memLp_indicator_iff_restrict hAm.nullMeasurableSet]
    refine h.mono_measure ?_
    have h2 : ((volume.restrict (Ioo (0 : ℝ) 1)).prod ν).restrict A = ((volume.restrict (Ioo (0 : ℝ) 1)).restrict (Ioo σ S)).prod ν := by
      rw [hA, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h2]
    refine Measure.prod_mono ?_ le_rfl
    rw [Measure.restrict_restrict measurableSet_Ioo]
    exact Measure.restrict_mono inter_subset_left le_rfl
  refine (memLp_congr_ae ?_).1 h1
  have h3 : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ≠ σ ∧ s ≠ S := by
    have h4 : ∀ᵐ s : ℝ, s ≠ σ ∧ s ≠ S := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton σ : volume ({σ} : Set ℝ) = 0),
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton S : volume ({S} : Set ℝ) = 0)] with s h5 h6 using ⟨h5, h6⟩
    exact ae_restrict_of_ae h4
  have h5 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod ν), p.1 ≠ σ ∧ p.1 ≠ S :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := ν)).ae h3
  filter_upwards [h5] with p hp
  by_cases hp1 : p.1 ∈ Icc σ S
  · rw [ite_eq_left hp1, indicator_of_mem (show p ∈ A from ⟨⟨lt_of_le_of_ne hp1.1 (Ne.symm hp.1), lt_of_le_of_ne hp1.2 hp.2⟩, mem_univ _⟩)]
  · rw [ite_eq_right hp1, indicator_of_notMem fun h => hp1 (Ioo_subset_Icc_self h.1)]

namespace Ext

variable {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} {X : PSeq d d₁ κ C₁ Vv} {σ0 S0 : ℝ} {z : ℝ → E3 → E3}

theorem _root_.NoFeller.Pth.PSeq.z_joint (X : PSeq d d₁ κ C₁ Vv) (hd : 0 ≤ d) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (fun p : ℝ × E3 => X.z n p.1 p.2) 2 ((volume.restrict (Ioo (X.σ n) (X.S n))).prod (volume.restrict (Metric.ball (0 : E3) R))) := by
  have mz : Measurable fun p : ℝ × E3 => X.z n p.1 p.2 := (X.P n).zR_meas _
  rw [memLp_two_iff_lintegral mz.stronglyMeasurable.aestronglyMeasurable, lintegral_prod _ (mz.enorm.pow_const 2).aemeasurable]
  calc _ ≤ ∫⁻ _s in Ioo (X.σ n) (X.S n), ENNReal.ofReal (C₁ * max R 1 ^ (2 * d)) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs => X.mass_one hd n (Ioo_subset_Icc_self hs) hR
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top

/-- The strong convergence in lower integrals. -/
theorem strong_lint (E : Ext X σ0 S0 z) (hd : 0 ≤ d) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y in Metric.ball (0 : E3) R,
      ‖(if s ∈ Icc (X.σ j) (X.S j) then X.z j s y else 0) - (if s ∈ Icc σ0 S0 then z s y else 0)‖ₑ ^ 2) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_ofReal (E.strong R hR))
  rw [ENNReal.ofReal_zero] at h1
  refine h1.congr fun j => ?_
  set ν : Measure E3 := (volume : Measure E3).restrict (Metric.ball 0 R) with hν
  have h2 : MemLp (fun p : ℝ × E3 => (if p.1 ∈ Icc (X.σ j) (X.S j) then X.z j p.1 p.2 else 0) - (if p.1 ∈ Icc σ0 S0 then z p.1 p.2 else 0)) 2
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod ν) := (ind_mem (X.z_joint hd j hR.le)).sub (ind_mem (E.joint R hR))
  have h3 := h2.integrable_norm_pow two_ne_zero
  have h4 := integral_prod _ h3
  rw [← h4, ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun p => by positivity)]
  have e1 : ∀ p : ℝ × E3, ENNReal.ofReal (‖(if p.1 ∈ Icc (X.σ j) (X.S j) then X.z j p.1 p.2 else 0) - (if p.1 ∈ Icc σ0 S0 then z p.1 p.2 else 0)‖ ^ 2)
      = ‖(if p.1 ∈ Icc (X.σ j) (X.S j) then X.z j p.1 p.2 else 0) - (if p.1 ∈ Icc σ0 S0 then z p.1 p.2 else 0)‖ₑ ^ 2 := fun p => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e1]
  exact lintegral_prod _ (h2.aestronglyMeasurable.enorm.pow_const 2)

/-- The strong convergence on a time interval inside. -/
theorem strong_in (E : Ext X σ0 S0 z) (hd : 0 ≤ d) (hσ0 : 0 ≤ σ0) (hS1 : S0 ≤ 1) {a s : ℝ} (ha : σ0 < a) (hs : s < S0) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => ∫⁻ t in Ioo a s, mss R fun y => X.z j t y - z t y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (E.strong_lint hd hR) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [E.σ_lim.eventually_lt_const ha, E.S_lim.eventually_const_lt hs] with j h1 h2
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) (lintegral_mono_set (Ioo_subset_Ioo (hσ0.trans ha.le) (hs.le.trans hS1)))
  have c1 : t ∈ Icc (X.σ j) (X.S j) := ⟨(h1.trans ht.1).le, (ht.2.trans h2).le⟩
  have c2 : t ∈ Icc σ0 S0 := ⟨(ha.trans ht.1).le, (ht.2.trans hs).le⟩
  refine le_of_eq (lintegral_congr fun y => ?_)
  rw [ite_eq_left c1, ite_eq_left c2]

end Ext

/-! ### The linear drift -/

theorem ball_cs {f : E3 → E3} {R : ℝ} (hR : 0 < R) (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : E3) R))) :
    ∫⁻ y in Metric.ball (0 : E3) R, ‖f y‖ₑ ≤ mss R f ^ (1 / 2 : ℝ) * (ENNReal.ofReal (R * √R) * v0) := by
  have h := hold2' (μ := (volume : Measure E3).restrict (Metric.ball 0 R)) (f := fun y => ‖f y‖ₑ) (g := fun _ => 1) hf.enorm
    aemeasurable_const (a := mss R f ^ (1 / 2 : ℝ)) (b := ENNReal.ofReal (R * √R) * v0) le_rfl (by
      rw [← vol_half hR]
      simp)
  simpa only [mul_one] using h

/-- The linear drift is controlled by the mean of the field on the support of the test. -/
theorem linD_le {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {z V : E3 → E3} {B : ℝ} (hB : 0 ≤ B)
    (hz : MemLp z 2 (volume.restrict (Metric.ball (0 : E3) (2 ^ m)))) (hV : AEStronglyMeasurable V (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hVb : ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V y‖ ≤ B) :
    Integrable (fun y => (inner ℝ (z y) (lap3 η y) + inner ℝ (V y) (fderiv ℝ η y (z y)) + inner ℝ (z y) (fderiv ℝ η y (V y)) : ℝ)) ∧
      ‖linD z V η‖ₑ ≤ ENNReal.ofReal (L * (1 + 2 * B)) * ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z y‖ₑ := by
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have hL := hη.L_nonneg
  have hz0 : ∀ y : E3, (2 : ℝ) ^ m < ‖y‖ → lap3 η y = 0 ∧ fderiv ℝ η y = 0 := fun y hy => by
    have h3 : η =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx using hη.supp x (le_of_lt hx)
    refine ⟨?_, by rw [h3.fderiv_eq]; simp⟩
    rw [lap3_congr h3]
    simp [lap3]
  have hDc : Continuous (fderiv ℝ η) := hη.test.1.continuous_fderiv (by simp)
  set μ : Measure E3 := volume.restrict (Metric.ball (0 : E3) (2 ^ m)) with hμ
  have mapp : ∀ {f : E3 → E3}, AEStronglyMeasurable f μ → AEStronglyMeasurable (fun x => fderiv ℝ η x (f x)) μ := fun hf => by
    have h1 : AEStronglyMeasurable (fun x => (fderiv ℝ η x, _)) μ := hDc.aestronglyMeasurable.prodMk hf
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable h1
  set f : E3 → ℝ := fun y => inner ℝ (z y) (lap3 η y) + inner ℝ (V y) (fderiv ℝ η y (z y)) + inner ℝ (z y) (fderiv ℝ η y (V y)) with hf
  have hfm : AEStronglyMeasurable f μ :=
    ((hz.aestronglyMeasurable.inner (contDiff_lapG hη.test.1).continuous.aestronglyMeasurable).add
      (hV.inner (mapp hz.aestronglyMeasurable))).add (hz.aestronglyMeasurable.inner (mapp hV))
  -- replace `V` by its values in the ball
  have hfb : ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖f y‖ ≤ L * (1 + 2 * B) * ‖z y‖ := fun y hy => by
    have h1 : ‖(inner ℝ (z y) (lap3 η y) : ℝ)‖ ≤ ‖z y‖ * L :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hη.lap y) (norm_nonneg _))
    have h2 : ‖(inner ℝ (V y) (fderiv ℝ η y (z y)) : ℝ)‖ ≤ B * (L * ‖z y‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hVb y hy) (hη.grad y _) (norm_nonneg _) hB)
    have h3 : ‖(inner ℝ (z y) (fderiv ℝ η y (V y)) : ℝ)‖ ≤ ‖z y‖ * (L * B) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hη.grad y _).trans (mul_le_mul_of_nonneg_left (hVb y hy) hL)) (norm_nonneg _))
    calc ‖f y‖ ≤ ‖z y‖ * L + B * (L * ‖z y‖) + ‖z y‖ * (L * B) :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
      _ = _ := by ring
  classical
  set g : E3 → ℝ≥0∞ := fun y => if y ∈ Metric.ball (0 : E3) (2 ^ m) then ENNReal.ofReal (L * (1 + 2 * B)) * ‖z y‖ₑ else ⊤ with hg
  have hg1 : ∫⁻ y, g y ∂μ = ENNReal.ofReal (L * (1 + 2 * B)) * ∫⁻ y, ‖z y‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
    simp only [hg]
    exact ite_eq_left hy
  have hfin : ∫⁻ y, ‖z y‖ₑ ∂μ < ⊤ := by
    have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (hz.integrable (by norm_num)).2
  have h5 := int_ball hm (f := f) (g := g) (fun y hy => by
      obtain ⟨z1, z2⟩ := hz0 y hy
      simp only [hf, z1, z2]
      simp) hfm (fun y => by
      by_cases hy : y ∈ Metric.ball (0 : E3) (2 ^ m)
      · simp only [hg]
        rw [ite_eq_left hy, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hfb y hy)
      · simp only [hg]
        rw [ite_eq_right hy]
        exact le_top) (by rw [← hμ, hg1]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨h5.1, h5.2.trans (le_of_eq hg1)⟩

/-- The derivative of a test vanishes on the sphere, too. -/
theorem TestB.fderiv_zero {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {y : E3} (hm : (2 : ℝ) ^ m ≤ ‖y‖) : fderiv ℝ η y = 0 := by
  have hcl : y ∈ closure {x : E3 | (2 : ℝ) ^ m < ‖x‖} := by
    rcases hm.lt_or_eq with h5 | h5
    · exact subset_closure h5
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • y, fun n => ?_, ?_⟩
      · change (2 : ℝ) ^ m < ‖(1 + 1 / ((n : ℝ) + 1)) • y‖
        rw [norm_smul, ← h5, Real.norm_of_nonneg (by positivity)]
        have h6 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h7 : (0 : ℝ) < 2 ^ m := by positivity
        nlinarith
      · have h6 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        have h7 := h6.smul_const y
        rwa [add_zero, one_smul] at h7
  have hcont : IsClosed {x : E3 | fderiv ℝ η x = 0} := isClosed_eq (hη.test.1.continuous_fderiv (by simp)) continuous_const
  have hsub : {x : E3 | (2 : ℝ) ^ m < ‖x‖} ⊆ {x : E3 | fderiv ℝ η x = 0} := fun x hx => by
    have h5 : η =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with x' hx' using hη.supp x' (le_of_lt hx')
    change fderiv ℝ η x = 0
    rw [h5.fderiv_eq]
    simp
  exact closure_minimal hsub hcont hcl

/-- The difference of two linear drifts. -/
theorem linD_diff {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {z z' V V' : E3 → E3} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hz : MemLp z 2 (volume.restrict (Metric.ball (0 : E3) (2 ^ m)))) (hz' : MemLp z' 2 (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hV : AEStronglyMeasurable V (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hV' : AEStronglyMeasurable V' (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hVb : ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V y‖ ≤ B) (hVb' : ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V' y‖ ≤ B)
    (hVV : ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V y - V' y‖ ≤ δ) :
    ‖linD z V η - linD z' V' η‖ₑ ≤ ENNReal.ofReal (L * (1 + 2 * B)) * (∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z y - z' y‖ₑ)
      + ENNReal.ofReal (2 * L * δ) * ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z' y‖ₑ := by
  obtain ⟨i1, _⟩ := linD_le hη hB hz hV hVb
  obtain ⟨i2, _⟩ := linD_le hη hB hz' hV' hVb'
  obtain ⟨i3, b3⟩ := linD_le hη (z := fun y => z y - z' y) hB (hz.sub hz') hV hVb
  obtain ⟨i4, b4⟩ := linD_le hη hB hz' hV hVb
  obtain ⟨i5, _⟩ := linD_le hη (V := fun y => V y - V' y) hδ hz' (hV.sub hV') hVV
  -- the pure `V` part
  have hL := hη.L_nonneg
  have e1 : linD z V η - linD z' V' η = linD (fun y => z y - z' y) V η + (linD z' V η - linD z' V' η) := by
    have e2 : linD (fun y => z y - z' y) V η = linD z V η - linD z' V η := by
      rw [linD, linD, linD, ← integral_sub i1 i4]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [inner_sub_left, map_sub, inner_sub_right]
      ring
    rw [e2]
    ring
  have b5 : ‖linD z' V η - linD z' V' η‖ₑ ≤ ENNReal.ofReal (2 * L * δ) * ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z' y‖ₑ := by
    rw [linD, linD, ← integral_sub i4 i2]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Metric.ball (0 : E3) (2 ^ m)
    · rw [indicator_of_mem hy, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e3 : (inner ℝ (z' y) (lap3 η y) + inner ℝ (V y) (fderiv ℝ η y (z' y)) + inner ℝ (z' y) (fderiv ℝ η y (V y)))
          - (inner ℝ (z' y) (lap3 η y) + inner ℝ (V' y) (fderiv ℝ η y (z' y)) + inner ℝ (z' y) (fderiv ℝ η y (V' y)))
          = (inner ℝ (V y - V' y) (fderiv ℝ η y (z' y)) + inner ℝ (z' y) (fderiv ℝ η y (V y - V' y)) : ℝ) := by
        simp only [inner_sub_left, map_sub, inner_sub_right]
        ring
      rw [e3]
      have h2 : ‖(inner ℝ (V y - V' y) (fderiv ℝ η y (z' y)) : ℝ)‖ ≤ δ * (L * ‖z' y‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul (hVV y hy) (hη.grad y _) (norm_nonneg _) hδ)
      have h3 : ‖(inner ℝ (z' y) (fderiv ℝ η y (V y - V' y)) : ℝ)‖ ≤ ‖z' y‖ * (L * δ) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hη.grad y _).trans (mul_le_mul_of_nonneg_left (hVV y hy) hL)) (norm_nonneg _))
      refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans (le_of_eq ?_))
      ring
    · have hm : (2 : ℝ) ^ m ≤ ‖y‖ := by simpa using hy
      have h1 : fderiv ℝ η y = 0 := hη.fderiv_zero hm
      rw [indicator_of_notMem hy, h1]
      simp
  rw [e1]
  exact (enorm_add_le _ _).trans (add_le_add b3 b5)

end NoFeller.Pth
