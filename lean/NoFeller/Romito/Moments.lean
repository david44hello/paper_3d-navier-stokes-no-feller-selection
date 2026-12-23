-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsLimit.SqMake

@[expose] public section

/-!
# Fourth moments of the solution of the linear heat equation with additive noise

One coordinate solves `z' = -μ z + M'`. It is an average of the increments `M(t) - M(s)` with the weights
`exp(-μ t) δ₀ + μ exp(-μ (t - s)) ds`, and these increments have fourth moments of the size `c² (t - s)²`.
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

/-! ### The average -/

/-- The weights of the average. -/
noncomputable def avgM (μ : ℝ) (t : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-μ * t)) • Measure.dirac 0 +
    (volume.restrict (Icc (0 : ℝ) t)).withDensity fun s => ENNReal.ofReal (μ * Real.exp (-μ * (t - s)))

theorem lint_avg (μ : ℝ) (t : ℝ≥0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂avgM μ t = ENNReal.ofReal (Real.exp (-μ * t)) * g 0
      + ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (μ * Real.exp (-μ * (t - s))) * g s := by
  have hd : Measurable fun s : ℝ => ENNReal.ofReal (μ * Real.exp (-μ * (t - s))) := by fun_prop
  rw [avgM, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hg,
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  rfl

theorem lint_deriv {t : ℝ≥0} {f F : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ f s)
    (hF : ∀ s, HasDerivAt F (f s) s) :
    ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (f s) = ENNReal.ofReal (F t - F 0) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hf0)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hf.intervalIntegrable _ _)]

theorem hasDerivAt_ex (μ t s : ℝ) : HasDerivAt (fun s => Real.exp (-μ * (t - s))) (μ * Real.exp (-μ * (t - s))) s := by
  have h : HasDerivAt (fun s => -μ * (t - s)) μ s := by
    simpa using ((hasDerivAt_id s).const_sub t).const_mul (-μ)
  simpa [mul_comm] using h.exp

theorem avg_univ {μ : ℝ} (hμ : 0 < μ) (t : ℝ≥0) : avgM μ t univ = 1 := by
  have h := lint_avg μ t (g := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  simp only [mul_one] at h
  rw [h, lint_deriv (F := fun s => Real.exp (-μ * (t - s))) (by fun_prop) (fun s _ => by positivity)
    (fun s => hasDerivAt_ex μ t s), ← ENNReal.ofReal_add (Real.exp_nonneg _)]
  · simp
  · simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [t.coe_nonneg]

theorem avg_prob {μ : ℝ} (hμ : 0 < μ) (t : ℝ≥0) : IsProbabilityMeasure (avgM μ t) := ⟨avg_univ hμ t⟩

/-- The second moment of the distance. -/
theorem avg_sq {μ : ℝ} (hμ : 0 < μ) (t : ℝ≥0) :
    ∫⁻ s, ENNReal.ofReal ((t - s) ^ 2) ∂avgM μ t ≤ ENNReal.ofReal (2 / μ ^ 2) := by
  have hF : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-μ * (t - s)) * ((t - s) ^ 2 + 2 * (t - s) / μ + 2 / μ ^ 2))
      (μ * Real.exp (-μ * (t - s)) * (t - s) ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => (t : ℝ) - s) (-1) s := (hasDerivAt_id s).const_sub _
    have h2 := (hasDerivAt_ex μ t s).mul (((h1.pow 2).add ((h1.const_mul 2).div_const μ)).add_const (2 / μ ^ 2))
    refine h2.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp
    ring
  rw [lint_avg μ t (by fun_prop)]
  have e : ∀ s : ℝ, ENNReal.ofReal (μ * Real.exp (-μ * (t - s))) * ENNReal.ofReal ((t - s) ^ 2)
      = ENNReal.ofReal (μ * Real.exp (-μ * (t - s)) * (t - s) ^ 2) := fun s =>
    (ENNReal.ofReal_mul (by positivity)).symm
  simp only [e]
  have h0 : (0 : ℝ) ≤ t := t.coe_nonneg
  rw [lint_deriv (by fun_prop) (fun s _ => by positivity) hF, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have h3 : 0 ≤ Real.exp (-μ * t) * (2 * t / μ + 2 / μ ^ 2) := by positivity
  have h5 : Real.exp (-μ * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  by_cases h4 : 0 ≤ 2 / μ ^ 2 - Real.exp (-μ * t) * (t ^ 2 + 2 * t / μ + 2 / μ ^ 2)
  · have h6 : Real.exp (-μ * (t - t)) * (((t : ℝ) - t) ^ 2 + 2 * ((t : ℝ) - t) / μ + 2 / μ ^ 2)
        - Real.exp (-μ * (t - 0)) * (((t : ℝ) - 0) ^ 2 + 2 * ((t : ℝ) - 0) / μ + 2 / μ ^ 2)
        = 2 / μ ^ 2 - Real.exp (-μ * t) * (t ^ 2 + 2 * t / μ + 2 / μ ^ 2) := by simp
    rw [h6, ← ENNReal.ofReal_add (by positivity) h4]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [sub_zero]
    nlinarith
  · exfalso
    -- the primitive increases
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t) (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).differentiableAt.differentiableWithinAt) (fun s _ => by rw [(hF s).deriv]; positivity)
      ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    simp only [sub_zero, sub_self, mul_zero, Real.exp_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, one_mul] at hm
    linarith

/-- **The solution is an average of increments.** -/
theorem path_avg {μ : ℝ} (hμ : 0 < μ) {z m : ℝ≥0 → ℝ} (hz : Continuous z) (hm : Continuous m) (h0 : m 0 = 0)
    (he : ∀ t, z t = -μ * timeInt t z + m t) (t : ℝ≥0) :
    ‖z t‖ₑ ≤ ∫⁻ s, ‖m t - m s.toNNReal‖ₑ ∂avgM μ t := by
  have hz' : Continuous fun r : ℝ => z r.toNNReal := hz.comp continuous_real_toNNReal
  have hm' : Continuous fun r : ℝ => m r.toNNReal := hm.comp continuous_real_toNNReal
  set I : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..r, z x.toNNReal with hI
  have hI' : ∀ r, HasDerivAt I (z r.toNNReal) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hz'.intervalIntegrable _ _)
      (hz'.stronglyMeasurableAtFilter _ _) hz'.continuousAt
  have hIz : ∀ r ∈ Icc (0 : ℝ) t, -μ * I r + m r.toNNReal = z r.toNNReal := fun r hr => by
    rw [he, timeInt_eq_interval, Real.coe_toNNReal _ hr.1]
  have hH : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r => Real.exp (-μ * (t - r)) * (-μ * I r + m t))
      (μ * Real.exp (-μ * (t - r)) * (m t - m r.toNNReal)) r := fun r hr => by
    rw [uIcc_of_le t.coe_nonneg] at hr
    have h1 := (hasDerivAt_ex μ t r).mul (((hI' r).const_mul (-μ)).add_const (m t))
    refine h1.congr_deriv ?_
    rw [← hIz r hr]
    ring
  have hc : Continuous fun r : ℝ => μ * Real.exp (-μ * (t - r)) * (m t - m r.toNNReal) :=
    (by fun_prop : Continuous fun r : ℝ => μ * Real.exp (-μ * (t - r))).mul (continuous_const.sub hm')
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hc.intervalIntegrable _ _)
  have h3 : z t = Real.exp (-μ * t) * (m t - m (0 : ℝ).toNNReal)
      + ∫ r in Icc (0 : ℝ) t, μ * Real.exp (-μ * (t - r)) * (m t - m r.toNNReal) := by
    have h4 := hIz t ⟨t.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe] at h4
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg, h2]
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero, hI, intervalIntegral.integral_same, zero_add,
      Real.toNNReal_zero, h0]
    rw [← h4]
    ring
  rw [lint_avg μ t (g := fun s => ‖m t - m s.toNNReal‖ₑ) (continuous_const.sub hm').measurable.enorm, h3]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)))
  · rw [enorm_mul, Real.enorm_eq_ofReal (Real.exp_nonneg _)]
  · refine lintegral_congr fun r => ?_
    rw [enorm_mul, Real.enorm_eq_ofReal (by positivity)]

/-- The fourth power of a mean. -/
theorem mean_four {α : Type*} {mα : MeasurableSpace α} (ν : Measure α) [IsProbabilityMeasure ν] {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) : (∫⁻ x, g x ∂ν) ^ 4 ≤ ∫⁻ x, g x ^ 4 ∂ν := by
  have h : ∀ f : α → ℝ≥0∞, AEMeasurable f ν → (∫⁻ x, f x ∂ν) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂ν := fun f hf => by
    simpa using cs_sq ν hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  calc (∫⁻ x, g x ∂ν) ^ 4 = ((∫⁻ x, g x ∂ν) ^ 2) ^ 2 := by ring
    _ ≤ (∫⁻ x, g x ^ 2 ∂ν) ^ 2 := pow_le_pow_left₀ zero_le (h g hg) 2
    _ ≤ ∫⁻ x, (g x ^ 2) ^ 2 ∂ν := h _ (hg.pow_const 2)
    _ = _ := lintegral_congr fun x => by ring

/-! ### Versions with continuous paths -/

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A process with almost surely continuous paths has a jointly measurable version with continuous paths. -/
theorem exists_cont_mod {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) : ∃ X' : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry X') ∧
      (∀ ω, Continuous fun t => X' t ω) ∧ ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hcont : ∀ ω, Continuous fun t => if ω ∈ N then 0 else X t ω := fun ω => by
    by_cases h : ω ∈ N
    · simpa [h] using continuous_const
    · simp only [h, ite_false]
      by_contra h1
      exact h (hN h1)
  refine ⟨fun t ω => if ω ∈ N then 0 else X t ω, ?_, hcont, ?_⟩
  · exact measurable_uncurry_of_continuous_of_measurable hcont fun t => Measurable.ite hNm measurable_const (hX t)
  · filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω t
    rw [ite_eq_right hω]

/-! ### Fourth moments -/

variable {M z : ℝ≥0 → Ω → ℝ} {c μ : ℝ}

theorem incr_four [IsProbabilityMeasure P] (h : Sq ℱ P M fun _ _ => c) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫⁻ ω, ‖M t ω - M s ω‖ₑ ^ 4 ∂P ≤ 4096 * ENNReal.ofReal c ^ 2 * ENNReal.ofReal (((t : ℝ) - s) ^ 2) := by
  have h1 := (h.shift s).pt_le (t - s) le_rfl
  simp only [add_tsub_cancel_of_le hst, timeLInt_const, lintegral_const, measure_univ, mul_one] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : ENNReal.ofReal (((t : ℝ) - s) ^ 2) = ((t - s : ℝ≥0) : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.ofReal_pow (sub_nonneg.2 (by exact_mod_cast hst)), ← NNReal.coe_sub hst, ENNReal.ofReal_coe_nnreal]
  rw [h2]
  ring

/-- **The fourth moment of a coordinate.** -/
theorem coord_four [IsProbabilityMeasure P] (h : Sq ℱ P M fun _ _ => c) (hμ : 0 < μ)
    (hz : ∀ᵐ ω ∂P, (Continuous fun t => z t ω) ∧ ∀ t, z t ω = -μ * timeInt t (fun r => z r ω) + M t ω) (t : ℝ≥0) :
    ∫⁻ ω, ‖z t ω‖ₑ ^ 4 ∂P ≤ 8192 * ENNReal.ofReal c ^ 2 / ENNReal.ofReal (μ ^ 2) := by
  have := avg_prob hμ t
  obtain ⟨M', hM'm, hM'c, hM'e⟩ := exists_cont_mod (P := P) h.measurable h.cont
  have hj : Measurable fun p : Ω × ℝ => ‖M' t p.1 - M' p.2.toNNReal p.1‖ₑ ^ 4 :=
    ((((hM'm.comp (measurable_const.prodMk measurable_fst)).sub (hM'm.comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))).enorm).pow_const 4
  have h1 : ∀ᵐ ω ∂P, ‖z t ω‖ₑ ^ 4 ≤ ∫⁻ s, ‖M' t ω - M' s.toNNReal ω‖ₑ ^ 4 ∂avgM μ t := by
    filter_upwards [hz, hM'e, h.zero] with ω h2 h3 h4
    have h5 := path_avg hμ h2.1 (hM'c ω) (by rw [h3, h4]) (fun t => by rw [h3]; exact h2.2 t) t
    refine (pow_le_pow_left₀ zero_le h5 4).trans (mean_four _ ?_)
    exact (continuous_const.sub ((hM'c ω).comp continuous_real_toNNReal)).measurable.enorm.aemeasurable
  have hae : ∀ᵐ s ∂avgM μ t, s ∈ Icc (0 : ℝ) t := by
    rw [avgM, ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, ?_⟩
    · exact (ae_dirac_iff (p := fun x => x ∈ Icc (0 : ℝ) t) measurableSet_Icc).2 ⟨le_rfl, t.coe_nonneg⟩
    · exact (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Icc)
  calc ∫⁻ ω, ‖z t ω‖ₑ ^ 4 ∂P ≤ ∫⁻ ω, ∫⁻ s, ‖M' t ω - M' s.toNNReal ω‖ₑ ^ 4 ∂avgM μ t ∂P := lintegral_mono_ae h1
    _ = ∫⁻ s, ∫⁻ ω, ‖M' t ω - M' s.toNNReal ω‖ₑ ^ 4 ∂P ∂avgM μ t := lintegral_lintegral_swap hj.aemeasurable
    _ ≤ ∫⁻ s, 4096 * ENNReal.ofReal c ^ 2 * ENNReal.ofReal ((t - s) ^ 2) ∂avgM μ t := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with s hs
        have h6 := incr_four h (s := s.toNNReal) (t := t) (Real.toNNReal_le_iff_le_coe.2 hs.2)
        rw [Real.coe_toNNReal _ hs.1] at h6
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h6
        filter_upwards [hM'e] with ω h7
        rw [h7, h7]
    _ ≤ 4096 * ENNReal.ofReal c ^ 2 * ENNReal.ofReal (2 / μ ^ 2) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact avg_sq hμ t
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv]
        ring

/-! ### Sums -/

/-- Minkowski's inequality for the second moments of a countable sum. -/
theorem sum_sq {J : Type*} [Countable J] {a : J → Ω → ℝ≥0∞} (ha : ∀ i, AEMeasurable (a i) P) {b : J → ℝ≥0∞}
    (h : ∀ i, ∫⁻ ω, a i ω ^ 2 ∂P ≤ b i ^ 2) : ∫⁻ ω, (∑' i, a i ω) ^ 2 ∂P ≤ (∑' i, b i) ^ 2 := by
  have h1 : ∀ i j, ∫⁻ ω, a i ω * a j ω ∂P ≤ b i * b j := fun i j => by
    have h2 := (cs_sq P (ha i) (ha j)).trans (mul_le_mul' (h i) (h j))
    rw [← mul_pow] at h2
    exact not_lt.1 fun h3 => absurd h2 (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero h3))
  have e : ∀ x : J → ℝ≥0∞, (∑' i, x i) ^ 2 = ∑' i, ∑' j, x i * x j := fun x => by
    rw [sq, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => ENNReal.tsum_mul_left.symm
  simp only [e]
  have hm : ∀ i j, AEMeasurable (fun ω => a i ω * a j ω) P := fun i j => (ha i).mul (ha j)
  rw [lintegral_tsum fun i => AEMeasurable.tsum fun j => hm i j]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_tsum fun j => hm i j]
  exact ENNReal.tsum_le_tsum fun j => h1 i j

end NoFeller.Rom
