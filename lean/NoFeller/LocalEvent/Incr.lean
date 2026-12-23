-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.SqMart

@[expose] public section

/-!
# Increments of continuous local martingales with integrable bracket
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem sq_eq_eLpNorm {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) :
    ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = eLpNorm g 2 P ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hg, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

theorem memLp_of_sq {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) (h : ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P < ⊤) :
    MemLp g 2 P := by
  rw [sq_eq_eLpNorm hg] at h
  exact lt_top_iff_ne_top.2 fun h1 => by simp [h1] at h

theorem sq_eq_integral {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]

/-- Increments of a square integrable martingale are orthogonal to the past. -/
theorem mart_orth [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : MemLp (Y t) 2 P) (hs : MemLp (Y s) 2 P) {g : Ω → ℝ} (hg : Measurable[ℱ s] g)
    (hg2 : MemLp g 2 P) : ∫ ω, g ω * (Y t ω - Y s ω) ∂P = 0 := by
  have h1 : Integrable (g * (Y t - Y s)) P := hg2.integrable_mul (ht.sub hs)
  have h2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hg.stronglyMeasurable h1
    ((hY.integrable t).sub (hY.integrable s))
  have h3 : P[Y t - Y s | ℱ s] =ᵐ[P] 0 := by
    have h4 := condExp_sub (hY.integrable t) (hY.integrable s) (ℱ s)
    filter_upwards [h4, hY.condExp_ae_eq hst, hY.condExp_ae_eq (le_refl s)] with ω h5 h6 h7
    rw [h5, Pi.sub_apply, h6, h7, sub_self]; rfl
  calc ∫ ω, g ω * (Y t ω - Y s ω) ∂P = ∫ ω, (P[g * (Y t - Y s) | ℱ s]) ω ∂P :=
        (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, h3] with ω h5 h6
        rw [h5, Pi.mul_apply, h6]; simp
    _ = 0 := by simp

theorem mart_incr [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : MemLp (Y t) 2 P) (hs : MemLp (Y s) 2 P) :
    ∫⁻ ω, ‖Y t ω - Y s ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖Y s ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖Y t ω‖ₑ ^ 2 ∂P := by
  have h1 := mart_orth hY hst ht hs ((hY.1 s).measurable) hs
  have hd : MemLp (fun ω => Y t ω - Y s ω) 2 P := ht.sub hs
  rw [sq_eq_integral hd, sq_eq_integral hs, sq_eq_integral ht, ← ENNReal.ofReal_add
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),
    ← integral_add hd.integrable_sq hs.integrable_sq]
  congr 1
  have h2 : Integrable (fun ω => Y s ω * (Y t ω - Y s ω)) P := hs.integrable_mul hd
  have h3 : ∫ ω, Y t ω ^ 2 ∂P = ∫ ω, ((Y t ω - Y s ω) ^ 2 + Y s ω ^ 2 + 2 * (Y s ω * (Y t ω - Y s ω))) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h4 : ∫ ω, ((Y t ω - Y s ω) ^ 2 + Y s ω ^ 2 + 2 * (Y s ω * (Y t ω - Y s ω))) ∂P
      = ∫ ω, ((Y t ω - Y s ω) ^ 2 + Y s ω ^ 2) ∂P + ∫ ω, 2 * (Y s ω * (Y t ω - Y s ω)) ∂P :=
    integral_add (hd.integrable_sq.add hs.integrable_sq) (h2.const_mul 2)
  rw [h3, h4, integral_const_mul, h1]
  ring

variable {N f : ℝ≥0 → Ω → ℝ}

/-- A continuous local martingale with integrable bracket is a martingale, after a change on a null
set. -/
theorem exists_mart_version [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) :
    ∃ Y, Martingale Y ℱ P ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω := by
  obtain ⟨σ, hσ, hM⟩ := hN.2
  have hb : ∀ n t, ∫⁻ ω, ‖loc (σ n) N t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, timeLInt (t + 1) (fun r => ENNReal.ofReal (f r ω)) ∂P := by
    intro n t
    have hst : IsStoppingTime ℱ
        fun ω => (((min (t : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) := by
      simp only [coe_untopA_min]
      exact (isStoppingTime_const ℱ t).min (hσ.isStoppingTime n)
    refine le_trans (lintegral_mono fun ω => ?_) (second_moment_at_stop h0 hN hB hf0 hfm (hfi (t + 1)) hst
      fun ω => untopA_min_le _ _)
    rcases loc_cases (σ n) N t ω with h1 | h1
    · simp [h1]
    · rw [h1]
  refine ⟨_, mart_limit hM (fun t => hfi (t + 1)) hb (Z := N) fun t => ?_, ?_⟩
  · filter_upwards [hσ.tendsto_top] with ω hω
    exact tendsto_const_nhds.congr' ((loc_tendsto hω N t).mono fun n hn => hn.symm)
  · filter_upwards [hσ.tendsto_top] with ω hω t
    rw [limsup_congr (loc_tendsto hω N t), limsup_const]

/-- The mean of the bracket is at most the second moment. -/
theorem bracket_le [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y ℱ P) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) (s : ℝ≥0) :
    ∫⁻ ω, timeLInt s (fun r => ENNReal.ofReal (f r ω)) ∂P ≤ ∫⁻ ω, ‖Y s ω‖ₑ ^ 2 ∂P := by
  have hB' := hB
  obtain ⟨-, σ, hσ, hM⟩ := hB
  have hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := by
    filter_upwards [hN.1, hYe] with ω h1 h2
    simpa only [h2] using h1
  have hgm : Measurable (Function.uncurry fun r ω => ENNReal.ofReal (f r ω)) := hfm.ennreal_ofReal
  set q : ℕ → Ω → ℝ≥0 := fun n ω => (min (s : WithTop ℝ≥0) (σ n ω)).untopA with hq
  have hqs : ∀ n ω, q n ω ≤ s := fun n ω => untopA_min_le _ _
  have hqo : ∀ n, IsOpt ℱ (q n) := fun n t => by
    have hst : IsStoppingTime ℱ fun ω => ((q n ω : ℝ≥0) : WithTop ℝ≥0) := by
      simp only [hq, coe_untopA_min]
      exact (isStoppingTime_const ℱ s).min (hσ.isStoppingTime n)
    simpa only [WithTop.coe_lt_coe] using hst.measurableSet_lt t
  set a : ℕ → Ω → ℝ≥0∞ := fun n ω => {ω | ⊥ < σ n ω}.indicator
    (fun ω => timeLInt (q n ω) fun r => ENNReal.ofReal (f r ω)) ω with ha
  have ham : ∀ n, AEMeasurable (a n) P := fun n =>
    ((measurable_timeLInt_at hgm (hqo n).measurable).indicator
      (by
        have h1 := (hσ.isStoppingTime n).measurableSet_le ⊥
        have h2 : {ω | ⊥ < σ n ω} = {ω | σ n ω ≤ ((⊥ : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
          ext ω
          simp only [mem_ofPred_eq, mem_compl_iff, not_le]
          rfl
        rw [h2]
        exact (ℱ.le _ _ h1).compl)).aemeasurable
  have hfin : ∀ᵐ ω ∂P, timeLInt s (fun r => ENNReal.ofReal (f r ω)) < ⊤ :=
    ae_lt_top (measurable_timeLInt hfm s) (hfi s).ne
  have hYs : MemLp (Y s) 2 P := by
    refine memLp_of_sq (hY.integrable s).1 (lt_of_le_of_lt (le_of_eq ?_)
      ((second_moment_le h0 hN hB' hf0 hfm hfi s).trans_lt (hfi s)))
    refine lintegral_congr_ae ?_
    filter_upwards [hYe] with ω hω
    rw [hω s]
  have key : ∀ n, ∫⁻ ω, a n ω ∂P ≤ ∫⁻ ω, ‖Y s ω‖ₑ ^ 2 ∂P := by
    intro n
    have h1 := mart_sample (hM n) (isStoppingTime_const ℱ s) (fun _ => le_rfl)
      ((countable_singleton s).mono (range_subset_iff.2 fun _ => mem_singleton s))
    have h2 : ∫ ω, loc (σ n) (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) s ω ∂P = 0 := by
      refine h1.2.trans (integral_eq_zero_of_ae ?_)
      filter_upwards [h0] with ω hω
      exact loc_zero _ _ _ (by simp [hω, timeInt_zero])
    have h3 := sq_opt_le hY hYc (hqo n) (hqs n)
    refine le_trans ?_ h3
    have hYq : MemLp (fun ω => Y (q n ω) ω) 2 P := memLp_of_sq
      (mart_sample_opt hY hYc (hqo n) (hqs n)).1.1 (h3.trans_lt (by
        rw [sq_eq_eLpNorm hYs.aestronglyMeasurable]; exact ENNReal.pow_lt_top hYs))
    have hsum : Integrable (fun ω => Y (q n ω) ω ^ 2
        - loc (σ n) (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) s ω) P := hYq.integrable_sq.sub h1.1
    have h4 : ∀ᵐ ω ∂P, a n ω ≤ ENNReal.ofReal (Y (q n ω) ω ^ 2
        - loc (σ n) (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) s ω) := by
      filter_upwards [hYe, hfin] with ω h5 h6
      by_cases h7 : ω ∈ {ω | ⊥ < σ n ω}
      · have h8 : loc (σ n) (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) s ω
            = N (q n ω) ω ^ 2 - timeInt (q n ω) fun r => f r ω := by
          unfold loc stoppedProcess
          exact indicator_of_mem h7 _
        have h9 : timeLInt (q n ω) (fun r => ENNReal.ofReal (f r ω)) ≠ ⊤ :=
          ne_top_of_le_ne_top h6.ne (timeLInt_mono_time (hqs n ω))
        rw [h8, h5, ha, sub_sub_cancel, timeInt_eq_toReal hf0 hfm, ENNReal.ofReal_toReal h9]
        simp only [indicator_of_mem h7, le_refl]
      · rw [ha]
        simp only [indicator_of_notMem h7]
        exact zero_le
    have h10 : 0 ≤ᵐ[P] fun ω => Y (q n ω) ω ^ 2
        - loc (σ n) (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) s ω := by
      filter_upwards [hYe] with ω h5
      rcases loc_cases (σ n) (fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω) s ω with h7 | h7
      · simp only [Pi.zero_apply, h7, sub_zero]; positivity
      · simp only [Pi.zero_apply, h7, h5]
        have := timeInt_nonneg hf0 (q n ω) ω
        simp only [hq] at this ⊢
        linarith
    refine (lintegral_mono_ae h4).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hsum h10, integral_sub hYq.integrable_sq h1.1, h2, sub_zero,
      sq_eq_integral hYq]
  calc ∫⁻ ω, timeLInt s (fun r => ENNReal.ofReal (f r ω)) ∂P
      ≤ ∫⁻ ω, liminf (fun n => a n ω) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hσ.tendsto_top] with ω hω
        have h1 : ∀ᶠ n in atTop, a n ω = timeLInt s fun r => ENNReal.ofReal (f r ω) := by
          filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top s))] with n hn
          have h2 : ω ∈ {ω | ⊥ < σ n ω} := bot_le.trans_lt hn
          have h3 : q n ω = s := by
            simp only [hq, min_eq_left hn.le]
            rfl
          simp only [ha, indicator_of_mem h2, h3]
        rw [liminf_congr h1, liminf_const]
    _ ≤ liminf (fun n => ∫⁻ ω, a n ω ∂P) atTop := lintegral_liminf_le' ham
    _ ≤ _ := (liminf_le_liminf (Eventually.of_forall key)).trans (by simp)

/-- **Second moments of increments.** -/
theorem incr_le [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤) {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y ℱ P) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫⁻ ω, ‖Y t ω - Y s ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (∫⁻ r in Ioc (s : ℝ) t, ENNReal.ofReal (f r.toNNReal ω)) ∂P := by
  have h1 : ∀ t, ∫⁻ ω, ‖Y t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, timeLInt t (fun r => ENNReal.ofReal (f r ω)) ∂P := by
    intro t
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (second_moment_le h0 hN hB hf0 hfm hfi t)
    filter_upwards [hYe] with ω hω
    rw [hω t]
  have h2 : ∀ t, MemLp (Y t) 2 P := fun t => memLp_of_sq (hY.integrable t).1 ((h1 t).trans_lt (hfi t))
  have h3 := mart_incr hY hst (h2 t) (h2 s)
  have h4 : ∀ ω, timeLInt t (fun r => ENNReal.ofReal (f r ω)) = timeLInt s (fun r => ENNReal.ofReal (f r ω))
      + ∫⁻ r in Ioc (s : ℝ) t, ENNReal.ofReal (f r.toNNReal ω) := by
    intro ω
    unfold timeLInt
    rw [← lintegral_union measurableSet_Ioc, Icc_union_Ioc_eq_Icc s.coe_nonneg (by exact_mod_cast hst)]
    exact Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  have h5 : ∫⁻ ω, ‖Y s ω‖ₑ ^ 2 ∂P ≠ ⊤ := ((h1 s).trans_lt (hfi s)).ne
  refine (ENNReal.add_le_add_iff_right h5).1 ?_
  rw [h3]
  refine (h1 t).trans ?_
  simp only [h4]
  rw [lintegral_add_left (measurable_timeLInt hfm s), add_comm]
  exact add_le_add le_rfl (bracket_le h0 hN hB hf0 hfm hfi hY hYe s)

end NoFeller.Evt
