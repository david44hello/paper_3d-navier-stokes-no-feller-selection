-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.SqMart

@[expose] public section

/-!
# From continuous local martingales to square integrable martingales, and Brownian motion
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {N f Y : ℝ≥0 → Ω → ℝ}

/-- A continuous local martingale that is dominated on bounded time intervals is a martingale. -/
theorem loc_mart [IsProbabilityMeasure P] {X X' : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMart ℱ P X)
    (hm : ∀ t, Measurable[ℱ t] (X' t)) (he : ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω)
    (hd : ∀ T : ℝ≥0, ∃ K : Ω → ℝ, Integrable K P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, |X t ω| ≤ K ω) :
    Martingale X' ℱ P := by
  obtain ⟨-, σ, hσ, hM⟩ := hX
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => loc (σ n) X t ω) atTop (𝓝 (X' t ω)) := fun t => by
    filter_upwards [hσ.tendsto_top, he] with ω h1 h2
    rw [h2 t]
    exact tendsto_const_nhds.congr' ((loc_tendsto h1 X t).mono fun n hn => hn.symm)
  have hbd : ∀ (t : ℝ≥0) (K : Ω → ℝ), (∀ᵐ ω ∂P, ∀ s ≤ t, |X s ω| ≤ K ω) → ∀ n, ∀ᵐ ω ∂P,
      ‖loc (σ n) X t ω‖ ≤ K ω := fun t K hK n => by
    filter_upwards [hK] with ω hω
    rw [Real.norm_eq_abs]
    rcases loc_cases (σ n) X t ω with h | h
    · rw [h, abs_zero]; exact (abs_nonneg _).trans (hω 0 zero_le)
    · rw [h]; exact hω _ (untopA_min_le _ _)
  have hXm : ∀ t, AEStronglyMeasurable (X' t) P := fun t =>
    ((hm t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
  have hi : ∀ t, Integrable (X' t) P := fun t => by
    obtain ⟨K, hK, hK'⟩ := hd t
    refine hK.mono' (hXm t) ?_
    filter_upwards [he, hK'] with ω h1 h2
    rw [h1 t]; exact h2 t le_rfl
  have hset : ∀ t (S : Set Ω), Tendsto (fun n => ∫ ω in S, loc (σ n) X t ω ∂P) atTop
      (𝓝 (∫ ω in S, X' t ω ∂P)) := fun t S => by
    obtain ⟨K, hK, hK'⟩ := hd t
    exact tendsto_integral_of_dominated_convergence K (fun n => ((hM n).integrable t).1.restrict)
      hK.integrableOn (fun n => ae_restrict_of_ae (hbd t K hK' n)) (ae_restrict_of_ae (hlim t))
  refine ⟨fun t => (hm t).stronglyMeasurable, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t) (fun S _ _ => (hi s).integrableOn)
    (fun S hS _ => ?_) (hm s).stronglyMeasurable.aestronglyMeasurable
  refine tendsto_nhds_unique (hset s S) ((hset t S).congr fun n => ?_)
  exact ((hM n).setIntegral_eq hst hS).symm

theorem memLp_max [IsProbabilityMeasure P] (hfm : Measurable (Function.uncurry f))
    (hN : IsContLocalMart ℱ P N) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω)
    (hfin : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P < ⊤)
    (hYm : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) (T : ℝ≥0) :
    ∫⁻ ω, runMax Y T ω ^ 4 ∂P < ⊤ := by
  have h1 : ∫⁻ ω, (timeLInt T fun r => ENNReal.ofReal (f r ω)) ^ 2 ∂P < ⊤ :=
    (bracket_sq_le hfm T).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hfin T))
  exact (four_moment hN h0 hB hf0 hfm hYm hYe h1).trans_lt (ENNReal.mul_lt_top (by simp) h1)

/-- **Local martingales with a square integrable bracket density are in the class.** -/
theorem exists_sq [IsProbabilityMeasure P] (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hN : IsContLocalMart ℱ P N)
    (hB : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => f r ω)
    (hf0 : ∀ r ω, 0 ≤ f r ω) (hfp : IsProgressive ℱ f)
    (hfin : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω) ^ 2) ∂P < ⊤) :
    ∃ Y, Sq ℱ P Y f ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω := by
  have hfm : Measurable (Function.uncurry f) := prog_measurable hfp
  obtain ⟨Y, hYm, hYe⟩ := exists_adapted hN
  have hYm' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le t) le_rfl
  have hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := by
    filter_upwards [hYe, hN.1] with ω h1 h2
    simpa only [h1] using h2
  have h4 : ∀ T, ∫⁻ ω, runMax Y T ω ^ 4 ∂P < ⊤ := memLp_max hfm hN h0 hB hf0 hfin hYm hYe
  have h2 : ∀ T, ∫⁻ ω, runMax Y T ω ^ 2 ∂P < ⊤ := fun T =>
    (lintegral_sq_le_of_four le_rfl).trans_lt (ENNReal.add_lt_top.2 ⟨by simp, h4 T⟩)
  have h1 : ∀ T, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f r ω)) ∂P < ⊤ := fun T => by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (((lintegral_add_left measurable_const _).trans_lt
      (ENNReal.add_lt_top.2 ⟨(by simp : ∫⁻ _ : Ω, 1 ∂P < ⊤), (bracket_sq_le hfm T).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (hfin T))⟩)))
    rcases le_total (timeLInt T fun r => ENNReal.ofReal (f r ω)) 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have hK : ∀ T, Integrable (fun ω => (runMax Y T ω ^ 2).toReal) P := fun T =>
    integrable_toReal_of_lintegral_ne_top ((measurable_runMax hYm' T).pow_const 2).aemeasurable (h2 T).ne
  have hbd : ∀ T, ∀ᵐ ω ∂P, ∀ t ≤ T, N t ω ^ 2 ≤ (runMax Y T ω ^ 2).toReal := fun T => by
    filter_upwards [hYe, hYc, ae_lt_top ((measurable_runMax hYm' T).pow_const 2) (h2 T).ne] with ω h1 h2 h3 t ht
    have h4 : ‖Y t ω‖ₑ ^ 2 ≤ runMax Y T ω ^ 2 := by gcongr; exact le_runMax h2 ht
    have h5 := ENNReal.toReal_mono h3.ne h4
    rwa [h1 t, ENNReal.toReal_pow, toReal_enorm, Real.norm_eq_abs, sq_abs] at h5
  refine ⟨Y, ⟨?_, hYc, ?_, hf0, hfp, ?_, hfin⟩, hYe⟩
  · refine loc_mart hN hYm hYe fun T => ⟨fun ω => 1 + (runMax Y T ω ^ 2).toReal,
      (integrable_const _).add (hK T), ?_⟩
    filter_upwards [hbd T] with ω hω t ht
    have := hω t ht
    rw [← sq_abs] at this
    nlinarith [sq_nonneg (|N t ω| - 1), abs_nonneg (N t ω)]
  · filter_upwards [hYe, h0] with ω h1 h2; rw [h1, h2]
  · have hA : ∀ T, Integrable (fun ω => (timeLInt T fun r => ENNReal.ofReal (f r ω)).toReal) P := fun T =>
      integrable_toReal_of_lintegral_ne_top (measurable_timeLInt hfm T).aemeasurable (h1 T).ne
    refine loc_mart hB (fun t => ((hYm t).pow_const 2).sub (adapted_timeInt hf0 hfp t))
      (hYe.mono fun ω h t => by rw [h t]) fun T => ⟨fun ω => (runMax Y T ω ^ 2).toReal
        + (timeLInt T fun r => ENNReal.ofReal (f r ω)).toReal, (hK T).add (hA T), ?_⟩
    filter_upwards [hbd T, fin_ae hfm hfin] with ω h2 h3 t ht
    have h5 := h2 t ht
    have h6 : 0 ≤ timeInt t (fun r => f r ω) := timeInt_nonneg hf0 t ω
    have h7 : timeInt t (fun r => f r ω) ≤ (timeLInt T fun r => ENNReal.ofReal (f r ω)).toReal := by
      rw [timeInt_eq_toReal hf0 hfm]
      exact ENNReal.toReal_mono (h3 T).ne (timeLInt_mono_time ht)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (N t ω)]

/-! ### Brownian motion -/

theorem brownian_zero {ι : Type} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsCylBrownian ℱ P W) (k : ι) :
    ∀ᵐ ω ∂P, W k 0 ω = 0 := (hW.brownian k).eval_zero_ae_eq_zero

theorem brownian_incr {ι : Type} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsCylBrownian ℱ P W) (k : ι) {s t : ℝ≥0}
    (hst : s ≤ t) : HasLaw (fun ω => W k t ω - W k s ω) (gaussianReal 0 (t - s)) P := by
  have h := (hW.brownian k).hasLaw_sub t s
  have h1 : (fun ω => W k t ω - W k s ω) = W k t - W k s := rfl
  rw [h1]
  convert h using 2
  refine NNReal.eq ?_
  rw [NNReal.coe_sub hst]
  exact (abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))).symm

/-- The coordinates of a cylindrical Brownian motion are in the class, with bracket `t`. -/
theorem sq_brownian [IsProbabilityMeasure P] {ι : Type} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsCylBrownian ℱ P W)
    (k : ι) : Sq ℱ P (W k) fun _ _ => 1 := by
  have hWm : ∀ t, Measurable (W k t) := fun t => (hW.adapted k t).measurable.mono (ℱ.le t) le_rfl
  have hle : ∀ s, (⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap (fun ω => W k (s + t) ω - W k s ω)
      inferInstance) ≤ mΩ := fun s => iSup_le fun k => iSup_le fun t =>
    ((((hW.adapted k (s + t)).measurable.mono (ℱ.le _) le_rfl)).sub
      ((hW.adapted k s).measurable.mono (ℱ.le _) le_rfl)).comap_le
  -- the conditional means of functions of the increment
  have hce : ∀ {s t : ℝ≥0}, s ≤ t → ∀ g : ℝ → ℝ, Measurable g →
      P[fun ω => g (W k t ω - W k s ω) | ℱ s] =ᵐ[P] fun _ => ∫ x, g x ∂(gaussianReal 0 (t - s)) := by
    intro s t hst g hg
    have hsm : @Measurable _ _ (⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap
        (fun ω => W k (s + t) ω - W k s ω) inferInstance) _ fun ω => W k t ω - W k s ω := by
      have h1 : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
      rw [h1]
      exact fun V hV => le_iSup₂ (f := fun (k : ι) (t : ℝ≥0) => MeasurableSpace.comap
        (fun ω => W k (s + t) ω - W k s ω) inferInstance) k (t - s) _ ⟨V, hV, rfl⟩
    refine (condExp_indep_eq (hle s) (ℱ.le s) (hg.comp hsm).stronglyMeasurable (hW.future s)).trans ?_
    refine Eventually.of_forall fun _ => ?_
    exact (brownian_incr hW k hst).integral_comp hg.aestronglyMeasurable
  have hlp : ∀ s t, MemLp (fun ω => W k t ω - W k s ω) 2 P := by
    have h : ∀ {s t : ℝ≥0}, s ≤ t → MemLp (fun ω => W k t ω - W k s ω) 2 P := fun {s t} hst => by
      have h1 := brownian_incr hW k hst
      have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (t - s)) := memLp_id_gaussianReal 2
      rw [← h1.map_eq] at h2
      exact h2.comp_of_map h1.aemeasurable
    intro s t
    rcases le_total s t with hst | hst
    · exact h hst
    · have h3 : (fun ω => W k t ω - W k s ω) = -fun ω => W k s ω - W k t ω := by ext ω; simp
      rw [h3]; exact (h hst).neg
  have hlp0 : ∀ t, MemLp (W k t) 2 P := fun t => by
    refine (memLp_congr_ae ?_).1 (hlp 0 t)
    filter_upwards [brownian_zero hW k] with ω hω
    rw [hω, sub_zero]
  have hi : ∀ t, Integrable (W k t) P := fun t => (hlp0 t).integrable (by norm_num)
  have hsm : ∀ s, StronglyMeasurable[ℱ s] (W k s) := fun s => hW.adapted k s
  have hm : Martingale (W k) ℱ P := by
    refine ⟨hW.adapted k, fun s t hst => ?_⟩
    have h1 : W k t = (fun ω => W k t ω - W k s ω) + W k s := by ext ω; simp
    have h2 := condExp_add ((hlp s t).integrable (by norm_num)) (hi s) (m := ℱ s)
    rw [← h1, condExp_of_stronglyMeasurable (ℱ.le s) (hsm s) (hi s)] at h2
    filter_upwards [h2, hce hst id measurable_id] with ω h3 h4
    rw [h3, Pi.add_apply]
    simp only [id] at h4
    rw [h4]; simp
  refine ⟨hm, (hW.brownian k).cont, brownian_zero hW k, fun _ _ => zero_le_one, ?_, ?_, fun T => ?_⟩
  · exact isProgressive_const ℱ (1 : ℝ)
  · have hti : ∀ t : ℝ≥0, timeInt t (fun _ => (1 : ℝ)) = t := fun t => by simp [timeInt]
    simp only [hti]
    refine ⟨fun t => ((hsm t).pow 2).sub stronglyMeasurable_const, fun s t hst => ?_⟩
    have hd := (hlp s t).integrable (by norm_num)
    have i1 : Integrable (fun ω => (W k t ω - W k s ω) ^ 2) P := (hlp s t).integrable_sq
    have i2 : Integrable (W k s * fun ω => W k t ω - W k s ω) P := (hlp0 s).integrable_mul (hlp s t)
    have i3 : Integrable (fun ω => W k s ω ^ 2 - (t : ℝ)) P := (hlp0 s).integrable_sq.sub (integrable_const _)
    have h1 : (fun ω => W k t ω ^ 2 - (t : ℝ)) = ((fun ω => (W k t ω - W k s ω) ^ 2)
        + (2 : ℝ) • (W k s * fun ω => W k t ω - W k s ω)) + fun ω => W k s ω ^ 2 - (t : ℝ) := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    have h2 := condExp_add (i1.add (i2.smul (2 : ℝ))) i3 (m := ℱ s)
    have h3 := condExp_add i1 (i2.smul (2 : ℝ)) (m := ℱ s)
    have h4 := condExp_smul (μ := P) (2 : ℝ) (W k s * fun ω => W k t ω - W k s ω) (ℱ s)
    have h5 := condExp_mul_of_stronglyMeasurable_left (hsm s) i2 hd
    have h6 : StronglyMeasurable[ℱ s] fun ω => W k s ω ^ 2 - (t : ℝ) :=
      ((hsm s).pow 2).sub stronglyMeasurable_const
    rw [condExp_of_stronglyMeasurable (ℱ.le s) h6 i3] at h2
    change P[fun ω => W k t ω ^ 2 - (t : ℝ) | ℱ s] =ᵐ[P] fun ω => W k s ω ^ 2 - (s : ℝ)
    rw [h1]
    filter_upwards [h2, h3, h4, h5, hce hst id measurable_id, hce hst (fun x => x ^ 2) (by fun_prop)]
      with ω e2 e3 e4 e5 e6 e7
    rw [e2, Pi.add_apply, e3, Pi.add_apply, e4, Pi.smul_apply, e5, Pi.mul_apply]
    simp only [id] at e6
    rw [e6, e7]
    have h8 : ∫ x, x ^ 2 ∂(gaussianReal 0 (t - s)) = (t : ℝ) - s := by
      have h9 := variance_id_gaussianReal (μ := 0) (v := t - s)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h9
      simp only [Pi.pow_apply, id, integral_id_gaussianReal] at h9
      rw [NNReal.coe_sub hst] at h9
      linarith
    rw [h8, integral_id_gaussianReal]
    simp
  · simp [timeLInt]

end NoFeller.Lim
