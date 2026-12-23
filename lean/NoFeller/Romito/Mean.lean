-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Partial

@[expose] public section

/-!
# The energy inequality in the mean at a localized time
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}
  {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- What is used of a heat-subtracted solution with additive noise. -/
structure SubSol (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (h : Dom.torusZero.H) (e : J → Dom.torusZero.H)
    (τ : J → testSpace Dom.torusZero) (μ c : J → ℝ) (u z : ℝ≥0 → Ω → Dom.torusZero.H)
    (M : J → ℝ≥0 → Ω → ℝ) : Prop where
  um : Measurable (Function.uncurry u)
  ua : ∀ r, Measurable[ℱ r] (u r)
  zm : Measurable (Function.uncurry z)
  path : ∀ᵐ ω ∂P, SubPath h (fun r => u r ω) fun r => z r ω
  sq : ∀ i, Sq ℱ P (M i) fun _ _ => c i
  eu : ∀ i, ∀ᵐ ω ∂P, ∀ t, inner ℝ (e i) (u t ω)
    = inner ℝ (e i) h + timeInt t (fun r => Dom.torusZero.drift (u r ω) (τ i).1) + M i t ω
  ez : ∀ i, ∀ᵐ ω ∂P, ∀ t, inner ℝ (e i) (z t ω) = -μ i * timeInt t (fun r => inner ℝ (e i) (z r ω)) + M i t ω
  z4 : ∀ T, ∫⁻ ω, timeLInt T (fun r => Dom.torusZero.dissip (z r ω) ^ 2) ∂P < ⊤

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {h : Dom.torusZero.H} {c : J → ℝ}
  {u z : ℝ≥0 → Ω → Dom.torusZero.H} {M : J → ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0} {T : ℝ≥0} {R : ℝ}

namespace SubSol

/-- The mean of the one-coordinate terms. -/
theorem dq_mean [IsProbabilityMeasure P] (S : SubSol ℱ P h e τ μ c u z M) (hρ : IsOpt ℱ ρ) (hT : ∀ ω, ρ ω ≤ T)
    (hR : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ‖u r ω‖ ≤ R) (i : J) :
    Integrable (fun ω => dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω)) P ∧
      ∫ ω, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω) ∂P = c i * (∫ ω, (ρ ω : ℝ) ∂P) / 2 := by
  obtain ⟨K, hK0, hK⟩ := path_drift_le (τ i).2.1
  have hd : Measurable fun w : Dom.torusZero.H => Dom.torusZero.drift w (τ i).1 :=
    (path_drift_continuous (τ i).2.1).measurable
  refine coord_mean (S.sq i) hρ hT (a := fun r ω => Dom.torusZero.drift (u r ω) (τ i).1)
    (u := fun r ω => inner ℝ (e i) (u r ω)) (z := fun r ω => inner ℝ (e i) (z r ω)) (hd.comp S.um)
    (fun r => hd.comp (S.ua r)) (K := K * (R + R ^ 2)) ?_ (μ := μ i) (x := inner ℝ (e i) h) ?_ ?_
  · filter_upwards [hR] with ω h1 r hr
    refine (hK _).trans ?_
    have := h1 r hr
    gcongr
  · filter_upwards [S.path, S.ez i] with ω h1 h2
    exact ⟨h1.ciz (e i), h2⟩
  · filter_upwards [S.path, S.eu i] with ω h1 h2
    exact ⟨h1.ci (e i), h2⟩

/-- The error of the partial sum. -/
noncomputable def err (e : J → Dom.torusZero.H) (τ : J → testSpace Dom.torusZero) (u z : ℝ≥0 → Ω → Dom.torusZero.H)
    (ρ : Ω → ℝ≥0) (F : Finset J) (ω : Ω) : ℝ≥0∞ :=
  timeLInt (ρ ω) fun r => ‖part e τ F (u r ω) (z r ω) - wk e τ (u r ω) (z r ω)‖ₑ

theorem err_meas (S : SubSol ℱ P h e τ μ c u z M) (b : Basis e τ μ) (hρ : IsOpt ℱ ρ) (F : Finset J) :
    Measurable (err e τ u z ρ F) :=
  measurable_timeLInt_at (a := fun r ω => ‖part e τ F (u r ω) (z r ω) - wk e τ (u r ω) (z r ω)‖ₑ)
    ((b.measurable_part F (u := Function.uncurry u) (z := Function.uncurry z) S.um S.zm).sub
      (b.measurable_wk (u := Function.uncurry u) (z := Function.uncurry z) S.um S.zm)).enorm hρ.measurable

/-- **The error tends to zero in the mean.** -/
theorem err_tendsto [IsProbabilityMeasure P] (S : SubSol ℱ P h e τ μ c u z M) (b : Basis e τ μ) (hρ : IsOpt ℱ ρ)
    (hT : ∀ ω, ρ ω ≤ T) (hR : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ‖u r ω‖ ≤ R)
    (hD : ∀ᵐ ω ∂P, timeLInt (ρ ω) (fun r => Dom.torusZero.dissip (u r ω)) ≤ ENNReal.ofReal R) :
    Tendsto (fun F => ∫⁻ ω, err e τ u z ρ F ω ∂P) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := b.bounds
  have hpt : ∀ F (a w : Dom.torusZero.H), ‖part e τ F a w - wk e τ a w‖ₑ ≤ 2 * domi C a w := fun F a w => by
    refine (enorm_sub_le).trans ?_
    rw [two_mul]
    exact add_le_add ((hb a w).1 F) (hb a w).2
  set Ξ : Ω → ℝ≥0∞ := fun ω => 2 * (ENNReal.ofReal (C * (1 + R)) * (ENNReal.ofReal R
    + timeLInt T fun r => Dom.torusZero.dissip (z r ω) ^ 2)) with hΞ
  have hz : Measurable fun p : ℝ≥0 × Ω => Dom.torusZero.dissip (z p.1 p.2) ^ 2 :=
    ((measurable_dissip _).comp S.zm).pow_const 2
  have hz' : Measurable fun ω => timeLInt T fun r => Dom.torusZero.dissip (z r ω) ^ 2 :=
    measurable_timeLInt_at (a := fun r ω => Dom.torusZero.dissip (z r ω) ^ 2) hz (measurable_const (a := T))
  have hΞf : ∫⁻ ω, Ξ ω ∂P ≠ ⊤ := by
    simp only [hΞ]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, (S.z4 T).ne⟩))
  have hle : ∀ᵐ ω ∂P, timeLInt (ρ ω) (fun r => 2 * domi C (u r ω) (z r ω)) ≤ Ξ ω := by
    filter_upwards [hR, hD, S.path] with ω h1 h2 h3
    have hm : Measurable fun r : ℝ => Dom.torusZero.dissip (u r.toNNReal ω) :=
      (measurable_dissip _).comp (h3.um.comp measurable_real_toNNReal)
    calc timeLInt (ρ ω) (fun r => 2 * domi C (u r ω) (z r ω))
        ≤ timeLInt (ρ ω) fun r => 2 * (ENNReal.ofReal (C * (1 + R)) * (Dom.torusZero.dissip (u r ω)
            + Dom.torusZero.dissip (z r ω) ^ 2)) := timeLInt_mono_fun fun r hr => by
          unfold domi
          have := h1 r hr
          gcongr
      _ = 2 * (ENNReal.ofReal (C * (1 + R)) * (timeLInt (ρ ω) (fun r => Dom.torusZero.dissip (u r ω))
            + timeLInt (ρ ω) fun r => Dom.torusZero.dissip (z r ω) ^ 2)) := by
          simp only [timeLInt]
          rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left hm]
      _ ≤ Ξ ω := by
          simp only [hΞ]
          gcongr
          exact timeLInt_mono_time (hT ω)
  have h0 : Tendsto (fun F => ∫⁻ ω, err e τ u z ρ F ω ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence Ξ
      (Eventually.of_forall fun F => (S.err_meas b hρ F)) (Eventually.of_forall fun F => ?_) hΞf ?_
    · filter_upwards [hle] with ω h1
      exact (timeLInt_mono_fun fun r _ => hpt F _ _).trans h1
    · filter_upwards [S.path, hle, ae_lt_top (by fun_prop : Measurable Ξ) hΞf] with ω h1 h2 h3
      have h4 : Tendsto (fun F => err e τ u z ρ F ω) atTop (𝓝 (∫⁻ _ in Icc (0 : ℝ) (ρ ω), 0)) := by
        refine tendsto_lintegral_filter_of_dominated_convergence
          (fun r : ℝ => 2 * domi C (u r.toNNReal ω) (z r.toNNReal ω)) (Eventually.of_forall fun F => ?_)
          (Eventually.of_forall fun F => ae_of_all _ fun r => hpt F _ _) (h2.trans_lt h3).ne ?_
        · exact (((b.measurable_part F h1.um h1.zm).sub (b.measurable_wk h1.um h1.zm)).comp
            measurable_real_toNNReal).enorm
        · filter_upwards [h1.ae_fin (ρ ω)] with r hr
          have h5 := (b.flux_tendsto hr.1 hr.2).sub_const (wk e τ (u r.toNNReal ω) (z r.toNNReal ω))
          rw [b.wk_eq hr.1 hr.2, sub_self] at h5
          have h6 := h5.enorm
          rw [enorm_zero] at h6
          rw [b.wk_eq hr.1 hr.2]
          exact h6
      simpa using h4
  simpa using h0

/-- The partial sums in the mean. -/
theorem partial_mean [IsProbabilityMeasure P] (S : SubSol ℱ P h e τ μ c u z M) (b : Basis e τ μ) (hρ : IsOpt ℱ ρ)
    (hT : ∀ ω, ρ ω ≤ T) (hR : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ‖u r ω‖ ≤ R) {G : ℝ} (hG : ∀ F : Finset J, ∑ i ∈ F, c i ≤ G)
    (F : Finset J) (hF : ∫⁻ ω, err e τ u z ρ F ω ∂P ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ F, lam e μ (fun r => u r ω) i (ρ ω)) ∂P
      ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (ρ ω : ℝ) ∂P) / 2) + ∫⁻ ω, err e τ u z ρ F ω ∂P := by
  have hm := S.err_meas b hρ F
  have i1 : Integrable (fun ω => (err e τ u z ρ F ω).toReal) P := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hF
  have i2 : Integrable (fun ω => ∑ i ∈ F, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω)) P :=
    integrable_finsetSum _ fun i _ => (S.dq_mean hρ hT hR i).1
  have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (∑ i ∈ F, lam e μ (fun r => u r ω) i (ρ ω))
      ≤ ENNReal.ofReal (∑ i ∈ F, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω) + ‖h‖ ^ 2 / 2
          + (err e τ u z ρ F ω).toReal) := by
    filter_upwards [S.path, ae_lt_top hm hF] with ω h2 h3
    refine ENNReal.ofReal_le_ofReal ((h2.partial_le b F (ρ ω)).trans ?_)
    gcongr
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono h3.ne (enorm_integral_le_lintegral_enorm _)
  have h0 : 0 ≤ᵐ[P] fun ω => ∑ i ∈ F, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω) + ‖h‖ ^ 2 / 2
      + (err e τ u z ρ F ω).toReal := by
    filter_upwards [S.path, ae_lt_top hm hF] with ω h2 h3
    have h4 := h2.partial_le b F (ρ ω)
    have h5 : 0 ≤ ∑ i ∈ F, lam e μ (fun r => u r ω) i (ρ ω) := Finset.sum_nonneg fun i _ => lam_nonneg b _ i _
    have h6 : timeInt (ρ ω) (fun r => part e τ F (u r ω) (z r ω) - wk e τ (u r ω) (z r ω))
        ≤ (err e τ u z ρ F ω).toReal := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs, ← toReal_enorm]
      exact ENNReal.toReal_mono h3.ne (enorm_integral_le_lintegral_enorm _)
    simp only [Pi.zero_apply]
    linarith
  have i3 : Integrable (fun ω => ∑ i ∈ F, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω) + ‖h‖ ^ 2 / 2) P :=
    i2.add (integrable_const _)
  have hρ0 : 0 ≤ ∫ ω, (ρ ω : ℝ) ∂P := integral_nonneg fun ω => (ρ ω).coe_nonneg
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ i ∈ F, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω) + ‖h‖ ^ 2 / 2
          + (err e τ u z ρ F ω).toReal) ∂P := lintegral_mono_ae h1
    _ = ENNReal.ofReal (∫ ω, (∑ i ∈ F, dq e τ μ (fun r => u r ω) (fun r => z r ω) i (ρ ω) + ‖h‖ ^ 2 / 2
          + (err e τ u z ρ F ω).toReal) ∂P) := (ofReal_integral_eq_lintegral_ofReal (i3.add i1) h0).symm
    _ = ENNReal.ofReal ((∑ i ∈ F, c i) * (∫ ω, (ρ ω : ℝ) ∂P) / 2 + ‖h‖ ^ 2 / 2
          + (∫⁻ ω, err e τ u z ρ F ω ∂P).toReal) := by
        rw [integral_add i3 i1, integral_add i2 (integrable_const _), integral_finsetSum _ fun i _ => (S.dq_mean hρ hT hR i).1,
          integral_toReal hm.aemeasurable (ae_lt_top hm hF), integral_const, probReal_univ, one_smul,
          Finset.sum_congr rfl fun i _ => (S.dq_mean hρ hT hR i).2, Finset.sum_mul, Finset.sum_div]
    _ ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (ρ ω : ℝ) ∂P) / 2 + (∫⁻ ω, err e τ u z ρ F ω ∂P).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (hG F) hρ0
        linarith
    _ ≤ _ := by
        refine ENNReal.ofReal_add_le.trans ?_
        rw [ENNReal.ofReal_toReal hF]

/-- **The energy inequality in the mean at a localized time.** -/
theorem local_mean [IsProbabilityMeasure P] (S : SubSol ℱ P h e τ μ c u z M) (b : Basis e τ μ) (hρ : IsOpt ℱ ρ)
    (hT : ∀ ω, ρ ω ≤ T) (hR : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ‖u r ω‖ ≤ R)
    (hD : ∀ᵐ ω ∂P, timeLInt (ρ ω) (fun r => Dom.torusZero.dissip (u r ω)) ≤ ENNReal.ofReal R)
    {G : ℝ} (hG : ∀ F : Finset J, ∑ i ∈ F, c i ≤ G) :
    ∫⁻ ω, (‖u (ρ ω) ω‖ₑ ^ 2 / 2 + timeLInt (ρ ω) fun r => Dom.torusZero.dissip (u r ω)) ∂P
      ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (ρ ω : ℝ) ∂P) / 2) := by
  have hl : ∀ i, Measurable fun ω => ENNReal.ofReal (lam e μ (fun r => u r ω) i (ρ ω)) := fun i => by
    have hc : Measurable fun p : ℝ≥0 × Ω => (inner ℝ (e i) (u p.1 p.2) : ℝ) :=
      (continuous_const.inner continuous_id : Continuous fun w : Dom.torusZero.H => (inner ℝ (e i) w : ℝ)).measurable.comp S.um
    have h1 : Measurable fun ω => (ρ ω, ω) := hρ.measurable.prodMk measurable_id
    have h2 := (measurable_timeInt (f := fun r ω => μ i * inner ℝ (e i) (u r ω) ^ 2)
      ((hc.pow_const 2).const_mul (μ i))).comp h1
    exact ((((hc.comp h1).pow_const 2).div_const 2).add h2).ennreal_ofReal
  have h1 : ∫⁻ ω, (‖u (ρ ω) ω‖ₑ ^ 2 / 2 + timeLInt (ρ ω) fun r => Dom.torusZero.dissip (u r ω)) ∂P
      = ∑' i, ∫⁻ ω, ENNReal.ofReal (lam e μ (fun r => u r ω) i (ρ ω)) ∂P := by
    rw [← lintegral_tsum fun i => (hl i).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [S.path] with ω h2
    exact (lam_sum b h2.uw (ρ ω)).symm
  have h2 : ∀ F : Finset J, ∑ i ∈ F, ∫⁻ ω, ENNReal.ofReal (lam e μ (fun r => u r ω) i (ρ ω)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (∑ i ∈ F, lam e μ (fun r => u r ω) i (ρ ω)) ∂P := fun F => by
    rw [← lintegral_finsetSum _ fun i _ => hl i]
    exact lintegral_congr fun ω => (ENNReal.ofReal_sum_of_nonneg fun i _ => lam_nonneg b _ i _).symm
  have h3 := S.err_tendsto b hρ hT hR hD
  have h4 := (tendsto_const_nhds (x := ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (ρ ω : ℝ) ∂P) / 2))).add h3
  rw [add_zero] at h4
  rw [h1]
  refine le_of_tendsto_of_tendsto ENNReal.summable.hasSum h4 ?_
  filter_upwards [h3.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with F hF
  rw [h2]
  exact S.partial_mean b hρ hT hR hG F hF.ne

end SubSol

end NoFeller.Rom
