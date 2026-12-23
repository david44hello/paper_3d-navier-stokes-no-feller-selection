-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Mean
public import NoFeller.LawsExact.Good
public import NoFeller.Stopped.FinalMeas

@[expose] public section

/-!
# The energy inequality in the mean at every bounded time
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Up to the first passage above `l` the norm of a weakly continuous path is at most `l`. -/
theorem norm_le_first {u : ℝ≥0 → Ω → Dom.torusZero.H} {ω : Ω} (hw : ∀ w, Continuous fun t => inner ℝ (u t ω) w)
    {τ : Ω → ℝ≥0} {l : ℝ} (h0 : ‖u 0 ω‖ ≤ l) : ∀ r ≤ first (fun t ω => ‖u t ω‖) τ l ω, ‖u r ω‖ ≤ l := by
  have hl : LowerSemicontinuous fun t => ‖u t ω‖ := by simpa using weakCurve_lsc hw 0
  have ho : IsOpen {t | l < ‖u t ω‖} := hl.isOpen_preimage l
  have h1 : Iio (first (fun t ω => ‖u t ω‖) τ l ω) ⊆ {t | l < ‖u t ω‖}ᶜ := fun r hr h2 => by
    obtain ⟨q, h3, h4⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      (ho.inter isOpen_Iio) ⟨r, h2, hr⟩
    have h5 : first (fun t ω => ‖u t ω‖) τ l ω ≤ TopologicalSpace.denseSeq ℝ≥0 q :=
      csInf_le (OrderBot.bddBelow _) (Or.inl ⟨⟨q, rfl⟩, h3⟩)
    exact absurd h5 (not_le.2 h4)
  intro r hr
  rcases eq_or_ne (first (fun t ω => ‖u t ω‖) τ l ω) 0 with h2 | h2
  · rw [h2] at hr
    rw [le_antisymm hr zero_le]
    exact h0
  · have h2' : (0 : ℝ≥0) < first (fun t ω => ‖u t ω‖) τ l ω := pos_iff_ne_zero.2 h2
    have h3 : closure (Iio (first (fun t ω => ‖u t ω‖) τ l ω : ℝ≥0)) = Iic (first (fun t ω => ‖u t ω‖) τ l ω) :=
      closure_Iio' ⟨0, h2'⟩
    have h4 := closure_minimal h1 ho.isClosed_compl
    rw [h3] at h4
    exact not_lt.1 (h4 hr)

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ c : J → ℝ}
  {h : Dom.torusZero.H} {u z : ℝ≥0 → Ω → Dom.torusZero.H} {M : J → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {T : ℝ≥0}

/-- **The energy inequality in the mean.** -/
theorem SubSol.mean [IsProbabilityMeasure P] (S : SubSol ℱ P h e τ μ c u z M) (b : Basis e τ μ)
    (hu : IsProgressive ℱ u) (hσ : IsOpt ℱ σ) (hT : ∀ ω, σ ω ≤ T) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ F : Finset J, ∑ i ∈ F, c i ≤ G) :
    ∫⁻ ω, (‖u (σ ω) ω‖ₑ ^ 2 / 2 + timeLInt (σ ω) fun r => Dom.torusZero.dissip (u r ω)) ∂P
      ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (σ ω : ℝ) ∂P) / 2) := by
  set L : ℕ → ℝ := fun n => ‖h‖ + n + 1 with hL
  have hL0 : ∀ n, 0 < L n := fun n => by positivity
  have hLn : ∀ n : ℕ, (n : ℝ) ≤ L n := fun n => by simp only [hL]; linarith [norm_nonneg h]
  have hm : ∀ n, ENNReal.ofReal (L n) ≠ 0 := fun n => (ENNReal.ofReal_pos.2 (hL0 n)).ne'
  set ρ : ℕ → Ω → ℝ≥0 := fun n ω => min (first (fun t ω => ‖u t ω‖) σ (L n) ω)
    (hit (fun r => Dom.torusZero.dissip (u r ω) / ENNReal.ofReal (L n)) T) with hρ
  have hd : Measurable fun p : ℝ≥0 × Dom.torusZero.H => Dom.torusZero.dissip p.2 := (measurable_dissip _).comp measurable_snd
  have hρo : ∀ n, IsOpt ℱ (ρ n) := fun n => isOpt_min (first_opt (fun t => measurable_norm.comp (S.ua t)) hσ)
    (isOpt_hit (a := fun r ω => Dom.torusZero.dissip (u r ω))
      (adapted_timeLInt hu (H := fun _ w => Dom.torusZero.dissip w) hd) (hm n) T)
  have hρσ : ∀ n ω, ρ n ω ≤ σ ω := fun n ω => (min_le_left _ _).trans (first_le ω)
  have hρT : ∀ n ω, ρ n ω ≤ T := fun n ω => (hρσ n ω).trans (hT ω)
  have hdj : Measurable fun p : ℝ≥0 × Ω => Dom.torusZero.dissip (u p.1 p.2) := (measurable_dissip _).comp S.um
  have iσ : ∀ ρ' : Ω → ℝ≥0, IsOpt ℱ ρ' → (∀ ω, ρ' ω ≤ T) → Integrable (fun ω => (ρ' ω : ℝ)) P := fun ρ' h1 h2 =>
    Integrable.of_bound h1.measurable.coe_nnreal_real.aestronglyMeasurable (T : ℝ) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ' ω).coe_nonneg]
      exact_mod_cast h2 ω)
  -- the inequality at the localized times
  have h1 : ∀ n, ∫⁻ ω, (‖u (ρ n ω) ω‖ₑ ^ 2 / 2 + timeLInt (ρ n ω) fun r => Dom.torusZero.dissip (u r ω)) ∂P
      ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (σ ω : ℝ) ∂P) / 2) := fun n => by
    refine (S.local_mean b (hρo n) (hρT n) (R := L n) ?_ (ae_of_all _ fun ω => ?_) hG).trans ?_
    · filter_upwards [S.path] with ω h2 r hr
      refine norm_le_first (u := u) h2.uw ?_ r (hr.trans (min_le_left _ _))
      rw [h2.u0]
      simp only [hL]
      linarith [n.cast_nonneg (α := ℝ)]
    · exact (timeLInt_mono_time (min_le_right _ _)).trans (timeLInt_hit_div_le (hm n) ENNReal.ofReal_ne_top _ T)
    · refine ENNReal.ofReal_le_ofReal ?_
      have := integral_mono (iσ _ (hρo n) (hρT n)) (iσ _ hσ hT) fun ω => by
        simp only
        exact_mod_cast hρσ n ω
      gcongr
  have hmeas : ∀ n, Measurable fun ω => ‖u (ρ n ω) ω‖ₑ ^ 2 / 2 + timeLInt (ρ n ω) fun r => Dom.torusZero.dissip (u r ω) :=
    fun n => (((S.um.comp ((hρo n).measurable.prodMk measurable_id)).enorm.pow_const 2).div_const 2).add
      (measurable_timeLInt_at (a := fun r ω => Dom.torusZero.dissip (u r ω)) hdj (hρo n).measurable)
  -- the localization is not active for large levels
  have h2 : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = σ ω := by
    filter_upwards [S.path] with ω h3
    obtain ⟨R0, -, hR0⟩ := h3.u_bdd T
    have h4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (max R0 (timeLInt T fun r => Dom.torusZero.dissip (u r ω)).toReal)
    filter_upwards [h4] with n hn
    have h5 : first (fun t ω => ‖u t ω‖) σ (L n) ω = σ ω := Exa.first_eq fun t ht =>
      (hR0 t (ht.trans (hT ω))).trans ((le_max_left _ _).trans (hn.le.trans (hLn n)))
    have h6 : T ≤ hit (fun r => Dom.torusZero.dissip (u r ω) / ENNReal.ofReal (L n)) T := by
      refine le_hit (hm n) ENNReal.ofReal_ne_top le_rfl ?_
      rw [← ENNReal.ofReal_toReal (h3.ug T).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (hL0 n)).2 ((le_max_right _ _).trans_lt (hn.trans_le (hLn n)))
    simp only [hρ, h5]
    exact min_eq_left ((hT ω).trans h6)
  calc _ ≤ ∫⁻ ω, liminf (fun n => ‖u (ρ n ω) ω‖ₑ ^ 2 / 2
          + timeLInt (ρ n ω) fun r => Dom.torusZero.dissip (u r ω)) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h2] with ω h3
        refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
        filter_upwards [h3] with n hn
        rw [hn]
    _ ≤ liminf (fun n => ∫⁻ ω, (‖u (ρ n ω) ω‖ₑ ^ 2 / 2
          + timeLInt (ρ n ω) fun r => Dom.torusZero.dissip (u r ω)) ∂P) atTop := lintegral_liminf_le hmeas
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (‖h‖ ^ 2 / 2 + G * (∫ ω, (σ ω : ℝ) ∂P) / 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall h1)
    _ = _ := liminf_const _

end NoFeller.Rom
