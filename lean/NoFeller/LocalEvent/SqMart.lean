-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Maximal

@[expose] public section

/-!
# Square integrable martingales

Limits of martingales under a bound for the second moments, continuous local martingales with
integrable bracket, second moments of increments, and Doob's inequality of weak type for finite
families.
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A pointwise limit of martingales with bounded second moments at every time is a martingale. -/
theorem mart_limit [IsProbabilityMeasure P] {F : ℕ → ℝ≥0 → Ω → ℝ} (hF : ∀ n, Martingale (F n) ℱ P)
    {K : ℝ≥0 → ℝ≥0∞} (hK : ∀ t, K t < ⊤) (hb : ∀ n t, ∫⁻ ω, ‖F n t ω‖ₑ ^ 2 ∂P ≤ K t)
    {Z : ℝ≥0 → Ω → ℝ} (hl : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => F n t ω) atTop (𝓝 (Z t ω))) :
    Martingale (fun t ω => limsup (fun n => F n t ω) atTop) ℱ P := by
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => limsup (fun n => F n t ω) atTop with hY
  have hYm : ∀ t, Measurable[ℱ t] (Y t) := fun t =>
    Measurable.limsup fun n => ((hF n).1 t).measurable
  have hl' : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => F n t ω) atTop (𝓝 (Y t ω)) := fun t => by
    filter_upwards [hl t] with ω hω
    have : Y t ω = Z t ω := hω.limsup_eq
    rwa [this]
  have hi : ∀ t, Integrable (Y t) P := fun t =>
    (tendsto_integral_of_sq_bound (fun n => ((hF n).integrable t).1) (hK t) (fun n => hb n t) (hl' t)).1
  refine ⟨fun t => (hYm t).stronglyMeasurable, fun i j hij => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hi j) (fun s _ _ => (hi i).integrableOn)
    (fun s hs _ => ?_) (hYm i).aestronglyMeasurable
  have hsm := ℱ.le i s hs
  have key : ∀ t, Tendsto (fun n => ∫ ω in s, F n t ω ∂P) atTop (𝓝 (∫ ω in s, Y t ω ∂P)) := by
    intro t
    simp only [← integral_indicator hsm]
    refine (tendsto_integral_of_sq_bound (fun n => ((hF n).integrable t).1.indicator hsm) (hK t)
      (fun n => (lintegral_mono fun ω => ?_).trans (hb n t)) ?_).2
    · by_cases h : ω ∈ s <;> simp [h]
    · filter_upwards [hl' t] with ω hω
      by_cases h : ω ∈ s <;> simp [h, hω]
  refine tendsto_nhds_unique (key i) ((key j).congr fun n => ?_)
  exact ((hF n).setIntegral_eq hij hs).symm

/-- The square of a martingale with continuous paths at a first passage time. -/
theorem sq_opt_le [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω) {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) {T : ℝ≥0}
    (hT : ∀ ω, ρ ω ≤ T) : ∫⁻ ω, ‖Y (ρ ω) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P := by
  set r : ℕ → Ω → ℝ≥0 := fun m ω => min (up ρ m ω) T with hr
  have hrc : ∀ m, (range (r m)).Countable := fun m => by
    refine ((up_range ρ m).image fun s => min s T).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨_, ⟨ω, rfl⟩, rfl⟩
  have hst : ∀ m, IsStoppingTime ℱ fun ω => (r m ω : WithTop ℝ≥0) := fun m => by
    have h := (up_stopping hρ m).min (isStoppingTime_const ℱ T)
    simpa only [hr, WithTop.coe_min] using h
  have hrT : ∀ m ω, r m ω ≤ T := fun m ω => min_le_right _ _
  have hs := fun m => mart_sample hY (hst m) (hrT m) (hrc m)
  refine lintegral_sq_le_of_tendsto (F := fun m ω => Y (r m ω) ω) (fun m => (hs m).1.1) (fun m => ?_) ?_
  · have hT' : ∀ ω, (r m ω : WithTop ℝ≥0) ≤ T := fun ω => by exact_mod_cast hrT m ω
    have hc' : (range fun ω => (r m ω : WithTop ℝ≥0)).Countable := by
      have : (range fun ω => (r m ω : WithTop ℝ≥0))
          = (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' range (r m) := by rw [← range_comp]; rfl
      rw [this]; exact (hrc m).image _
    have h1 : (fun ω => Y (r m ω) ω) =ᵐ[P] P[Y T | (hst m).measurableSpace] :=
      hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hst m) hT' hc'
    have h2 := eLpNorm_condExp_le_eLpNorm (μ := P) (m := (hst m).measurableSpace) (Y T) (p := 2) (by simp)
    rw [← eLpNorm_congr_ae h1] at h2
    have e : ∀ g : Ω → ℝ, AEStronglyMeasurable g P → ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = eLpNorm g 2 P ^ 2 := by
      intro g hg
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hg, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      simp
    rw [e _ (hs m).1.1, e _ (hY.integrable T).1]
    gcongr
  · filter_upwards [hc] with ω hω
    refine (hω.tendsto (ρ ω)).comp ?_
    have h := (up_tendsto ρ ω).min (tendsto_const_nhds (x := T))
    rwa [min_eq_left (hT ω)] at h

/-- Doob's inequality of weak type for a finite family of martingales with continuous paths. -/
theorem doob [IsProbabilityMeasure P] {J : Type*} (s : Finset J) {Y : J → ℝ≥0 → Ω → ℝ}
    (hY : ∀ i, Martingale (Y i) ℱ P) (hc : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => Y i t ω) (T : ℝ≥0) {l : ℝ}
    (hl : 0 < l) : P {ω | ∃ t ≤ T, l < ∑ i ∈ s, Y i t ω ^ 2}
      ≤ (∑ i ∈ s, ∫⁻ ω, ‖Y i T ω‖ₑ ^ 2 ∂P) / ENNReal.ofReal l := by
  have hYm : ∀ i t, Measurable[ℱ t] (Y i t) := fun i t => ((hY i).1 t).measurable
  set S : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i ∈ s, Y i t ω ^ 2 with hS
  have hSm : ∀ t, Measurable[ℱ t] (S t) := fun t => Finset.measurable_fun_sum s fun i _ => (hYm i t).pow_const 2
  set ρ : Ω → ℝ≥0 := first S (fun _ => T) l with hρdef
  have hρ : IsOpt ℱ ρ := first_opt hSm (isOpt_const T)
  have hρT : ∀ ω, ρ ω ≤ T := fun ω => first_le ω
  have hci : ∀ i, ∀ᵐ ω ∂P, Continuous fun t => Y i t ω := fun i => by
    filter_upwards [hc] with ω hω using hω i
  have hm : ∀ i, AEMeasurable (fun ω => ‖Y i (ρ ω) ω‖ₑ ^ 2) P := fun i =>
    (mart_sample_opt (hY i) (hci i) hρ hρT).1.1.enorm.pow_const 2
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have e : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := fun x => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  calc ENNReal.ofReal l * P {ω | ∃ t ≤ T, l < ∑ i ∈ s, Y i t ω ^ 2}
      ≤ ENNReal.ofReal l * P {ω | ENNReal.ofReal l ≤ ∑ i ∈ s, ‖Y i (ρ ω) ω‖ₑ ^ 2} := by
        gcongr 1
        refine measure_mono_ae ?_
        filter_upwards [hc] with ω hω
        rintro ⟨t, ht, h1⟩
        have hcS : Continuous fun t => S t ω := continuous_finsetSum _ fun i _ => (hω i).pow 2
        have h2 := ge_at_first (X := S) (Y := S) (τ := fun _ => T) hcS (fun _ => rfl) ht h1
        have h3 := ENNReal.ofReal_le_ofReal h2
        rw [show S (first S (fun _ => T) l ω) ω = ∑ i ∈ s, Y i (ρ ω) ω ^ 2 from rfl,
          ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _] at h3
        simpa only [e] using h3
    _ ≤ ∫⁻ ω, ∑ i ∈ s, ‖Y i (ρ ω) ω‖ₑ ^ 2 ∂P :=
        mul_meas_ge_le_lintegral₀ (Finset.aemeasurable_fun_sum s fun i _ => hm i) _
    _ = ∑ i ∈ s, ∫⁻ ω, ‖Y i (ρ ω) ω‖ₑ ^ 2 ∂P := lintegral_finsetSum' s fun i _ => hm i
    _ ≤ ∑ i ∈ s, ∫⁻ ω, ‖Y i T ω‖ₑ ^ 2 ∂P :=
        Finset.sum_le_sum fun i _ => sq_opt_le (hY i) (hci i) hρ hρT

end NoFeller.Evt
