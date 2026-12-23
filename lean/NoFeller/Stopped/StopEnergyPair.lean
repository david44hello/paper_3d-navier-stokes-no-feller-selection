-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyPath

@[expose] public section

/-!
# Section 6: the mean of the velocity tested with a moving test at a stopping time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

variable {D : Dom} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- What is used of a stopped-energy solution up to time `T`: second moments at stopping times and
the vanishing mean of the tested noise. -/
structure Sto (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → Ω → D.H) (h : D.H) (T : ℝ≥0)
    (K : ℝ≥0∞) : Prop where
  prob : IsProbabilityMeasure P
  meas : Measurable (Function.uncurry u)
  fin : K < ⊤
  sq : ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ T) →
    ∫⁻ ω, ‖u (σ ω) ω‖ₑ ^ 2 ∂P ≤ K
  mean : ∀ φ, D.IsSolTest φ → ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) →
    (∀ ω, σ ω ≤ T) → Integrable (fun ω => noise h (fun r => u r ω) φ (σ ω)) P ∧
      ∫ ω, noise h (fun r => u r ω) φ (σ ω) ∂P = 0

variable {u : ℝ≥0 → Ω → D.H} {h : D.H} {T : ℝ≥0} {K : ℝ≥0∞}

theorem enorm_sq_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖(‖x‖ ^ 2 : ℝ)‖ₑ = ‖x‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_pow, norm_norm]

/-- The region below `τ` is part of the box. -/
theorem nu_le [SFinite P] {τ : Ω → ℝ≥0} (hT : ∀ ω, τ ω ≤ T) :
    nu P τ ≤ P.prod (volume.restrict (Icc (0 : ℝ) T)) := by
  have h1 : P.prod (volume.restrict (Icc (0 : ℝ) T))
      = (P.prod volume).restrict (univ ×ˢ Icc (0 : ℝ) T) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h1, nu]
  refine Measure.restrict_mono (fun p hp => ?_) le_rfl
  have h2 : (τ p.1 : ℝ) ≤ T := by exact_mod_cast hT p.1
  exact ⟨mem_univ _, hp.1, hp.2.trans h2⟩

namespace Sto

theorem measurable_at (X : Sto P ℱ u h T K) {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun ω => u (σ ω) ω := X.meas.comp (hσ.prodMk measurable_id)

theorem integrable_sq (X : Sto P ℱ u h T K) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hT : ∀ ω, σ ω ≤ T) :
    Integrable (fun ω => ‖u (σ ω) ω‖ ^ 2) P := by
  refine ⟨((X.measurable_at (stopping_measurable hσ)).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp only [enorm_sq_norm]
  exact (X.sq σ hσ hT).trans_lt X.fin

theorem box_sq (X : Sto P ℱ u h T K) {σ : ℝ → Ω → ℝ≥0}
    (hσm : Measurable fun p : Ω × ℝ => σ p.2 p.1)
    (hσ : ∀ r, IsStoppingTime ℱ (fun ω => (σ r ω : WithTop ℝ≥0))) (hT : ∀ r ω, σ r ω ≤ T) :
    Integrable (fun p : Ω × ℝ => ‖u (σ p.2 p.1) p.1‖ ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) T))) := by
  haveI := X.prob
  have hm : Measurable fun p : Ω × ℝ => u (σ p.2 p.1) p.1 := X.meas.comp (hσm.prodMk measurable_fst)
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp only [enorm_sq_norm]
  rw [lintegral_prod_symm _ (hm.enorm.pow_const 2).aemeasurable]
  refine (lintegral_mono fun r => X.sq (σ r) (hσ r) (hT r)).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.mul_lt_top X.fin ENNReal.ofReal_lt_top

theorem measurable_min {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun p : Ω × ℝ => min (τ p.1) p.2.toNNReal :=
  (hτ.comp measurable_fst).min (measurable_real_toNNReal.comp measurable_snd)

theorem stopping_min {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (r : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => ((min (τ ω) r : ℝ≥0) : WithTop ℝ≥0)) := by
  have h1 := hτ.min (isStoppingTime_const ℱ r)
  simpa only [WithTop.coe_min] using h1

theorem box_min (X : Sto P ℱ u h T K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T) :
    Integrable (fun p : Ω × ℝ => ‖u (min (τ p.1) p.2.toNNReal) p.1‖ ^ 2)
      (P.prod (volume.restrict (Icc (0 : ℝ) T))) :=
  X.box_sq (σ := fun r ω => min (τ ω) r.toNNReal) (measurable_min (stopping_measurable hτ))
    (fun r => stopping_min hτ _) (fun r ω => (min_le_left _ _).trans (hT ω))

theorem ae_box : ∀ᵐ p ∂P.prod (volume.restrict (Icc (0 : ℝ) T)), p.2 ∈ Icc (0 : ℝ) T :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)

/-- The square of the velocity is integrable in time and event. -/
theorem box_full (X : Sto P ℱ u h T K) :
    Integrable (fun p : Ω × ℝ => ‖u p.2.toNNReal p.1‖ ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) T))) := by
  refine (X.box_min (isStoppingTime_const ℱ T) fun _ => le_rfl).congr ?_
  filter_upwards [ae_box] with p hp
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hp.2)]

theorem nu_full (X : Sto P ℱ u h T K) {τ : Ω → ℝ≥0} (hT : ∀ ω, τ ω ≤ T) :
    Integrable (fun p : Ω × ℝ => ‖u p.2.toNNReal p.1‖ ^ 2) (nu P τ) :=
  haveI := X.prob
  X.box_full.mono_measure (nu_le hT)

theorem nu_finite (X : Sto P ℱ u h T K) {τ : Ω → ℝ≥0} (hT : ∀ ω, τ ω ≤ T) : IsFiniteMeasure (nu P τ) := by
  haveI := X.prob
  exact isFiniteMeasure_of_le _ (nu_le hT)

/-- Measurable functions with quadratic growth in the velocity are integrable below `τ`. -/
theorem nu_quad (X : Sto P ℱ u h T K) {τ : Ω → ℝ≥0} (hT : ∀ ω, τ ω ≤ T) {f : Ω × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (nu P τ)) {M : ℝ}
    (hM : ∀ᵐ p ∂nu P τ, |f p| ≤ M * (1 + ‖u p.2.toNNReal p.1‖ ^ 2)) : Integrable f (nu P τ) := by
  haveI := X.nu_finite hT
  exact (((integrable_const 1).add (X.nu_full hT)).const_mul M).mono' hf hM

/-- The equation in the mean, with a fixed test, at a stopping time. -/
theorem frozen_test (X : Sto P ℱ u h T K) {φ : E3 → E3} (hφ : D.IsSolTest φ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T) :
    Integrable (fun ω => D.pair (u (τ ω) ω) φ) P ∧
    Integrable (fun p : Ω × ℝ => D.drift (u p.2.toNNReal p.1) φ) (nu P τ) ∧
    ∫ ω, D.pair (u (τ ω) ω) φ ∂P = D.pair h φ + ∫ p, D.drift (u p.2.toNNReal p.1) φ ∂nu P τ := by
  haveI := X.prob
  have hτm := stopping_measurable hτ
  obtain ⟨M, hM0, hM⟩ := drift_abs_le hφ.1
  have hum : Measurable fun p : Ω × ℝ => u p.2.toNNReal p.1 :=
    X.meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have i1 : Integrable (fun p : Ω × ℝ => D.drift (u p.2.toNNReal p.1) φ) (nu P τ) :=
    X.nu_quad hT ((Stp.continuous_drift hφ.1).measurable.comp hum).aestronglyMeasurable
      (Eventually.of_forall fun p => hM _)
  obtain ⟨i2, e2⟩ := integral_nu hτm (f := fun r ω => D.drift (u r ω) φ) i1
  obtain ⟨i3, e3⟩ := X.mean φ hφ τ hτ hT
  have e4 : ∀ ω, D.pair (u (τ ω) ω) φ = noise h (fun r => u r ω) φ (τ ω)
      + (D.pair h φ + timeInt (τ ω) fun r => D.drift (u r ω) φ) := fun ω => by
    rw [noise]; ring
  have i4 : Integrable (fun ω => D.pair h φ + timeInt (τ ω) fun r => D.drift (u r ω) φ) P :=
    (integrable_const _).add i2
  refine ⟨?_, i1, ?_⟩
  · simp only [e4]; exact i3.add i4
  · simp only [e4]
    rw [integral_add i3 i4, e3, integral_add (integrable_const _) i2, e2]
    simp

end Sto

end NoFeller.Stp
