-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyPair

@[expose] public section

/-!
# Section 6: the equation in the mean with a moving test
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

variable {D : Dom} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → Ω → D.H} {h : D.H} {T : ℝ≥0} {K : ℝ≥0∞} {ρ : ℝ} {W : ℝ → E3 → E3}

/-- The time derivative of a family. -/
noncomputable def dtW (W : ℝ → E3 → E3) (q : ℝ) (x : E3) : E3 := deriv (fun r => W r x) q

theorem Fam.dtW (hW : Fam ρ W) : Fam ρ (dtW W) := hW.dt

theorem Fam.tsupport_subset (hW : Fam ρ W) (hρ : ρ < 1 / 2) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    tsupport (W q) ⊆ Metric.ball 0 (1 / 2) := by
  have h1 : tsupport (W q) ⊆ Metric.closedBall 0 ρ := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h0
    rw [mem_closedBall_zero_iff, not_le] at h0
    exact hx (hW.zero q hq x h0)
  exact h1.trans (Metric.closedBall_subset_ball hρ)

theorem drift_ext {f : E3 → E3} (hf : tsupport f ⊆ Metric.ball 0 (1 / 2)) (v : D.H) :
    D.drift v (D.ext f) = D.drift v f := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_cell D] with x hx
  have h1 := ext_eventuallyEq D hf hx
  rw [lap3_congr h1, h1.fderiv_eq]

theorem pair_ext {f : E3 → E3} (hf : tsupport f ⊆ Metric.ball 0 (1 / 2)) (v : D.H) :
    D.pair v (D.ext f) = D.pair v f := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_cell D] with x hx
  rw [(ext_eventuallyEq D hf hx).eq_of_nhds]

theorem noise_ext {f : E3 → E3} (hf : tsupport f ⊆ Metric.ball 0 (1 / 2)) (v : ℝ≥0 → D.H) (t : ℝ≥0) :
    noise h v (D.ext f) t = noise h v f t := by
  simp only [noise, pair_ext hf, drift_ext hf]

theorem timeInt_abs_le {f g : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t) (hfg : ∀ r, |f r| ≤ g r)
    (hg : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc (0 : ℝ) t)) :
    |timeInt s f| ≤ timeInt t g := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right (by exact_mod_cast hst)
  have h1 : |timeInt s f| ≤ timeInt s g := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (f := fun r : ℝ => f r.toNNReal) (hg.mono_set hsub)
      (Eventually.of_forall fun r => hfg _)
  refine h1.trans (setIntegral_mono_set hg ?_ (Eventually.of_forall hsub))
  exact Eventually.of_forall fun r => (abs_nonneg _).trans (hfg _)

theorem toNNReal_min (t : ℝ≥0) (r : ℝ) : (min (t : ℝ) r).toNNReal = min t r.toNNReal := by
  have h1 : (min (t : ℝ) r).toNNReal = min (t : ℝ).toNNReal r.toNNReal :=
    Monotone.map_min (f := Real.toNNReal) fun _ _ h => Real.toNNReal_le_toNNReal h
  rw [h1, Real.toNNReal_coe]

theorem coe_min_toNNReal {t : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) :
    ((min t r.toNNReal : ℝ≥0) : ℝ) = min (t : ℝ) r := by
  rw [NNReal.coe_min, Real.coe_toNNReal _ hr]

section comp

variable {α : Type*} [MeasurableSpace α]

theorem meas_u (hu : Measurable (Function.uncurry u)) {s : α → ℝ≥0} {e : α → Ω} (hs : Measurable s)
    (he : Measurable e) : Measurable fun x => u (s x) (e x) := hu.comp (hs.prodMk he)

theorem Fam.meas_drift (hW : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) {r : α → ℝ}
    {v : α → D.H} (hr : Measurable r) (hv : Measurable v) :
    Measurable fun x => D.drift (v x) (W (clp a c (r x))) := by
  have h1 := (hW.measurable_drift (D := D) ha hac hc).comp (hr.prodMk hv)
  simpa only [Function.comp_def] using h1

theorem Fam.meas_pair (hW : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) {r : α → ℝ}
    {v : α → D.H} (hr : Measurable r) (hv : Measurable v) :
    Measurable fun x => D.pair (v x) (W (clp a c (r x))) :=
  (hW.measurable_pair ha hac hc).comp (hr.prodMk hv)

end comp

/-- The noise at time `min τ r`, tested with the time derivative of the moving test at time `r`. -/
noncomputable def frz (h : D.H) (u : ℝ≥0 → Ω → D.H) (W : ℝ → E3 → E3) (τ : Ω → ℝ≥0) (a c : ℝ)
    (p : Ω × ℝ) : ℝ :=
  noise h (fun s => u s p.1) (dtW W (clp a c (p.2 + a))) (min (τ p.1) p.2.toNNReal)

theorem measurable_frz (hu : Measurable (Function.uncurry u)) (hW : Fam ρ W) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) :
    Measurable (frz h u W τ a c) := by
  have hm := Sto.measurable_min hτ
  have hr : Measurable fun p : Ω × ℝ => p.2 + a := measurable_snd.add_const a
  have h1 : Measurable fun p : Ω × ℝ =>
      D.pair (u (min (τ p.1) p.2.toNNReal) p.1) (dtW W (clp a c (p.2 + a))) :=
    hW.dtW.meas_pair ha hac hc hr (meas_u hu hm measurable_fst)
  have h2 : Measurable fun p : Ω × ℝ => D.pair h (dtW W (clp a c (p.2 + a))) :=
    hW.dtW.meas_pair ha hac hc hr measurable_const
  have h3 : Measurable fun x : ℝ≥0 × (Ω × ℝ) =>
      D.drift (u x.1 x.2.1) (dtW W (clp a c (x.2.2 + a))) :=
    hW.dtW.meas_drift ha hac hc (hr.comp measurable_snd)
      (meas_u hu measurable_fst (measurable_fst.comp measurable_snd))
  have h4 : Measurable fun p : Ω × ℝ => timeInt (min (τ p.1) p.2.toNNReal) fun s =>
      D.drift (u s p.1) (dtW W (clp a c (p.2 + a))) :=
    (measurable_timeInt (f := fun (s : ℝ≥0) (p : Ω × ℝ) =>
      D.drift (u s p.1) (dtW W (clp a c (p.2 + a)))) h3).comp (hm.prodMk measurable_id)
  have h5 := (h1.sub h2).sub h4
  unfold frz noise
  exact h5

/-- The frozen noise is integrable and its integral vanishes. -/
theorem Sto.frz_integral (X : Sto P ℱ u h T K) (hW : Fam ρ W) (hρ : ρ < 1 / 2)
    (hs : ∀ q ∈ Ioo (0 : ℝ) 1, D.IsSolTest (D.ext (dtW W q))) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T) {a : ℝ} (ha : 0 < a)
    (hc : T + a < 1) :
    Integrable (frz h u W τ a (T + a)) (P.prod (volume.restrict (Icc (0 : ℝ) T))) ∧
      ∫ p, frz h u W τ a (T + a) p ∂P.prod (volume.restrict (Icc (0 : ℝ) T)) = 0 := by
  haveI := X.prob
  have hac : a ≤ T + a := by linarith [T.coe_nonneg]
  have hτm := stopping_measurable hτ
  obtain ⟨M, hM0, hM⟩ := hW.dtW.bound (D := D) ha hc
  have hcl : ∀ r, clp a (T + a) (r + a) ∈ Icc a (T + a) := fun r => clp_mem hac _
  have hcl' : ∀ r, clp a (T + a) (r + a) ∈ Ioo (0 : ℝ) 1 := fun r => Icc_subset_Ioo ha hc (hcl r)
  have hi : Integrable (frz h u W τ a (T + a)) (P.prod (volume.restrict (Icc (0 : ℝ) T))) := by
    have b1 : Integrable (fun p : Ω × ℝ => M * (1 + ‖u (min (τ p.1) p.2.toNNReal) p.1‖ ^ 2))
        (P.prod (volume.restrict (Icc (0 : ℝ) T))) :=
      ((integrable_const 1).add (X.box_min hτ hT)).const_mul M
    have b2 : Integrable (fun p : Ω × ℝ => M * (1 + ‖u p.2.toNNReal p.1‖ ^ 2))
        (P.prod (volume.restrict (Icc (0 : ℝ) T))) :=
      ((integrable_const 1).add X.box_full).const_mul M
    have b3 : Integrable (fun p : Ω × ℝ => timeInt T fun s => M * (1 + ‖u s p.1‖ ^ 2))
        (P.prod (volume.restrict (Icc (0 : ℝ) T))) :=
      b2.integral_prod_left.comp_fst _
    refine ((b1.add (integrable_const (M * (1 + ‖h‖ ^ 2)))).add b3).mono'
      (measurable_frz X.meas hW hτm ha hac hc).aestronglyMeasurable ?_
    have h4 : ∀ᵐ p ∂P.prod (volume.restrict (Icc (0 : ℝ) T)),
        IntegrableOn (fun r : ℝ => M * (1 + ‖u r.toNNReal p.1‖ ^ 2)) (Icc (0 : ℝ) T) :=
      Measure.quasiMeasurePreserving_fst.ae b2.prod_right_ae
    filter_upwards [h4] with p hp
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (hM _ (hcl _) _).1
    · exact (hM _ (hcl _) _).1
    · exact timeInt_abs_le (g := fun s => M * (1 + ‖u s p.1‖ ^ 2)) ((min_le_left _ _).trans (hT p.1))
        (fun s => (hM _ (hcl _) _).2) hp
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
  have h5 := (X.mean _ (hs _ (hcl' r)) (fun ω => min (τ ω) r.toNNReal) (Sto.stopping_min hτ _)
    fun ω => (min_le_left _ _).trans (hT ω)).2
  have h6 : ∀ ω, frz h u W τ a (T + a) (ω, r) = noise h (fun s => u s ω)
      (D.ext (dtW W (clp a (T + a) (r + a)))) (min (τ ω) r.toNNReal) := fun ω =>
    (noise_ext (hW.dtW.tsupport_subset hρ (hcl' r)) _ _).symm
  simp only [h6, Pi.zero_apply]
  exact h5

/-- The identity along one path. -/
theorem moving_path (hu : Measurable (Function.uncurry u)) (hW : Fam ρ W) {a : ℝ} (ha : 0 < a)
    (hc : T + a < 1) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω)
    (hi : IntegrableOn (fun r : ℝ => ‖u r.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) :
    D.pair (u t ω) (W (t + a)) = D.pair h (W a)
      + timeInt t (fun s => D.drift (u s ω) (W (s + a)) + D.pair (u s ω) (dtW W (s + a)))
      + noise h (fun s => u s ω) (W (T + a)) t
      - ∫ r in Icc (0 : ℝ) T, frz h u W (fun _ => t) a (T + a) (ω, r) := by
  have hac : a ≤ T + a := by linarith [T.coe_nonneg]
  have hq : ∀ r ∈ Icc (0 : ℝ) T, r + a ∈ Icc a (T + a) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hq' : ∀ r ∈ Icc (0 : ℝ) T, r + a ∈ Ioo (0 : ℝ) 1 := fun r hr => Icc_subset_Ioo ha hc (hq r hr)
  have hcl : ∀ r ∈ Icc (0 : ℝ) T, clp a (T + a) (r + a) = r + a := fun r hr => clp_eq (hq r hr)
  obtain ⟨M, hM0, hM⟩ := hW.dtW.bound (D := D) ha hc
  obtain ⟨M', hM0', hM'⟩ := hW.bound (D := D) ha hc
  have huω : Measurable fun s : ℝ => u s.toNNReal ω :=
    hu.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have ik : ∀ m : ℝ, IntegrableOn (fun s : ℝ => m * (1 + ‖u s.toNNReal ω‖ ^ 2)) (Icc (0 : ℝ) T) :=
    fun m => ((integrableOn_const (by simp)).add hi).const_mul m
  have shift : ∀ {G : ℝ → ℝ} {G' : ℝ} {r : ℝ}, HasDerivAt G G' (r + a) →
      HasDerivAt (fun r => G (r + a)) G' r := fun hG => hG.comp_add_const _ _
  have cs : ∀ {G : ℝ → ℝ}, (∀ q ∈ Ioo (0 : ℝ) 1, ContinuousAt G q) →
      ContinuousOn (fun r => G (r + a)) (Icc (0 : ℝ) T) := fun hG r hr =>
    (ContinuousAt.comp (f := fun r => r + a) (hG _ (hq' r hr))
      (continuous_add_const a).continuousAt).continuousWithinAt
  have key := path_identity (T := (T : ℝ)) (τ := (t : ℝ)) t.coe_nonneg (by exact_mod_cast ht)
    (κ := fun s => M * (1 + ‖u s.toNNReal ω‖ ^ 2)) (ik M)
    (Ah := fun r => D.pair h (W (r + a))) (Ah' := fun r => D.pair h (dtW W (r + a)))
    (A := fun s r => D.pair (u s.toNNReal ω) (W (r + a)))
    (A' := fun s r => D.pair (u s.toNNReal ω) (dtW W (r + a)))
    (B := fun s r => D.drift (u s.toNNReal ω) (W (r + a)))
    (B' := fun s r => D.drift (u s.toNNReal ω) (dtW W (r + a)))
    (fun r hr => shift (hW.hasDerivAt_pair h (hq' r hr)))
    (cs fun q hq => (hW.dtW.hasDerivAt_pair h hq).continuousAt)
    (fun s r hr => shift (hW.hasDerivAt_pair _ (hq' r hr)))
    (fun s => cs fun q hq => (hW.dtW.hasDerivAt_pair _ hq).continuousAt)
    (fun s r hr => shift (hW.hasDerivAt_drift _ (hq' r hr)))
    (fun s => cs fun q hq => (hW.dtW.hasDerivAt_drift _ hq).continuousAt) ?_
    (fun s hs r hr => (hM _ (hq r hr) _).2) ?_ ?_ ?_
  · have e1 : ∀ s : ℝ≥0, (s : ℝ).toNNReal = s := fun s => Real.toNNReal_coe
    have e2 : ∫ s in Icc (0 : ℝ) t, (D.drift (u s.toNNReal ω) (W (s + a))
          + D.pair (u s.toNNReal ω) (dtW W (s + a)))
        = timeInt t (fun s => D.drift (u s ω) (W (s + a)) + D.pair (u s ω) (dtW W (s + a))) := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [Real.coe_toNNReal s hs.1]
    have e3 : ∫ r in Icc (0 : ℝ) T, (D.pair (u (min (t : ℝ) r).toNNReal ω) (dtW W (r + a))
          - D.pair h (dtW W (r + a))
          - ∫ s in Icc (0 : ℝ) (min (t : ℝ) r), D.drift (u s.toNNReal ω) (dtW W (r + a)))
        = ∫ r in Icc (0 : ℝ) T, frz h u W (fun _ => t) a (T + a) (ω, r) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      simp only [frz, noise, timeInt, hcl r hr, toNNReal_min, coe_min_toNNReal hr.1]
    simp only [e1, zero_add] at key
    rw [e2, e3] at key
    have e4 : noise h (fun s => u s ω) (W (T + a)) t = D.pair (u t ω) (W (T + a))
        - D.pair h (W (T + a)) - ∫ s in Icc (0 : ℝ) t, D.drift (u s.toNNReal ω) (W (T + a)) := rfl
    rw [e4]
    linarith
  · have h1 : Measurable fun p : ℝ × ℝ => D.drift (u p.1.toNNReal ω)
        (dtW W (clp a (T + a) (p.2 + a))) :=
      hW.dtW.meas_drift ha hac hc (measurable_snd.add_const a) (huω.comp measurable_fst)
    refine h1.aestronglyMeasurable.congr ?_
    have h2 : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T)),
        p.2 ∈ Icc (0 : ℝ) T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h2] with p hp
    simp only [Function.uncurry, hcl p.2 hp]
  · have hT1 : (T : ℝ) + a ∈ Ioo (0 : ℝ) 1 := hq' T ⟨hT0, le_rfl⟩
    refine (ik M').mono' ((hW.continuous_drift hT1).measurable.comp huω).aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => (hM' _ (hq T ⟨hT0, le_rfl⟩) _).2
  · have h1 : Measurable fun s : ℝ => D.drift (u s.toNNReal ω) (W (clp a (T + a) (s + a))) :=
      hW.meas_drift ha hac hc (measurable_id.add_const a) huω
    refine (ik M').mono' (h1.aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [hcl s hs]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hM' _ (hq s hs) _).2
  · have h1 : Measurable fun s : ℝ => D.pair (u s.toNNReal ω) (dtW W (clp a (T + a) (s + a))) :=
      hW.dtW.meas_pair ha hac hc (measurable_id.add_const a) huω
    refine (ik M).mono' (h1.aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [hcl s hs]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hM _ (hq s hs) _).1

theorem int_combine {F F₁ F₂ F₃ : Ω → ℝ} (h : F =ᵐ[P] fun ω => F₁ ω + F₂ ω - F₃ ω)
    (i₁ : Integrable F₁ P) (i₂ : Integrable F₂ P) (i₃ : Integrable F₃ P) :
    Integrable F P ∧ ∫ ω, F ω ∂P = (∫ ω, F₁ ω ∂P) + (∫ ω, F₂ ω ∂P) - ∫ ω, F₃ ω ∂P := by
  have i4 : Integrable (fun ω => F₁ ω + F₂ ω) P := i₁.add i₂
  refine ⟨(i4.sub i₃).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_sub i4 i₃, integral_add i₁ i₂]

/-- The equation in the mean with a moving test, at a stopping time. -/
theorem Sto.moving_test (X : Sto P ℱ u h T K) (hW : Fam ρ W) (hρ : ρ < 1 / 2)
    (hs : ∀ q ∈ Ioo (0 : ℝ) 1, D.IsSolTest (D.ext (W q)))
    (hs' : ∀ q ∈ Ioo (0 : ℝ) 1, D.IsSolTest (D.ext (dtW W q))) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T) {a : ℝ} (ha : 0 < a)
    (hc : T + a < 1) :
    Integrable (fun ω => D.pair (u (τ ω) ω) (W (τ ω + a))) P ∧
    Integrable (fun p : Ω × ℝ => D.drift (u p.2.toNNReal p.1) (W (p.2.toNNReal + a))
      + D.pair (u p.2.toNNReal p.1) (dtW W (p.2.toNNReal + a))) (nu P τ) ∧
    ∫ ω, D.pair (u (τ ω) ω) (W (τ ω + a)) ∂P = D.pair h (W a)
      + ∫ p, (D.drift (u p.2.toNNReal p.1) (W (p.2.toNNReal + a))
        + D.pair (u p.2.toNNReal p.1) (dtW W (p.2.toNNReal + a))) ∂nu P τ := by
  haveI := X.prob
  have hτm := stopping_measurable hτ
  have hac : a ≤ T + a := by linarith [T.coe_nonneg]
  have hq : ∀ s : ℝ≥0, s ≤ T → (s : ℝ) + a ∈ Icc a (T + a) := fun s hs =>
    ⟨by linarith [s.coe_nonneg], by gcongr⟩
  have hum : Measurable fun p : Ω × ℝ => u p.2.toNNReal p.1 :=
    X.meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hrm : Measurable fun p : Ω × ℝ => ((p.2.toNNReal : ℝ) + a) :=
    (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_snd)).add_const a
  obtain ⟨M, hM0, hM⟩ := hW.dtW.bound (D := D) ha hc
  obtain ⟨M', hM0', hM'⟩ := hW.bound (D := D) ha hc
  have hreg : ∀ᵐ p ∂nu P τ, p.2.toNNReal ≤ T := by
    filter_upwards [ae_nu (P := P) hτm] with p hp
    exact (Real.toNNReal_le_iff_le_coe.2 hp.2).trans (hT p.1)
  have i1 : Integrable (fun p : Ω × ℝ => D.drift (u p.2.toNNReal p.1) (W (p.2.toNNReal + a))) (nu P τ) := by
    refine X.nu_quad hT (M := M') ?_ ?_
    · refine (hW.meas_drift ha hac hc hrm hum).aestronglyMeasurable.congr ?_
      filter_upwards [hreg] with p hp
      simp only [clp_eq (hq _ hp)]
    · filter_upwards [hreg] with p hp
      exact (hM' _ (hq _ hp) _).2
  have i2 : Integrable (fun p : Ω × ℝ => D.pair (u p.2.toNNReal p.1) (dtW W (p.2.toNNReal + a)))
      (nu P τ) := by
    refine X.nu_quad hT (M := M) ?_ ?_
    · refine (hW.dtW.meas_pair ha hac hc hrm hum).aestronglyMeasurable.congr ?_
      filter_upwards [hreg] with p hp
      simp only [clp_eq (hq _ hp)]
    · filter_upwards [hreg] with p hp
      exact (hM _ (hq _ hp) _).1
  have i3 := i1.add i2
  obtain ⟨i4, e4⟩ := integral_nu hτm (f := fun r ω => D.drift (u r ω) (W (r + a))
    + D.pair (u r ω) (dtW W (r + a))) i3
  have hT1 : (T : ℝ) + a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hc⟩
  obtain ⟨i5, e5⟩ := X.mean _ (hs _ hT1) τ hτ hT
  simp only [noise_ext (hW.tsupport_subset hρ hT1)] at i5 e5
  obtain ⟨i6, e6⟩ := X.frz_integral hW hρ hs' hτ hT ha hc
  have i7 := i6.integral_prod_left
  rw [integral_prod _ i6] at e6
  have hpath : (fun ω => D.pair (u (τ ω) ω) (W (τ ω + a))) =ᵐ[P] fun ω => D.pair h (W a)
      + timeInt (τ ω) (fun s => D.drift (u s ω) (W (s + a)) + D.pair (u s ω) (dtW W (s + a)))
      + noise h (fun s => u s ω) (W (T + a)) (τ ω)
      - ∫ r in Icc (0 : ℝ) T, frz h u W τ a (T + a) (ω, r) := by
    filter_upwards [X.box_full.prod_right_ae] with ω hω
    exact moving_path X.meas hW ha hc (hT ω) ω hω
  have i8 : Integrable (fun ω => D.pair h (W a)
      + timeInt (τ ω) (fun s => D.drift (u s ω) (W (s + a)) + D.pair (u s ω) (dtW W (s + a)))) P :=
    (integrable_const _).add i4
  obtain ⟨i9, e9⟩ := int_combine hpath i8 i5 i7
  refine ⟨i9, i3, ?_⟩
  rw [e9, e5, e6, integral_add (integrable_const _) i4, e4]
  simp

end NoFeller.Stp
