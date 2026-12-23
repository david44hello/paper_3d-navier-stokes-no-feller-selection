-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.VbFacts
public import NoFeller.Stopped.ApproxTests

@[expose] public section

/-!
# Section 6: measurability and size of the tested terms, and the region below a random time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

variable {D : Dom}

/-! ### Quadratic functionals of the velocity -/

/-- `∫ u · a + u · (B u)`: the pairing with a test and the drift have this form. -/
noncomputable def quad (D : Dom) (u : D.H) (a : E3 → E3) (B : E3 → E3 →L[ℝ] E3) : ℝ :=
  ∫ x, (inner ℝ (u.1 x) (a x) + inner ℝ (u.1 x) (B x (u.1 x))) ∂D.vol

theorem drift_eq_quad (u : D.H) (φ : E3 → E3) : D.drift u φ = quad D u (lap3 φ) (fderiv ℝ φ) := rfl

theorem pair_eq_quad (u : D.H) (φ : E3 → E3) : D.pair u φ = quad D u φ fun _ => 0 := by
  simp [quad, Dom.pair]

theorem integrable_inner_L2 (u v : D.L2) : Integrable (fun x => (inner ℝ (u x) (v x) : ℝ)) D.vol :=
  L2.integrable_inner u v

theorem integrable_norm_sq (u : D.L2) : Integrable (fun x => ‖u x‖ ^ 2) D.vol :=
  (Lp.memLp u).integrable_norm_pow (by simp)

theorem integral_norm_sq (u : D.L2) : ∫ x, ‖u x‖ ^ 2 ∂D.vol = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)

theorem continuous_quad {a : E3 → E3} {B : E3 → E3 →L[ℝ] E3} (ha : MemLp a 2 D.vol)
    (hB : MemLp B ∞ D.vol) : Continuous fun u : D.H => quad D u a B := by
  set T : D.L2 →L[ℝ] D.L2 :=
    (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)).holderL D.vol ∞ 2 2 (hB.toLp B) with hT
  have h : ∀ u : D.H, quad D u a B = inner ℝ u.1 (ha.toLp a) + inner ℝ u.1 (T u.1) := by
    intro u
    rw [L2.inner_def, L2.inner_def, ← integral_add (integrable_inner_L2 _ _) (integrable_inner_L2 _ _)]
    refine integral_congr_ae ?_
    have h1 := (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)).coeFn_holder (r := 2) (hB.toLp B) u.1
    filter_upwards [ha.coeFn_toLp, hB.coeFn_toLp, h1] with x h2 h3 h4
    have h5 : T u.1 x = B x (u.1 x) := by
      rw [← h3]; exact h4
    rw [h2, h5]
  simp only [h]
  have hc : Continuous fun u : D.H => u.1 := continuous_subtype_val
  exact (hc.inner continuous_const).add (hc.inner (T.continuous.comp hc))

theorem quad_abs_le {a : E3 → E3} {B : E3 → E3 →L[ℝ] E3} {M : ℝ} {S : Set E3} (hM : 0 ≤ M)
    (hS : MeasurableSet S) (hSf : D.vol S < ⊤) (ha : ∀ᵐ x ∂D.vol, ‖a x‖ ≤ S.indicator (fun _ => M) x)
    (hB : ∀ᵐ x ∂D.vol, ‖B x‖ ≤ M) (u : D.H) :
    |quad D u a B| ≤ M * ((D.vol S).toReal + 2 * ‖u‖ ^ 2) := by
  have hi : Integrable (fun x => S.indicator (fun _ => M) x + 2 * M * ‖u.1 x‖ ^ 2) D.vol :=
    ((integrable_indicator_iff hS).2 (integrableOn_const hSf.ne)).add
      ((integrable_norm_sq u.1).const_mul _)
  rw [← Real.norm_eq_abs, quad]
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · filter_upwards [ha, hB] with x h1 h2
    have h3 : ‖(inner ℝ (u.1 x) (a x) : ℝ)‖ ≤ ‖u.1 x‖ * ‖a x‖ := norm_inner_le_norm _ _
    have h4 : ‖(inner ℝ (u.1 x) (B x (u.1 x)) : ℝ)‖ ≤ ‖u.1 x‖ * (M * ‖u.1 x‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((B x).le_of_opNorm_le h2 _) (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖u.1 x‖ * ‖a x‖ ≤ S.indicator (fun _ => M) x + M * ‖u.1 x‖ ^ 2 := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx] at h1 ⊢
        have h6 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (u.1 x))
        nlinarith [mul_nonneg hM (sq_nonneg (‖u.1 x‖ - 1)), mul_nonneg hM (sq_nonneg (‖u.1 x‖))]
      · rw [indicator_of_notMem hx] at h1 ⊢
        have h6 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (u.1 x))
        nlinarith [mul_nonneg hM (sq_nonneg (‖u.1 x‖))]
    nlinarith
  · rw [integral_add ((integrable_indicator_iff hS).2 (integrableOn_const hSf.ne))
      ((integrable_norm_sq u.1).const_mul _), integral_indicator hS, setIntegral_const,
      integral_const_mul, integral_norm_sq]
    simp only [smul_eq_mul, Measure.real]
    have : ‖u.1‖ = ‖u‖ := rfl
    rw [this]; ring

/-! ### Tests -/

theorem isTest_fderiv_clm {φ : E3 → E3} (h : D.IsTest φ) : D.IsTest (fderiv ℝ φ) where
  smooth := h.smooth.fderiv_right (by simp)
  support := fun hD => (h.support hD).fderiv ℝ
  periodic := fun hD k x => by
    have : (fun y => φ (y + latt k)) = φ := funext (h.periodic hD k)
    rw [← fderiv_comp_add_right, this]

theorem continuous_drift {φ : E3 → E3} (h : D.IsTest φ) : Continuous fun u : D.H => D.drift u φ :=
  continuous_quad ((isTest_lap3 h).memLp 2) ((isTest_fderiv_clm h).memLp ∞)

theorem continuous_pair {φ : E3 → E3} (h : D.IsTest φ) : Continuous fun u : D.H => D.pair u φ := by
  have h0 : MemLp (fun _ : E3 => (0 : E3 →L[ℝ] E3)) ∞ D.vol :=
    memLp_top_of_bound aestronglyMeasurable_const 0 (Eventually.of_forall fun _ => norm_zero.le)
  have h1 := continuous_quad (D := D) (h.memLp 2) h0
  simpa only [pair_eq_quad] using h1

theorem exists_test_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E3 → G}
    (h : D.IsTest φ) : ∃ M R, 0 ≤ M ∧ ∀ᵐ x ∂D.vol,
      ‖φ x‖ ≤ (Metric.closedBall (0 : E3) R).indicator (fun _ => M) x := by
  obtain ⟨C, hC0, hC⟩ := h.bdd
  obtain ⟨R, hR0, hR⟩ := h.zero_far
  refine ⟨C, R, hC0, ?_⟩
  filter_upwards [ae_mem_cell D] with x hx
  by_cases hxR : x ∈ Metric.closedBall (0 : E3) R
  · rw [indicator_of_mem hxR]; exact hC x
  · rw [indicator_of_notMem hxR]
    rw [mem_closedBall_zero_iff, not_le] at hxR
    have := hR x 0 hx (by simpa using hxR)
    rw [add_zero] at this
    rw [this, norm_zero]

/-- The drift tested with `φ` grows at most quadratically. -/
theorem drift_abs_le {φ : E3 → E3} (h : D.IsTest φ) :
    ∃ M, 0 ≤ M ∧ ∀ u : D.H, |D.drift u φ| ≤ M * (1 + ‖u‖ ^ 2) := by
  obtain ⟨M, R, hM, hφ⟩ := exists_test_bound (isTest_lap3 h)
  obtain ⟨C, hC0, hC⟩ := (isTest_fderiv_clm h).bdd
  set K : ℝ := max M C with hK
  have hK0 : 0 ≤ K := hM.trans (le_max_left _ _)
  set m : ℝ := (D.vol (Metric.closedBall 0 R)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨K * (m + 2), by positivity, fun u => ?_⟩
  have h1 := quad_abs_le (D := D) (a := lap3 φ) (B := fderiv ℝ φ) hK0
    (measurableSet_closedBall (x := (0 : E3)) (ε := R)) (vol_closedBall_lt D R)
    (hφ.mono fun x hx => hx.trans (indicator_le_indicator (le_max_left _ _)))
    (Eventually.of_forall fun x => (hC x).trans (le_max_right _ _)) u
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  nlinarith [sq_nonneg ‖u‖, mul_nonneg hm0 (sq_nonneg ‖u‖)]

theorem pair_eq_inner {φ : E3 → E3} (h : D.IsTest φ) (u : D.H) :
    D.pair u φ = inner ℝ u.1 (tL h) := by
  rw [inner_tL]; rfl

theorem pair_sub {φ : E3 → E3} (h : D.IsTest φ) (u v : D.H) :
    D.pair (u - v) φ = D.pair u φ - D.pair v φ := by
  rw [pair_eq_inner h, pair_eq_inner h, pair_eq_inner h, ← inner_sub_left]; rfl

theorem pair_abs_le {φ : E3 → E3} (h : D.IsTest φ) (u : D.H) : |D.pair u φ| ≤ ‖u‖ * ‖tL h‖ := by
  rw [pair_eq_inner h]; exact abs_real_inner_le_norm _ _

/-! ### Joint measurability -/

instance instSecondCountableH : SecondCountableTopology D.H :=
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  haveI : SecondCountableTopology D.L2 := Lp.SecondCountableTopology
  TopologicalSpace.Subtype.secondCountableTopology _

section process

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem prog_measurable {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {u : ℝ≥0 → Ω → β}
    (h : IsProgressive ℱ u) : Measurable (Function.uncurry u) := by
  have h1 : ∀ n : ℕ, Measurable fun p : ℝ≥0 × Ω => u (min p.1 n) p.2 := by
    intro n
    have h2 : Measurable fun p : Set.Iic (n : ℝ≥0) × Ω => u p.1 p.2 :=
      (h n).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le n))) le_rfl
    have h3 : Measurable fun p : ℝ≥0 × Ω =>
        ((⟨min p.1 n, min_le_right _ _⟩ : Set.Iic (n : ℝ≥0)), p.2) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h2.comp h3
  refine measurable_of_tendsto_metrizable h1 ?_
  rw [tendsto_pi_nhds]
  intro p
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with n hn
  rw [min_eq_left ((Nat.le_ceil p.1).trans (by exact_mod_cast hn))]
  rfl

theorem stopping_measurable {τ : Ω → ℝ≥0} (h : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) :
    Measurable τ := by
  refine measurable_of_Iic fun t => ?_
  have h1 := ℱ.le t _ (h t)
  simp only [WithTop.coe_le_coe] at h1
  exact h1

/-- Time integrals are jointly measurable. -/
theorem measurable_timeInt {f : ℝ≥0 → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ≥0 × Ω => timeInt p.1 fun r => f r p.2 := by
  have h1 : ∀ p : ℝ≥0 × Ω, timeInt p.1 (fun r => f r p.2)
      = ∫ r, {q : (ℝ≥0 × Ω) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.1}.indicator
        (fun q => f q.2.toNNReal q.1.2) (p, r) := by
    intro p
    rw [timeInt, ← integral_indicator measurableSet_Icc]
    rfl
  simp only [h1]
  have hm : Measurable ({q : (ℝ≥0 × Ω) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.1}.indicator
      fun q => f q.2.toNNReal q.1.2) := by
    refine Measurable.indicator ?_ ?_
    · exact hf.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    · exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
        (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)))
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

theorem measurable_noise' {u : ℝ≥0 → Ω → D.H} (hu : Measurable (Function.uncurry u)) (h : D.H)
    {φ : E3 → E3} (hφ : D.IsTest φ) :
    Measurable fun p : ℝ≥0 × Ω => noise h (fun r => u r p.2) φ p.1 := by
  unfold noise
  refine (((continuous_pair hφ).measurable.comp hu).sub measurable_const).sub ?_
  exact measurable_timeInt (f := fun r ω => D.drift (u r ω) φ)
    ((continuous_drift hφ).measurable.comp hu)

/-! ### The region below a random time -/

/-- The measure `dP dr` on `{(ω, r) : 0 ≤ r ≤ τ(ω)}`. -/
noncomputable def nu (P : Measure Ω) (τ : Ω → ℝ≥0) : Measure (Ω × ℝ) :=
  (P.prod volume).restrict {p | 0 ≤ p.2 ∧ p.2 ≤ τ p.1}

theorem measurableSet_reg {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    MeasurableSet {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 ≤ τ p.1} :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hτ.comp measurable_fst)))

theorem ae_nu {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    ∀ᵐ p ∂nu P τ, (0 : ℝ) ≤ p.2 ∧ p.2 ≤ (τ p.1 : ℝ) := ae_restrict_mem (measurableSet_reg hτ)

theorem lintegral_nu {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : Measurable τ) {f : ℝ≥0 → Ω → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p, f p.2.toNNReal p.1 ∂nu P τ = ∫⁻ ω, timeLInt (τ ω) (fun r => f r ω) ∂P := by
  have hm : Measurable fun p : Ω × ℝ => f p.2.toNNReal p.1 :=
    hf.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  rw [nu, ← lintegral_indicator (measurableSet_reg hτ),
    lintegral_prod _ (hm.indicator (measurableSet_reg hτ)).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [timeLInt, ← lintegral_indicator measurableSet_Icc]
  rfl

theorem lintegral_nu_le {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : Measurable τ) (f : ℝ≥0 → Ω → ℝ≥0∞) :
    ∫⁻ p, f p.2.toNNReal p.1 ∂nu P τ ≤ ∫⁻ ω, timeLInt (τ ω) (fun r => f r ω) ∂P := by
  rw [nu, ← lintegral_indicator (measurableSet_reg hτ)]
  refine (lintegral_prod_le _).trans (le_of_eq (lintegral_congr fun ω => ?_))
  rw [timeLInt, ← lintegral_indicator measurableSet_Icc]
  rfl

theorem integral_nu {P : Measure Ω} [SFinite P] {τ : Ω → ℝ≥0} (hτ : Measurable τ) {f : ℝ≥0 → Ω → ℝ}
    (hf : Integrable (fun p : Ω × ℝ => f p.2.toNNReal p.1) (nu P τ)) :
    Integrable (fun ω => timeInt (τ ω) fun r => f r ω) P ∧
      ∫ ω, timeInt (τ ω) (fun r => f r ω) ∂P = ∫ p, f p.2.toNNReal p.1 ∂nu P τ := by
  have h1 : Integrable ({p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 ≤ τ p.1}.indicator
      fun p => f p.2.toNNReal p.1) (P.prod volume) :=
    (integrable_indicator_iff (measurableSet_reg hτ)).2 hf
  have h2 : ∀ ω, timeInt (τ ω) (fun r => f r ω) = ∫ r, {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 ≤ τ p.1}.indicator
      (fun p => f p.2.toNNReal p.1) (ω, r) := by
    intro ω
    rw [timeInt, ← integral_indicator measurableSet_Icc]
    rfl
  simp only [h2]
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← integral_prod _ h1, integral_indicator (measurableSet_reg hτ)]
  rfl

end process

end NoFeller.Stp
