-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Base
import Mathlib

@[expose] public section

/-!
# An equation for fixed tests gives the equation for tests that move in time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

/-- `L τ q` is a functional at time `τ` applied to a test at time `q`, and `L'` the same for the time derivative of the
test. -/
structure MovPair (a b : ℝ) (L L' : ℝ → ℝ → ℝ) : Prop where
  deriv : ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Icc a b)), ∀ q ∈ Icc a b, HasDerivWithinAt (L τ) (L' τ q) (Icc a b) q
  cont : ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Icc a b)), ContinuousOn (L' τ) (Icc a b)
  int : Integrable (Function.uncurry L') (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc a b)))

theorem MovPair.add {a b : ℝ} {L L' M M' : ℝ → ℝ → ℝ} (h : MovPair a b L L') (h' : MovPair a b M M') :
    MovPair a b (fun τ q => L τ q + M τ q) fun τ q => L' τ q + M' τ q where
  deriv := by
    filter_upwards [h.deriv, h'.deriv] with τ h1 h2 q hq using (h1 q hq).add (h2 q hq)
  cont := by
    filter_upwards [h.cont, h'.cont] with τ h1 h2 using h1.add h2
  int := h.int.add h'.int

theorem MovPair.sum {ι : Type*} {a b : ℝ} (s : Finset ι) {L L' : ι → ℝ → ℝ → ℝ} (h : ∀ i ∈ s, MovPair a b (L i) (L' i)) :
    MovPair a b (fun τ q => ∑ i ∈ s, L i τ q) fun τ q => ∑ i ∈ s, L' i τ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Eventually.of_forall fun τ q _ => hasDerivWithinAt_const _ _ _, Eventually.of_forall fun τ => continuousOn_const,
      integrable_zero _ _ _⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The fundamental theorem of calculus for the second variable. -/
theorem MovPair.ftc {a b : ℝ} {f f' : ℝ → ℝ} (h1 : ∀ q ∈ Icc a b, HasDerivWithinAt f (f' q) (Icc a b) q)
    (h2 : ContinuousOn f' (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) : f b = f s + ∫ q in s..b, f' q := by
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
    (fun q hq => ((h1 q (hsub hq)).mono hsub).continuousWithinAt)
    (fun q hq => (h1 q (hsub (Ioo_subset_Icc_self hq))).hasDerivAt
      (Icc_mem_nhds (hs.1.trans_lt hq.1) hq.2))
    ((h2.mono hsub).intervalIntegrable_of_Icc hs.2)
  linarith

/-- **The equation for moving tests.** -/
theorem moving_eq {a b : ℝ} (hab : a ≤ b) {P P' L L' : ℝ → ℝ → ℝ} (hL : MovPair a b L L')
    (hP : ∀ q ∈ Icc a b, HasDerivWithinAt (P a) (P' a q) (Icc a b) q) (hP' : ContinuousOn (P' a) (Icc a b))
    (h1 : P b b = P a b + ∫ τ in a..b, L τ b)
    (h2 : ∀ q ∈ Icc a b, P' q q = P' a q + ∫ τ in a..q, L' τ q)
    (hLb : IntervalIntegrable (fun τ => L τ b) volume a b) :
    IntervalIntegrable (fun τ => L τ τ) volume a b ∧ IntervalIntegrable (fun q => P' q q) volume a b ∧
      P b b = P a a + (∫ τ in a..b, L τ τ) + ∫ q in a..b, P' q q := by
  set μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b) with hμ
  -- the triangle
  set F : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (Function.uncurry L') with hF
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hFi : Integrable F (μ.prod μ) := hL.int.indicator hm
  have e1 : ∀ τ ∈ Icc a b, ∫ q, F (τ, q) ∂μ = ∫ q in τ..b, L' τ q := fun τ hτ => by
    have h3 : (fun q => F (τ, q)) = (Ici τ).indicator (L' τ) := funext fun q => by
      by_cases hq : τ ≤ q
      · rw [indicator_of_mem (show q ∈ Ici τ from hq), hF, indicator_of_mem (show (τ, q) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from hq)]
        rfl
      · rw [indicator_of_notMem (show q ∉ Ici τ from hq), hF, indicator_of_notMem (show (τ, q) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from hq)]
    rw [h3, integral_indicator measurableSet_Ici, hμ, Measure.restrict_restrict measurableSet_Ici,
      intervalIntegral.integral_of_le hτ.2, ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext q
    constructor
    · rintro ⟨x1, x2⟩; exact ⟨x1, x2.2⟩
    · rintro ⟨x1, x2⟩; exact ⟨x1, hτ.1.trans x1, x2⟩
  have e2 : ∀ q ∈ Icc a b, ∫ τ, F (τ, q) ∂μ = ∫ τ in a..q, L' τ q := fun q hq => by
    have h3 : (fun τ => F (τ, q)) = (Iic q).indicator fun τ => L' τ q := funext fun τ => by
      by_cases hτ : τ ≤ q
      · rw [indicator_of_mem (show τ ∈ Iic q from hτ), hF, indicator_of_mem (show (τ, q) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from hτ)]
        rfl
      · rw [indicator_of_notMem (show τ ∉ Iic q from hτ), hF, indicator_of_notMem (show (τ, q) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from hτ)]
    rw [h3, integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic,
      intervalIntegral.integral_of_le hq.1, ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext τ
    constructor
    · rintro ⟨x1, x2⟩; exact ⟨x2.1, x1⟩
    · rintro ⟨x1, x2⟩; exact ⟨x2, x1, x2.trans hq.2⟩
  have hswap : ∫ τ, (∫ q, F (τ, q) ∂μ) ∂μ = ∫ q, (∫ τ, F (τ, q) ∂μ) ∂μ :=
    integral_integral_swap (f := fun τ q => F (τ, q)) hFi
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  -- the diagonal
  have hd : ∀ᵐ τ ∂μ, L τ b = L τ τ + ∫ q, F (τ, q) ∂μ := by
    filter_upwards [hL.deriv, hL.cont, ae_restrict_mem measurableSet_Icc] with τ h3 h4 h5
    rw [e1 τ h5]
    exact MovPair.ftc h3 h4 h5
  have i0 : Integrable (fun τ => ∫ q, F (τ, q) ∂μ) μ := hFi.integral_prod_left
  have i0' : Integrable (fun q => ∫ τ, F (τ, q) ∂μ) μ := hFi.integral_prod_right
  have iLb : Integrable (fun τ => L τ b) μ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hLb
  have iL : Integrable (fun τ => L τ τ) μ := by
    refine (iLb.sub i0).congr ?_
    filter_upwards [hd] with τ h3
    simp only [Pi.sub_apply]
    rw [h3]
    ring
  have hq' : ∀ᵐ q ∂μ, P' q q = P' a q + ∫ τ, F (τ, q) ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    rw [e2 q hq]
    exact h2 q hq
  have iPa : Integrable (P' a) μ := hP'.integrableOn_compact isCompact_Icc
  have iP : Integrable (fun q => P' q q) μ := (iPa.add i0').congr (by filter_upwards [hq'] with q h3 using h3.symm)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 iL, (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 iP, ?_⟩
  have conv : ∀ f : ℝ → ℝ, ∫ τ in a..b, f τ = ∫ τ, f τ ∂μ := fun f => by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have h5 : ∫ τ, L τ b ∂μ = (∫ τ, L τ τ ∂μ) + ∫ τ, (∫ q, F (τ, q) ∂μ) ∂μ := by
    rw [← integral_add iL i0]
    exact integral_congr_ae hd
  have h6 : ∫ q, P' q q ∂μ = (∫ q, P' a q ∂μ) + ∫ q, (∫ τ, F (τ, q) ∂μ) ∂μ := by
    rw [← integral_add iPa i0']
    exact integral_congr_ae hq'
  have h7 := MovPair.ftc hP hP' ha
  rw [h1, h7, conv, conv, conv, conv, h5, h6, hswap]
  ring

/-! ### Pairings with moving tests -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A test that moves in time, with its time derivative. -/
structure MovTest (a b : ℝ) (K : Set E3) (ψ ψ' : ℝ → E3 → W) : Prop where
  compact : IsCompact K
  cont : ContinuousOn (Function.uncurry ψ') (Icc a b ×ˢ univ)
  slice : ∀ q ∈ Icc a b, Continuous (ψ q)
  deriv : ∀ q ∈ Icc a b, ∀ y, HasDerivWithinAt (fun q => ψ q y) (ψ' q y) (Icc a b) q
  zero : ∀ q ∈ Icc a b, ∀ y ∉ K, ψ q y = 0
  zero' : ∀ q ∈ Icc a b, ∀ y ∉ K, ψ' q y = 0

theorem MovTest.bound {a b : ℝ} {K : Set E3} {ψ ψ' : ℝ → E3 → W} (h : MovTest a b K ψ ψ') :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ Icc a b, ∀ y, ‖ψ' q y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod h.compact).exists_bound_of_continuousOn
    (h.cont.mono (prod_mono le_rfl (subset_univ _)))
  refine ⟨max M 0, le_max_right _ _, fun q hq y => ?_⟩
  by_cases hy : y ∈ K
  · exact (hM (q, y) ⟨hq, hy⟩).trans (le_max_left _ _)
  · rw [h.zero' q hq y hy, norm_zero]
    exact le_max_right _ _

theorem MovTest.slice' {a b : ℝ} {K : Set E3} {ψ ψ' : ℝ → E3 → W} (h : MovTest a b K ψ ψ') {q : ℝ} (hq : q ∈ Icc a b) :
    Continuous (ψ' q) := by
  have : Continuous fun y : E3 => (q, y) := by fun_prop
  exact continuousOn_univ.1 (h.cont.comp this.continuousOn fun y _ => ⟨hq, mem_univ _⟩)

/-- The derivative of a pairing with a moving test. -/
theorem MovTest.hasDeriv {a b : ℝ} {K : Set E3} {ψ ψ' : ℝ → E3 → W} (h : MovTest a b K ψ ψ') {c : E3 → W}
    (hc : IntegrableOn c K) {q : ℝ} (hq : q ∈ Icc a b) :
    HasDerivWithinAt (fun q => ∫ y, (inner ℝ (c y) (ψ q y) : ℝ)) (∫ y, inner ℝ (c y) (ψ' q y)) (Icc a b) q := by
  obtain ⟨M, hM0, hM⟩ := h.bound
  have hK := h.compact.measurableSet
  have hset : ∀ f : E3 → W, (∀ y ∉ K, f y = 0) → ∫ y, (inner ℝ (c y) (f y) : ℝ) = ∫ y in K, inner ℝ (c y) (f y) := fun f hf =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hf y hy, inner_zero_right]).symm
  have e1 : ∀ q ∈ Icc a b, ∫ y, (inner ℝ (c y) (ψ q y) : ℝ) = ∫ y in K, inner ℝ (c y) (ψ q y) := fun q hq => hset _ (h.zero q hq)
  rw [hset _ (h.zero' q hq)]
  refine HasDerivWithinAt.congr_of_mem ?_ e1 hq
  rw [hasDerivWithinAt_iff_tendsto_slope]
  -- difference quotients
  have hq0 : ∀ q ∈ Icc a b, IntegrableOn (fun y => (inner ℝ (c y) (ψ q y) : ℝ)) K := fun q hq => by
    obtain ⟨M', hM'⟩ := h.compact.exists_bound_of_continuousOn (h.slice q hq).continuousOn
    refine Integrable.mono' (hc.norm.mul_const M') (hc.aestronglyMeasurable.inner (h.slice q hq).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK] with y hy
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM' y hy) (norm_nonneg _))
  have hsl : ∀ q' ∈ Icc a b \ {q}, slope (fun q => ∫ y in K, (inner ℝ (c y) (ψ q y) : ℝ)) q q'
      = ∫ y in K, inner ℝ (c y) (slope (fun q => ψ q y) q q') := fun q' hq' => by
    rw [slope_def_field, ← integral_sub (hq0 q' hq'.1) (hq0 q hq), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [slope, vsub_eq_sub, inner_smul_right, inner_sub_right]
    ring
  have key : Tendsto (fun q' => ∫ y in K, (inner ℝ (c y) (slope (fun q => ψ q y) q q') : ℝ)) (𝓝[Icc a b \ {q}] q)
      (𝓝 (∫ y in K, inner ℝ (c y) (ψ' q y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖c y‖ * M) ?_ ?_ (hc.norm.mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with q' hq'
      refine hc.aestronglyMeasurable.inner ?_
      simp only [slope, vsub_eq_sub]
      exact (((h.slice q' hq'.1).sub (h.slice q hq)).const_smul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with q' hq'
      refine Eventually.of_forall fun y => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h3 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun q => ψ q y) (C := M)
        (fun x hx => h.deriv x hx y) (fun x hx => hM x hx y) hq hq'.1
      have h4 : q' - q ≠ 0 := sub_ne_zero.2 hq'.2
      simp only [slope, vsub_eq_sub, norm_smul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 h4), mul_comm]
      exact h3
    · refine Eventually.of_forall fun y => ?_
      have h3 := hasDerivWithinAt_iff_tendsto_slope.1 (h.deriv q hq y)
      exact (tendsto_const_nhds.inner h3)
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q' hq' using (hsl q' hq').symm

theorem MovTest.contOn {a b : ℝ} {K : Set E3} {ψ ψ' : ℝ → E3 → W} (h : MovTest a b K ψ ψ') {c : E3 → W}
    (hc : IntegrableOn c K) : ContinuousOn (fun q => ∫ y, (inner ℝ (c y) (ψ' q y) : ℝ)) (Icc a b) := by
  obtain ⟨M, hM0, hM⟩ := h.bound
  have hset : ∀ q ∈ Icc a b, ∫ y, (inner ℝ (c y) (ψ' q y) : ℝ) = ∫ y in K, inner ℝ (c y) (ψ' q y) := fun q hq =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [h.zero' q hq y hy, inner_zero_right]).symm
  refine ContinuousOn.congr ?_ hset
  intro q hq
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖c y‖ * M) ?_ ?_ (hc.norm.mul_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with q' hq'
    exact hc.aestronglyMeasurable.inner (h.slice' hq').aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q' hq'
    exact Eventually.of_forall fun y => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM q' hq' y) (norm_nonneg _))
  · refine Eventually.of_forall fun y => tendsto_const_nhds.inner ?_
    have h3 : ContinuousWithinAt (Function.uncurry ψ') (Icc a b ×ˢ univ) (q, y) := h.cont (q, y) ⟨hq, mem_univ _⟩
    have h4 : ContinuousWithinAt (fun q' : ℝ => (q', y)) (Icc a b) q := by fun_prop
    exact ContinuousWithinAt.comp (g := Function.uncurry ψ') (f := fun q' : ℝ => (q', y)) (t := Icc a b ×ˢ univ) (x := q)
      h3 h4 fun q' hq' => ⟨hq', mem_univ _⟩

/-- The pairing of a measurable family of fields with a moving test. -/
theorem MovTest.pair [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] {a b : ℝ} {K : Set E3}
    {ψ ψ' : ℝ → E3 → W} (h : MovTest a b K ψ ψ') {c : ℝ → E3 → W}
    (hc : Integrable (Function.uncurry c) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K))) :
    MovPair a b (fun τ q => ∫ y, inner ℝ (c τ y) (ψ q y)) fun τ q => ∫ y, inner ℝ (c τ y) (ψ' q y) where
  deriv := by
    filter_upwards [hc.prod_right_ae] with τ hτ q hq using h.hasDeriv hτ hq
  cont := by
    filter_upwards [hc.prod_right_ae] with τ hτ using h.contOn hτ
  int := by
    obtain ⟨M, hM0, hM⟩ := h.bound
    set μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b) with hμ
    set ν : Measure E3 := (volume : Measure E3).restrict K with hν
    have hKf : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact h.compact.measure_lt_top⟩
    -- a function on `(τ, q) × y`
    have m1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × E3 => c p.1.1 p.2) ((μ.prod μ).prod ν) := by
      have hq : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × E3 => (p.1.1, p.2)) ((μ.prod μ).prod ν) (μ.prod ν) := by
        have := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).prodMap (QuasiMeasurePreserving.id ν)
        exact this
      exact hc.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    have m2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × E3 => ψ' p.1.2 p.2) ((μ.prod μ).prod ν) := by
      have h3 : AEStronglyMeasurable (Function.uncurry ψ') (μ.prod ν) := by
        rw [hμ, hν, Measure.prod_restrict]
        exact (h.cont.mono (prod_mono le_rfl (subset_univ _))).aestronglyMeasurable
          (measurableSet_Icc.prod h.compact.measurableSet)
      have hq : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × E3 => (p.1.2, p.2)) ((μ.prod μ).prod ν) (μ.prod ν) := by
        have := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).prodMap (QuasiMeasurePreserving.id ν)
        exact this
      exact h3.comp_quasiMeasurePreserving hq
    have m3 : AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ y, (inner ℝ (c p.1 y) (ψ' p.2 y) : ℝ) ∂ν) (μ.prod μ) := by
      have m12 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × E3 => (inner ℝ (c p.1.1 p.2) (ψ' p.1.2 p.2) : ℝ)) ((μ.prod μ).prod ν) :=
        m1.inner m2
      exact m12.integral_prod_right'
    have hset : ∀ᵐ p ∂μ.prod μ, Function.uncurry (fun τ q => ∫ y, (inner ℝ (c τ y) (ψ' q y) : ℝ)) p
        = ∫ y, (inner ℝ (c p.1 y) (ψ' p.2 y) : ℝ) ∂ν := by
      have : ∀ᵐ p ∂μ.prod μ, p.2 ∈ Icc a b := by
        rw [hμ, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp using hp.2
      filter_upwards [this] with p hp
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [h.zero' _ hp y hy, inner_zero_right]).symm
    have hμf : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have i1 : Integrable (fun τ => ∫ y, ‖c τ y‖ ∂ν) μ := hc.integral_norm_prod_left
    have i2 : Integrable (fun p : ℝ × ℝ => (∫ y, ‖c p.1 y‖ ∂ν) * M) (μ.prod μ) :=
      (i1.mul_prod (integrable_const (1 : ℝ) (μ := μ))).congr (Eventually.of_forall fun p => mul_one _) |>.mul_const M
    refine Integrable.mono' i2 (m3.congr (by filter_upwards [hset] with p hp using hp.symm)) ?_
    have h5 : ∀ᵐ p ∂μ.prod μ, Integrable (c p.1) ν :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hc.prod_right_ae
    have h6 : ∀ᵐ p ∂μ.prod μ, p.2 ∈ Icc a b := by
      rw [hμ, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp using hp.2
    filter_upwards [hset, h5, h6] with p hp h7 h8
    rw [hp, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (h7.norm.mul_const M) (Eventually.of_forall fun y => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _ h8 y) (norm_nonneg _))

end NoFeller.Pth
