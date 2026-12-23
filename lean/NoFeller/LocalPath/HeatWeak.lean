-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.JointTest
public import NavierStokesPrevalence.Analysis.Recovery.Linear
public import NavierStokesPrevalence.Analysis.HeatTests.Calculus
import Mathlib

@[expose] public section

/-!
# The forced heat equation with fixed tests gives the space-time form of the library
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The right side of the forced heat equation for a fixed test. -/
noncomputable def heatL (G : E3 → Fin 3 → Fin 3 → ℝ) (z : E3 → E3) (η : E3 → E3) : ℝ :=
  (∫ y, inner ℝ (z y) (lap3 η y)) + ∑ i, ∑ k, ∫ y, inner ℝ (G y i k) (fderiv ℝ η y (ej k) i)

theorem int_of_l2 {W : Type*} [NormedAddCommGroup W] {a b : ℝ} {K : Set E3} (hK : IsCompact K) {f : ℝ → E3 → W}
    (hf : MemLp (fun p : ℝ × E3 => f p.1 p.2) 2 (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K))) :
    Integrable (Function.uncurry f) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) := by
  have h1 : IsFiniteMeasure ((volume : Measure E3).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h2 : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact hf.integrable (by norm_num)

theorem JT.coord {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → E3} (h : JT J K Z) (i : Fin 3) : JT J K fun p => Z p i where
  isOpen := h.isOpen
  compact := h.compact
  smooth := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn h.smooth
  zero := fun q hq y hy => by rw [h.zero q hq y hy]; rfl

theorem heatL_zero (G : E3 → Fin 3 → Fin 3 → ℝ) (z : E3 → E3) {η : E3 → E3} (h : ∀ y, η y = 0) : heatL G z η = 0 := by
  have h0 : η = fun _ => 0 := funext h
  have h1 : lap3 (fun _ : E3 => (0 : E3)) = fun _ => 0 := funext fun y => by simp [lap3]
  rw [h0, heatL, h1]
  simp

/-- The time support of a space-time test. -/
theorem exists_time_support {σ S : ℝ} (hσS : σ < S) {ζ : ℝ × E3 → E3} (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ Ioo σ S ×ˢ (univ : Set E3)) : ∃ a a' b' b, σ < a ∧ a < a' ∧ a' ≤ b' ∧ b' < b ∧ b < S ∧
      ∀ q, q ∉ Icc a' b' → ∀ y, ζ (q, y) = 0 := by
  rcases (Prod.fst '' tsupport ζ).eq_empty_or_nonempty with he | hne
  · set δ : ℝ := (S - σ) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    refine ⟨σ + δ, σ + 2 * δ, σ + 2 * δ, σ + 3 * δ, by linarith, by linarith, le_rfl, by linarith, by rw [hδ]; linarith,
      fun q _ y => ?_⟩
    by_contra h0
    have : q ∈ Prod.fst '' tsupport ζ := ⟨(q, y), subset_tsupport ζ h0, rfl⟩
    rw [he] at this
    exact this
  · have hcomp : IsCompact (Prod.fst '' tsupport ζ) := hζc.isCompact.image continuous_fst
    obtain ⟨q₀, hq₀⟩ := hcomp.exists_isLeast hne
    obtain ⟨q₁, hq₁⟩ := hcomp.exists_isGreatest hne
    have h1 : ∀ q ∈ Prod.fst '' tsupport ζ, q ∈ Ioo σ S := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hζs hp).1
    have h2 := h1 q₀ hq₀.1
    have h3 := h1 q₁ hq₁.1
    refine ⟨(σ + q₀) / 2, q₀, q₁, (q₁ + S) / 2, by linarith [h2.1], by linarith [h2.1], hq₀.2 hq₁.1, by linarith [h3.2],
      by linarith [h3.2], fun q hq y => ?_⟩
    by_contra h0
    have h5 : q ∈ Prod.fst '' tsupport ζ := ⟨(q, y), subset_tsupport ζ h0, rfl⟩
    exact hq ⟨hq₀.2 h5, hq₁.2 h5⟩

/-- The two sides of the equation for a moving test. -/
theorem heatL_mov {a b : ℝ} {K : Set E3} {ζ : ℝ × E3 → E3} (hJ : JT univ K ζ) {G : ℝ → E3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → E3 → E3}
    (hz : Integrable (Function.uncurry z) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)))
    (hG : ∀ i k, Integrable (Function.uncurry fun τ y => G τ y i k) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K))) :
    MovPair a b (fun τ q => heatL (G τ) (z τ) fun y => ζ (q, y))
      fun τ q => heatL (G τ) (z τ) fun y => fderiv ℝ ζ (q, y) (1, 0) := by
  have hab : Icc a b ⊆ (univ : Set ℝ) := subset_univ _
  have h1 := (hJ.lapJ.movTest hab).pair hz
  have h2 := fun i k => (((hJ.dir (0, ej k)).coord i).movTest hab).pair (hG i k)
  have h3 := h1.add (MovPair.sum Finset.univ fun i _ => MovPair.sum Finset.univ fun k _ => h2 i k)
  have hu : ∀ q : ℝ, q ∈ (univ : Set ℝ) := mem_univ
  have e1 : (fun τ q => heatL (G τ) (z τ) fun y => ζ (q, y)) = fun τ q => (∫ y, inner ℝ (z τ y) (lapJ ζ (q, y)))
      + ∑ i, ∑ k, ∫ y, inner ℝ (G τ y i k) (fderiv ℝ ζ (q, y) (0, ej k) i) := by
    funext τ q
    rw [heatL]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← hJ.lapJ_slice (hu q) y]
      rfl
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hJ.fderiv_slice (hu q) y]
  have e2 : (fun τ q => heatL (G τ) (z τ) fun y => fderiv ℝ ζ (q, y) (1, 0))
      = fun τ q => (∫ y, inner ℝ (z τ y) (fderiv ℝ (lapJ ζ) (q, y) (1, 0)))
      + ∑ i, ∑ k, ∫ y, inner ℝ (G τ y i k) (fderiv ℝ (fun p => fderiv ℝ ζ p (0, ej k) i) (q, y) (1, 0)) := by
    funext τ q
    rw [heatL]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hJ.lapJ_time (hu q) y, ← (hJ.dir (1, 0)).lapJ_slice (hu q) y]
      rfl
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      have h4 : fderiv ℝ (fun p => fderiv ℝ ζ p (0, ej k) i) (q, y) (1, 0)
          = fderiv ℝ (fun p => fderiv ℝ ζ p (0, ej k)) (q, y) (1, 0) i := by
        have := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp (q, y) ((hJ.dir (0, ej k)).diffAt (hu q) y).hasFDerivAt).fderiv
        exact congrArg (fun L : ℝ × E3 →L[ℝ] ℝ => L (1, 0)) this
      rw [h4, hJ.comm (hu q) y, (hJ.dir (1, 0)).fderiv_slice (hu q) y]
  rw [e1, e2]
  exact h3

/-- **From fixed tests to space-time tests.** -/
theorem forcedHeat_of_slices {σ S : ℝ} (hσS : σ < S) {G : ℝ → E3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → E3 → E3}
    (hz1 : ∀ s ∈ Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : E3) R)))
    (hz2 : ∀ s ∈ Icc σ S, ∀ φ : E3 → ℝ, IsSmoothCompactScalar φ → ∫ y, inner ℝ (z s y) (gradScalar φ y) = 0)
    (hz : ∀ R : ℝ, 0 < R → MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo σ S)).prod (volume.restrict (Metric.ball 0 R))))
    (hG : ∀ i k, MemLp (fun p : ℝ × E3 => G p.1 p.2 i k) 2 ((volume.restrict (Ioo σ S)).prod (volume : Measure E3)))
    (heq : ∀ η, IsSmoothCompactSolenoidal η → ∀ a s, σ < a → a ≤ s → s < S →
      ∫ y, inner ℝ (z s y) (η y) = (∫ y, inner ℝ (z a y) (η y)) + ∫ τ in a..s, heatL (G τ) (z τ) η) :
    SatisfiesForcedHeatEq σ S G z := by
  refine ⟨hz1, hz2, fun ζ hζ hζc hζs hζd => ?_⟩
  obtain ⟨a, a', b', b, hσa, haa, hab', hbb, hbS, hsupp⟩ := exists_time_support hσS hζc hζs
  have hab : a ≤ b := by linarith
  have hI : Icc a b ⊆ Ioo σ S := fun q hq => ⟨hσa.trans_le hq.1, hq.2.trans_lt hbS⟩
  set K : Set E3 := Prod.snd '' tsupport ζ with hK
  have hKc : IsCompact K := hζc.isCompact.image continuous_snd
  have hJ : JT univ K ζ := ⟨isOpen_univ, hKc, hζ.contDiffOn, fun q _ y hy => by
    by_contra h0
    exact hy ⟨(q, y), subset_tsupport ζ h0, rfl⟩⟩
  have hu : ∀ q : ℝ, q ∈ (univ : Set ℝ) := mem_univ
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball_lt 0 0
  have hKR : K ⊆ Metric.ball 0 R := hR.2
  -- integrability
  have iz : Integrable (Function.uncurry z) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) :=
    int_of_l2 hKc ((hz R hR.1).mono_measure (Measure.prod_mono (Measure.restrict_mono hI le_rfl) (Measure.restrict_mono hKR le_rfl)))
  have iG : ∀ i k, Integrable (Function.uncurry fun τ y => G τ y i k) (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict K)) :=
    fun i k => int_of_l2 hKc ((hG i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hI le_rfl) Measure.restrict_le_self))
  have hL := heatL_mov (a := a) (b := b) hJ iz iG
  have hdiv0 : ∀ q ∈ (univ : Set ℝ), ∀ y, div3 (fun x => ζ (q, x)) y = 0 := fun q _ y => by
    rw [← divVec_eq_div3 ((hJ.slice (hu q)).1.differentiable (by simp) y)]
    exact hζd q y
  have hsol : ∀ q, IsSmoothCompactSolenoidal fun y => ζ (q, y) := fun q => ⟨hJ.slice (hu q), hζd q⟩
  have hsol' : ∀ q, IsSmoothCompactSolenoidal fun y => fderiv ℝ ζ (q, y) (1, 0) := fun q =>
    ⟨(hJ.dir (1, 0)).slice (hu q), fun y => by
      rw [divVec_eq_div3 (((hJ.dir (1, 0)).slice (hu q)).1.differentiable (by simp) y)]
      exact hJ.div_time hdiv0 (hu q) y⟩
  have hza : IntegrableOn (z a) K := by
    have h1 : MemLp (z a) 2 ((volume : Measure E3).restrict K) :=
      (hz1 a (Ioo_subset_Icc_self (hI (left_mem_Icc.2 hab))) R hR.1).mono_measure (Measure.restrict_mono hKR le_rfl)
    have : IsFiniteMeasure ((volume : Measure E3).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    exact h1.integrable (by norm_num)
  have hmt := hJ.movTest (a := a) (b := b) (subset_univ _)
  have hb0 : ∀ y, ζ (b, y) = 0 := hsupp b fun h => by linarith [h.2]
  have ha0 : ∀ y, ζ (a, y) = 0 := hsupp a fun h => by linarith [h.1]
  have hLb : ∀ τ, heatL (G τ) (z τ) (fun y => ζ (b, y)) = 0 := fun τ => heatL_zero _ _ hb0
  have key := moving_eq hab (P := fun s q => ∫ y, inner ℝ (z s y) (ζ (q, y)))
    (P' := fun s q => ∫ y, inner ℝ (z s y) (fderiv ℝ ζ (q, y) (1, 0))) hL
    (fun q hq => hmt.hasDeriv hza hq) (hmt.contOn hza)
    (heq _ (hsol b) a b hσa hab hbS)
    (fun q hq => heq _ (hsol' q) a q hσa hq.1 (hq.2.trans_lt hbS))
    (by simp only [hLb]; exact intervalIntegrable_const)
  obtain ⟨k1, k2, k3⟩ := key
  simp only [hb0, ha0, inner_zero_right, integral_zero, zero_add] at k3
  -- the space-time integral
  set H : ℝ → ℝ := fun s => ∫ y, (-inner ℝ (z s y) (timeDerivVec ζ s y + laplacianVec (fun x => ζ (s, x)) y)
    - ∑ i, ∑ k, G s y i k * partialDerivScalar k (fun x => ζ (s, x) i) y) with hH
  have hH0 : ∀ s ∈ Ioo σ S \ Ioo a b, H s = 0 := fun s hs => by
    have h1 : s ∉ Icc a' b' := fun h => hs.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2 : ∀ᶠ q in 𝓝 s, q ∉ Icc a' b' := isClosed_Icc.isOpen_compl.mem_nhds h1
    have h3 : (fun x => ζ (s, x)) = fun _ => 0 := funext (hsupp s h1)
    have h4 : ∀ y, timeDerivVec ζ s y = 0 := fun y => by
      have : (fun q => ζ (q, y)) =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [h2] with q hq using hsupp q hq y
      rw [timeDerivVec, this.deriv_eq, deriv_const]
    have h5 : ∀ y, laplacianVec (fun _ : E3 => (0 : E3)) y = 0 := fun y => by
      rw [laplacianVec_eq_lap3 contDiff_const]
      simp [lap3]
    have h6 : ∀ i, (fun x : E3 => ζ (s, x) i) = fun _ => 0 := fun i => funext fun x => by rw [hsupp s h1 x]; rfl
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    simp only [h3, h4, h5, h6]
    simp [partialDerivScalar]
  have hHab : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), H s = -(heatL (G s) (z s) (fun y => ζ (s, y))
      + ∫ y, inner ℝ (z s y) (fderiv ℝ ζ (s, y) (1, 0))) := by
    have r1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), IntegrableOn (z s) K :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self iz.prod_right_ae
    have r2 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ∀ i k, IntegrableOn (fun y => G s y i k) K :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (iG i k).prod_right_ae
    filter_upwards [r1, r2] with s h1 h2
    have hcts : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c f : E3 → W}, IntegrableOn c K → Continuous f →
        (∀ y ∉ K, f y = 0) → Integrable fun y => (inner ℝ (c y) (f y) : ℝ) := by
      intro W _ _ c f hc hf h0
      obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf.continuousOn
      have h3 : IntegrableOn (fun y => (inner ℝ (c y) (f y) : ℝ)) K := by
        refine Integrable.mono' (hc.norm.mul_const M) (hc.aestronglyMeasurable.inner hf.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hKc.measurableSet] with y hy
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _))
      exact (integrableOn_iff_integrable_of_support_subset fun y hy => by
        by_contra h4
        exact hy (by simp only [h0 y h4, inner_zero_right])).1 h3
    have c1 : Continuous fun y => fderiv ℝ ζ (s, y) (1, 0) := ((hJ.dir (1, 0)).slice (hu s)).1.continuous
    have c2 : Continuous (lap3 fun y => ζ (s, y)) := (contDiff_lapG (hJ.slice (hu s)).1).continuous
    have c3 : ∀ i k : Fin 3, Continuous fun y => fderiv ℝ (fun y => ζ (s, y)) y (ej k) i := fun i k =>
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp (contDiff_pd (hJ.slice (hu s)).1 (ej k)).continuous
    have z2 : ∀ y ∉ K, lap3 (fun y => ζ (s, y)) y = 0 := fun y hy => by
      have h3 := hJ.lapJ_slice (hu s) y
      rw [hJ.lapJ.zero s (hu s) y hy] at h3
      exact h3
    have z3 : ∀ i k : Fin 3, ∀ y ∉ K, fderiv ℝ (fun y => ζ (s, y)) y (ej k) i = 0 := fun i k y hy => by
      rw [hJ.fderiv_slice (hu s) y, (hJ.dir (0, ej k)).zero s (hu s) y hy]
      rfl
    have j1 := hcts h1 c1 fun y hy => (hJ.dir (1, 0)).zero s (hu s) y hy
    have j2 := hcts h1 c2 z2
    have j3 := fun i k => hcts (h2 i k) (c3 i k) (z3 i k)
    have e1 : ∀ y, (-inner ℝ (z s y) (timeDerivVec ζ s y + laplacianVec (fun x => ζ (s, x)) y)
        - ∑ i, ∑ k, G s y i k * partialDerivScalar k (fun x => ζ (s, x) i) y)
        = -((inner ℝ (z s y) (lap3 (fun y => ζ (s, y)) y)
          + ∑ i, ∑ k, inner ℝ (G s y i k) (fderiv ℝ (fun y => ζ (s, y)) y (ej k) i))
          + inner ℝ (z s y) (fderiv ℝ ζ (s, y) (1, 0))) := fun y => by
      have h3 : timeDerivVec ζ s y = fderiv ℝ ζ (s, y) (1, 0) := (hJ.hasDeriv (hu s) y).deriv
      have h4 : ∀ i k, partialDerivScalar k (fun x => ζ (s, x) i) y = fderiv ℝ (fun y => ζ (s, y)) y (ej k) i := fun i k =>
        partialDerivScalar_apply ((hJ.slice (hu s)).1.differentiable (by simp) y) i k
      rw [h3, laplacianVec_eq_lap3 (hJ.slice (hu s)).1, inner_add_right]
      simp only [h4]
      have h5 : ∀ x y : ℝ, (inner ℝ x y : ℝ) = x * y := fun x y => by simp [mul_comm]
      simp only [h5]
      ring
    have j3' : Integrable fun y => ∑ i, ∑ k, (inner ℝ (G s y i k) (fderiv ℝ (fun y => ζ (s, y)) y (ej k) i) : ℝ) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => j3 i k
    have j4 : Integrable fun y => (inner ℝ (z s y) (lap3 (fun y => ζ (s, y)) y) : ℝ)
        + ∑ i, ∑ k, (inner ℝ (G s y i k) (fderiv ℝ (fun y => ζ (s, y)) y (ej k) i) : ℝ) := j2.add j3'
    change ∫ y, _ = _
    rw [integral_congr_ae (Eventually.of_forall e1), integral_neg, integral_add j4 j1, integral_add j2 j3',
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => j3 i k, heatL]
    congr 3
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => j3 i k)
  have hsub : Ioo a b ⊆ Ioo σ S := Ioo_subset_Icc_self.trans hI
  change ∫ s in Ioo σ S, H s = 0
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo hsub hH0, integral_congr_ae hHab, integral_neg,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add k1 k2]
  rw [← k3, neg_zero]

end NoFeller.Pth
