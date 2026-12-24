-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowTests
public import NavierStokesPrevalence.Analysis.AubinLions.LocalCompact
import Mathlib

@[expose] public section

/-!
# Section 6: the local compactness inequality for fields with a gradient on a large ball
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- `g` is the weak gradient of `u` on the ball of radius `R`. -/
def GradOn (R : ℝ) (u : L2Field) (g : Fin 3 → L2Field) : Prop :=
  ∀ (i : Fin 3) (η : E3 → E3), IsSmoothCompactVec η → tsupport η ⊆ Metric.ball 0 R →
    ∫ y, inner ℝ (g i y) (η y) = -∫ y, inner ℝ (u y) (partialDerivVec i η y)

theorem test_smul {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {η : E3 → E3} (hη : IsSmoothCompactVec η) :
    IsSmoothCompactVec fun y => χ y • η y :=
  ⟨hχ.smul hη.1, HasCompactSupport.smul_left (f := χ) (f' := η) hη.2⟩

theorem partialDerivVec_smul {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {η : E3 → E3} (hη : IsSmoothCompactVec η)
    (i : Fin 3) (y : E3) : partialDerivVec i (fun y => χ y • η y) y =
      χ y • partialDerivVec i η y + partialDerivScalar i χ y • η y := by
  unfold partialDerivVec partialDerivScalar
  rw [fderiv_fun_smul (hχ.differentiable (by simp) y) (hη.1.differentiable (by simp) y)]
  simp

theorem integrable_pair (u : L2Field) {η : E3 → E3} (hη : IsSmoothCompactVec η) :
    Integrable fun y => (inner ℝ (u y) (η y) : ℝ) :=
  AubinLions.integrable_inner (Lp.memLp u) (test_memLp hη)

/-- The localized field has the localized gradient on all tests. -/
theorem weakGrad_cut {R L : ℝ} {χ : E3 → ℝ} (h : AubinLions.Cutoff (R + 2) χ L) {u : L2Field}
    {g : Fin 3 → L2Field} (hg : GradOn (R + 4) u g) :
    AubinLions.WeakGrad (fun y => χ y • u y) fun y i => χ y • g i y + partialDerivScalar i χ y • u y := by
  intro i η hη
  have h1 : IsSmoothCompactVec fun y => χ y • η y := test_smul h.smooth hη
  have hd : ContDiff ℝ ∞ (partialDerivScalar i χ) :=
    (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h2 : IsSmoothCompactVec fun y => partialDerivScalar i χ y • η y := test_smul hd hη
  have h3 : IsSmoothCompactVec fun y => χ y • partialDerivVec i η y := test_smul h.smooth (test_deriv hη i)
  have hs : tsupport (fun y => χ y • η y) ⊆ Metric.ball 0 (R + 4) :=
    (tsupport_smul_subset_left χ η).trans (h.tsupp.trans (Metric.closedBall_subset_ball (by linarith)))
  have key := hg i _ h1 hs
  simp only [partialDerivVec_smul h.smooth hη, inner_add_right] at key
  rw [integral_add (integrable_pair u h3) (integrable_pair u h2)] at key
  simp only [inner_add_left, real_inner_smul_left]
  simp only [inner_smul_right] at key
  rw [integral_add, key]
  · ring
  · simpa only [inner_smul_right] using integrable_pair (g i) h1
  · simpa only [inner_smul_right] using integrable_pair u h2

theorem partialDerivScalar_one {R L : ℝ} {χ : E3 → ℝ} (h : AubinLions.Cutoff R χ L) (i : Fin 3) {y : E3}
    (hy : y ∈ Metric.ball (0 : E3) R) : partialDerivScalar i χ y = 0 := by
  have h1 : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
    exact h.one x hx
  unfold partialDerivScalar
  rw [h1.fderiv_eq]
  simp

theorem setIntegral_sq_le (u : L2Field) (B : Set E3) : ∫ y in B, ‖u y‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [AubinLions.norm_sq_Lp]
  exact setIntegral_le_integral (Lp.memLp u).norm.integrable_sq (Eventually.of_forall fun y => sq_nonneg _)

/-- The local compactness inequality for a field that has a gradient on a large ball. -/
theorem local_ehrling {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → L2Field) (C : ℝ), 0 ≤ C ∧ ∀ (u : L2Field) (g : Fin 3 → L2Field),
      GradOn (R + 4) u g → ∫ y in Metric.ball (0 : E3) R, ‖u y‖ ^ 2 ≤
        ε * (‖u‖ ^ 2 + ∑ i, ‖g i‖ ^ 2) + C * ∑ n, (inner ℝ u (e n) : ℝ) ^ 2 := by
  obtain ⟨χ, L, hL, h⟩ := AubinLions.exists_cutoff (R := R + 2) (by linarith)
  obtain ⟨ι, hι, η, C, hC, hη, hE⟩ := AubinLions.ehrling hR hε
  refine ⟨ι, hι, fun n => tLp (test_smul h.smooth (hη n)), C, hC, fun u g hg => ?_⟩
  have hχ : Continuous χ := h.smooth.continuous
  have hd : ∀ i, Continuous (partialDerivScalar i χ) := fun i =>
    AubinLions.continuous_partialDerivScalar h.smooth i
  have m1 : ∀ v : L2Field, MemLp (fun y => χ y • v y) 2 (volume : Measure E3) := fun v => by
    refine (Lp.memLp v).of_le_mul (c := 1)
      (hχ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h.le_one y) (norm_nonneg _)
  have m2 : ∀ i, MemLp (fun y => partialDerivScalar i χ y • u y) 2 (volume : Measure E3) := fun i => by
    refine (Lp.memLp u).of_le_mul (c := L)
      ((hd i).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h.deriv_le i y) (norm_nonneg _)
  have key := hE (fun y => χ y • u y) (fun y i => χ y • g i y + partialDerivScalar i χ y • u y)
    ((m1 u).restrict _) (fun i => ((m1 (g i)).add (m2 i)).restrict _) (weakGrad_cut h hg)
  have hsub : Metric.ball (0 : E3) R ⊆ Metric.ball 0 (R + 2) := Metric.ball_subset_ball (by linarith)
  have e1 : ∫ y in Metric.ball (0 : E3) R, ‖χ y • u y‖ ^ 2 = ∫ y in Metric.ball (0 : E3) R, ‖u y‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun y hy => by
      simp only [h.one y (hsub hy), one_smul]
  have e2 : ∫ y in Metric.ball (0 : E3) (R + 2), ‖χ y • u y‖ ^ 2 =
      ∫ y in Metric.ball (0 : E3) (R + 2), ‖u y‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun y hy => by
      simp only [h.one y hy, one_smul]
  have e3 : ∀ i, ∫ y in Metric.ball (0 : E3) (R + 2), ‖χ y • g i y + partialDerivScalar i χ y • u y‖ ^ 2 =
      ∫ y in Metric.ball (0 : E3) (R + 2), ‖g i y‖ ^ 2 := fun i =>
    setIntegral_congr_fun measurableSet_ball fun y hy => by
      simp only [h.one y hy, one_smul, partialDerivScalar_one h i hy, zero_smul, add_zero]
  have e4 : ∀ n, ∫ y, (inner ℝ (χ y • u y) (η n y) : ℝ) = inner ℝ u (tLp (test_smul h.smooth (hη n))) := fun n => by
    rw [inner_tLp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [real_inner_smul_left, inner_smul_right]
  rw [e1, e2] at key
  simp only [e3, e4] at key
  refine key.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (setIntegral_sq_le _ _) ?_) hε.le) le_rfl)
  exact Finset.sum_le_sum fun i _ => setIntegral_sq_le _ _

theorem GradOn.sub {R : ℝ} {u u' : L2Field} {g g' : Fin 3 → L2Field} (h : GradOn R u g) (h' : GradOn R u' g') :
    GradOn R (u - u') (g - g') := by
  intro i η hη hs
  have h1 := h i η hη hs
  have h2 := h' i η hη hs
  have hd := test_deriv hη i
  rw [← inner_tLp _ hη] at h1 h2 ⊢
  change _ = -∫ y, inner ℝ (u y) (fderiv ℝ η y (basis3 i)) at h1
  change _ = -∫ y, inner ℝ (u' y) (fderiv ℝ η y (basis3 i)) at h2
  change _ = -∫ y, inner ℝ ((u - u' : L2Field) y) (fderiv ℝ η y (basis3 i))
  rw [← inner_tLp _ hd] at h1 h2 ⊢
  rw [Pi.sub_apply, inner_sub_left, inner_sub_left, h1, h2]
  ring

theorem GradOn.zero (R : ℝ) : GradOn R 0 0 := by
  intro i η hη _
  have hd := test_deriv hη i
  rw [← inner_tLp _ hη]
  change _ = -∫ y, inner ℝ ((0 : L2Field) y) (fderiv ℝ η y (basis3 i))
  rw [← inner_tLp _ hd]
  simp

end NoFeller.Stp
