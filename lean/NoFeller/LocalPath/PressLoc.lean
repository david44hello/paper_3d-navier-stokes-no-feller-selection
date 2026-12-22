-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Harmonic
import Mathlib

@[expose] public section

/-!
# The pressure near the center

A solution `q` of `-Δq = ∑ ∂_i ∂_k (A + W)_{ik}` in the ball of radius `1/4` is on the ball of radius `r` the sum of a
function in `L²`, which is controlled by `A` and by `W` on the ball of radius `2r`, and of a bounded function.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The norm in `L²(ℝ³)` as an integral. -/
noncomputable def n2 (f : E3 → ℝ) : ℝ := √(∫ x, f x ^ 2)

theorem n2_nonneg (f : E3 → ℝ) : 0 ≤ n2 f := Real.sqrt_nonneg _

theorem norm_toLp_n2 {f : E3 → ℝ} (hf : MemLp f 2 (volume : Measure E3)) : ‖hf.toLp f‖ = n2 f := by
  rw [norm_toLp_sqrt, n2]
  simp only [Real.norm_eq_abs, sq_abs]

theorem n2_Lp (f : L2Scalar) : n2 f = ‖f‖ := by
  rw [← norm_toLp_n2 (Lp.memLp f), Lp.toLp_coeFn]

/-- The operator `∑ R_i R_k F_{ik}`. -/
noncomputable def rzS (F : Fin 3 → Fin 3 → L2Scalar) : L2Scalar := ∑ i, ∑ k, mult (rieszSym i k) (F i k)

theorem rzS_add (F F' : Fin 3 → Fin 3 → L2Scalar) : rzS (F + F') = rzS F + rzS F' := by
  simp only [rzS, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem norm_riesz_le (i k : Fin 3) (f : L2Scalar) : ‖mult (rieszSym i k) f‖ ≤ ‖f‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_mult_le (isSymbol_rieszSym i k))

theorem norm_rzS_le (F : Fin 3 → Fin 3 → L2Scalar) : ‖rzS F‖ ≤ ∑ i, ∑ k, ‖F i k‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => norm_riesz_le i k _))

/-- The second derivative `∂_k ∂_i φ`. -/
noncomputable def pd2 (φ : E3 → ℝ) (i k : Fin 3) (x : E3) : ℝ := fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) x (ej k)

theorem rzS_lap (F : Fin 3 → Fin 3 → L2Scalar) {φ : E3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    inner ℝ (rzS F) (RieszPressure.testL2 (RieszPressure.isSmoothCompact_laplacian hφ))
      = -∑ i, ∑ k, ∫ x, F i k x * pd2 φ i k x := by
  simp only [rzS, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← RieszPressure.integral_mul_laplacian_eq_inner _ hφ, RieszPressure.integral_riesz_mul_laplacian _ hφ]
  rfl

/-- The integral of `|y|⁻³ |f|`. -/
noncomputable def farI (f : E3 → ℝ) : ℝ := ∫ y, ‖y‖ ^ (-(3 : ℝ)) * |f y|

theorem farI_nonneg (f : E3 → ℝ) : 0 ≤ farI f :=
  integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)

theorem farI_congr {f g : E3 → ℝ} (h : f =ᵐ[volume] g) : farI f = farI g := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- The far estimate for `∑ R_i R_k F_{ik}`. -/
theorem rzS_far : ∃ C, 0 < C ∧ ∀ (r : ℝ) (F : Fin 3 → Fin 3 → L2Scalar), 0 < r →
    (∀ i k, Integrable (F i k) (volume : Measure E3)) →
    (∀ i k, ∀ᵐ y : E3, y ∈ Metric.ball (0 : E3) (2 * r) → F i k y = 0) →
    (∀ i k, Integrable (fun y : E3 => ‖y‖ ^ (-(3 : ℝ)) * |F i k y|)) →
    ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 r)), |rzS F x| ≤ C * ∑ i, ∑ k, farI (F i k) := by
  have h1 := fun i k => RieszPressure.exists_far_L2 (RieszPressure.isHomogeneous_rieszSym i k)
  choose Df hD hf using h1
  refine ⟨1 + ∑ i, ∑ k, Df i k, ?_, fun r F hr h1 h2 h3 => ?_⟩
  · have : 0 ≤ ∑ i, ∑ k, Df i k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => (hD i k).le
    linarith
  have h4 : ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 r)), ∀ i k,
      |mult (rieszSym i k) (F i k) x| ≤ Df i k * farI (F i k) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun k => hf i k r (F i k) hr (h1 i k) (h2 i k) (h3 i k)
  have h5 : ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 r)),
      rzS F x = ∑ i, ∑ k, mult (rieszSym i k) (F i k) x := by
    refine ae_restrict_of_ae ?_
    have e1 := Lp.coeFn_finsetSum Finset.univ fun i => ∑ k, mult (rieszSym i k) (F i k)
    have e2 : ∀ᵐ x : E3, ∀ i, (∑ k, mult (rieszSym i k) (F i k) : L2Scalar) x = ∑ k, mult (rieszSym i k) (F i k) x := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => mult (rieszSym i k) (F i k)] with x hx
      rw [hx, Finset.sum_apply]
    filter_upwards [e1, e2] with x h6 h7
    rw [rzS, h6, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h7 i
  filter_upwards [h4, h5] with x h6 h7
  rw [h7, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (h6 i k).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (farI_nonneg _)
  have h8 : Df i k ≤ ∑ k, Df i k :=
    Finset.single_le_sum (f := fun k => Df i k) (fun k _ => (hD i k).le) (Finset.mem_univ k)
  have h9 : ∑ k, Df i k ≤ ∑ i, ∑ k, Df i k :=
    Finset.single_le_sum (f := fun i => ∑ k, Df i k)
      (fun i _ => Finset.sum_nonneg fun k _ => (hD i k).le) (Finset.mem_univ i)
  linarith

/-- **The pressure near the center.** -/
theorem press_local : ∃ C, 0 < C ∧ ∀ (r : ℝ) (q : E3 → ℝ) (A W : Fin 3 → Fin 3 → E3 → ℝ), 0 < r → r ≤ 1 / 8 →
    MemLp q 2 (volume : Measure E3) → (∀ i k, MemLp (A i k) 2 (volume : Measure E3)) →
    (∀ i k, MemLp (W i k) 2 (volume : Measure E3)) → (∀ i k, ∀ x, 1 / 4 ≤ ‖x‖ → W i k x = 0) →
    (∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) →
      ∫ x, q x * lapS φ x = -∑ i, ∑ k, ∫ x, (A i k x + W i k x) * pd2 φ i k x) →
    ∃ q₁ q₂ : E3 → ℝ, MemLp q₁ 2 (volume : Measure E3) ∧ MemLp q₂ 2 (volume : Measure E3) ∧
      (q =ᵐ[volume] fun x => q₁ x + q₂ x) ∧
      n2 q₁ ≤ ∑ i, ∑ k, (n2 (A i k) + n2 ((Metric.ball (0 : E3) (2 * r)).indicator (W i k))) ∧
      ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 r)), |q₂ x| ≤
        C * ((∑ i, ∑ k, farI ((Metric.ball (0 : E3) (2 * r))ᶜ.indicator (W i k)))
          + (n2 q + ∑ i, ∑ k, (n2 (A i k) + n2 (W i k)))) := by
  obtain ⟨C₁, hC₁, hsup⟩ := harmonic_sup
  obtain ⟨C₂, hC₂, hfar⟩ := rzS_far
  refine ⟨C₁ + C₂, by positivity, fun r q A W hr hr' hq hA hW hW0 heq => ?_⟩
  set B : Set E3 := Metric.ball 0 (2 * r) with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hW1 : ∀ i k, MemLp (B.indicator (W i k)) 2 (volume : Measure E3) := fun i k => (hW i k).indicator hBm.nullMeasurableSet
  have hW2 : ∀ i k, MemLp (Bᶜ.indicator (W i k)) 2 (volume : Measure E3) := fun i k => (hW i k).indicator hBm.compl.nullMeasurableSet
  let AL : Fin 3 → Fin 3 → L2Scalar := fun i k => (hA i k).toLp
  let WL : Fin 3 → Fin 3 → L2Scalar := fun i k => (hW i k).toLp
  let W1 : Fin 3 → Fin 3 → L2Scalar := fun i k => (hW1 i k).toLp
  let W2 : Fin 3 → Fin 3 → L2Scalar := fun i k => (hW2 i k).toLp
  have hsplit : WL = W1 + W2 := by
    funext i k
    refine Lp.ext ?_
    filter_upwards [(hW i k).coeFn_toLp, (hW1 i k).coeFn_toLp, (hW2 i k).coeFn_toLp,
      Lp.coeFn_add (W1 i k) (W2 i k)] with x h1 h2 h3 h4
    change (hW i k).toLp _ x = (W1 i k + W2 i k) x
    rw [h1, h4, Pi.add_apply]
    change _ = (hW1 i k).toLp _ x + (hW2 i k).toLp _ x
    rw [h2, h3]
    exact (indicator_self_add_compl_apply B (W i k) x).symm
  set h : L2Scalar := hq.toLp - rzS (AL + WL) with hh
  -- the difference is weakly harmonic
  have hharm : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) →
      ∫ x, h x * lapS φ x = 0 := by
    intro φ hφ hφc hφs
    have hφ' : IsSmoothCompactScalar φ := ⟨hφ, hφc⟩
    have e0 : ∀ x, lapS φ x = laplacianScalar φ x := lapS_eq_library φ
    simp only [e0]
    rw [RieszPressure.integral_mul_laplacian_eq_inner h hφ', hh, inner_sub_left, rzS_lap _ hφ',
      ← RieszPressure.integral_mul_laplacian_eq_inner (hq.toLp) hφ']
    have e1 : ∫ x, hq.toLp q x * laplacianScalar φ x = ∫ x, q x * lapS φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hq.coeFn_toLp] with x hx
      rw [hx, e0]
    have e2 : ∀ i k, ∫ x, (AL + WL) i k x * pd2 φ i k x = ∫ x, (A i k x + W i k x) * pd2 φ i k x := fun i k => by
      refine integral_congr_ae ?_
      filter_upwards [(hA i k).coeFn_toLp, (hW i k).coeFn_toLp, Lp.coeFn_add (AL i k) (WL i k)] with x h1 h2 h3
      change (AL i k + WL i k) x * _ = _
      rw [h3, Pi.add_apply]
      change ((hA i k).toLp _ x + (hW i k).toLp _ x) * _ = _
      rw [h1, h2]
    rw [e1, heq φ hφ hφc hφs]
    simp only [e2, sub_neg_eq_add, neg_add_cancel]
  have h1 := hsup h (Lp.memLp h) hharm
  change ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 (1 / 8))), |h x| ≤ C₁ * n2 h at h1
  have hnh : n2 h ≤ n2 q + ∑ i, ∑ k, (n2 (A i k) + n2 (W i k)) := by
    rw [n2_Lp, hh]
    refine (norm_sub_le _ _).trans (add_le_add (norm_toLp_n2 hq).le ((norm_rzS_le _).trans ?_))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    change ‖(hA i k).toLp _ + (hW i k).toLp _‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_toLp_n2, norm_toLp_n2]
  -- the far part
  have hint : ∀ i k, Integrable (Bᶜ.indicator (W i k)) (volume : Measure E3) := fun i k => by
    have h2 : (Metric.ball (0 : E3) (1 / 4)).indicator (Bᶜ.indicator (W i k)) = Bᶜ.indicator (W i k) := by
      refine indicator_eq_self.2 fun x hx => ?_
      rw [mem_ball_zero_iff]
      by_contra h3
      refine hx ?_
      by_cases hxB : x ∈ Bᶜ
      · rw [indicator_of_mem hxB, hW0 i k x (not_lt.1 h3)]
      · rw [indicator_of_notMem hxB]
    rw [← h2, integrable_indicator_iff measurableSet_ball]
    have : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 (1 / 4))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ((hW2 i k).restrict _).integrable (by norm_num)
  have hint2 : ∀ i k, Integrable (fun y : E3 => ‖y‖ ^ (-(3 : ℝ)) * |Bᶜ.indicator (W i k) y|) := fun i k => by
    have h2 : Integrable (fun y : E3 => (Bᶜ.indicator (fun y : E3 => ‖y‖ ^ (-(3 : ℝ))) y) * |Bᶜ.indicator (W i k) y|) := by
      refine (hint i k).abs.bdd_mul (c := (2 * r) ^ (-(3 : ℝ))) ?_ (Eventually.of_forall fun y => ?_)
      · exact (((measurable_norm.pow_const _).indicator hBm.compl)).aestronglyMeasurable
      · by_cases hy : y ∈ Bᶜ
        · rw [indicator_of_mem hy]
          have h3 : 2 * r ≤ ‖y‖ := by simpa [hB] using hy
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
        · rw [indicator_of_notMem hy, norm_zero]
          positivity
    refine h2.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Bᶜ
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, abs_zero, mul_zero]
  have hW2ae : ∀ i k, W2 i k =ᵐ[volume] Bᶜ.indicator (W i k) := fun i k => (hW2 i k).coeFn_toLp
  have h2 := hfar r W2 hr (fun i k => (hint i k).congr (hW2ae i k).symm)
    (fun i k => by
      filter_upwards [hW2ae i k] with y hy hyB
      rw [hy, indicator_of_notMem (notMem_compl_iff.2 hyB)])
    (fun i k => (hint2 i k).congr (by
      filter_upwards [hW2ae i k] with y hy
      rw [hy]))
  have hdec : (hq.toLp : L2Scalar) = rzS (AL + W1) + (h + rzS W2) := by
    rw [hh, hsplit, ← add_assoc AL, rzS_add (AL + W1) W2]
    abel
  refine ⟨rzS (AL + W1), (h + rzS W2 : L2Scalar), Lp.memLp _, Lp.memLp _, ?_, ?_, ?_⟩
  · filter_upwards [hq.coeFn_toLp, Lp.coeFn_add (rzS (AL + W1)) (h + rzS W2)] with x h3 h4
    rw [← h3, hdec, h4, Pi.add_apply]
  · rw [n2_Lp]
    refine (norm_rzS_le _).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
    change ‖(hA i k).toLp _ + (hW1 i k).toLp _‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_toLp_n2, norm_toLp_n2]
  · have h3 : ∀ᵐ x ∂((volume : Measure E3).restrict (Metric.ball 0 r)), |h x| ≤ C₁ * n2 h :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hr') h1
    filter_upwards [h2, h3, ae_restrict_of_ae (Lp.coeFn_add h (rzS W2))] with x h4 h5 h6
    rw [h6, Pi.add_apply]
    have h7 : ∀ i k, farI (W2 i k) = farI (Bᶜ.indicator (W i k)) := fun i k => farI_congr (hW2ae i k)
    simp only [h7] at h4
    set X := ∑ i, ∑ k, farI (Bᶜ.indicator (W i k)) with hX
    set Y := n2 q + ∑ i, ∑ k, (n2 (A i k) + n2 (W i k)) with hY
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => farI_nonneg _
    have hY0 : 0 ≤ Y := (n2_nonneg h).trans hnh
    calc |h x + rzS W2 x| ≤ |h x| + |rzS W2 x| := abs_add_le _ _
      _ ≤ C₁ * Y + C₂ * X := add_le_add (h5.trans (mul_le_mul_of_nonneg_left hnh hC₁.le)) h4
      _ ≤ (C₁ + C₂) * (X + Y) := by nlinarith [mul_nonneg hC₁.le hX0, mul_nonneg hC₂.le hY0]

end NoFeller.Pth
