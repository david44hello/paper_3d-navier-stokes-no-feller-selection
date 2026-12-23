-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
public import NoFeller.LocalEvent.Noise

@[expose] public section

/-!
# Cut-offs of a bounded weight

A bounded weight `χ` on `ℝ³` is a limit of the compactly supported weights `χ(x) θ(x / (j + 1))`, with bounds that do
not depend on `j` and equality near every point for large `j`.
-/

namespace NoFeller.Exa

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology ContDiff

/-- Compactly supported weights that converge to `χ`. -/
structure CutSeq (χ : E3 → ℝ) (χs : ℕ → E3 → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  smooths : ∀ j, ContDiff ℝ ∞ (χs j)
  weight : ∀ j, Dom.space.IsWeight (χs j)
  nonneg : ∀ x, 0 ≤ χ x
  nonnegs : ∀ j x, 0 ≤ χs j x
  val : ∀ x, |χ x| ≤ C
  vals : ∀ j x, |χs j x| ≤ C
  der : ∀ x, ‖fderiv ℝ χ x‖ ≤ C
  ders : ∀ j x, ‖fderiv ℝ (χs j) x‖ ≤ C
  lap : ∀ x, |lapS χ x| ≤ C
  laps : ∀ j x, |lapS (χs j) x| ≤ C
  near : ∀ x, ∀ᶠ j in atTop, χs j =ᶠ[𝓝 x] χ

theorem CutSeq.comp {χ : E3 → ℝ} {χs : ℕ → E3 → ℝ} {C : ℝ} (h : CutSeq χ χs C) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    CutSeq χ (fun j => χs (φ j)) C where
  smooth := h.smooth
  smooths := fun j => h.smooths _
  weight := fun j => h.weight _
  nonneg := h.nonneg
  nonnegs := fun j => h.nonnegs _
  val := h.val
  vals := fun j => h.vals _
  der := h.der
  ders := fun j => h.ders _
  lap := h.lap
  laps := fun j => h.laps _
  near := fun x => hφ.tendsto_atTop.eventually (h.near x)

theorem lapS_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) : lapS f x = lapS g x := by
  unfold lapS
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
      fun z => fderiv ℝ g z (EuclideanSpace.single i (1 : ℝ)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
    rw [hz]
  rw [h1.fderiv_eq]

/-- The values of the derivatives in the limit. -/
theorem CutSeq.limits {χ : E3 → ℝ} {χs : ℕ → E3 → ℝ} {C : ℝ} (h : CutSeq χ χs C) (x : E3) :
    ∀ᶠ j in atTop, χs j x = χ x ∧ fderiv ℝ (χs j) x = fderiv ℝ χ x ∧ lapS (χs j) x = lapS χ x := by
  filter_upwards [h.near x] with j hj
  exact ⟨hj.eq_of_nhds, hj.fderiv_eq, lapS_congr hj⟩

theorem lapS_abs_le {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E3) : |lapS f x| ≤ 3 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h1 : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have h2 : ∀ i : Fin 3, |fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)|
      ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
    intro i
    have h3 : fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
        = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have h4 : ‖(EuclideanSpace.single i 1 : E3)‖ = 1 := by simp
    rw [h3, ← h1, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [h4, mul_one]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [h4, mul_one]
  unfold lapS
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_))
  simp

/-- The cut-off function. -/
noncomputable def cutB : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

theorem cutB_bdd (k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k cutB x‖ ≤ M := by
  have h1 : Continuous (iteratedFDeriv ℝ k cutB) := (cutB.contDiff (n := k)).continuous_iteratedFDeriv le_rfl
  obtain ⟨M, hM⟩ := h1.bounded_above_of_compact_support (cutB.hasCompactSupport.iteratedFDeriv k)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem exists_cutSeq {χ : E3 → ℝ} (hχ : Dom.space.IsBddWeight χ) : ∃ χs C, CutSeq χ χs C := by
  have hs : ContDiff ℝ ∞ χ := hχ.smooth
  choose A hA using hχ.bounded
  have hA0 : ∀ k, 0 ≤ A k := fun k => (norm_nonneg _).trans (hA k 0)
  choose M hM0 hM using cutB_bdd
  set a : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹ with ha
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have ha1 : ∀ j, a j ≤ 1 := fun j => inv_le_one_of_one_le₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  set θ : ℕ → E3 → ℝ := fun j x => cutB (a j • x) with hθ
  have hθs : ∀ j, ContDiff ℝ ∞ (θ j) := fun j => cutB.contDiff.comp (contDiff_const_smul _)
  have hθb : ∀ j k x, ‖iteratedFDeriv ℝ k (θ j) x‖ ≤ M k := by
    intro j k x
    have h1 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := k) (f := cutB) (a j) cutB.contDiff) x
    have h2 : iteratedFDeriv ℝ k (θ j) x = a j ^ k • iteratedFDeriv ℝ k cutB (a j • x) := h1
    rw [h2, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (ha0 j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (ha0 j).le (ha1 j))).trans (hM k _)
  set χs : ℕ → E3 → ℝ := fun j x => χ x * θ j x with hχs
  have hχss : ∀ j, ContDiff ℝ ∞ (χs j) := fun j => hs.mul (hθs j)
  set B : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * M (k - i) with hB
  have hB0 : ∀ k, 0 ≤ B k := fun k => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 i)) (hM0 _)
  have hb : ∀ j k x, ‖iteratedFDeriv ℝ k (χs j) x‖ ≤ B k := by
    intro j k x
    refine (norm_iteratedFDeriv_mul_le hs (hθs j) x (n := k) (by exact_mod_cast le_top)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    have := hA0 i
    gcongr
    · exact hA i x
    · exact hθb j _ x
  set C : ℝ := (A 0 + A 1 + 3 * A 2) + (B 0 + B 1 + 3 * B 2) with hC
  have hA00 := hA0 0
  have hA01 := hA0 1
  have hA02 := hA0 2
  have hB00 := hB0 0
  have hB01 := hB0 1
  have hB02 := hB0 2
  have hθ0 : ∀ j x, 0 ≤ θ j x := fun j x => cutB.nonneg
  have hnn : ∀ j x, 0 ≤ χs j x := fun j x => mul_nonneg (hχ.nonneg x) (hθ0 j x)
  have hsupp : ∀ j, HasCompactSupport (χs j) := fun j => by
    refine HasCompactSupport.mul_left ?_
    exact cutB.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (a j) (ha0 j).ne')
  refine ⟨χs, C, ⟨hs, hχss, fun j => Or.inl ⟨⟨hχss j, fun _ => hsupp j, fun h => absurd rfl h⟩, hnn j⟩, hχ.nonneg, hnn,
    fun x => ?_, fun j x => ?_, fun x => ?_, fun j x => ?_, fun x => ?_, fun j x => ?_, fun x => ?_⟩⟩
  · have := hA 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    linarith
  · have := hb j 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    linarith
  · have := hA 1 x
    rw [norm_iteratedFDeriv_one] at this
    linarith
  · have := hb j 1 x
    rw [norm_iteratedFDeriv_one] at this
    linarith
  · have := hA 2 x
    linarith [lapS_abs_le hs x]
  · have := hb j 2 x
    linarith [lapS_abs_le (hχss j) x]
  · obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop J] with j hj
    have h1 : ∀ᶠ y in 𝓝 x, ‖y‖ < J := continuous_norm.continuousAt.eventually (gt_mem_nhds hJ)
    filter_upwards [h1] with y hy
    have h2 : a j • y ∈ Metric.closedBall (0 : E3) cutB.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (ha0 j)]
      have h3 : (J : ℝ) ≤ j := by exact_mod_cast hj
      change ((j : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    simp only [hχs, hθ, cutB.one_of_mem_closedBall h2, mul_one]

end NoFeller.Exa
