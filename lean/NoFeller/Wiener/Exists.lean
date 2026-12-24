-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.BrownianMotion.Basic
public import NoFeller.Wiener.Continuity
public import NoFeller.Wiener.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Brownian motion exists

Kolmogorov's extension theorem gives a process with the finite-dimensional laws of Brownian motion,
and Kolmogorov's continuity theorem gives it continuous paths. The extension theorem is taken from
github.com/RemyDegenne/kolmogorov_extension4. A more general construction of Brownian motion in Lean
is in github.com/RemyDegenne/brownian-motion (R. Degenne, D. Ledvinka, E. Marion, P. Pfaffelhuber).
-/

@[expose] public section

namespace NoFeller

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Wiener

/-- The fourth moment of a centred Gaussian law with variance `v` is `v ^ 2` times the one with
variance `1`. -/
lemma lintegral_enorm_pow_four_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 v = (v : ℝ≥0∞) ^ 2 * ∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 1 := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hsq : ‖√(v : ℝ)‖ₑ ^ 2 = v := by
    rw [← enorm_pow, Real.sq_sqrt v.coe_nonneg, Real.enorm_eq_ofReal v.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  rw [hmap, lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  rw [enorm_mul, mul_pow, ← hsq, ← pow_mul]

lemma lintegral_enorm_pow_four_gaussianReal_ne_top :
    ∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 1 ≠ ∞ := by
  have h := ((IsGaussian.memLp_id (gaussianReal 0 1) 4 (by finiteness)).integrable_norm_pow
    (by norm_num)).2
  simpa [HasFiniteIntegral, enorm_pow] using h.ne

end Wiener

open Wiener

/-- **Wiener's theorem.** Standard real Brownian motion on `[0, ∞)` exists. Mathlib defines it and has its
finite-dimensional laws, but no construction. Independent families, the filtration and the driving noise
in `H` are built from this one Brownian motion in `NoFeller/LawsScheme/Wiener.lean`. -/
theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsBrownianReal B P := by
  let P : Measure (ℝ≥0 → ℝ) :=
    projectiveLimit BrownianReal.projectiveFamily
      BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
  have hX : IsPreBrownianReal X P := ⟨fun I ↦
    { aemeasurable := (Finset.measurable_restrict I).aemeasurable
      map_eq := isProjectiveLimit_projectiveLimit
        BrownianReal.isProjectiveMeasureFamily_projectiveFamily I }⟩
  have hM (s t : ℝ≥0) : ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P
      ≤ (∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 1).toNNReal * (nndist s t : ℝ≥0∞) ^ 2 := by
    have h := (hX.hasLaw_sub s t).lintegral_comp (f := fun x ↦ ‖x‖ₑ ^ 4) (by fun_prop)
    rw [ENNReal.coe_toNNReal lintegral_enorm_pow_four_gaussianReal_ne_top, mul_comm]
    exact (h.trans (lintegral_enorm_pow_four_gaussianReal _)).le
  obtain ⟨Y, hXY, hY⟩ := exists_continuous_modification (fun t ↦ measurable_pi_apply t) hM
  exact ⟨ℝ≥0 → ℝ, inferInstance, P, Y, inferInstance, hX.congr hXY, ae_of_all _ hY⟩

end NoFeller
