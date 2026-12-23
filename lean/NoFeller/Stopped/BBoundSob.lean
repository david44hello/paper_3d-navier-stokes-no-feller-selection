-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.Basic
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

/-!
# Section 6: an elementary Sobolev bound on `ℝ³`

The square of a smooth function at one point is at most a constant times the sum of the squares of
the `L²` norms of its derivatives of order at most three. The proof integrates over one line after
the other.
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem sob_sq_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  have h2 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [h2] at h
  simpa using h

/-- The square of an integral over a probability space. -/
theorem sob_sq_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by constructor <;> norm_num) hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc (∫⁻ x, f x ∂μ) ^ 2 ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ x, f x ^ 2 ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      simp

/-- A curve at one time is controlled by the integrals of the curve and of its speed. -/
theorem sob_line {h : ℝ → G} (hh : ContDiff ℝ 1 h) (s : ℝ) :
    ‖h s‖ₑ ^ 2 ≤ 2 * ∫⁻ t, (‖h t‖ₑ ^ 2 + ‖deriv h t‖ₑ ^ 2) := by
  have hm : Measurable fun t => ‖h t‖ₑ := hh.continuous.enorm.measurable
  have hd : Measurable fun t => ‖deriv h t‖ₑ := (hh.continuous_deriv le_rfl).enorm.measurable
  set μ : Measure ℝ := volume.restrict (Icc s (s + 1)) with hμ
  haveI : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
  have h1 : ∀ t ∈ Icc s (s + 1), ‖h s‖ₑ ≤ ‖h t‖ₑ + ∫⁻ r, ‖deriv h r‖ₑ ∂μ := by
    intro t ht
    have h2 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hh.contDiffOn (s := Icc s t)) ht.1
    have h3 : ∫⁻ r in Icc s t, ‖deriv h r‖ₑ ≤ ∫⁻ r, ‖deriv h r‖ₑ ∂μ :=
      lintegral_mono_set (Icc_subset_Icc_right ht.2)
    calc ‖h s‖ₑ = ‖h t - (h t - h s)‖ₑ := by rw [sub_sub_cancel]
      _ ≤ ‖h t‖ₑ + ‖h t - h s‖ₑ := enorm_sub_le
      _ ≤ _ := by gcongr; exact h2.trans h3
  have h4 : ‖h s‖ₑ ≤ ∫⁻ t, ‖h t‖ₑ ∂μ + ∫⁻ r, ‖deriv h r‖ₑ ∂μ := by
    calc ‖h s‖ₑ = ∫⁻ _, ‖h s‖ₑ ∂μ := by simp
      _ ≤ ∫⁻ t, (‖h t‖ₑ + ∫⁻ r, ‖deriv h r‖ₑ ∂μ) ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono h1)
      _ = _ := by rw [lintegral_add_left hm]; simp
  calc ‖h s‖ₑ ^ 2 ≤ (∫⁻ t, ‖h t‖ₑ ∂μ + ∫⁻ r, ‖deriv h r‖ₑ ∂μ) ^ 2 := by gcongr
    _ ≤ 2 * ((∫⁻ t, ‖h t‖ₑ ∂μ) ^ 2 + (∫⁻ r, ‖deriv h r‖ₑ ∂μ) ^ 2) := sob_sq_add _ _
    _ ≤ 2 * (∫⁻ t, ‖h t‖ₑ ^ 2 ∂μ + ∫⁻ r, ‖deriv h r‖ₑ ^ 2 ∂μ) := by
      gcongr
      · exact sob_sq_int hm.aemeasurable
      · exact sob_sq_int hd.aemeasurable
    _ = 2 * ∫⁻ t, (‖h t‖ₑ ^ 2 + ‖deriv h t‖ₑ ^ 2) ∂μ := by
      rw [lintegral_add_left (hm.pow_const 2)]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- The sum of the squares of the derivatives of order less than `m`, in coordinates. -/
noncomputable def sobW (f : E3 → G) (m : ℕ) (p : Fin 3 → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range m, ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 p)‖ₑ ^ 2

theorem sobW_measurable {f : E3 → G} (hf : ContDiff ℝ ∞ f) (m : ℕ) : Measurable (sobW f m) := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have h : Continuous (iteratedFDeriv ℝ j f) := hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact ((h.comp (PiLp.continuous_toLp 2 _)).enorm.measurable).pow_const 2

theorem sob_update {f : E3 → G} (hf : ContDiff ℝ ∞ f) (j : ℕ) (p : Fin 3 → ℝ) (i : Fin 3) :
    ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 p)‖ₑ ^ 2 ≤
      2 * ∫⁻ t, (‖iteratedFDeriv ℝ j f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2
        + ‖iteratedFDeriv ℝ (j + 1) f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2) := by
  set c : ℝ → E3 := fun t => WithLp.toLp 2 (Function.update p i t) with hc
  have hc1 : c = fun t => WithLp.toLp 2 (Function.update p i 0) + t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    ext k
    by_cases hk : k = i
    · subst hk; simp [hc]
    · simp [hc, hk]
  have hcd : ∀ t, HasDerivAt c (EuclideanSpace.single i (1 : ℝ)) t := by
    intro t
    rw [hc1]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (WithLp.toLp 2 (Function.update p i 0))
  have hcs : ContDiff ℝ 1 c := by rw [hc1]; fun_prop
  have hit : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top)
  have h := sob_line (hit.comp hcs) (p i)
  have h0 : c (p i) = WithLp.toLp 2 p := by simp [hc]
  simp only [Function.comp_apply, h0] at h
  refine h.trans ?_
  gcongr with t
  have hd := ((hit.differentiable one_ne_zero (c t)).hasFDerivAt.comp_hasDerivAt t (hcd t)).deriv
  change ‖deriv (iteratedFDeriv ℝ j f ∘ c) t‖ₑ ≤ _
  rw [hd, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [norm_fderiv_iteratedFDeriv]
  simp [hc]

theorem sobW_step {f : E3 → G} (hf : ContDiff ℝ ∞ f) (m : ℕ) (p : Fin 3 → ℝ) (i : Fin 3) :
    sobW f m p ≤ ∫⁻ t, 4 * sobW f (m + 1) (Function.update p i t) := by
  have hmj : ∀ j, Measurable fun t =>
      ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2 := by
    intro j
    have h : Continuous (iteratedFDeriv ℝ j f) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    exact ((h.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))).enorm.measurable).pow_const 2
  calc sobW f m p ≤ ∑ j ∈ Finset.range m, 2 * ∫⁻ t,
        (‖iteratedFDeriv ℝ j f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2
        + ‖iteratedFDeriv ℝ (j + 1) f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2) :=
      Finset.sum_le_sum fun j _ => sob_update hf j p i
    _ = ∫⁻ t, 2 * ∑ j ∈ Finset.range m,
        (‖iteratedFDeriv ℝ j f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2
        + ‖iteratedFDeriv ℝ (j + 1) f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2) := by
      have hma : ∀ j, Measurable fun t =>
          ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2
            + ‖iteratedFDeriv ℝ (j + 1) f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2 :=
        fun j => (hmj j).add (hmj (j + 1))
      rw [← Finset.mul_sum, lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hma j),
        lintegral_finsetSum _ fun j _ => hma j]
    _ ≤ _ := by
      refine lintegral_mono fun t => ?_
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.range m,
          ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2
            ≤ sobW f (m + 1) (Function.update p i t) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ m))
      have h2 : ∑ j ∈ Finset.range m,
          ‖iteratedFDeriv ℝ (j + 1) f (WithLp.toLp 2 (Function.update p i t))‖ₑ ^ 2
            ≤ sobW f (m + 1) (Function.update p i t) := by
        rw [sobW, Finset.sum_range_succ']
        exact le_self_add
      calc _ ≤ 2 * (sobW f (m + 1) (Function.update p i t) + sobW f (m + 1) (Function.update p i t)) := by
            gcongr
        _ = _ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem sobW_lmarginal {f : E3 → G} (hf : ContDiff ℝ ∞ f) (s : Finset (Fin 3)) :
    ∀ m, sobW f m ≤ ∫⋯∫⁻_s, fun p => 4 ^ s.card * sobW f (m + s.card) p := by
  induction s using Finset.induction with
  | empty => intro m; simp
  | insert i s hi ih =>
    intro m p
    have hM : ∀ k n, Measurable fun p => (4 : ℝ≥0∞) ^ k * sobW f n p := fun k n =>
      (sobW_measurable hf n).const_mul _
    rw [lmarginal_insert _ (hM _ _) hi]
    refine (sobW_step hf m p i).trans (lintegral_mono fun t => ?_)
    rw [Finset.card_insert_of_notMem hi]
    have h := ih (m + 1) (Function.update p i t)
    calc 4 * sobW f (m + 1) (Function.update p i t)
        ≤ 4 * (∫⋯∫⁻_s, fun p => 4 ^ s.card * sobW f (m + 1 + s.card) p) (Function.update p i t) := by
          gcongr
      _ = _ := by
        simp only [lmarginal]
        have hm' : Measurable fun y : (j : s) → ℝ => (4 : ℝ≥0∞) ^ s.card
            * sobW f (m + 1 + s.card) (Function.updateFinset (Function.update p i t) s y) :=
          (hM _ _).comp measurable_updateFinset
        rw [← lintegral_const_mul _ hm']
        refine lintegral_congr fun y => ?_
        rw [pow_succ', mul_assoc, show m + 1 + s.card = m + (s.card + 1) by ring]

/-- The elementary Sobolev bound. -/
theorem sob_bound {f : E3 → G} (hf : ContDiff ℝ ∞ f) (x : E3) :
    ‖f x‖ₑ ^ 2 ≤ 64 * ∑ j ∈ Finset.range 4, ∫⁻ y, ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2 := by
  have h := sobW_lmarginal hf Finset.univ 1 (WithLp.ofLp x)
  rw [lmarginal_univ] at h
  have h0 : sobW f 1 (WithLp.ofLp x) = ‖f x‖ₑ ^ 2 := by
    simp only [sobW, Finset.range_one, Finset.sum_singleton, WithLp.toLp_ofLp]
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
  rw [h0, lintegral_const_mul _ (sobW_measurable hf _)] at h
  refine h.trans (le_of_eq ?_)
  have hc : ∀ j, Continuous (iteratedFDeriv ℝ j f) := fun j =>
    hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have h1 : ∫⁻ p : Fin 3 → ℝ, sobW f 4 p
      = ∑ j ∈ Finset.range 4, ∫⁻ y, ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2 := by
    simp only [sobW]
    have hm' : ∀ j, Measurable fun p : Fin 3 → ℝ => ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 p)‖ₑ ^ 2 :=
      fun j => (((hc j).comp (PiLp.continuous_toLp 2 _)).enorm.measurable).pow_const 2
    rw [lintegral_finsetSum _ fun j _ => hm' j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp ((hc j).enorm.measurable.pow_const 2)
  rw [← h1]
  norm_num
  rfl

end NoFeller.Stp
