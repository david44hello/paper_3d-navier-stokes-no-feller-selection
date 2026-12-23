-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.EnergyMain
public import NoFeller.LocalPath.DeRhamMain
public import NoFeller.LocalPath.PressUniq
import Mathlib

@[expose] public section

/-!
# Linear functionals on the tests of the domain, and measurable curves
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### Measurable curves -/

/-- A map into a separable metric space whose distances to all points are measurable is measurable. -/
theorem meas_of_dist {α X : Type*} [MeasurableSpace α] [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {U : α → X} (hU : ∀ v, Measurable fun s => dist (U s) v) : Measurable U := by
  classical
  set d : ℕ → X := TopologicalSpace.denseSeq X with hd
  have hex : ∀ (k : ℕ) (s : α), ∃ n, dist (U s) (d n) < (1 / 2) ^ k := fun k s => by
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt (U s) (ε := (1 / 2) ^ k) (by positivity)
    exact ⟨n, hn⟩
  have hNm : ∀ k, Measurable fun s => Nat.find (hex k s) := fun k =>
    measurable_find (hex k) fun n => measurableSet_lt (hU (d n)) measurable_const
  have hgm : ∀ k, Measurable fun s => d (Nat.find (hex k s)) := fun k => (measurable_from_nat (f := d)).comp (hNm k)
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun s => ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [dist_comm]
  exact (Nat.find_spec (hex k s)).le

/-- A jointly measurable family of square integrable functions is a measurable curve in `L²`. -/
theorem curve_meas {α X F : Type*} [MeasurableSpace α] [MeasurableSpace X] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {μ : Measure X} [SFinite μ] {f : α → X → F}
    (hf : Measurable (Function.uncurry f)) (hm : ∀ s, MemLp (f s) 2 μ) (v : Lp F 2 μ) : Measurable fun s => dist ((hm s).toLp (f s)) v := by
  have h1 : ∀ s, dist ((hm s).toLp (f s)) v = ((∫⁻ x, ‖f s x - (Lp.aestronglyMeasurable v).mk v x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)).toReal := fun s => by
    rw [dist_edist, Lp.edist_def]
    congr 1
    have e1 : eLpNorm (fun x => ((hm s).toLp (f s) : X → F) x - v x) 2 μ = eLpNorm (fun x => f s x - (Lp.aestronglyMeasurable v).mk v x) 2 μ := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hm s).coeFn_toLp, (Lp.aestronglyMeasurable v).ae_eq_mk] with x h2 h3
      rw [h2, ← h3]
    refine e1.trans ?_
    have h4 : AEStronglyMeasurable (fun x => f s x - (Lp.aestronglyMeasurable v).mk v x) μ :=
      (hm s).aestronglyMeasurable.sub (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.aestronglyMeasurable
    rw [← lint_sq h4, sqrt_sq']
  simp only [h1]
  have h5 : Measurable fun p : α × X => ‖f p.1 p.2 - (Lp.aestronglyMeasurable v).mk v p.2‖ₑ ^ 2 :=
    ((hf.sub ((Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable.comp measurable_snd)).enorm).pow_const 2
  exact ((Measurable.lintegral_prod_right' (ν := μ) h5).pow_const _).ennreal_toReal

/-! ### Functionals -/

variable {D : Dom}

theorem pair_l2 {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f φ : α → F}
    (hf : MemLp f 2 μ) (hφ : MemLp φ 2 μ) : |∫ x, (inner ℝ (f x) (φ x) : ℝ) ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm φ 2 μ).toReal := by
  have h1 : ∫ x, (inner ℝ (f x) (φ x) : ℝ) ∂μ = inner ℝ (hf.toLp f) (hφ.toLp φ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hφ.coeFn_toLp] with x h2 h3
    rw [h2, h3]
  rw [h1, ← Lp.norm_toLp f hf, ← Lp.norm_toLp φ hφ]
  exact abs_real_inner_le_norm _ _

/-- The functional `φ ↦ ∫ f·φ + ∑ ∫ h_j·∂_jφ`. -/
noncomputable def linF1 (D : Dom) (f : E3 → E3) (h : Fin 3 → E3 → E3) (φ : E3 → E3) : ℝ :=
  (∫ x, inner ℝ (f x) (φ x) ∂D.vol) + ∑ j, ∫ x, inner ℝ (h j x) (fderiv ℝ φ x (ej j)) ∂D.vol

theorem linF1_add {f : E3 → E3} {h : Fin 3 → E3 → E3} (hf : MemLp f 2 D.vol) (hh : ∀ j, MemLp (h j) 2 D.vol) {φ ψ : E3 → E3} (hφ : D.IsTest φ)
    (hψ : D.IsTest ψ) : linF1 D f h (fun x => φ x + ψ x) = linF1 D f h φ + linF1 D f h ψ := by
  have e1 : ∀ x j, fderiv ℝ (fun x => φ x + ψ x) x (ej j) = fderiv ℝ φ x (ej j) + fderiv ℝ ψ x (ej j) := fun x j => by
    rw [fderiv_fun_add (isTest_differentiable hφ x) (isTest_differentiable hψ x)]
    rfl
  simp only [linF1, e1, inner_add_right]
  rw [integral_add (int_inner hf (hφ.memLp 2)) (int_inner hf (hψ.memLp 2))]
  have h2 : ∀ j, ∫ x, ((inner ℝ (h j x) (fderiv ℝ φ x (ej j)) : ℝ) + inner ℝ (h j x) (fderiv ℝ ψ x (ej j))) ∂D.vol
      = (∫ x, (inner ℝ (h j x) (fderiv ℝ φ x (ej j)) : ℝ) ∂D.vol) + ∫ x, (inner ℝ (h j x) (fderiv ℝ ψ x (ej j)) : ℝ) ∂D.vol := fun j =>
    integral_add (int_inner (hh j) ((isTest_fderiv hφ (ej j)).memLp 2)) (int_inner (hh j) ((isTest_fderiv hψ (ej j)).memLp 2))
  simp only [h2, Finset.sum_add_distrib]
  ring

theorem linF1_le {f : E3 → E3} {h : Fin 3 → E3 → E3} (hf : MemLp f 2 D.vol) (hh : ∀ j, MemLp (h j) 2 D.vol) {φ : E3 → E3} (hφ : D.IsTest φ) :
    |linF1 D f h φ| ≤ ((eLpNorm f 2 D.vol).toReal + ∑ j, (eLpNorm (h j) 2 D.vol).toReal) * testN D φ := by
  set A := (eLpNorm f 2 D.vol).toReal with hA
  set B : Fin 3 → ℝ := fun j => (eLpNorm (h j) 2 D.vol).toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : ∀ j, 0 ≤ B j := fun j => ENNReal.toReal_nonneg
  have t0 : 0 ≤ (eLpNorm φ 2 D.vol).toReal := ENNReal.toReal_nonneg
  have t1 : ∀ j, 0 ≤ (eLpNorm (fun x => fderiv ℝ φ x (ej j)) 2 D.vol).toReal := fun j => ENNReal.toReal_nonneg
  have t2 : 0 ≤ (eLpNorm (lap3 φ) 2 D.vol).toReal := ENNReal.toReal_nonneg
  have t3 : 0 ≤ ∑ j, (eLpNorm (fun x => fderiv ℝ φ x (ej j)) 2 D.vol).toReal := Finset.sum_nonneg fun j _ => t1 j
  have h1 : (eLpNorm φ 2 D.vol).toReal ≤ testN D φ := by
    rw [testN]
    linarith
  have h2 : ∀ j, (eLpNorm (fun x => fderiv ℝ φ x (ej j)) 2 D.vol).toReal ≤ testN D φ := fun j => by
    have := Finset.single_le_sum (f := fun j => (eLpNorm (fun x => fderiv ℝ φ x (ej j)) 2 D.vol).toReal) (fun j _ => t1 j) (Finset.mem_univ j)
    rw [testN]
    linarith
  rw [linF1, add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  · exact (pair_l2 hf (hφ.memLp 2)).trans (mul_le_mul_of_nonneg_left h1 hA0)
  · exact (pair_l2 (hh j) ((isTest_fderiv hφ (ej j)).memLp 2)).trans (mul_le_mul_of_nonneg_left (h2 j) (hB0 j))

/-- **From solenoidal tests and gradients to all tests**, for functionals of the first order. -/
theorem linF1_zero {f : E3 → E3} {h : Fin 3 → E3 → E3} (hf : MemLp f 2 D.vol) (hh : ∀ j, MemLp (h j) 2 D.vol)
    (h1 : ∀ φ, D.IsSolTest φ → linF1 D f h φ = 0) (h2 : ∀ g : E3 → ℝ, D.IsTest g → linF1 D f h (gradient g) = 0) :
    ∀ φ, D.IsTest φ → linF1 D f h φ = 0 :=
  deRham D (fun _ _ hφ hψ => linF1_add hf hh hφ hψ) (fun _ hφ => linF1_le hf hh hφ) h1 h2

/-- The derivatives of a gradient. -/
theorem fderiv_gradient {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : E3) (i k : Fin 3) : fderiv ℝ (gradient g) x (ej k) i = pd2 g i k x := by
  rw [← fderiv_coord (contDiff_gradient hg)]
  have : (fun y => gradient g y i) = fun y => fderiv ℝ g y (ej i) := funext fun y => gradient_coord g y i
  rw [this]
  rfl

theorem inner_sum3 (a b : E3) : (inner ℝ a b : ℝ) = ∑ i, a i * b i := by
  rw [inn3, Fin.sum_univ_three]

end NoFeller.Pth
