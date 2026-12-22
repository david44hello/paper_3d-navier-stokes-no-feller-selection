-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.SolReg
import Mathlib

@[expose] public section

/-!
# The equation of the solution with its pressure, for all tests
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- The Laplacian of a gradient is a gradient. -/
theorem lap3_gradient {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : E3) : lap3 (gradient g) x = gradient (lapS g) x := by
  ext i
  rw [lap3_coord (contDiff_gradient hg), gradient_coord]
  have e1 : (fun y => gradient g y i) = fun y => fderiv ℝ g y (ej i) := funext fun y => gradient_coord g y i
  have e2 : ∀ k, ContDiff ℝ ∞ fun y => pd2 g k k y := fun k => contDiff_pd (contDiff_pd hg (ej k)) (ej k)
  have e3 : lapS g = fun y => ∑ k, pd2 g k k y := funext fun y => lapS_eq_pd2 g y
  rw [e1, lapS_eq_pd2, e3, fderiv_fun_sum fun k _ => (e2 k).differentiable (by simp) x, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e4 : (fun y => fderiv ℝ (fun z => fderiv ℝ g z (ej i)) y (ej k)) = fun y => fderiv ℝ (fun z => fderiv ℝ g z (ej k)) y (ej i) :=
    funext fun y => pd2_comm hg i k y
  calc pd2 (fun y => fderiv ℝ g y (ej i)) k k x = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ g z (ej i)) y (ej k)) x (ej k) := rfl
    _ = pd2 (fun z => fderiv ℝ g z (ej k)) i k x := by rw [e4]; rfl
    _ = pd2 (fun z => fderiv ℝ g z (ej k)) k i x := pd2_comm (contDiff_pd hg (ej k)) i k x
    _ = _ := rfl

theorem pair_grad (u : D.H) {g : E3 → ℝ} (hg : D.IsTest g) : D.pair u (gradient g) = 0 := by
  have h1 := gradient_memLp hg
  have h2 : (h1.toLp (gradient g) : D.L2) =ᵐ[D.vol] gradient g := h1.coeFn_toLp
  rw [Dom.pair, ← inner_grad u.1 h2]
  exact (Submodule.mem_orthogonal _ _).1 u.2 _ (Submodule.subset_span (Or.inl ⟨g, hg, h2⟩))

/-- The right side of the equation at one time. -/
noncomputable def rhsP (D : Dom) (u : D.H) (p : E3 → ℝ) (φ : E3 → E3) : ℝ := D.drift u φ + ∫ x, p x * div3 φ x ∂D.vol

/-- A velocity and its pressure at a good time. -/
structure Good (u : D.H) (p : E3 → ℝ) : Prop where
  four : ∫⁻ x, ‖u.1 x‖ₑ ^ 4 ∂D.vol < ⊤
  press : D.IsPressure u p

theorem p_int {p : E3 → ℝ} (hp : MemLp p 2 D.vol) {f : E3 → ℝ} (hf : D.IsTest f) : Integrable (fun x => p x * f x) D.vol := by
  refine (int_inner hp (hf.memLp 2)).congr (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem Good.split {u : D.H} {p : E3 → ℝ} (h : Good u p) {φ : E3 → E3} (hφ : D.IsTest φ) :
    rhsP D u p φ = (∫ x, inner ℝ (u.1 x) (lap3 φ x) ∂D.vol) + linF1 D (fun _ => 0) (fun j x => u.1 x j • u.1 x + p x • ej j) φ := by
  have hu := Lp.aestronglyMeasurable u.1
  have m1 : ∀ j, MemLp (fun x => u.1 x j • u.1 x) 2 D.vol := fun j => by
    have hc : AEStronglyMeasurable (fun x => u.1 x j) D.vol := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp_aestronglyMeasurable hu
    refine (sq_memD hu h.four).of_le (hc.smul hu) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u.1 x) j) (norm_nonneg _)
  have m2 : ∀ j, MemLp (fun x => u.1 x j • u.1 x + p x • (ej j : E3)) 2 D.vol := fun j => (m1 j).add (smul_ej h.press.mem j)
  have i1 : Integrable (fun x => (inner ℝ (u.1 x) (lap3 φ x) : ℝ)) D.vol := int_inner (Lp.memLp u.1) ((isTest_lap3 hφ).memLp 2)
  have i2 : ∀ j, Integrable (fun x => (inner ℝ (u.1 x j • u.1 x + p x • (ej j : E3)) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol := fun j =>
    int_inner (m2 j) ((isTest_fderiv hφ (ej j)).memLp 2)
  have i3 := p_int h.press.mem (isTest_div3 hφ)
  rw [rhsP, Dom.drift, ← integral_add (drift_integrable hφ u) i3, linF1, ← integral_finsetSum _ fun j _ => i2 j]
  simp only [inner_zero_left, integral_zero, zero_add]
  rw [← integral_add i1 (integrable_finsetSum _ fun j _ => i2 j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hej : ∀ (j : Fin 3) (v : E3), (inner ℝ (ej j) v : ℝ) = v j := fun j v => by simp [EuclideanSpace.inner_single_left]
  simp only
  rw [clm_eq_sum (fderiv ℝ φ x) (u.1 x), div3_pdv]
  simp only [inner_add_left, inner_smul_left, hej, pdv, Fin.sum_univ_three, inner_add_right, inner_smul_right, conj_trivial]
  ring

/-- **The bound of the right side at one time.** -/
theorem Good.le {u : D.H} {p : E3 → ℝ} (h : Good u p) {φ : E3 → E3} (hφ : D.IsTest φ) :
    ‖rhsP D u p φ‖ₑ ≤ (‖u‖ₑ + 30 * x4 D u.1) * ENNReal.ofReal (testN D φ) := by
  have hu := Lp.aestronglyMeasurable u.1
  have hx : x4 D u.1 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) h.four.ne
  have hpl := press_le h.press h.four
  have hc : ∀ j : Fin 3, AEStronglyMeasurable (fun x => u.1 x j) D.vol := fun j =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp_aestronglyMeasurable hu
  have m1 : ∀ j, MemLp (fun x => u.1 x j • u.1 x) 2 D.vol := fun j => by
    refine (sq_memD hu h.four).of_le ((hc j).smul hu) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u.1 x) j) (norm_nonneg _)
  have m2 : ∀ j, MemLp (fun x => u.1 x j • u.1 x + p x • (ej j : E3)) 2 D.vol := fun j => (m1 j).add (smul_ej h.press.mem j)
  have n1 : ∀ j, eLpNorm (fun x => u.1 x j • u.1 x + p x • (ej j : E3)) 2 D.vol ≤ 10 * x4 D u.1 := fun j => by
    refine (eLpNorm_add_le (f := fun x => u.1 x j • u.1 x) (g := fun x => p x • (ej j : E3)) (μ := D.vol) (p := 2) (by norm_num)).trans ?_
    have h1 : eLpNorm (fun x => u.1 x j • u.1 x) 2 D.vol ≤ x4 D u.1 := by
      rw [x4_eq hu]
      refine eLpNorm_mono_ae ((hc j).smul hu) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u.1 x) j) (norm_nonneg _)
    have h2 : eLpNorm (fun x => p x • (ej j : E3)) 2 D.vol ≤ eLpNorm p 2 D.vol :=
      eLpNorm_mono_ae (smul_ej h.press.mem j).aestronglyMeasurable (Eventually.of_forall fun x => by rw [norm_smul, ej_norm, mul_one])
    calc _ ≤ x4 D u.1 + 9 * x4 D u.1 := add_le_add h1 (h2.trans hpl)
      _ = _ := by ring
  have t0 : 0 ≤ testN D φ := by
    rw [testN]
    have : 0 ≤ ∑ i, (eLpNorm (fun x => fderiv ℝ φ x (ej i)) 2 D.vol).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    positivity
  have l1 : |∫ x, (inner ℝ (u.1 x) (lap3 φ x) : ℝ) ∂D.vol| ≤ ‖u‖ * testN D φ := by
    refine (pair_l2 (Lp.memLp u.1) ((isTest_lap3 hφ).memLp 2)).trans ?_
    have e1 : (eLpNorm u.1 2 D.vol).toReal = ‖u‖ := rfl
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [testN]
    have h1 : 0 ≤ ∑ i, (eLpNorm (fun x => fderiv ℝ φ x (ej i)) 2 D.vol).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have h2 : 0 ≤ (eLpNorm φ 2 D.vol).toReal := ENNReal.toReal_nonneg
    linarith
  have l2 := linF1_le (D := D) (f := fun _ => 0) (MemLp.zero' (p := 2) (μ := D.vol)) m2 hφ
  have l3 : ∑ j, (eLpNorm (fun x => u.1 x j • u.1 x + p x • (ej j : E3)) 2 D.vol).toReal ≤ (30 * x4 D u.1).toReal := by
    calc _ ≤ ∑ _j : Fin 3, (10 * x4 D u.1).toReal := Finset.sum_le_sum fun j _ =>
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hx) (n1 j)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
          norm_num
          ring
  have l4 : |rhsP D u p φ| ≤ (‖u‖ + (30 * x4 D u.1).toReal) * testN D φ := by
    rw [h.split hφ, add_mul]
    refine (abs_add_le _ _).trans (add_le_add l1 (l2.trans (mul_le_mul_of_nonneg_right ?_ t0)))
    simpa using l3
  rw [← ofReal_norm, Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal l4).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) hx)]
  congr 2
  exact ofReal_norm u

/-- The right side vanishes on gradients. -/
theorem Good.grad {u : D.H} {p : E3 → ℝ} (h : Good u p) {g : E3 → ℝ} (hg : D.IsTest g) : rhsP D u p (gradient g) = 0 := by
  have hgg := isTest_gradient hg
  have i1 : Integrable (fun x => (inner ℝ (u.1 x) (lap3 (gradient g) x) : ℝ)) D.vol := int_inner (Lp.memLp u.1) ((isTest_lap3 hgg).memLp 2)
  have i0 := drift_integrable hgg u
  have i2 : Integrable (fun x => (inner ℝ (u.1 x) (fderiv ℝ (gradient g) x (u.1 x)) : ℝ)) D.vol := by
    refine (i0.sub i1).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have h1 : ∫ x, (inner ℝ (u.1 x) (lap3 (gradient g) x) : ℝ) ∂D.vol = 0 := by
    have := pair_grad u (isTest_lapS hg)
    rw [Dom.pair] at this
    simp only [lap3_gradient hg.smooth]
    exact this
  have h2 := h.press.equation g hg
  have h3 : ∀ x, div3 (gradient g) x = lapS g x := fun x => div3_gradient hg.smooth x
  rw [rhsP, Dom.drift, integral_add i1 i2, h1, zero_add]
  simp only [h3]
  rw [h2, ← sub_eq_add_neg, sub_eq_zero]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [inner_sum3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_eq_sum (fderiv ℝ (gradient g) x) (u.1 x)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, fderiv_gradient hg.smooth, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd2_comm hg.smooth i k, mul_assoc]
  rfl

end NoFeller.Pth
