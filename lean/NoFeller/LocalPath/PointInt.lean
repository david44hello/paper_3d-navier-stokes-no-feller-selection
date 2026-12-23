-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PointAlg
public import NoFeller.LocalPath.L4Dom
import Mathlib

@[expose] public section

/-!
# The integrals of the divergences in the local energy identity vanish
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- `f` is integrable with integral `c`. -/
structure IV (f : E3 → ℝ) (c : ℝ) : Prop where
  int : Integrable f
  val : ∫ x, f x = c

theorem IV.add {f g : E3 → ℝ} {a b : ℝ} (h : IV f a) (h' : IV g b) : IV (fun x => f x + g x) (a + b) :=
  ⟨h.int.add h'.int, by rw [integral_add h.int h'.int, h.val, h'.val]⟩

theorem IV.sub {f g : E3 → ℝ} {a b : ℝ} (h : IV f a) (h' : IV g b) : IV (fun x => f x - g x) (a - b) :=
  ⟨h.int.sub h'.int, by rw [integral_sub h.int h'.int, h.val, h'.val]⟩

theorem IV.neg {f : E3 → ℝ} {a : ℝ} (h : IV f a) : IV (fun x => -f x) (-a) :=
  ⟨h.int.neg, by rw [integral_neg, h.val]⟩

theorem IV.mul {f : E3 → ℝ} {a : ℝ} (c : ℝ) (h : IV f a) : IV (fun x => c * f x) (c * a) :=
  ⟨h.int.const_mul c, by rw [integral_const_mul, h.val]⟩

theorem IV.div {f : E3 → ℝ} {a : ℝ} (h : IV f a) (c : ℝ) : IV (fun x => f x / c) (a / c) :=
  ⟨h.int.div_const c, by rw [integral_div, h.val]⟩

theorem IV.sum {f : Fin 3 → E3 → ℝ} {a : Fin 3 → ℝ} (h : ∀ j, IV (f j) (a j)) : IV (fun x => ∑ j, f j x) (∑ j, a j) :=
  ⟨integrable_finsetSum _ fun j _ => (h j).int, by
    rw [integral_finsetSum _ fun j _ => (h j).int]
    exact Finset.sum_congr rfl fun j _ => (h j).val⟩

theorem IV.of {f : E3 → ℝ} (h : Integrable f) : IV f (∫ x, f x) := ⟨h, rfl⟩

theorem IV.congr {f g : E3 → ℝ} {a : ℝ} (h : IV f a) (hfg : ∀ x, f x = g x) : IV g a := by
  have : f = g := funext hfg
  rwa [this] at h

/-- A weight near the center. -/
structure Wt (χ : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : tsupport χ ⊆ Metric.ball 0 (1 / 10)

/-- The derivative of the weight. -/
noncomputable def dw (χ : E3 → ℝ) (j : Fin 3) (x : E3) : ℝ := fderiv ℝ χ x (ej j)

/-- The field `(w, g)` can be approximated by tests without divergence near the center. -/
def Dens (w : E3 → E3) (g : Fin 3 → E3 → E3) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ φ, CTest φ ∧ (∀ x, ‖x‖ < 1 / 10 → div3 φ x = 0) ∧
    mss (1 / 10) (fun x => w x - φ x) ^ (1 / 2 : ℝ) ≤ δ ∧ ∀ j, mss (1 / 10) (fun x => g j x - fderiv ℝ φ x (ej j)) ^ (1 / 2 : ℝ) ≤ δ

/-- A solenoidal field near the center with its gradient. -/
structure Fld (w : E3 → E3) (g : Fin 3 → E3 → E3) : Prop where
  mem : MemLp w 2 (volume : Measure E3)
  gmem : ∀ j, MemLp (g j) 2 (volume : Measure E3)
  wg : WG (1 / 4) w g
  div : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) → ∫ x, fderiv ℝ φ x (w x) = 0
  dens : Dens w g

/-- A smooth solenoidal field near the center. -/
structure Bgf (V : E3 → E3) : Prop where
  smooth : ContDiff ℝ ∞ V
  supp : tsupport V ⊆ Metric.ball 0 (1 / 8)
  div : ∀ x, div3 V x = 0

/-- The derivatives of a field. -/
noncomputable def pdv (V : E3 → E3) (j : Fin 3) (x : E3) : E3 := fderiv ℝ V x (ej j)

theorem Wt.compact {χ : E3 → ℝ} (h : Wt χ) : HasCompactSupport χ :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (Metric.isBounded_ball.subset h.supp)

theorem Wt.zero {χ : E3 → ℝ} (h : Wt χ) {x : E3} (hx : 1 / 10 ≤ ‖x‖) : χ x = 0 :=
  zero_of_supp h.supp (by simpa using hx)

theorem Wt.dzero {χ : E3 → ℝ} (h : Wt χ) (j : Fin 3) {x : E3} (hx : 1 / 10 ≤ ‖x‖) : dw χ j x = 0 := by
  rw [dw, fderiv_zero_of_supp h.supp (by simpa using hx)]
  rfl

theorem Wt.dcont {χ : E3 → ℝ} (h : Wt χ) (j : Fin 3) : Continuous (dw χ j) := (contDiff_pd h.smooth (ej j)).continuous

theorem Wt.dcompact {χ : E3 → ℝ} (h : Wt χ) (j : Fin 3) : HasCompactSupport (dw χ j) :=
  compact_of_zero_far (R := 1 / 10) fun _ hy => h.dzero j hy.le

theorem Bgf.compact {V : E3 → E3} (h : Bgf V) : HasCompactSupport V := hasCompactSupport_of_ball h.supp

theorem Bgf.ctest {V : E3 → E3} (h : Bgf V) : CTest V :=
  ⟨⟨h.smooth, h.compact⟩, h.supp.trans (Metric.ball_subset_ball (by norm_num))⟩

/-- Multiplication with a continuous function of compact support. -/
theorem cs_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F} (hf : MemLp f 2 (volume : Measure E3)) {c : E3 → ℝ}
    (hc : Continuous c) (hs : HasCompactSupport c) : MemLp (fun x => c x • f x) 2 (volume : Measure E3) := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact smul_memLp hf hc hC

theorem cont_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F} (hf : Continuous f) (hs : HasCompactSupport f) :
    MemLp f 2 (volume : Measure E3) := hf.memLp_of_hasCompactSupport hs

/-- A smooth solenoidal field near the center is a field of the class. -/
theorem Bgf.fld {V : E3 → E3} (h : Bgf V) : Fld V (pdv V) where
  mem := cont_mem h.smooth.continuous h.compact
  gmem := fun j => cont_mem (contDiff_pd h.smooth (ej j)).continuous (h.compact.fderiv_apply ℝ (ej j))
  wg := fun j η hη _ => integral_inner_fderiv (D := Dom.space) (isTest_space_vec.2 ⟨h.smooth, h.compact⟩) (isTest_space_vec.2 hη) j
  div := fun φ hφ hc _ => integral_div_zero (D := Dom.space) ⟨hφ, fun _ => hc, fun h' => absurd rfl h'⟩ ⟨h.smooth, fun h' => absurd rfl h'⟩ h.div
  dens := fun δ _ => ⟨V, h.ctest, fun x _ => h.div x, by simp [mss], fun j => by simp [mss, pdv]⟩

/-! ### Density -/

theorem pair_small {f h : E3 → E3} {R : ℝ} (hf : MemLp f 2 (volume : Measure E3)) (hh : MemLp h 2 (volume : Measure E3))
    (h0 : ∀ x, R ≤ ‖x‖ → f x = 0) :
    ‖∫ x, (inner ℝ (f x) (h x) : ℝ)‖ₑ ≤ (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * mss R h ^ (1 / 2 : ℝ) := by
  calc ‖∫ x, (inner ℝ (f x) (h x) : ℝ)‖ₑ ≤ ∫⁻ x, ‖(inner ℝ (f x) (h x) : ℝ)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x in Metric.ball (0 : E3) R, ‖f x‖ₑ * ‖h x‖ₑ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Metric.ball (0 : E3) R
        · rw [indicator_of_mem hx]
          exact enorm_inner_le_enorm _ _
        · rw [h0 x (by simpa using hx)]
          simp
    _ ≤ _ := hold2' hf.aestronglyMeasurable.restrict.enorm hh.aestronglyMeasurable.restrict.enorm
        (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)) le_rfl

/-- **A linear relation for the tests holds for the fields of the class.** -/
theorem Dens.zero {w : E3 → E3} {g : Fin 3 → E3 → E3} (H : Dens w g) (hw : MemLp w 2 (volume : Measure E3))
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure E3)) {f₀ : E3 → E3} {f : Fin 3 → E3 → E3} (hf₀ : MemLp f₀ 2 (volume : Measure E3))
    (hf : ∀ j, MemLp (f j) 2 (volume : Measure E3)) (z₀ : ∀ x, 1 / 10 ≤ ‖x‖ → f₀ x = 0) (z : ∀ j x, 1 / 10 ≤ ‖x‖ → f j x = 0)
    (h : ∀ φ, CTest φ → (∀ x, ‖x‖ < 1 / 10 → div3 φ x = 0) →
      ∫ x, ((inner ℝ (f₀ x) (φ x) : ℝ) + ∑ j, inner ℝ (f j x) (fderiv ℝ φ x (ej j))) = 0) :
    IV (fun x => (inner ℝ (f₀ x) (w x) : ℝ) + ∑ j, inner ℝ (f j x) (g j x)) 0 := by
  have hI : Integrable (fun x => (inner ℝ (f₀ x) (w x) : ℝ) + ∑ j, inner ℝ (f j x) (g j x)) :=
    (int_inner hf₀ hw).add (integrable_finsetSum _ fun j _ => int_inner (hf j) (hg j))
  refine ⟨hI, ?_⟩
  set c : ℝ≥0∞ := (∫⁻ x, ‖f₀ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) + ∑ j, (∫⁻ x, ‖f j x‖ₑ ^ 2) ^ (1 / 2 : ℝ) with hc
  have hfin : ∀ {f : E3 → E3}, MemLp f 2 (volume : Measure E3) → (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ := fun hf => by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [← lint_sq hf.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hf.eLpNorm_ne_top
  have hct : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfin hf₀, ENNReal.sum_ne_top.2 fun j _ => hfin (hf j)⟩
  have key : ∀ δ : ℝ≥0∞, 0 < δ → ‖∫ x, ((inner ℝ (f₀ x) (w x) : ℝ) + ∑ j, inner ℝ (f j x) (g j x))‖ₑ ≤ c * δ := fun δ hδ => by
    obtain ⟨φ, hφ, hd, h1, h2⟩ := H δ hδ
    have mφ : MemLp φ 2 (volume : Measure E3) := cont_mem hφ.1.1.continuous hφ.1.2
    have mφ' : ∀ j, MemLp (fun x => fderiv ℝ φ x (ej j)) 2 (volume : Measure E3) := fun j =>
      cont_mem (contDiff_pd hφ.1.1 (ej j)).continuous (hφ.1.2.fderiv_apply ℝ (ej j))
    have e1 : ∫ x, ((inner ℝ (f₀ x) (w x) : ℝ) + ∑ j, inner ℝ (f j x) (g j x))
        = (∫ x, (inner ℝ (f₀ x) (w x - φ x) : ℝ)) + ∑ j, ∫ x, (inner ℝ (f j x) (g j x - fderiv ℝ φ x (ej j)) : ℝ) := by
      have i1 : Integrable fun x => (inner ℝ (f₀ x) (w x - φ x) : ℝ) := int_inner hf₀ (hw.sub mφ)
      have i2 : ∀ j, Integrable fun x => (inner ℝ (f j x) (g j x - fderiv ℝ φ x (ej j)) : ℝ) := fun j => int_inner (hf j) ((hg j).sub (mφ' j))
      have i3 : Integrable fun x => ((inner ℝ (f₀ x) (φ x) : ℝ) + ∑ j, inner ℝ (f j x) (fderiv ℝ φ x (ej j))) :=
        (int_inner hf₀ mφ).add (integrable_finsetSum _ fun j _ => int_inner (hf j) (mφ' j))
      rw [← integral_finsetSum _ fun j _ => i2 j, ← integral_add i1 (integrable_finsetSum _ fun j _ => i2 j), ← sub_zero (∫ x, _), ← h φ hφ hd,
        ← integral_sub hI i3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_sub_right, Finset.sum_sub_distrib]
      ring
    rw [e1]
    refine (enorm_add_le _ _).trans ?_
    rw [hc, add_mul, Finset.sum_mul]
    refine add_le_add ((pair_small hf₀ (hw.sub mφ) z₀).trans (mul_le_mul_right h1 _)) ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    exact (pair_small (hf j) ((hg j).sub (mφ' j)) (z j)).trans (mul_le_mul_right (h2 j) _)
  have h0 : ‖∫ x, ((inner ℝ (f₀ x) (w x) : ℝ) + ∑ j, inner ℝ (f j x) (g j x))‖ₑ ≤ 0 := by
    have h1 : Tendsto (fun n : ℕ => c * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [ENNReal.ofReal_zero] at h2
      have h3 := ENNReal.Tendsto.const_mul (a := c) h2 (Or.inr hct)
      rwa [mul_zero] at h3
    exact ge_of_tendsto' h1 fun n => key _ (by
      rw [ENNReal.ofReal_pos]
      positivity)
  exact enorm_eq_zero.1 (nonpos_iff_eq_zero.1 h0)

end NoFeller.Pth
