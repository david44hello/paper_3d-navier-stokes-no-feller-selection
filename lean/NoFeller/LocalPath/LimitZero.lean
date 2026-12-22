-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.HeatWeak
public import NoFeller.LocalPath.FluxY
public import NoFeller.Stopped.BlowExt
public import NavierStokesPrevalence.Analysis.Recovery.Linearized
import Mathlib

@[expose] public section

/-!
# Solutions of the linearized equation with growth `R^d` and zero datum vanish
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem lint_of_balls {f : E3 → ℝ≥0∞} {K : ℝ≥0∞} (h : ∀ n : ℕ, ∫⁻ x in Metric.ball (0 : E3) (n + 1), f x ≤ K) :
    ∫⁻ x, f x ≤ K := by
  have h1 : (⋃ n : ℕ, Metric.ball (0 : E3) (n + 1)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, mem_ball_zero_iff.2 (by linarith)⟩
  have h2 : Directed (· ⊆ ·) fun n : ℕ => Metric.ball (0 : E3) (n + 1) := by
    refine Monotone.directed_le fun m n hmn => Metric.ball_subset_ball ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  calc ∫⁻ x, f x = ∫⁻ x in ⋃ n : ℕ, Metric.ball (0 : E3) (n + 1), f x := by rw [h1, setLIntegral_univ]
    _ = ⨆ n : ℕ, ∫⁻ x in Metric.ball (0 : E3) (n + 1), f x := setLIntegral_iUnion_of_directed _ h2
    _ ≤ K := iSup_le h

theorem mss_eq_ofReal {F : Type*} [NormedAddCommGroup F] {R : ℝ} {f : E3 → F}
    (hf : MemLp f 2 ((volume : Measure E3).restrict (Metric.ball 0 R))) :
    mss R f = ENNReal.ofReal (∫ x in Metric.ball (0 : E3) R, ‖f x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero) (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The tensor of the linearized equation. -/
noncomputable def linG (V z : E3 → E3) (y : E3) (i k : Fin 3) : ℝ := V y i * z y k + z y i * V y k

theorem linG_norm (V z : E3 → E3) (y : E3) : tensorNormSq (linG V z y) ≤ 4 * (‖V y‖ ^ 2 * ‖z y‖ ^ 2) := by
  have := Recovery.tensorNormSq_sym_le (V y) (z y)
  rw [← mul_assoc]
  exact this

theorem linG_comp (V z : E3 → E3) (y : E3) (i k : Fin 3) : ‖linG V z y i k‖ ≤ 2 * (‖V y‖ * ‖z y‖) := by
  rw [linG]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, two_mul]
  refine add_le_add (mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)) ?_
  rw [mul_comm]
  exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

/-- The linearized drift as the right side of the forced heat equation. -/
theorem heatL_linG {V z η : E3 → E3} (hV : Continuous V) (hz : ∀ R : ℝ, 0 < R → MemLp z 2 (volume.restrict (Metric.ball (0 : E3) R)))
    (hη : IsSmoothCompactVec η) : heatL (linG V z) z η = linD z V η := by
  have hcts : ∀ {f : E3 → E3}, Continuous f → HasCompactSupport f → Integrable fun y => (inner ℝ (z y) (f y) : ℝ) := fun hf hc =>
    Recovery.integrable_inner_test hz hf hc
  have hd : ∀ k : Fin 3, Continuous fun y => fderiv ℝ η y (ej k) := fun k => (contDiff_pd hη.1 _).continuous
  have hdc : ∀ k : Fin 3, HasCompactSupport fun y => fderiv ℝ η y (ej k) := fun k => hη.2.fderiv_apply ℝ _
  have hc : ∀ i : Fin 3, Continuous fun y : E3 => y i := fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  -- single terms as pairings with `z`
  have i1 : ∀ i k : Fin 3, Integrable fun y => (V y i * z y k) * fderiv ℝ η y (ej k) i := fun i k => by
    have h1 := hcts (f := fun y => (V y i * fderiv ℝ η y (ej k) i) • ej k)
      ((((hc i).comp hV).mul ((hc i).comp (hd k))).smul continuous_const)
      ((hdc k).mono fun y hy h0 => hy (by simp only [h0]; simp))
    refine h1.congr (Eventually.of_forall fun y => ?_)
    simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
    ring
  have i2 : ∀ i k : Fin 3, Integrable fun y => (z y i * V y k) * fderiv ℝ η y (ej k) i := fun i k => by
    have h1 := hcts (f := fun y => (V y k * fderiv ℝ η y (ej k) i) • ej i)
      ((((hc k).comp hV).mul ((hc i).comp (hd k))).smul continuous_const)
      ((hdc k).mono fun y hy h0 => hy (by simp only [h0]; simp))
    refine h1.congr (Eventually.of_forall fun y => ?_)
    simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
    ring
  have h5 : ∀ x y : ℝ, (inner ℝ x y : ℝ) = x * y := fun x y => by simp [mul_comm]
  have i3 : ∀ i k : Fin 3, Integrable fun y => (inner ℝ (linG V z y i k) (fderiv ℝ η y (ej k) i) : ℝ) := fun i k =>
    ((i1 i k).add (i2 i k)).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply, h5, linG]; ring)
  have i0 : Integrable fun y => (inner ℝ (z y) (lap3 η y) : ℝ) :=
    hcts (contDiff_lapG hη.1).continuous (HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun y hy => by
      by_contra h0
      exact hy (lap3_eq_zero_off hη.1 h0))
  rw [heatL, linD, ← Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => i3 i k,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i3 i k,
    ← integral_add i0 (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i3 i k)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [add_assoc]
  congr 1
  have e1 : ∀ a c : E3, (inner ℝ a (fderiv ℝ η y c) : ℝ) = ∑ i, ∑ k, a i * c k * fderiv ℝ η y (ej k) i := fun a c => by
    rw [clm_eq_sum, inner_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  rw [e1, e1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h5, linG]
  ring

theorem linD_congr {z z' V η : E3 → E3} (h : z =ᵐ[volume] z') : linD z V η = linD z' V η := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

end NoFeller.Pth
