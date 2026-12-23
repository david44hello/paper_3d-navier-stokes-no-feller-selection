-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.RadialPot
import Mathlib

@[expose] public section

/-!
# Functionals on tests that vanish on solenoidal tests and on gradients

A linear functional on the vector tests that is bounded by the `L²` norms of `φ`, `∇φ` and `Δφ` and vanishes on
solenoidal tests and on gradients of tests is zero. This gives the equation with pressure for all tests.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Averages and potentials of tests -/

theorem zero_far_of_compact {φ : E3 → G} (h : HasCompactSupport φ) : ∃ R, 0 < R ∧ ∀ y, R < ‖y‖ → φ y = 0 := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun y hy => ?_⟩
  by_contra h0
  have h1 := hR (subset_tsupport φ h0)
  rw [mem_closedBall_zero_iff] at h1
  linarith [le_max_left R 1]

theorem compact_of_zero_far {φ : E3 → G} {R : ℝ} (h : ∀ y, R < ‖y‖ → φ y = 0) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact h z hz

theorem avgK_far {φ : E3 → G} {R : ℝ} (h : ∀ y, R < ‖y‖ → φ y = 0) (b : ℝ) {x : E3} (hx : R + |b| < ‖x‖) :
    avgK b φ x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ballM_ae] with z hz
  have h1 : ‖b • z‖ ≤ |b| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have h2 : ‖x‖ ≤ ‖x - b • z‖ + ‖b • z‖ := by simpa using norm_add_le (x - b • z) (b • z)
  simp [h (x - b • z) (by linarith)]

theorem potP_far {φ : E3 → G} {R : ℝ} (h : ∀ y, R < ‖y‖ → φ y = 0) {b : ℝ} {x : E3} (hx : R + b < ‖x‖) :
    potP b φ x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [pot_ae b] with p hp
  have h1 : ‖p.1 • p.2‖ ≤ b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_right hp.1.1 hp.2).trans hp.1.2
  have h2 : ‖x‖ ≤ ‖x - p.1 • p.2‖ + ‖p.1 • p.2‖ := by simpa using norm_add_le (x - p.1 • p.2) (p.1 • p.2)
  simp [h (x - p.1 • p.2) (by linarith)]

variable {D : Dom}

theorem isTest_avgK {φ : E3 → G} (h : D.IsTest φ) (b : ℝ) : D.IsTest (avgK b φ) where
  smooth := contDiff_avgK b h.smooth
  support := fun hD => by
    obtain ⟨R, _, hR⟩ := zero_far_of_compact (h.support hD)
    exact compact_of_zero_far fun x hx => avgK_far hR b hx
  periodic := fun hD k x => by
    simp only [avgK]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [add_sub_right_comm, h.periodic hD]

theorem isTest_potP {φ : E3 → G} (h : D.IsTest φ) {b : ℝ} (hb : 0 ≤ b) : D.IsTest (potP b φ) where
  smooth := contDiff_potP hb h.smooth
  support := fun hD => by
    obtain ⟨R, _, hR⟩ := zero_far_of_compact (h.support hD)
    exact compact_of_zero_far fun x hx => potP_far hR hx
  periodic := fun hD k x => by
    simp only [potP]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [add_sub_right_comm, h.periodic hD]

/-! ### The Laplacian of a test is a solenoidal test plus a gradient -/

theorem fderiv_coord {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (x v : E3) :
    fderiv ℝ (fun y => φ y i) x v = fderiv ℝ φ x v i := by
  have := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
    (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : E3 →L[ℝ] ℝ => L v) this

theorem contDiff_coord {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ fun y => φ y i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp hφ

theorem contDiff_pd {φ : E3 → G} (hφ : ContDiff ℝ ∞ φ) (v : E3) : ContDiff ℝ ∞ fun y => fderiv ℝ φ y v :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem lap3_coord {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (x : E3) :
    lap3 φ x i = lapS (fun y => φ y i) x := by
  simp only [lap3, lapS, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (fun z => fderiv ℝ (fun y => φ y i) z (EuclideanSpace.single k 1))
      = fun z => fderiv ℝ φ z (EuclideanSpace.single k 1) i := funext fun z => fderiv_coord hφ i z _
  rw [this, fderiv_coord (contDiff_pd hφ _)]

theorem lapS_eq_library (g : E3 → ℝ) (x : E3) : lapS g x = laplacianScalar g x := by
  rw [RieszPressure.laplacianScalar_eq]
  rfl

theorem div3_eq_sum {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    div3 φ x = ∑ i, partialDerivScalar i (fun y => φ y i) x :=
  Finset.sum_congr rfl fun i _ => (fderiv_coord hφ i x _).symm

theorem contDiff_div3 {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (div3 φ) :=
  ContDiff.sum fun i _ => contDiff_coord (contDiff_pd hφ _) i

theorem lapS_sum {f : Fin 3 → E3 → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : E3) :
    lapS (fun y => ∑ i, f i y) x = ∑ i, lapS (f i) x := by
  have h1 : ∀ k : Fin 3, (fun z => fderiv ℝ (fun y => ∑ i, f i y) z (EuclideanSpace.single k 1))
      = fun z => ∑ i, fderiv ℝ (f i) z (EuclideanSpace.single k 1) := fun k => funext fun z => by
    rw [fderiv_fun_sum fun i _ => (hf i).differentiable (by simp) z, sum_apply]
  simp only [lapS, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_sum fun i _ => (contDiff_pd (hf i) _).differentiable (by simp) x, sum_apply]

theorem div3_lap3 {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (x : E3) : div3 (lap3 φ) x = lapS (div3 φ) x := by
  have h1 : (div3 φ) = fun y => ∑ i, partialDerivScalar i (fun y => φ y i) y := funext (div3_eq_sum hφ)
  have h0 : ContDiff ℝ ∞ (lap3 φ) := contDiff_lapG hφ
  have h3 := lapS_sum (f := fun i => partialDerivScalar i fun y => φ y i)
    (fun i => contDiff_pd (contDiff_coord hφ i) _) x
  rw [h1, div3_eq_sum h0, h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (fun y => lap3 φ y i) = laplacianScalar fun y => φ y i :=
    funext fun y => by rw [lap3_coord hφ, lapS_eq_library]
  rw [h2, lapS_eq_library, ← RieszPressure.partialDeriv_laplacian (contDiff_coord hφ i)]

theorem gradient_coord (g : E3 → ℝ) (x : E3) (i : Fin 3) : gradient g x i = fderiv ℝ g x (ej i) := by
  have h1 : (inner ℝ (gradient g x) (ej i) : ℝ) = fderiv ℝ g x (ej i) := by rw [inner_gradient_left]
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

theorem contDiff_gradient {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (gradient g) :=
  contDiff_euclidean.2 fun i => by
    simp only [gradient_coord]
    exact contDiff_pd hg _

theorem div3_gradient {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : E3) : div3 (gradient g) x = lapS g x := by
  rw [div3_eq_sum (contDiff_gradient hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gradient_coord]
  rfl

theorem isTest_div3 {φ : E3 → E3} (h : D.IsTest φ) : D.IsTest (div3 φ) :=
  isTest_sum _ fun i _ => isTest_coord (isTest_fderiv h _) i

theorem isTest_fd {φ : E3 → G} (h : D.IsTest φ) : D.IsTest (fderiv ℝ φ) where
  smooth := h.smooth.fderiv_right (m := ∞) (by simp)
  support := fun hD => (h.support hD).fderiv ℝ
  periodic := fun hD k x => by
    have : (fun y => φ (y + latt k)) = φ := funext (h.periodic hD k)
    rw [← fderiv_comp_add_right, this]

theorem isTest_sub {φ ψ : E3 → G} (h : D.IsTest φ) (h' : D.IsTest ψ) : D.IsTest fun x => φ x - ψ x := by
  have h1 : (fun x => φ x - ψ x) = fun x => φ x + (-1 : ℝ) • ψ x := funext fun x => by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h1]
  exact isTest_add h (isTest_const_smul (-1) h')

theorem isTest_gradient {g : E3 → ℝ} (h : D.IsTest g) : D.IsTest (gradient g) where
  smooth := contDiff_gradient h.smooth
  support := fun hD => by
    obtain ⟨R, _, hR⟩ := zero_far_of_compact ((isTest_fd h).support hD)
    refine compact_of_zero_far (R := R) fun y hy => ?_
    ext i
    rw [gradient_coord, hR y hy]
    rfl
  periodic := fun hD k x => by
    ext i
    rw [gradient_coord, gradient_coord]
    exact (isTest_fderiv h (ej i)).periodic hD k x

/-- The part of `Δφ` without divergence. -/
theorem lap3_decomp {φ : E3 → E3} (h : D.IsTest φ) : D.IsSolTest fun x => lap3 φ x - gradient (div3 φ) x := by
  have h1 := isTest_lap3 h
  have h2 := isTest_gradient (isTest_div3 h)
  have h3 : D.IsTest fun x => lap3 φ x - gradient (div3 φ) x := isTest_sub h1 h2
  refine ⟨h3, fun x => ?_⟩
  have h4 : div3 (fun x => lap3 φ x - gradient (div3 φ) x) x = div3 (lap3 φ) x - div3 (gradient (div3 φ)) x := by
    simp only [div3]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_sub (h1.smooth.differentiable (by simp) x) (h2.smooth.differentiable (by simp) x)]
    rfl
  rw [h4, div3_lap3 h.smooth, div3_gradient (contDiff_div3 h.smooth), sub_self]

/-! ### Large averages are small -/

/-- The size of a test in the functionals. -/
noncomputable def testN (D : Dom) (φ : E3 → E3) : ℝ :=
  (eLpNorm φ 2 D.vol).toReal + (∑ i, (eLpNorm (fun x => fderiv ℝ φ x (ej i)) 2 D.vol).toReal)
    + (eLpNorm (lap3 φ) 2 D.vol).toReal

theorem contDiff_radK : ContDiff ℝ ∞ radK :=
  contDiff_const.mul (contDiff_const.mul (contDiff_deriv_glue.comp (contDiff_const.sub (contDiff_norm_sq ℝ))))

theorem compact_radK : HasCompactSupport radK := HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1)
  fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact radK_zero hz.le

/-- The average as an integral over the whole space. -/
theorem avgK_whole (b : ℝ) (φ : E3 → G) (x : E3) : avgK b φ x = ∫ z, radK z • φ (x - b • z) :=
  integral_ballM (fun _ => radK_zero) _

/-- The average of a derivative is small when the scale is large. -/
theorem avgK_deriv_bound : ∃ C, 0 ≤ C ∧ ∀ (φ : E3 → G) (M b : ℝ) (i : Fin 3) (x : E3), ContDiff ℝ ∞ φ → 0 < b →
    (∀ y, ‖φ y‖ ≤ M) → ‖avgK b (fun y => fderiv ℝ φ y (ej i)) x‖ ≤ C * M / b := by
  have hcs : ∀ i, HasCompactSupport fun z => fderiv ℝ radK z (ej i) := fun i => compact_radK.fderiv_apply ℝ (ej i)
  have hci : ∀ i, Continuous fun z => fderiv ℝ radK z (ej i) := fun i =>
    (contDiff_radK.continuous_fderiv (by simp)).clm_apply continuous_const
  have hin : ∀ i, Integrable fun z => fderiv ℝ radK z (ej i) := fun i =>
    (hci i).integrable_of_hasCompactSupport (hcs i)
  refine ⟨∑ i, ∫ z, ‖fderiv ℝ radK z (ej i)‖, Finset.sum_nonneg fun i _ => integral_nonneg fun _ => norm_nonneg _,
    fun φ M b i x hφ hb hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hs : ContDiff ℝ ∞ fun z : E3 => φ (x - b • z) := hφ.comp (by fun_prop)
  have hd : ∀ z, fderiv ℝ (fun z : E3 => φ (x - b • z)) z (ej i) = -(b • fderiv ℝ φ (x - b • z) (ej i)) := fun z => by
    have h1 : HasFDerivAt (fun z : E3 => x - b • z) (-(b • ContinuousLinearMap.id ℝ E3)) z := by
      simpa using ((hasFDerivAt_id z).const_smul b).const_sub x
    have h2 := ((hφ.differentiable (by simp) (x - b • z)).hasFDerivAt).comp z h1
    have h3 : fderiv ℝ (fun z : E3 => φ (x - b • z)) z = _ := h2.fderiv
    rw [h3]
    simp
  have h1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure E3)) (𝕜 := ℝ)
    (f := radK) (g := fun z => φ (x - b • z)) (v := ej i)
    (((hci i).smul hs.continuous).integrable_of_hasCompactSupport (hcs i).smul_right)
    ((continuous_radK.smul ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      compact_radK.smul_right)
    ((continuous_radK.smul hs.continuous).integrable_of_hasCompactSupport compact_radK.smul_right)
    (fun z _ => contDiff_radK.differentiable (by simp) z) (fun z _ => hs.differentiable (by simp) z)
  have h2 : b • avgK b (fun y => fderiv ℝ φ y (ej i)) x = ∫ z, fderiv ℝ radK z (ej i) • φ (x - b • z) := by
    rw [avgK_whole, ← integral_smul, ← neg_eq_iff_eq_neg.2 h1, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hd]
    rw [smul_neg, neg_neg, smul_comm]
  have h3 : ‖∫ z, fderiv ℝ radK z (ej i) • φ (x - b • z)‖ ≤ (∫ z, ‖fderiv ℝ radK z (ej i)‖) * M := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hin i).norm.mul_const M) (Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have h4 : ∫ z, ‖fderiv ℝ radK z (ej i)‖ ≤ ∑ i, ∫ z, ‖fderiv ℝ radK z (ej i)‖ :=
    Finset.single_le_sum (f := fun i => ∫ z, ‖fderiv ℝ radK z (ej i)‖)
      (fun i _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i)
  rw [le_div_iff₀ hb]
  calc ‖avgK b (fun y => fderiv ℝ φ y (ej i)) x‖ * b
      = ‖b • avgK b (fun y => fderiv ℝ φ y (ej i)) x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_comm]
    _ ≤ (∫ z, ‖fderiv ℝ radK z (ej i)‖) * M := by rw [h2]; exact h3
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hM0

/-- The average of an integrable function is small when the scale is large. -/
theorem avgK_int_bound : ∃ C, 0 ≤ C ∧ ∀ (φ : E3 → G) (b : ℝ) (x : E3), Integrable φ → 0 < b →
    ‖avgK b φ x‖ ≤ C * (∫ y, ‖φ y‖) / b ^ 3 := by
  obtain ⟨M, hM0, hM⟩ := exists_radK_bound
  refine ⟨M, hM0, fun φ b x hφ hb => ?_⟩
  have h1 : ∫ z, ‖φ (x - b • z)‖ = (b ^ 3)⁻¹ * ∫ y, ‖φ y‖ := by
    have h2 := Measure.integral_comp_smul (volume : Measure E3) (fun z => ‖φ (x - z)‖) b
    have h3 : Module.finrank ℝ E3 = 3 := by simp
    rw [h2, h3, integral_sub_left_eq_self (fun z => ‖φ z‖) volume x, abs_of_pos (by positivity), smul_eq_mul]
  have h4 : Integrable fun z => ‖φ (x - b • z)‖ :=
    ((hφ.comp_sub_left x).norm.comp_smul hb.ne' : Integrable fun z => ‖φ (x - b • z)‖)
  rw [avgK_whole]
  calc ‖∫ z, radK z • φ (x - b • z)‖ ≤ ∫ z, M * ‖φ (x - b • z)‖ := by
        refine norm_integral_le_of_norm_le (h4.const_mul M) (Eventually.of_forall fun z => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul, h1, div_eq_mul_inv]; ring

end NoFeller.Pth
