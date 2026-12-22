-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Words
import Mathlib

@[expose] public section

/-!
# The weight for large lifting radius
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The square of the cylindrical radius. -/
noncomputable def qq (x : E3) : ℝ := x 0 ^ 2 + x 1 ^ 2

theorem qq_nonneg (x : E3) : 0 ≤ qq x := by unfold qq; positivity

theorem cylRad_sq (x : E3) : cylRad x ^ 2 = qq x := by unfold cylRad qq; exact Real.sq_sqrt (by positivity)

/-- The profile `exp (N q / (1 + q))`. -/
noncomputable def phW (N q : ℝ) : ℝ := Real.exp (N * (q / (1 + q)))

/-- Its derivative. -/
noncomputable def phW' (N q : ℝ) : ℝ := phW N q * (N * ((1 + q) ^ 2)⁻¹)

/-- Its second derivative. -/
noncomputable def phW'' (N q : ℝ) : ℝ := phW N q * (N ^ 2 * ((1 + q) ^ 4)⁻¹ - 2 * N * ((1 + q) ^ 3)⁻¹)

theorem hasDerivAt_phW (N : ℝ) {q : ℝ} (hq : 0 ≤ q) : HasDerivAt (phW N) (phW' N q) q := by
  have h1 : (1 + q) ≠ 0 := by positivity
  have h2 : HasDerivAt (fun q : ℝ => q / (1 + q)) ((1 * (1 + q) - q * 1) / (1 + q) ^ 2) q := (hasDerivAt_id q).div ((hasDerivAt_id q).const_add 1) h1
  refine ((h2.const_mul N).exp).congr_deriv ?_
  unfold phW' phW; field_simp; ring

theorem hasDerivAt_phW' (N : ℝ) {q : ℝ} (hq : 0 ≤ q) : HasDerivAt (phW' N) (phW'' N q) q := by
  have h1 : (1 + q) ≠ 0 := by positivity
  have h2 : HasDerivAt (fun q : ℝ => ((1 + q) ^ 2)⁻¹) (-((2 : ℕ) * (1 + q) ^ (2 - 1) * 1) / ((1 + q) ^ 2) ^ 2) q :=
    (((hasDerivAt_id q).const_add 1).pow 2).inv (pow_ne_zero 2 h1)
  refine ((hasDerivAt_phW N hq).mul (h2.const_mul N)).congr_deriv ?_
  unfold phW'' phW'; field_simp; ring

theorem phW_ge (N : ℝ) (hN : 0 ≤ N) {q : ℝ} (hq : 0 ≤ q) : 1 ≤ phW N q := Real.one_le_exp (by positivity)

theorem phW_le (N : ℝ) (hN : 0 ≤ N) {q : ℝ} (hq : 0 ≤ q) : phW N q ≤ Real.exp N := by
  refine Real.exp_le_exp.2 (mul_le_of_le_one_right hN ?_)
  rw [div_le_one (by positivity)]; linarith

/-- The weight as a function on `ℝ³`. -/
noncomputable def muW (N : ℝ) (x : E3) : ℝ := phW N (qq x)

/-- The derivatives of the square of the radius. -/
noncomputable def qd (l : Fin 3) (x : E3) : ℝ := if l = 2 then 0 else 2 * x l

theorem contDiff_qq : ContDiff ℝ ∞ qq := by unfold qq; fun_prop

theorem contDiff_muW (N : ℝ) : ContDiff ℝ ∞ (muW N) := by
  have h1 := contDiff_qq
  have h2 : ContDiff ℝ ∞ fun x => qq x / (1 + qq x) := h1.div (contDiff_const.add h1) fun x => by have := qq_nonneg x; positivity
  exact (contDiff_const.mul h2).exp

theorem hasFDerivAt_qq (x : E3) : HasFDerivAt qq ((2 * x 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) + (2 * x 1) • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)) x := by
  have h := fun i : Fin 3 => ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  refine ((h 0).add (h 1)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp

theorem pd_qq (l : Fin 3) (x : E3) : partialDerivScalar l qq x = qd l x := by
  unfold partialDerivScalar qd
  rw [(hasFDerivAt_qq x).fderiv]
  fin_cases l <;> simp [basis3]

theorem pd_comp_qq {φ φ' : ℝ → ℝ} (h : ∀ q, 0 ≤ q → HasDerivAt φ (φ' q) q) (l : Fin 3) (x : E3) :
    partialDerivScalar l (fun x => φ (qq x)) x = φ' (qq x) * qd l x := by
  have h1 := (h (qq x) (qq_nonneg x)).comp_hasFDerivAt x (hasFDerivAt_qq x)
  have h2 : fderiv ℝ (fun x => φ (qq x)) x = _ := h1.fderiv
  rw [← pd_qq]
  unfold partialDerivScalar
  rw [h2, (hasFDerivAt_qq x).fderiv]; rfl

theorem pd_muW (N : ℝ) (l : Fin 3) (x : E3) : partialDerivScalar l (muW N) x = phW' N (qq x) * qd l x := pd_comp_qq (fun _ => hasDerivAt_phW N) l x

theorem pd_qd (l : Fin 3) (x : E3) : partialDerivScalar l (qd l) x = if l = 2 then 0 else 2 := by
  unfold partialDerivScalar
  by_cases hl : l = 2
  · have : qd l = fun _ => 0 := funext fun x => by simp [qd, hl]
    rw [this]; simp [hl]
  · have h1 : qd l = fun x => 2 * x l := funext fun x => by simp [qd, hl]
    have h2 : HasFDerivAt (fun x : E3 => 2 * x l) ((2 : ℝ) • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) x := ((EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul 2
    rw [h1, h2.fderiv]; simp [hl, basis3]

theorem contDiff_qd (l : Fin 3) : ContDiff ℝ ∞ (qd l) := by
  by_cases hl : l = 2
  · have : qd l = fun _ => 0 := funext fun x => by simp [qd, hl]
    rw [this]; exact contDiff_const
  · have h1 : qd l = fun x => 2 * x l := funext fun x => by simp [qd, hl]
    rw [h1]; fun_prop

theorem pd2_muW (N : ℝ) (l : Fin 3) (x : E3) : partialDerivScalar l (partialDerivScalar l (muW N)) x =
    phW'' N (qq x) * qd l x * qd l x + phW' N (qq x) * (if l = 2 then 0 else 2) := by
  have e : partialDerivScalar l (muW N) = fun x => (fun x => phW' N (qq x)) x * qd l x := funext fun x => pd_muW N l x
  have hd1 : DifferentiableAt ℝ (fun x => phW' N (qq x)) x := ((hasDerivAt_phW' N (qq_nonneg x)).comp_hasFDerivAt x (hasFDerivAt_qq x)).differentiableAt
  have hd2 : DifferentiableAt ℝ (qd l) x := (contDiff_qd l).differentiable (by simp) x
  rw [e]
  have h1 : fderiv ℝ (fun x => phW' N (qq x) * qd l x) x = phW' N (qq x) • fderiv ℝ (qd l) x + qd l x • fderiv ℝ (fun x => phW' N (qq x)) x :=
    (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
  have h2 := pd_comp_qq (fun _ => hasDerivAt_phW' N) l x
  have h3 := pd_qd l x
  unfold partialDerivScalar at h2 h3 ⊢
  rw [h1]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [h2, h3]; ring

theorem abs_qd_le (l : Fin 3) (x : E3) : |qd l x| ≤ 1 + qq x := by
  unfold qd qq
  split_ifs with h
  · rw [abs_zero]; positivity
  · have h1 : x l ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
      fin_cases l
      · simp; positivity
      · simp; positivity
      · exact absurd rfl h
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x l - 1), sq_nonneg (x l + 1)]

theorem abs_pd_muW_le {N : ℝ} (hN : 0 ≤ N) (l : Fin 3) (x : E3) : |partialDerivScalar l (muW N) x| ≤ N * Real.exp N := by
  have hq := qq_nonneg x
  have h1 := phW_le N hN hq
  have h0 : 0 < phW N (qq x) := Real.exp_pos _
  rw [pd_muW, abs_mul, phW', abs_of_nonneg (by positivity)]
  have h2 : ((1 + qq x) ^ 2)⁻¹ * |qd l x| ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact (abs_qd_le l x).trans (by nlinarith)
  calc _ = phW N (qq x) * N * (((1 + qq x) ^ 2)⁻¹ * |qd l x|) := by ring
    _ ≤ Real.exp N * N * 1 := by gcongr
    _ = _ := by ring

theorem abs_pd2_muW_le {N : ℝ} (hN : 0 ≤ N) (l : Fin 3) (x : E3) :
    |partialDerivScalar l (partialDerivScalar l (muW N)) x| ≤ (N ^ 2 + 4 * N) * Real.exp N := by
  have hq := qq_nonneg x
  have h1 := phW_le N hN hq
  have h0 : 0 < phW N (qq x) := Real.exp_pos _
  have hp : 0 < 1 + qq x := by positivity
  have hq1 := abs_qd_le l x
  have h2 : |qd l x * qd l x| ≤ (1 + qq x) ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hq1 hq1 (abs_nonneg _) hp.le
  have h3 : |phW'' N (qq x)| ≤ phW N (qq x) * ((N ^ 2 + 2 * N) * ((1 + qq x) ^ 2)⁻¹) := by
    unfold phW''
    rw [abs_mul, abs_of_pos h0]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have a1 : ((1 + qq x) ^ 4)⁻¹ ≤ ((1 + qq x) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have a2 : ((1 + qq x) ^ 3)⁻¹ ≤ ((1 + qq x) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have a3 : 0 ≤ ((1 + qq x) ^ 4)⁻¹ := by positivity
    have a4 : 0 ≤ ((1 + qq x) ^ 3)⁻¹ := by positivity
    calc |N ^ 2 * ((1 + qq x) ^ 4)⁻¹ - 2 * N * ((1 + qq x) ^ 3)⁻¹| ≤ N ^ 2 * ((1 + qq x) ^ 4)⁻¹ + 2 * N * ((1 + qq x) ^ 3)⁻¹ := by
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sq_nonneg N) a3, mul_nonneg hN a4]
      _ ≤ N ^ 2 * ((1 + qq x) ^ 2)⁻¹ + 2 * N * ((1 + qq x) ^ 2)⁻¹ := by gcongr
      _ = _ := by ring
  have h4 : |phW' N (qq x)| ≤ phW N (qq x) * N := by
    unfold phW'
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN ?_) h0.le
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  rw [pd2_muW]
  calc _ ≤ |phW'' N (qq x)| * |qd l x * qd l x| + |phW' N (qq x)| * 2 := by
        refine (abs_add_le _ _).trans (add_le_add (by rw [mul_assoc, abs_mul]) ?_)
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); split_ifs <;> norm_num
    _ ≤ phW N (qq x) * ((N ^ 2 + 2 * N) * ((1 + qq x) ^ 2)⁻¹) * (1 + qq x) ^ 2 + phW N (qq x) * N * 2 := by gcongr
    _ = phW N (qq x) * (N ^ 2 + 4 * N) := by field_simp; ring
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

end NoFeller.Spectral
