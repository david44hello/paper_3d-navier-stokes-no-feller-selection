-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.PolyBound
public import NoFeller.Flat.Cutoff

@[expose] public section

/-!
# Weighted bounds for the train at every age

Everything here follows from Lemma 3.2 of BCL. The one cancellation is `(K + 1) (1 - K) G = 0` for
the heat kernel, which makes the radial derivative of the axial velocity decay.
-/

namespace NoFeller

open Set MeasureTheory
open scoped ContDiff

variable (D : Train)

/-- The fluctuation decays faster than any power of the age. -/
theorem fluct_bound (w : List (Fin 3)) (j k : ℕ) :
    PB fun ν _ x => (1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (fun y => D.ψ ν y - D.S ν y) x) := by
  obtain ⟨κ, hκ, h⟩ := D.fluctuation w k
  refine ((pb_age_pow_exp j hκ).mul h.toPB).congr 1 one_pos fun ν _ _ ε _ _ x _ => ?_
  have : Real.exp (-(κ * ν * x.2.2 / cell ν ^ 2)) * Real.exp (κ * ν * x.2.2 / cell ν ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  calc _ = (1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (fun y => D.ψ ν y - D.S ν y) x) * 1 := by ring
    _ = _ := by rw [← this]; ring

theorem mean_q_zero {ν : ℝ} (h0 : 0 < ν) (hν : ν < D.νT) (w : List (Fin 3)) (hw : 0 ∈ w) :
    ∀ x ∈ ages, pds w (D.S ν) x = 0 := by
  intro x hx
  rw [pds_congr (fun y hy => D.S_mean ν h0 hν y hy) w x hx]
  exact pds_eq_zero (fun _ _ => rfl) w hw x

theorem psi_split {ν : ℝ} (h0 : 0 < ν) (hν : ν < D.νT) (w : List (Fin 3)) :
    ∀ x ∈ ages, pds w (D.ψ ν) x = pds w (fun y => D.ψ ν y - D.S ν y) x + pds w (D.S ν) x := by
  intro x hx
  rw [← pds_add ((D.ψ_smooth ν h0 hν).sub (D.S_smooth ν h0 hν)) (D.S_smooth ν h0 hν) w x hx]
  exact pds_congr (fun y _ => by ring) w x hx

/-- `|(√(1+s))^j η^k ∂_w S| ≤ P` as long as the powers fit the printed decay. -/
theorem mean_bound (w : List (Fin 3)) (j k : ℕ) (hw : 0 ∉ w)
    (h : j + k ≤ cnt 1 w + 2 * cnt 2 w + 1) :
    PB fun ν _ x => √(1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (D.S ν) x) := by
  refine (D.mean w k hw).toPB.mono' fun ν _ _ ε _ _ x hx => ?_
  have hs : 0 < x.2.2 := hx
  have e : √(1 + x.2.2) ^ j ≤ (1 + x.2.2) ^ ((cnt 1 w + 1 - k : ℝ) / 2 + cnt 2 w) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (j : ℝ) + k ≤ cnt 1 w + 2 * cnt 2 w + 1 := by exact_mod_cast h
    linarith
  rw [abs_mul, abs_mul (x.2.1 ^ k * _), mul_comm |x.2.1 ^ k * _|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact e

theorem psi_bound (w : List (Fin 3)) (j k : ℕ)
    (h : 0 ∈ w ∨ j + k ≤ cnt 1 w + 2 * cnt 2 w + 1) :
    PB fun ν _ x => √(1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (D.ψ ν) x) := by
  have f : PB fun ν _ x =>
      √(1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (fun y => D.ψ ν y - D.S ν y) x) := by
    refine (fluct_bound D w j k).mono' fun ν _ _ ε _ _ x hx => ?_
    have hs : 0 < x.2.2 := hx
    rw [abs_mul, abs_mul ((1 + x.2.2) ^ j)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ j
    exact Real.sqrt_le_self_iff.2 (Or.inr (by linarith))
  by_cases hw : 0 ∈ w
  · refine f.congr D.νT D.νT_pos fun ν h0 hν ε _ _ x hx => ?_
    rw [psi_split D h0 hν w x hx, mean_q_zero D h0 hν w hw x hx, add_zero]
  · refine (f.add (mean_bound D w j k hw (h.resolve_left hw))).congr D.νT D.νT_pos
      fun ν h0 hν ε _ _ x hx => ?_
    rw [psi_split D h0 hν w x hx]; ring

/-! ### The cancellation -/

/-- `(1 - K²) f`, which is `(K + 1) (1 - K) f`. -/
noncomputable def cancel (f : Pt → ℝ) (x : Pt) : ℝ := f x - dil (dil f) x

theorem Sm.dil {f : Pt → ℝ} (hf : Sm f) : Sm (dil f) :=
  (sm_eta.mul (hf.pd 1)).add ((contDiffOn_const.mul sm_age).mul (hf.pd 2))

theorem pd_dil {f : Pt → ℝ} (hf : Sm f) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (dil f) x = (if i = 1 then pd 1 f x else 0) + x.2.1 * pd i (pd 1 f) x
      + ((if i = 2 then 2 * pd 2 f x else 0) + 2 * x.2.2 * pd i (pd 2 f) x) := by
  have e : ∀ y ∈ ages, NoFeller.dil f y = y.2.1 * pd 1 f y + 2 * (y.2.2 * pd 2 f y) := fun y _ => by
    rw [NoFeller.dil]; ring
  rw [pd_congr e i x hx, pd_add (sm_eta.mul (hf.pd 1))
    (contDiffOn_const.mul (sm_age.mul (hf.pd 2))) i hx, pd_mul sm_eta (hf.pd 1) i hx,
    pd_const_mul (sm_age.mul (hf.pd 2)) 2 i hx, pd_mul sm_age (hf.pd 2) i hx, pd_eta, pd_age]
  split_ifs <;> ring

theorem cancel_eq {f : Pt → ℝ} (hf : Sm f) {x : Pt} (hx : x ∈ ages) :
    cancel f x = pds [] f x - (x.2.1 * pds [1] f x + x.2.1 ^ 2 * pds [1, 1] f x
      + 2 * (x.2.2 * (x.2.1 * pds [1, 2] f x)) + 2 * (x.2.2 * (x.2.1 * pds [2, 1] f x))
      + 4 * (x.2.2 * pds [2] f x) + 4 * (x.2.2 ^ 2 * pds [2, 2] f x)) := by
  rw [cancel, dil, pd_dil hf 1 hx, pd_dil hf 2 hx]
  simp only [pds]
  norm_num
  ring

theorem cancel_add {f g : Pt → ℝ} (hf : Sm f) (hg : Sm g) {x : Pt} (hx : x ∈ ages) :
    cancel (fun y => f y + g y) x = cancel f x + cancel g x := by
  rw [cancel_eq (hf.add hg) hx, cancel_eq hf hx, cancel_eq hg hx]
  simp only [pds_add hf hg _ x hx]
  ring

theorem cancel_const_mul {f : Pt → ℝ} (hf : Sm f) (a : ℝ) {x : Pt} (hx : x ∈ ages) :
    cancel (fun y => a * f y) x = a * cancel f x := by
  rw [cancel_eq (contDiffOn_const.mul hf) hx, cancel_eq hf hx]
  simp only [pds_const_mul hf a _ x hx]
  ring

theorem sm_lineHeat {ν : ℝ} (hν : 0 < ν) : Sm (lineHeat ν) := by
  have h1 : Sm fun x => 4 * Real.pi * (ν * x.2.2) :=
    contDiffOn_const.mul (contDiffOn_const.mul sm_age)
  have h2 : Sm fun x => 4 * (ν * x.2.2) := contDiffOn_const.mul (contDiffOn_const.mul sm_age)
  refine ContDiffOn.mul (ContDiffOn.inv (h1.sqrt fun x hx => ?_) fun x hx => ?_)
    (ContDiffOn.exp (((sm_eta.pow 2).neg).div h2 fun x hx => ?_))
  all_goals
    have hs : 0 < x.2.2 := hx
    positivity

theorem dil_lineHeat {ν : ℝ} (hν : 0 < ν) {x : Pt} (hx : x ∈ ages) :
    dil (lineHeat ν) x = -lineHeat ν x := by
  have hs : 0 < x.2.2 := hx
  have hpi := Real.pi_pos
  have h1 : HasFDerivAt (fun y : Pt => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Pt => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have d1 : HasDerivAt (fun t => lineHeat ν (x.1, t, x.2.2))
      (lineHeat ν x * (-(2 * x.2.1) / (4 * (ν * x.2.2)))) x.2.1 := by
    have := (((((hasDerivAt_id x.2.1).pow 2).neg).div_const (4 * (ν * x.2.2))).exp).const_mul
      (√(4 * Real.pi * (ν * x.2.2)))⁻¹
    refine this.congr_deriv ?_
    simp [lineHeat]; ring
  have d2 : HasDerivAt (fun t => lineHeat ν (x.1, x.2.1, t))
      (lineHeat ν x * (-(2 * x.2.2)⁻¹ + x.2.1 ^ 2 / (4 * (ν * x.2.2 ^ 2)))) x.2.2 := by
    have a1 : HasDerivAt (fun t => 4 * Real.pi * (ν * t)) (4 * Real.pi * ν) x.2.2 := by
      simpa using ((hasDerivAt_id x.2.2).const_mul ν).const_mul (4 * Real.pi)
    have a2 : HasDerivAt (fun t => 4 * (ν * t)) (4 * ν) x.2.2 := by
      simpa using ((hasDerivAt_id x.2.2).const_mul ν).const_mul 4
    have p1 : (0 : ℝ) < 4 * Real.pi * (ν * x.2.2) := by positivity
    have a3 := (a1.sqrt p1.ne').inv (Real.sqrt_pos.2 p1).ne'
    have a4 := ((hasDerivAt_const x.2.2 (-x.2.1 ^ 2)).div a2 (by positivity)).exp
    refine (a3.mul a4).congr_deriv ?_
    have q1 : √(4 * Real.pi * (ν * x.2.2)) ^ 2 = 4 * Real.pi * (ν * x.2.2) := Real.sq_sqrt p1.le
    simp only [lineHeat, Pi.inv_apply, Pi.div_apply]
    rw [q1]
    field_simp
    ring
  have c1 : pd 1 (lineHeat ν) x = lineHeat ν x * (-(2 * x.2.1) / (4 * (ν * x.2.2))) := by
    have hd := ((sm_lineHeat hν).diffAt hx).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => ((x.1, t, x.2.2) : Pt)) (dir 1) x.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact (HasFDerivAt.comp_hasDerivAt (l := lineHeat ν) x.2.1 hd hl).unique d1
  have c2 : pd 2 (lineHeat ν) x
      = lineHeat ν x * (-(2 * x.2.2)⁻¹ + x.2.1 ^ 2 / (4 * (ν * x.2.2 ^ 2))) := by
    have hd := ((sm_lineHeat hν).diffAt hx).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => ((x.1, x.2.1, t) : Pt)) (dir 2) x.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact (HasFDerivAt.comp_hasDerivAt (l := lineHeat ν) x.2.2 hd hl).unique d2
  rw [dil, c1, c2]
  field_simp
  ring

theorem cancel_lineHeat {ν : ℝ} (hν : 0 < ν) {x : Pt} (hx : x ∈ ages) :
    cancel (lineHeat ν) x = 0 := by
  have h : ∀ y ∈ ages, dil (lineHeat ν) y = -1 * lineHeat ν y := fun y hy => by
    rw [dil_lineHeat hν hy]; ring
  have : dil (dil (lineHeat ν)) x = lineHeat ν x := by
    rw [dil, pd_congr h 1 x hx, pd_congr h 2 x hx, pd_const_mul (sm_lineHeat hν) _ _ hx,
      pd_const_mul (sm_lineHeat hν) _ _ hx]
    have := dil_lineHeat hν hx
    rw [dil] at this
    linarith
  rw [cancel, this, sub_self]

/-- The seven weighted terms of `(1 - K²) f`. -/
theorem abs_cancel_le {f : Pt → ℝ} (hf : Sm f) {x : Pt} (hx : x ∈ ages) :
    |cancel f x| ≤ |pds [] f x| + |x.2.1 * pds [1] f x| + |x.2.1 ^ 2 * pds [1, 1] f x|
      + 2 * |x.2.2 * (x.2.1 * pds [1, 2] f x)| + 2 * |x.2.2 * (x.2.1 * pds [2, 1] f x)|
      + 4 * |x.2.2 * pds [2] f x| + 4 * |x.2.2 ^ 2 * pds [2, 2] f x| := by
  rw [cancel_eq hf hx]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
  linarith [abs_le.1 (le_refl |pds [] f x|), abs_le.1 (le_refl |x.2.1 * pds [1] f x|),
    abs_le.1 (le_refl |x.2.1 ^ 2 * pds [1, 1] f x|),
    abs_le.1 (le_refl |x.2.2 * (x.2.1 * pds [1, 2] f x)|),
    abs_le.1 (le_refl |x.2.2 * (x.2.1 * pds [2, 1] f x)|),
    abs_le.1 (le_refl |x.2.2 * pds [2] f x|), abs_le.1 (le_refl |x.2.2 ^ 2 * pds [2, 2] f x|)]

end NoFeller
