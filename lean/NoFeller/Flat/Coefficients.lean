-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.TrainBounds

@[expose] public section

/-!
# The coefficients of the curved row: value at `ε = 0` plus `ε` times a bounded part
-/

namespace NoFeller

open Set
open scoped ContDiff

/-- `(1 - K) φ`, the axial correction of the velocity. -/
noncomputable def axial (φ : Pt → ℝ) (x : Pt) : ℝ := φ x - dil φ x

/-- The planar gradient of `(-φ_η, φ_q)`: row `i`, derivative in `q` or `η`. -/
noncomputable def grad₀ (φ : Pt → ℝ) : Fin 2 → Fin 2 → Pt → ℝ :=
  ![![fun x => -pds [0, 1] φ x, fun x => -pds [1, 1] φ x],
    ![fun x => pds [0, 0] φ x, fun x => pds [1, 0] φ x]]

/-- The part of the exact gradient that carries the factor `ε`. -/
noncomputable def grad₁ (ε : ℝ) (φ : Pt → ℝ) : Fin 2 → Fin 2 → Pt → ℝ :=
  ![![fun x => x.2.1 * pds [1, 1] φ x + 2 * (x.2.2 * pds [2, 1] φ x) + pds [1] φ x, fun _ => 0],
    ![fun x => pds [0] φ x - (x.2.1 * pds [0, 1] φ x + 2 * (x.2.2 * pds [0, 2] φ x))
        - (x.2.1 * pds [1, 0] φ x + 2 * (x.2.2 * pds [2, 0] φ x) + pds [0] φ x) - ε * cancel φ x,
      fun x => -(x.2.1 * pds [1, 1] φ x) - 2 * (x.2.2 * pds [1, 2] φ x)]]

theorem axial_eq (φ : Pt → ℝ) (x : Pt) :
    axial φ x = pds [] φ x - x.2.1 * pds [1] φ x - 2 * (x.2.2 * pds [2] φ x) := by
  simp only [axial, dil, pds]; ring

theorem Sm.axial {φ : Pt → ℝ} (h : Sm φ) : Sm (axial φ) := h.sub h.dil

theorem vel_zero (ε : ℝ) (φ : Pt → ℝ) : vel ε φ 0 = fun x => -pd 1 φ x := rfl
theorem vel_one (ε : ℝ) (φ : Pt → ℝ) :
    vel ε φ 1 = fun x => pd 0 φ x + ε * axial φ x := rfl

theorem Sm.vel {φ : Pt → ℝ} (h : Sm φ) (ε : ℝ) (i : Fin 2) : Sm (vel ε φ i) := by
  fin_cases i
  · exact (h.pd 1).neg
  · exact (h.pd 0).add (contDiffOn_const.mul h.axial)

theorem pd_axial {φ : Pt → ℝ} (h : Sm φ) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (axial φ) x = pd i φ x - pd i (dil φ) x := by
  have e : ∀ y ∈ ages, axial φ y = φ y + -1 * dil φ y := fun y _ => by rw [axial]; ring
  rw [pd_congr e i x hx, pd_add h (contDiffOn_const.mul h.dil) i hx, pd_const_mul h.dil _ i hx]
  ring

/-- The exact gradient of the velocity in the chart. -/
theorem grad_split {φ : Pt → ℝ} (h : Sm φ) (ε : ℝ) (i j : Fin 2) {x : Pt} (hx : x ∈ ages) :
    ![radial ε (vel ε φ i) x, pd 1 (vel ε φ i) x] j = grad₀ φ i j x + ε * grad₁ ε φ i j x := by
  have n : ∀ l, pd l (fun y => -pd 1 φ y) x = -pd l (pd 1 φ) x := fun l => by
    have e : ∀ y ∈ ages, -pd 1 φ y = -1 * pd 1 φ y := fun y _ => by ring
    rw [pd_congr e l x hx, pd_const_mul (h.pd 1) _ l hx]; ring
  have p : ∀ l, pd l (fun y => pd 0 φ y + ε * axial φ y) x
      = pd l (pd 0 φ) x + ε * pd l (axial φ) x := fun l => by
    rw [pd_add (h.pd 0) (contDiffOn_const.mul h.axial) l hx, pd_const_mul h.axial _ l hx]
  have c : dil (axial φ) x + axial φ x = cancel φ x := by
    rw [cancel, dil, pd_axial h 1 hx, pd_axial h 2 hx, axial]
    simp only [dil]; ring
  have q : dil (fun y => pd 0 φ y + ε * axial φ y) x = dil (pd 0 φ) x + ε * dil (axial φ) x := by
    rw [dil, p, p]; simp only [dil]; ring
  have a0 := pd_dil h 0 hx
  have a1 := pd_dil h 1 hx
  norm_num at a0 a1
  fin_cases i <;> fin_cases j
  · change radial ε (fun y => -pd 1 φ y) x = _
    simp only [radial, dil, n]
    simp only [grad₀, grad₁, pds, Matrix.cons_val_zero, Fin.zero_eta]
    ring
  · change pd 1 (fun y => -pd 1 φ y) x = _
    rw [n]; simp [grad₀, grad₁, pds]
  · change radial ε (fun y => pd 0 φ y + ε * axial φ y) x = _
    rw [radial, q, p, pd_axial h 0 hx, a0]
    have c' : dil (axial φ) x = cancel φ x - axial φ x := by linarith
    rw [c']
    change _ = pds [0, 0] φ x + ε * (pds [0] φ x
      - (x.2.1 * pds [0, 1] φ x + 2 * (x.2.2 * pds [0, 2] φ x))
      - (x.2.1 * pds [1, 0] φ x + 2 * (x.2.2 * pds [2, 0] φ x) + pds [0] φ x) - ε * cancel φ x)
    simp only [pds, dil]
    ring
  · change pd 1 (fun y => pd 0 φ y + ε * axial φ y) x = _
    rw [p, pd_axial h 1 hx, a1]
    change _ = pds [1, 0] φ x + ε * (-(x.2.1 * pds [1, 1] φ x) - 2 * (x.2.2 * pds [1, 2] φ x))
    simp only [pds]
    ring

/-! ### The bounds for the train -/

variable (D : Train)

theorem PB.abs {f : ℝ → ℝ → Pt → ℝ} (hf : PB f) : PB fun ν ε x => |f ν ε x| :=
  hf.mono' fun _ _ _ _ _ _ _ _ => by rw [abs_abs]

theorem PB.const_mul {f : ℝ → ℝ → Pt → ℝ} (hf : PB f) (a : ℝ) : PB fun ν ε x => a * f ν ε x :=
  (PB.const a).mul hf

theorem sqrt_age_pow (n : ℕ) {x : Pt} (hx : x ∈ ages) : x.2.2 ^ n ≤ √(1 + x.2.2) ^ (2 * n) := by
  have hs : 0 < x.2.2 := hx
  rw [pow_mul, Real.sq_sqrt (by positivity)]
  gcongr; linarith

theorem psi_term (w : List (Fin 3)) (j n k : ℕ)
    (h : 0 ∈ w ∨ j + 2 * n + k ≤ cnt 1 w + 2 * cnt 2 w + 1) :
    PB fun ν _ x => √(1 + x.2.2) ^ j * (x.2.2 ^ n * (x.2.1 ^ k * pds w (D.ψ ν) x)) := by
  refine (psi_bound D w (j + 2 * n) k h).mono' fun ν _ _ ε _ _ x hx => ?_
  have hs : 0 < x.2.2 := hx
  rw [← mul_assoc, abs_mul, abs_mul (√(1 + x.2.2) ^ (j + 2 * n))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_add]
  gcongr
  exact sqrt_age_pow n hx

/-- The remainder after the first heat kernel. -/
noncomputable def rem (ν : ℝ) (y : Pt) : ℝ := D.S ν y + -(D.a ν 0) * lineHeat ν y

theorem rem_bound (w : List (Fin 3)) (n m : ℕ) (hw : 0 ∉ w)
    (h : m + 2 * n ≤ cnt 1 w + 2 * cnt 2 w + 3) :
    PB fun ν _ x => if 1 ≤ x.2.2 then x.2.2 ^ n * (x.2.1 ^ m * pds w (rem D ν) x) else 0 := by
  refine (D.expansion 0 w m hw).toPB.mono' fun ν _ _ ε _ _ x hx => ?_
  have hs : 0 < x.2.2 := hx
  have e : (fun y => D.S ν y - ∑ j ∈ Finset.range (0 + 1),
      D.a ν j * pds (List.replicate (2 * j) 1) (lineHeat ν) y) = rem D ν := by
    funext y; simp [rem, pds]; ring
  rw [e]
  split_ifs with h1
  · rw [abs_mul, abs_mul (x.2.1 ^ m * _), mul_comm |x.2.1 ^ m * _|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    have : (m : ℝ) + 2 * n ≤ cnt 1 w + 2 * cnt 2 w + 3 := by exact_mod_cast h
    push_cast
    linarith
  · simp

/-- `(1 + s) (K + 1) (1 - K) ψ` is bounded: the printed decay of the stream alone would leave a
growing factor `√s`. -/
theorem cancel_bound : PB fun ν _ x => (1 + x.2.2) * cancel (D.ψ ν) x := by
  -- the fluctuation
  have F : ∀ (w : List (Fin 3)) (n k : ℕ), PB fun ν _ x =>
      |(1 + x.2.2) ^ (n + 1) * (x.2.1 ^ k * pds w (fun y => D.ψ ν y - D.S ν y) x)| :=
    fun w n k => (fluct_bound D w (n + 1) k).abs
  have f1 : PB fun ν _ x => (1 + x.2.2) * cancel (fun y => D.ψ ν y - D.S ν y) x := by
    refine (((((((F [] 0 0).add (F [1] 0 1)).add (F [1, 1] 0 2)).add
      ((F [1, 2] 1 1).const_mul 2)).add ((F [2, 1] 1 1).const_mul 2)).add
      ((F [2] 1 0).const_mul 4)).add ((F [2, 2] 2 0).const_mul 4)).mono D.νT D.νT_pos
      fun ν h0 hν ε _ _ x hx => ?_
    have hs : 0 < x.2.2 := hx
    have sf := (D.ψ_smooth ν h0 hν).sub (D.S_smooth ν h0 hν)
    have c := abs_cancel_le sf hx
    have g : ∀ (n k : ℕ) (u : ℝ), (1 + x.2.2) * |x.2.2 ^ n * (x.2.1 ^ k * u)|
        ≤ |(1 + x.2.2) ^ (n + 1) * (x.2.1 ^ k * u)| := by
      intro n k u
      rw [abs_mul, abs_mul ((1 + x.2.2) ^ (n + 1)), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_succ, mul_comm]
      gcongr; linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + x.2.2)]
    refine le_trans ?_ (le_abs_self _)
    refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
    have g1 := g 0 0 (pds [] (fun y => D.ψ ν y - D.S ν y) x)
    have g2 := g 0 1 (pds [1] (fun y => D.ψ ν y - D.S ν y) x)
    have g3 := g 0 2 (pds [1, 1] (fun y => D.ψ ν y - D.S ν y) x)
    have g4 := g 1 1 (pds [1, 2] (fun y => D.ψ ν y - D.S ν y) x)
    have g5 := g 1 1 (pds [2, 1] (fun y => D.ψ ν y - D.S ν y) x)
    have g6 := g 1 0 (pds [2] (fun y => D.ψ ν y - D.S ν y) x)
    have g7 := g 2 0 (pds [2, 2] (fun y => D.ψ ν y - D.S ν y) x)
    simp only [pow_zero, one_mul, pow_one] at g1 g2 g3 g4 g5 g6 g7 ⊢
    linarith
  -- the mean
  have M : ∀ (w : List (Fin 3)) (k : ℕ), 0 ∉ w → k ≤ cnt 1 w + 2 * cnt 2 w + 1 →
      PB fun ν _ x => |x.2.1 ^ k * pds w (D.S ν) x| := fun w k hw h =>
    ((mean_bound D w 0 k hw (by omega)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by simp).abs
  have E : ∀ (w : List (Fin 3)) (n k : ℕ), 0 ∉ w → k + 2 * (n + 1) ≤ cnt 1 w + 2 * cnt 2 w + 3 →
      PB fun ν _ x =>
        |if 1 ≤ x.2.2 then x.2.2 ^ (n + 1) * (x.2.1 ^ k * pds w (rem D ν) x) else 0| :=
    fun w n k hw h => (rem_bound D w (n + 1) k hw h).abs
  have f2 : PB fun ν _ x => (1 + x.2.2) * cancel (D.S ν) x := by
    have m := ((((((M [] 0 (by simp) (by simp)).add (M [1] 1 (by simp) (by simp))).add
      (M [1, 1] 2 (by simp) (by simp))).add
      ((M [1, 2] 1 (by simp) (by simp)).const_mul 2)).add
      ((M [2, 1] 1 (by simp) (by simp)).const_mul 2)).add
      ((M [2] 0 (by simp) (by simp)).const_mul 4)).add
      ((M [2, 2] 0 (by simp) (by simp)).const_mul 4)
    have e := ((((((E [] 0 0 (by simp) (by simp)).add (E [1] 0 1 (by simp) (by simp))).add
      (E [1, 1] 0 2 (by simp) (by simp))).add
      ((E [1, 2] 1 1 (by simp) (by simp)).const_mul 2)).add
      ((E [2, 1] 1 1 (by simp) (by simp)).const_mul 2)).add
      ((E [2] 1 0 (by simp) (by simp)).const_mul 4)).add
      ((E [2, 2] 2 0 (by simp) (by simp)).const_mul 4)
    refine ((m.add e).const_mul 2).mono D.νT D.νT_pos fun ν h0 hν ε _ _ x hx => ?_
    have hs : 0 < x.2.2 := hx
    have sS := D.S_smooth ν h0 hν
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + x.2.2)]
    refine le_trans ?_ (le_abs_self _)
    by_cases h1 : 1 ≤ x.2.2
    · have sR : Sm (rem D ν) := sS.add (contDiffOn_const.mul (sm_lineHeat h0))
      have c0 : cancel (D.S ν) x = cancel (rem D ν) x := by
        change _ = cancel (fun y => D.S ν y + -(D.a ν 0) * lineHeat ν y) x
        rw [cancel_add sS (contDiffOn_const.mul (sm_lineHeat h0)) hx,
          cancel_const_mul (sm_lineHeat h0) _ hx, cancel_lineHeat h0 hx]
        ring
      have c := abs_cancel_le sR hx
      have g : ∀ (n k : ℕ) (u : ℝ), (1 + x.2.2) * |x.2.2 ^ n * (x.2.1 ^ k * u)|
          ≤ 2 * |x.2.2 ^ (n + 1) * (x.2.1 ^ k * u)| := by
        intro n k u
        rw [abs_mul, abs_mul (x.2.2 ^ (n + 1)), ← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_succ]
        have : 0 < x.2.2 ^ n := by positivity
        nlinarith
      have g1 := g 0 0 (pds [] (rem D ν) x)
      have g2 := g 0 1 (pds [1] (rem D ν) x)
      have g3 := g 0 2 (pds [1, 1] (rem D ν) x)
      have g4 := g 1 1 (pds [1, 2] (rem D ν) x)
      have g5 := g 1 1 (pds [2, 1] (rem D ν) x)
      have g6 := g 1 0 (pds [2] (rem D ν) x)
      have g7 := g 2 0 (pds [2, 2] (rem D ν) x)
      rw [c0]
      refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
      simp only [ite_eq_left h1]
      simp only [pow_zero, one_mul, pow_one, zero_add, Nat.reduceAdd] at g1 g2 g3 g4 g5 g6 g7 ⊢
      have p : ∀ u : ℝ, 0 ≤ |u| := abs_nonneg
      linarith [p (pds [] (D.S ν) x), p (x.2.1 * pds [1] (D.S ν) x),
        p (x.2.1 ^ 2 * pds [1, 1] (D.S ν) x), p (x.2.1 * pds [1, 2] (D.S ν) x),
        p (x.2.1 * pds [2, 1] (D.S ν) x), p (pds [2] (D.S ν) x), p (pds [2, 2] (D.S ν) x)]
    · have c := abs_cancel_le sS hx
      have h1' : x.2.2 ≤ 1 := (not_le.1 h1).le
      have g : ∀ (n : ℕ) (u : ℝ), |x.2.2 ^ n * u| ≤ |u| := by
        intro n u
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.le h1')
      have g4 := g 1 (x.2.1 * pds [1, 2] (D.S ν) x)
      have g5 := g 1 (x.2.1 * pds [2, 1] (D.S ν) x)
      have g6 := g 1 (pds [2] (D.S ν) x)
      have g7 := g 2 (pds [2, 2] (D.S ν) x)
      simp only [ite_eq_right h1, abs_zero, mul_zero, add_zero]
      simp only [pow_one, pow_zero, one_mul] at g4 g5 g6 g7 ⊢
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + x.2.2 ≤ 2) (abs_nonneg _)
        (a := |cancel (D.S ν) x|)
      linarith
  refine (f1.add f2).congr D.νT D.νT_pos fun ν h0 hν ε _ _ x hx => ?_
  rw [← mul_add, ← cancel_add ((D.ψ_smooth ν h0 hν).sub (D.S_smooth ν h0 hν))
    (D.S_smooth ν h0 hν) hx]
  congr 2
  funext y; ring

end NoFeller
