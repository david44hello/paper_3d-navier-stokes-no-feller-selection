-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.FluxBound
import Mathlib

@[expose] public section

/-!
# One path near the center, as a path of fields on `ℝ³`

`CPath` lists what is used of the deviation `w(s) = u(s - ε) - V_b(s)` on the ball of radius `1/4`, in absolute time
`s ∈ [ε, T]`, on the interval on which `w` has the growth bound `∫_{B_R} |w|² ≤ C₁ R^{2d}`, `R ≥ √s`.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The right side of the equation of `w`, tested with a field that need not be solenoidal. -/
noncomputable def fluxT (V w : E3 → E3) (Df : Fin 3 → E3 → E3) (q : E3 → ℝ) (φ : E3 → E3) : ℝ :=
  ∫ x, (inner ℝ (w x) (lap3 φ x) + inner ℝ (V x) (fderiv ℝ φ x (w x)) + inner ℝ (w x) (fderiv ℝ φ x (V x))
    + inner ℝ (w x) (fderiv ℝ φ x (w x)) + ∑ j, inner ℝ (Df j x) (fderiv ℝ φ x (ej j)) + q x * div3 φ x)

/-- Tests with support in the ball of radius `1/4`. -/
def CTest (φ : E3 → E3) : Prop := IsSmoothCompactVec φ ∧ tsupport φ ⊆ Metric.ball 0 (1 / 4)

/-- The deviation of one path near the center. -/
structure CPath (d d₁ κ C₁ : ℝ) (V : ℝ → E3 → E3) (ε T : ℝ) where
  /-- the deviation `w` -/
  w : ℝ → E3 → E3
  /-- its gradient -/
  g : ℝ → Fin 3 → E3 → E3
  /-- the difference of the pressures -/
  q : ℝ → E3 → ℝ
  /-- the tensor `D_b` -/
  Df : ℝ → Fin 3 → E3 → E3
  /-- the driving path, tested -/
  mm : ℝ → (E3 → E3) → ℝ
  C₁_ge : 1 ≤ C₁
  ε_pos : 0 < ε
  ε_lt : ε < T
  T_le : √T ≤ 1 / 16
  w_meas : Measurable (Function.uncurry w)
  g_meas : ∀ i, Measurable fun p : ℝ × E3 => g p.1 i p.2
  q_meas : Measurable (Function.uncurry q)
  D_meas : ∀ j, Measurable fun p : ℝ × E3 => Df p.1 j p.2
  V_meas : Measurable (Function.uncurry V)
  w_zero : ∀ s x, 1 / 4 ≤ ‖x‖ → w s x = 0
  slice : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo ε T)), Slice (V s) (w s) (Df s) (q s) ∧
    (∀ i, MemLp (g s i) 2 (volume : Measure E3)) ∧ WG (1 / 4) (w s) (g s)
  w_mem : ∀ s ∈ Icc ε T, MemLp (w s) 2 (volume : Measure E3)
  div : ∀ s ∈ Icc ε T, ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) →
    ∫ x, fderiv ℝ φ x (w s x) = 0
  mass : ∀ s ∈ Icc ε T, ∀ R, √s ≤ R → R ≤ 1 / 4 → mss R (w s) ≤ ENNReal.ofReal (C₁ * R ^ (2 * d))
  dis : ∀ R, √T ≤ R → R ≤ 1 / 4 → ∫⁻ s in Ioo ε T, ∑ i, mss R (g s i) ≤ ENNReal.ofReal (C₁ * R ^ (2 * d))
  V_bd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E3) (1 / 4), ‖V s x‖ ≤ C₁ / (√s + ‖x‖)
  D_bd : ∫⁻ s in Ioo ε T, ∑ j, ∫⁻ x, ‖Df s j x‖ₑ ^ 2 ≤ ENNReal.ofReal (C₁ * T ^ d₁)
  top_bd : ∫⁻ s in Ioo ε T, topS (w s) (q s) ≤ ENNReal.ofReal (C₁ * T ^ (1 / 4 : ℝ))
  eqn : ∀ φ, CTest φ → ∀ s ∈ Icc ε T, ∫ x, inner ℝ (w s x) (φ x)
    = (∫ x, inner ℝ (w ε x) (φ x)) + (∫ r in ε..s, fluxT (V r) (w r) (Df r) (q r) φ) + mm s φ
  cont : ∀ φ, CTest φ → ContinuousOn (fun s => ∫ x, (inner ℝ (w s x) (φ x) : ℝ)) (Icc ε T)
  mm_bd : ∀ φ, CTest φ → ∀ s ∈ Icc ε T, |mm s φ| ≤ T ^ ((d + κ) / 2) * √(∫ x, ‖φ x‖ ^ 2)
  init : ∀ R, 0 < R → R ≤ 1 / 4 → mss R (w ε) ≤ ENNReal.ofReal (C₁ * (R + ε) ^ 3)

theorem rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  positivity

theorem rad_le (k : ℕ) : rad k ≤ 1 / 16 := by
  unfold rad
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem rad_succ (k : ℕ) : rad (k + 1) = rad k / 2 := by
  unfold rad
  rw [pow_succ]
  ring

theorem rad_add (k m : ℕ) : 2 ^ m * rad (k + m) = rad k := by
  unfold rad
  rw [pow_add]
  have : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ m * ((1 / 2) ^ k * (1 / 2) ^ m / 16) = (2 ^ m * (1 / 2) ^ m) * ((1 / 2) ^ k / 16) := by ring
    _ = _ := by rw [this, one_mul]

namespace CPath

variable {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T)
include P

theorem T_pos : 0 < T := P.ε_pos.trans P.ε_lt

theorem T_le_one : T ≤ 1 := by
  have h1 := P.T_le
  have h2 := Real.sq_sqrt P.T_pos.le
  have h3 := Real.sqrt_nonneg T
  nlinarith

theorem mem_time {s : ℝ} (hs : s ∈ Ioo ε T) : s ∈ Ioc (0 : ℝ) 1 := ⟨P.ε_pos.trans hs.1, hs.2.le.trans P.T_le_one⟩

theorem sqrt_time {s : ℝ} (hs : s ≤ T) : √s ≤ √T := Real.sqrt_le_sqrt hs

theorem C₁_pos : 0 < C₁ := one_pos.trans_le P.C₁_ge

theorem meas_mss_w (R : ℝ) : Measurable fun s => mss R (P.w s) := by
  have h : Measurable fun p : ℝ × E3 => ‖P.w p.1 p.2‖ₑ ^ 2 := (P.w_meas.enorm).pow_const 2
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure E3).restrict (Metric.ball 0 R)) h

theorem meas_mss_g (R : ℝ) : Measurable fun s => ∑ i, mss R (P.g s i) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable fun p : ℝ × E3 => ‖P.g p.1 i p.2‖ₑ ^ 2 := ((P.g_meas i).enorm).pow_const 2
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure E3).restrict (Metric.ball 0 R)) h

theorem meas_X (S : Set E3) : Measurable fun s => ∫⁻ x in S, ‖V s x‖ₑ ^ 2 * ‖P.w s x‖ₑ ^ 2 := by
  have h : Measurable fun p : ℝ × E3 => ‖V p.1 p.2‖ₑ ^ 2 * ‖P.w p.1 p.2‖ₑ ^ 2 :=
    ((P.V_meas.enorm).pow_const 2).mul ((P.w_meas.enorm).pow_const 2)
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure E3).restrict S) h

theorem meas_D : Measurable fun s => ∑ j, ∫⁻ x, ‖P.Df s j x‖ₑ ^ 2 := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable fun p : ℝ × E3 => ‖P.Df p.1 i p.2‖ₑ ^ 2 := ((P.D_meas i).enorm).pow_const 2
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure E3)) h

theorem meas_yS : Measurable fun s => yS (V s) (P.w s) (P.Df s) :=
  ((P.meas_X _).pow_const _).add (P.meas_D.pow_const _)

theorem meas_fourS (r : ℝ) : Measurable fun s => fourS r (P.w s) := by
  have h : Measurable fun p : ℝ × E3 => ‖P.w p.1 p.2‖ₑ ^ 4 := (P.w_meas.enorm).pow_const 4
  exact (Measurable.lintegral_prod_right' (ν := (volume : Measure E3).restrict (Metric.ball 0 (2 * r))) h).pow_const _

theorem meas_topS : Measurable fun s => topS (P.w s) (P.q s) := by
  have h : Measurable fun p : ℝ × E3 => ‖P.w p.1 p.2‖ₑ ^ 4 := (P.w_meas.enorm).pow_const 4
  have h' : Measurable fun p : ℝ × E3 => ‖P.q p.1 p.2‖ₑ ^ 2 := (P.q_meas.enorm).pow_const 2
  exact ((Measurable.lintegral_prod_right' (ν := (volume : Measure E3)) h').pow_const _).add
    ((Measurable.lintegral_prod_right' (ν := (volume : Measure E3)) h).pow_const _)

theorem meas_farS (r : ℝ) : Measurable fun s => farS r (P.w s) := by
  have h : Measurable fun p : ℝ × E3 => ENNReal.ofReal (‖p.2‖ ^ (-(3 : ℝ))) * ‖P.w p.1 p.2‖ₑ ^ 2 :=
    ((measurable_snd.norm.pow_const _).ennreal_ofReal).mul ((P.w_meas.enorm).pow_const 2)
  exact Measurable.lintegral_prod_right'
    (ν := (volume : Measure E3).restrict (Metric.ball (0 : E3) (1 / 4) \ Metric.ball 0 (2 * r))) h

end CPath

end NoFeller.Pth
