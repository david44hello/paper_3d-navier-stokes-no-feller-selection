-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Kernel

@[expose] public section

/-!
# Scaled bounds for a function and its derivatives

`Gr w N a f C` says that every partial derivative of `f` of order `j ≤ N` is at most `C w^{a+j}`.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

/-- All derivatives of order `j ≤ N` are at most `C w^{a+j}`. -/
def Gr (w : E3 → ℝ) : ℕ → ℕ → (E3 → ℝ) → ℝ → Prop
  | 0, a, f, C => ∀ z, |f z| ≤ C * w z ^ a
  | N + 1, a, f, C => (∀ z, |f z| ≤ C * w z ^ a) ∧ ∀ i, Gr w N (a + 1) (dd i f) C

variable {w : E3 → ℝ} {N a b : ℕ} {f g : E3 → ℝ} {C C' : ℝ}

theorem Gr.bound (h : Gr w N a f C) (z : E3) : |f z| ≤ C * w z ^ a := by
  cases N with
  | zero => exact h z
  | succ N => exact h.1 z

theorem Gr.dd (h : Gr w (N + 1) a f C) (i : Fin 3) : Gr w N (a + 1) (dd i f) C := h.2 i

theorem Gr.pred (h : Gr w (N + 1) a f C) : Gr w N a f C := by
  induction N generalizing a f with
  | zero => exact h.1
  | succ N ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

theorem Gr.le {M : ℕ} (h : Gr w N a f C) (hM : M ≤ N) : Gr w M a f C := by
  induction N with
  | zero => rwa [Nat.le_zero.1 hM]
  | succ N ih =>
    rcases Nat.lt_or_ge N M with h' | h'
    · rwa [le_antisymm hM h']
    · exact ih h.pred h'

theorem Gr.mono (hw : ∀ z, 0 ≤ w z) (h : Gr w N a f C) (hC : C ≤ C') : Gr w N a f C' := by
  have h0 : ∀ (a : ℕ) (f : E3 → ℝ), (∀ z, |f z| ≤ C * w z ^ a) → ∀ z, |f z| ≤ C' * w z ^ a :=
    fun a f h z => (h z).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg (hw z) a))
  induction N generalizing a f with
  | zero => exact h0 a f h
  | succ N ih => exact ⟨h0 a f h.1, fun i => ih (h.2 i)⟩

theorem Gr.zero (hC : 0 ≤ C) (hw : ∀ z, 0 ≤ w z) : Gr w N a (fun _ => 0) C := by
  have h0 : ∀ (a : ℕ) (z : E3), |(0 : ℝ)| ≤ C * w z ^ a := fun a z => by
    rw [abs_zero]; exact mul_nonneg hC (pow_nonneg (hw z) a)
  induction N generalizing a with
  | zero => exact h0 a
  | succ N ih => exact ⟨h0 a, fun i => by rw [dd_const]; exact ih⟩

theorem Gr.add (hf : Gr w N a f C) (hg : Gr w N a g C') (sf : ContDiff ℝ ∞ f)
    (sg : ContDiff ℝ ∞ g) : Gr w N a (fun z => f z + g z) (C + C') := by
  have h0 : ∀ (a : ℕ) (f g : E3 → ℝ), (∀ z, |f z| ≤ C * w z ^ a) → (∀ z, |g z| ≤ C' * w z ^ a) →
      ∀ z, |f z + g z| ≤ (C + C') * w z ^ a := fun a f g hf hg z => by
    rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (hf z) (hg z))
  induction N generalizing a f g with
  | zero => exact h0 a f g hf hg
  | succ N ih =>
    refine ⟨h0 a f g hf.1 hg.1, fun i => ?_⟩
    rw [dd_add sf sg]
    exact ih (hf.2 i) (hg.2 i) (smooth_dd sf i) (smooth_dd sg i)

theorem Gr.const_mul (hf : Gr w N a f C) (sf : ContDiff ℝ ∞ f) (c : ℝ) :
    Gr w N a (fun z => c * f z) (|c| * C) := by
  have h0 : ∀ (a : ℕ) (f : E3 → ℝ), (∀ z, |f z| ≤ C * w z ^ a) →
      ∀ z, |c * f z| ≤ |c| * C * w z ^ a := fun a f hf z => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg c)
  induction N generalizing a f with
  | zero => exact h0 a f hf
  | succ N ih =>
    refine ⟨h0 a f hf.1, fun i => ?_⟩
    rw [dd_const_mul sf]
    exact ih (hf.2 i) (smooth_dd sf i)

theorem Gr.neg (hf : Gr w N a f C) (sf : ContDiff ℝ ∞ f) : Gr w N a (fun z => -f z) C := by
  simpa using hf.const_mul sf (-1)

theorem Gr.sub (hf : Gr w N a f C) (hg : Gr w N a g C') (sf : ContDiff ℝ ∞ f)
    (sg : ContDiff ℝ ∞ g) : Gr w N a (fun z => f z - g z) (C + C') := by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg sg) sf sg.neg

theorem Gr.sum (hw : ∀ z, 0 ≤ w z) {ι : Type*} (S : Finset ι) {f : ι → E3 → ℝ} {C : ι → ℝ}
    (h : ∀ i, Gr w N a (f i) (C i)) (sf : ∀ i, ContDiff ℝ ∞ (f i)) :
    Gr w N a (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Gr.zero le_rfl hw
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih (sf i) (ContDiff.sum fun j _ => sf j)

theorem Gr.nonneg (hw : ∀ z, 0 < w z) (h : Gr w N a f C) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (h.bound 0)
  exact nonneg_of_mul_nonneg_left h1 (pow_pos (hw 0) a)

theorem Gr.mul (hw : ∀ z, 0 < w z) (hf : Gr w N a f C) (hg : Gr w N b g C')
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) :
    Gr w N (a + b) (fun z => f z * g z) (2 ^ N * (C * C')) := by
  have hC := hf.nonneg hw
  have hC' := hg.nonneg hw
  have h0 : ∀ (a b : ℕ) (f g : E3 → ℝ), (∀ z, |f z| ≤ C * w z ^ a) → (∀ z, |g z| ≤ C' * w z ^ b) →
      ∀ z, |f z * g z| ≤ C * C' * w z ^ (a + b) := fun a b f g hf hg z => by
    rw [abs_mul, pow_add]
    calc |f z| * |g z| ≤ (C * w z ^ a) * (C' * w z ^ b) :=
          mul_le_mul (hf z) (hg z) (abs_nonneg _) ((abs_nonneg _).trans (hf z))
      _ = C * C' * (w z ^ a * w z ^ b) := by ring
  induction N generalizing a b f g with
  | zero => rw [pow_zero, one_mul]; exact h0 a b f g hf hg
  | succ N ih =>
    refine ⟨fun z => (h0 a b f g hf.1 hg.1 z).trans ?_, fun i => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hw z).le _)
      exact le_mul_of_one_le_left (mul_nonneg hC hC') (one_le_pow₀ one_le_two)
    · rw [dd_mul sf sg]
      have h1 := ih (hf.2 i) hg.pred (smooth_dd sf i) sg
      have h2 := ih hf.pred (hg.2 i) sf (smooth_dd sg i)
      rw [show a + 1 + b = a + b + 1 by ring] at h1
      rw [show a + (b + 1) = a + b + 1 by ring] at h2
      have h3 := h1.add h2 ((smooth_dd sf i).mul sg) (sf.mul (smooth_dd sg i))
      rwa [← mul_two, mul_right_comm, ← pow_succ] at h3

theorem Gr.coord (hw : ∀ z, 0 ≤ w z) (hw1 : ∀ z, ‖z‖ * w z ≤ 1) (hC : 0 ≤ C)
    (hf : Gr w N (a + 1) f C) (sf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Gr w N a (fun z => z i * f z) ((N + 1) * C) := by
  have h0 : ∀ (a : ℕ) (f : E3 → ℝ), (∀ z, |f z| ≤ C * w z ^ (a + 1)) →
      ∀ z : E3, |z i * f z| ≤ C * w z ^ a := fun a f hf z => by
    rw [abs_mul]
    calc |z i| * |f z| ≤ ‖z‖ * (C * w z ^ (a + 1)) :=
          mul_le_mul (abs_coord_le z i) (hf z) (abs_nonneg _) (norm_nonneg _)
      _ = (‖z‖ * w z) * (C * w z ^ a) := by ring
      _ ≤ 1 * (C * w z ^ a) :=
          mul_le_mul_of_nonneg_right (hw1 z) (mul_nonneg hC (pow_nonneg (hw z) a))
      _ = C * w z ^ a := one_mul _
  induction N generalizing a f with
  | zero => rw [Nat.cast_zero, zero_add, one_mul]; exact h0 a f hf
  | succ N ih =>
    refine ⟨fun z => (h0 a f hf.1 z).trans ?_, fun j => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hw z) _)
      push_cast
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [dd_mul (smooth_coord i) sf]
      simp only [dd_coord]
      have h1 := (hf.pred.const_mul sf (if j = i then 1 else 0)).mono hw (C' := C) (by
        split_ifs <;> simp [hC])
      have h2 := ih (hf.2 j) (smooth_dd sf j)
      have h3 := h1.add h2 (contDiff_const.mul sf) ((smooth_coord i).mul (smooth_dd sf j))
      refine h3.mono hw (le_of_eq ?_)
      push_cast; ring

/-! ### The kernel -/

theorem Wk_gr (N m : ℕ) : ∃ C, 0 < C ∧ ∀ T, 0 < T → Gr (wt T) N (2 * m + 1) (Wk m T) C := by
  induction N generalizing m with
  | zero => exact exists_Wk_bound m
  | succ N ih =>
    obtain ⟨C0, hC0, h0⟩ := exists_Wk_bound m
    obtain ⟨C1, hC1, h1⟩ := ih (m + 1)
    refine ⟨C0 + (N + 1) * C1, by positivity, fun T hT => ⟨fun z => ?_, fun i => ?_⟩⟩
    · refine (h0 T hT z).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (wt_pos hT z).le _))
      have : 0 ≤ ((N : ℝ) + 1) * C1 := by positivity
      linarith
    · have h2 : dd i (Wk m T) = fun z => z i * Wk (m + 1) T z := funext (dd_Wk m T i)
      rw [h2]
      have h3 : Gr (wt T) N (2 * m + 1 + 1 + 1) (Wk (m + 1) T) C1 := h1 T hT
      exact (h3.coord (fun z => (wt_pos hT z).le) norm_mul_wt_le hC1.le (smooth_Wk _ T) i).mono
        (fun z => (wt_pos hT z).le) (by linarith)

/-- Dilation of a function of compact support. -/
theorem dilate_gr (N a : ℕ) {g : E3 → ℝ} (hg : Cc g) (hs : ∀ z, 1 < ‖z‖ → g z = 0) :
    ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T →
      Gr (wt T) N a (fun z => R⁻¹ ^ a * g (R⁻¹ • z)) C := by
  have base : ∀ (a : ℕ) {g : E3 → ℝ}, Cc g → (∀ z, 1 < ‖z‖ → g z = 0) →
      ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T → ∀ z,
        |R⁻¹ ^ a * g (R⁻¹ • z)| ≤ C * wt T z ^ a := by
    intro a g hg hs
    obtain ⟨M, hM⟩ := hg.compact.exists_bound_of_continuous hg.smooth.continuous
    refine ⟨2 ^ a * (|M| + 1), by positivity, fun R T hR hT hRT z => ?_⟩
    have hw := wt_pos hT z
    by_cases hz : ‖z‖ ≤ R
    · have h1 : R⁻¹ ≤ 2 * wt T z := by
        have h2 : √(T⁻¹ ^ 2 + ‖z‖ ^ 2) ≤ 2 * R := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have h3 : T⁻¹ ≤ R := by rw [inv_le_iff_one_le_mul₀ hT]; linarith
          have h4 : 0 < T⁻¹ := inv_pos.2 hT
          nlinarith [norm_nonneg z]
        have h3 : (2 * R)⁻¹ ≤ wt T z := inv_anti₀ (by positivity) h2
        rw [mul_inv] at h3
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ a)]
      calc R⁻¹ ^ a * |g (R⁻¹ • z)| ≤ (2 * wt T z) ^ a * (|M| + 1) := by
            gcongr
            exact ((hM _).trans (le_abs_self M)).trans (by linarith)
        _ = 2 ^ a * (|M| + 1) * wt T z ^ a := by rw [mul_pow]; ring
    · rw [hs, mul_zero, abs_zero]
      · positivity
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← div_eq_inv_mul, one_lt_div hR]
        exact not_le.1 hz
  induction N generalizing a g with
  | zero => exact base a hg hs
  | succ N ih =>
    obtain ⟨C0, hC0, h0⟩ := base a hg hs
    have hs' : ∀ i, ∀ z, 1 < ‖z‖ → dd i g z = 0 := fun i z hz => by
      refine dd_eq_zero (fun h => ?_) i
      have : tsupport g ⊆ Metric.closedBall 0 1 := closure_minimal (fun y hy => by
        by_contra h'
        exact hy (hs y (by simpa using h'))) Metric.isClosed_closedBall
      exact absurd (mem_closedBall_zero_iff.1 (this h)) (not_le.2 hz)
    choose C1 hC1 h1 using fun i => ih (a + 1) (hg.dd i) (hs' i)
    have hsum : 0 ≤ ∑ i, C1 i := Finset.sum_nonneg fun i _ => (hC1 i).le
    refine ⟨C0 + ∑ i, C1 i, by linarith, fun R T hR hT hRT => ⟨fun z => ?_, fun i => ?_⟩⟩
    · refine (h0 R T hR hT hRT z).trans
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (wt_pos hT z).le _))
      linarith
    · have sg : ContDiff ℝ ∞ fun z : E3 => g (R⁻¹ • z) :=
        hg.smooth.comp (contDiff_const_smul _)
      have e : dd i (fun z => R⁻¹ ^ a * g (R⁻¹ • z))
          = fun z => R⁻¹ ^ (a + 1) * dd i g (R⁻¹ • z) := by
        rw [dd_const_mul sg]
        funext z
        have h2 : dd i (fun z => g (R⁻¹ • z)) z = R⁻¹ * dd i g (R⁻¹ • z) := by
          have := fderiv_comp_smul (𝕜 := ℝ) (f := g) (x := z) R⁻¹
          rw [dd, this]; rfl
        rw [h2]; ring
      rw [e]
      refine (h1 i R T hR hT hRT).mono (fun z => (wt_pos hT z).le) ?_
      have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => (hC1 i).le) (Finset.mem_univ i)
      linarith

end NoFeller.Cut
