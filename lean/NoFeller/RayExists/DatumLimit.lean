-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.DatumClass

@[expose] public section

/-!
# The chart velocity at age zero

A function with a bounded age derivative has a limit at age zero, with a rate. This gives the limit of the
chart velocity of the train and of the inlets, with a weight in `η`, and a bound of the difference at every age.
-/

namespace NoFeller.Ray.Dat

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff NNReal

/-- A function on `(0, 1]` with a bounded derivative has a limit at zero, with a rate. -/
theorem exists_age_zero {ff f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt ff (f' s) s)
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1, |f' s| ≤ C) : ∃ L : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, |ff s - L| ≤ C * s := by
  have h1 : LipschitzOnWith C.toNNReal ff (Ioc 0 1) :=
    (convex_Ioc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun s hs => (hd s hs).hasDerivWithinAt) fun s hs => by
      refine NNReal.le_toNNReal_of_coe_le ?_
      rw [coe_nnnorm]; exact hb s hs
  obtain ⟨g, hg, he⟩ := h1.extend_real
  refine ⟨g 0, fun s hs => ?_⟩
  have := hg.dist_le_mul s 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1, Real.coe_toNNReal C hC] at this
  rw [he hs]; exact this

/-- `b` tends to `b0` at age zero, with the rate and the weight that the datum needs, and with a bound at old ages. -/
def RateC (bb b0 : Pt → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ages, (1 + |x.2.1| ^ 3) * |bb x - b0 x| ≤ C * x.2.2

theorem line_age {FF : Pt → ℝ} (h : Sm FF) {x : Pt} (hx : x ∈ ages) :
    HasDerivAt (fun s : ℝ => FF (x.1, x.2.1, s)) (pd 2 FF x) x.2.2 := by
  have hl : HasDerivAt (fun t : ℝ => ((x.1, x.2.1, t) : Pt)) (dir 2) x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  exact HasFDerivAt.comp_hasDerivAt (l := FF) x.2.2 (h.diffAt hx).hasFDerivAt hl

/-! ### Bounded functions on a set of chart points -/

/-- `f` is bounded on `S`. -/
def Bd (S : Set Pt) (f : Pt → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, |f x| ≤ C

variable {S : Set Pt} {f g : Pt → ℝ}

theorem Bd.of_le {C : ℝ} (h : ∀ x ∈ S, |f x| ≤ C) : Bd S f :=
  ⟨|C|, abs_nonneg _, fun x hx => (h x hx).trans (le_abs_self C)⟩

theorem Bd.congr (h : Bd S f) (hg : ∀ x ∈ S, f x = g x) : Bd S g := by
  obtain ⟨C, c0, hC⟩ := h
  exact ⟨C, c0, fun x hx => by rw [← hg x hx]; exact hC x hx⟩

theorem Bd.add (h : Bd S f) (h' : Bd S g) : Bd S fun x => f x + g x := by
  obtain ⟨C, c0, hC⟩ := h
  obtain ⟨C', c0', hC'⟩ := h'
  exact ⟨C + C', by positivity, fun x hx => (abs_add_le _ _).trans (add_le_add (hC x hx) (hC' x hx))⟩

theorem Bd.cmul (h : Bd S f) (a : ℝ) : Bd S fun x => a * f x := by
  obtain ⟨C, c0, hC⟩ := h
  exact ⟨|a| * C, by positivity, fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg a)⟩

theorem Bd.mono {S' : Set Pt} (h : Bd S f) (hS : S' ⊆ S) : Bd S' f := by
  obtain ⟨C, c0, hC⟩ := h
  exact ⟨C, c0, fun x hx => hC x (hS hx)⟩

/-- Two weighted bounds give the weight `1 + |η|³`. -/
theorem wt_three (h0 : Bd S f) (h3 : Bd S fun x => x.2.1 ^ 3 * f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, (1 + |x.2.1| ^ 3) * |f x| ≤ C := by
  obtain ⟨C, c0, hC⟩ := h0
  obtain ⟨C', c0', hC'⟩ := h3
  refine ⟨C + C', by positivity, fun x hx => ?_⟩
  have h1 := hC x hx
  have h2 := hC' x hx
  rw [abs_mul, abs_pow] at h2
  linarith

/-- Young ages. -/
def yng : Set Pt := {x | 0 < x.2.2 ∧ x.2.2 ≤ 1}

/-- Old ages. -/
def old : Set Pt := {x | 1 ≤ x.2.2}

/-- **The limit at age zero.** The age derivative decays for `s ≤ 1`, and at old ages the function grows at most like `s`. -/
theorem exists_rate {bb : Pt → ℝ} (hs : Sm bb) (h0 : Bd yng (pd 2 bb)) (h3 : Bd yng fun x => x.2.1 ^ 3 * pd 2 bb x)
    (g0 : Bd old fun x => x.2.2⁻¹ * bb x) (g3 : Bd old fun x => x.2.1 ^ 3 * (x.2.2⁻¹ * bb x)) :
    ∃ b0 : ℝ × ℝ → ℝ, RateC bb fun x => b0 (x.1, x.2.1) := by
  obtain ⟨C1, c1, h1⟩ := wt_three h0 h3
  obtain ⟨C2, c2, h2⟩ := wt_three g0 g3
  replace h2 : ∀ x : Pt, 1 ≤ x.2.2 → (1 + |x.2.1| ^ 3) * |bb x| ≤ C2 * x.2.2 := fun x hx => by
    have p : 0 < x.2.2 := by linarith
    have := h2 x hx
    rw [abs_mul, abs_of_pos (inv_pos.2 p)] at this
    calc _ = (1 + |x.2.1| ^ 3) * (x.2.2⁻¹ * |bb x|) * x.2.2 := by field_simp
      _ ≤ _ := by gcongr
  have wp : ∀ et : ℝ, 0 < 1 + |et| ^ 3 := fun et => by positivity
  have key : ∀ z : ℝ × ℝ, ∃ L : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, |bb (z.1, z.2, s) - L| ≤ C1 / (1 + |z.2| ^ 3) * s := fun z =>
    exists_age_zero (f' := fun s => pd 2 bb (z.1, z.2, s)) (div_nonneg c1 (wp _).le)
      (fun s hs' => line_age hs (x := (z.1, z.2, s)) hs'.1) fun s hs' => by
        rw [le_div_iff₀ (wp _), mul_comm]; exact h1 (z.1, z.2, s) hs'
  choose b0 hb using key
  have y1 : ∀ x : Pt, 0 < x.2.2 → x.2.2 ≤ 1 → (1 + |x.2.1| ^ 3) * |bb x - b0 (x.1, x.2.1)| ≤ C1 * x.2.2 := by
    intro x a b
    have := hb (x.1, x.2.1) x.2.2 ⟨a, b⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (wp _), mul_comm] at this
    exact this
  refine ⟨b0, 2 * C1 + 2 * C2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x.2.2 := hx
  rcases le_total x.2.2 1 with h | h
  · refine (y1 x hx h).trans ?_
    gcongr; linarith
  · have a1 := y1 (x.1, x.2.1, 1) one_pos le_rfl
    have a2 := h2 (x.1, x.2.1, 1) le_rfl
    have a3 := h2 x h
    simp only [mul_one] at a1 a2
    have a4 : |bb x - b0 (x.1, x.2.1)| ≤ |bb x| + (|bb (x.1, x.2.1, 1)| + |bb (x.1, x.2.1, 1) - b0 (x.1, x.2.1)|) := by
      have : bb x - b0 (x.1, x.2.1) = bb x + (-(bb (x.1, x.2.1, 1)) + (bb (x.1, x.2.1, 1) - b0 (x.1, x.2.1))) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
      rw [abs_neg]
    calc _ ≤ (1 + |x.2.1| ^ 3) * (|bb x| + (|bb (x.1, x.2.1, 1)| + |bb (x.1, x.2.1, 1) - b0 (x.1, x.2.1)|)) := by gcongr
      _ = (1 + |x.2.1| ^ 3) * |bb x| + ((1 + |x.2.1| ^ 3) * |bb (x.1, x.2.1, 1)|
          + (1 + |x.2.1| ^ 3) * |bb (x.1, x.2.1, 1) - b0 (x.1, x.2.1)|) := by ring
      _ ≤ C2 * x.2.2 + (C2 * 1 + C1 * 1) := by rw [mul_one, mul_one]; exact add_le_add a3 (add_le_add a2 a1)
      _ ≤ C2 * x.2.2 + (C2 * x.2.2 + C1 * x.2.2) := by gcongr
      _ ≤ _ := by nlinarith

/-- An age-free profile that agrees with the function at young ages. -/
theorem rate_of_eq {bb b0 : Pt → ℝ} {s0 : ℝ} (hs0 : 0 < s0) (h : ∀ x ∈ ages, x.2.2 < s0 → bb x = b0 x)
    (h0 : Bd ages bb) (h3 : Bd ages fun x => x.2.1 ^ 3 * bb x) (g0 : Bd ages b0) (g3 : Bd ages fun x => x.2.1 ^ 3 * b0 x) :
    RateC bb b0 := by
  obtain ⟨C1, c1, h1⟩ := wt_three h0 h3
  obtain ⟨C2, c2, h2⟩ := wt_three g0 g3
  refine ⟨(C1 + C2) / s0, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x.2.2 := hx
  rcases lt_or_ge x.2.2 s0 with h3 | h3
  · rw [h x hx h3, sub_self, abs_zero, mul_zero]; positivity
  · calc _ ≤ (1 + |x.2.1| ^ 3) * (|bb x| + |b0 x|) := by gcongr; exact abs_sub _ _
      _ ≤ C1 + C2 := by rw [mul_add]; exact add_le_add (h1 x hx) (h2 x hx)
      _ = (C1 + C2) / s0 * s0 := by field_simp
      _ ≤ _ := by gcongr

/-- Sums with coefficients keep the rate. -/
theorem RateC.add {b1 c1 b2 c2 : Pt → ℝ} (h : RateC b1 c1) (h' : RateC b2 c2) :
    RateC (fun x => b1 x + b2 x) fun x => c1 x + c2 x := by
  obtain ⟨C, h0, hC⟩ := h
  obtain ⟨C', h0', hC'⟩ := h'
  refine ⟨C + C', by positivity, fun x hx => ?_⟩
  have e : b1 x + b2 x - (c1 x + c2 x) = (b1 x - c1 x) + (b2 x - c2 x) := by ring
  rw [e]
  calc _ ≤ (1 + |x.2.1| ^ 3) * (|b1 x - c1 x| + |b2 x - c2 x|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [mul_add (1 + |x.2.1| ^ 3), add_mul C]; exact add_le_add (hC x hx) (hC' x hx)

theorem RateC.cmul {b1 c1 : Pt → ℝ} (h : RateC b1 c1) (a : ℝ) : RateC (fun x => a * b1 x) fun x => a * c1 x := by
  obtain ⟨C, h0, hC⟩ := h
  refine ⟨|a| * C, by positivity, fun x hx => ?_⟩
  rw [← mul_sub, abs_mul]
  calc _ = |a| * ((1 + |x.2.1| ^ 3) * |b1 x - c1 x|) := by ring
    _ ≤ |a| * (C * x.2.2) := mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg a)
    _ = _ := by ring

end NoFeller.Ray.Dat
