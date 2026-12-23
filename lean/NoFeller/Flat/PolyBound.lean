-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.BCL
public import NoFeller.Flat.Calculus

@[expose] public section

/-!
# Polynomial bounds in `ν⁻¹`, uniformly in `0 ≤ ε ≤ 1`
-/

namespace NoFeller

open Set

/-- `|f ν ε x| ≤ C ν^{-N}` for small `ν`, all `0 ≤ ε ≤ 1` and all positive ages. -/
def PB (f : ℝ → ℝ → Pt → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧
    ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages, |f ν ε x| ≤ C * ν⁻¹ ^ N

theorem one_le_inv_pow {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) (n : ℕ) : 1 ≤ ν⁻¹ ^ n :=
  one_le_pow₀ ((one_le_inv₀ h0).2 h1)

theorem PolyLe.toPB {f : ℝ → Pt → ℝ} (h : PolyLe f) : PB fun ν _ x => f ν x := by
  obtain ⟨C, N, ν₁, h1, h⟩ := h
  refine ⟨max C 0, N, min ν₁ 1, le_max_right _ _, by positivity, min_le_right _ _, ?_⟩
  intro ν h0 hν ε _ _ x hx
  refine (h ν h0 (hν.trans_le (min_le_left _ _)) x hx).trans ?_
  have : (0 : ℝ) ≤ ν⁻¹ ^ N := by positivity
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

theorem PB.mono {f g : ℝ → ℝ → Pt → ℝ} (hg : PB g) (ν₀ : ℝ) (h₀ : 0 < ν₀)
    (h : ∀ ν, 0 < ν → ν < ν₀ → ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages, |f ν ε x| ≤ |g ν ε x|) : PB f := by
  obtain ⟨C, N, ν₁, hC, h1, h1', hg⟩ := hg
  refine ⟨C, N, min ν₁ ν₀, hC, by positivity, (min_le_left _ _).trans h1', ?_⟩
  intro ν h0 hν ε he he' x hx
  exact (h ν h0 (hν.trans_le (min_le_right _ _)) ε he he' x hx).trans
    (hg ν h0 (hν.trans_le (min_le_left _ _)) ε he he' x hx)

theorem PB.mono' {f g : ℝ → ℝ → Pt → ℝ} (hg : PB g)
    (h : ∀ ν, 0 < ν → ν < 1 → ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages, |f ν ε x| ≤ |g ν ε x|) : PB f :=
  hg.mono 1 one_pos h

theorem PB.add {f g : ℝ → ℝ → Pt → ℝ} (hf : PB f) (hg : PB g) :
    PB fun ν ε x => f ν ε x + g ν ε x := by
  obtain ⟨C, N, ν₁, hC, h1, h1', hf⟩ := hf
  obtain ⟨D, M, ν₂, hD, h2, h2', hg⟩ := hg
  refine ⟨C + D, N + M, min ν₁ ν₂, by positivity, by positivity,
    (min_le_left _ _).trans h1', ?_⟩
  intro ν h0 hν ε he he' x hx
  have hν1 := hν.trans_le (min_le_left _ _)
  have a := hf ν h0 hν1 ε he he' x hx
  have b := hg ν h0 (hν.trans_le (min_le_right _ _)) ε he he' x hx
  have p := one_le_inv_pow h0 (hν1.le.trans h1') N
  have q := one_le_inv_pow h0 (hν1.le.trans h1') M
  refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
  rw [pow_add]
  have e1 : C * ν⁻¹ ^ N ≤ C * (ν⁻¹ ^ N * ν⁻¹ ^ M) := by
    gcongr; exact le_mul_of_one_le_right (by positivity) q
  have e2 : D * ν⁻¹ ^ M ≤ D * (ν⁻¹ ^ N * ν⁻¹ ^ M) := by
    gcongr; exact le_mul_of_one_le_left (by positivity) p
  linarith

theorem PB.mul {f g : ℝ → ℝ → Pt → ℝ} (hf : PB f) (hg : PB g) :
    PB fun ν ε x => f ν ε x * g ν ε x := by
  obtain ⟨C, N, ν₁, hC, h1, h1', hf⟩ := hf
  obtain ⟨D, M, ν₂, hD, h2, h2', hg⟩ := hg
  refine ⟨C * D, N + M, min ν₁ ν₂, by positivity, by positivity,
    (min_le_left _ _).trans h1', ?_⟩
  intro ν h0 hν ε he he' x hx
  have a := hf ν h0 (hν.trans_le (min_le_left _ _)) ε he he' x hx
  have b := hg ν h0 (hν.trans_le (min_le_right _ _)) ε he he' x hx
  rw [abs_mul, pow_add]
  calc |f ν ε x| * |g ν ε x| ≤ (C * ν⁻¹ ^ N) * (D * ν⁻¹ ^ M) := by gcongr
    _ = _ := by ring

theorem PB.const (a : ℝ) : PB fun _ _ _ => a :=
  ⟨|a|, 0, 1, abs_nonneg a, one_pos, le_rfl, fun _ _ _ _ _ _ _ _ => by simp⟩

theorem PB.visc : PB fun ν _ _ => ν :=
  ⟨1, 0, 1, zero_le_one, one_pos, le_rfl, fun ν h0 h1 _ _ _ _ _ => by
    simpa [abs_of_pos h0] using h1.le⟩

theorem PB.eps : PB fun _ ε _ => ε :=
  ⟨1, 0, 1, zero_le_one, one_pos, le_rfl, fun ν _ _ ε h h' _ _ => by
    simpa [abs_of_nonneg h] using h'⟩

theorem PB.congr {f g : ℝ → ℝ → Pt → ℝ} (hg : PB g) (ν₀ : ℝ) (h₀ : 0 < ν₀)
    (h : ∀ ν, 0 < ν → ν < ν₀ → ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages, f ν ε x = g ν ε x) : PB f :=
  hg.mono ν₀ h₀ fun ν a b ε c d x hx => by rw [h ν a b ε c d x hx]

theorem PB.neg {f : ℝ → ℝ → Pt → ℝ} (hf : PB f) : PB fun ν ε x => -f ν ε x :=
  hf.mono' fun _ _ _ _ _ _ _ _ => by simp

theorem PB.sub {f g : ℝ → ℝ → Pt → ℝ} (hf : PB f) (hg : PB g) :
    PB fun ν ε x => f ν ε x - g ν ε x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- An exponential in the age pays any power of the age. -/
theorem pb_age_pow_exp (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    PB fun ν _ x => (1 + x.2.2) ^ k * Real.exp (-(κ * ν * x.2.2 / cell ν ^ 2)) := by
  set κ' := min κ 1 with hκ'
  have h' : 0 < κ' := lt_min hκ one_pos
  refine ⟨(κ'⁻¹) ^ k * (k.factorial * Real.exp 1), 5 * k, 1, by positivity, one_pos, le_rfl, ?_⟩
  intro ν h0 h1 _ _ _ x hx
  have hs : 0 < x.2.2 := hx
  have ec : κ * ν * x.2.2 / cell ν ^ 2 = κ * ν ^ 5 * x.2.2 := by
    rw [cell]; field_simp
  beta_reduce
  rw [ec, abs_of_nonneg (by positivity)]
  set t := κ * ν ^ 5 * x.2.2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h5 : ν ^ 5 ≤ 1 := pow_le_one₀ h0.le h1.le
  have b1 : 1 + x.2.2 ≤ κ'⁻¹ * ν⁻¹ ^ 5 * (1 + t) := by
    rw [inv_pow, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have a1 : κ' * ν ^ 5 ≤ 1 := mul_le_one₀ (min_le_right _ _) (by positivity) h5
    have a2 : κ' * ν ^ 5 * x.2.2 ≤ t := by
      rw [ht]; gcongr; exact min_le_left _ _
    nlinarith
  have b2 : (1 + t) ^ k * Real.exp (-t) ≤ k.factorial * Real.exp 1 := by
    have := Real.pow_div_factorial_le_exp (1 + t) (by positivity) k
    rw [div_le_iff₀ (by positivity), Real.exp_add] at this
    calc (1 + t) ^ k * Real.exp (-t)
        ≤ (Real.exp 1 * Real.exp t * k.factorial) * Real.exp (-t) := by gcongr
      _ = k.factorial * Real.exp 1 * (Real.exp t * Real.exp (-t)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  calc (1 + x.2.2) ^ k * Real.exp (-t)
      ≤ (κ'⁻¹ * ν⁻¹ ^ 5 * (1 + t)) ^ k * Real.exp (-t) := by gcongr
    _ = κ'⁻¹ ^ k * (ν⁻¹ ^ 5) ^ k * ((1 + t) ^ k * Real.exp (-t)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ κ'⁻¹ ^ k * (ν⁻¹ ^ 5) ^ k * (k.factorial * Real.exp 1) := by gcongr
    _ = _ := by rw [pow_mul]; ring

end NoFeller
