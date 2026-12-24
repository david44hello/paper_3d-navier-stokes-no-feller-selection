-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Evolution
import Mathlib

@[expose] public section

/-!
# Growth of the periodic evolution from the powers of the period map
-/

namespace NoFeller.Spectral

open Set Filter

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : FreeSys H T} {A : ℝ → H →L[ℝ] T} {a P : ℝ}

theorem Good.evo_int (hA : F.Good A a) (hP : ∀ r, A (r + P) = A r) (n : ℤ) {σ τ : ℝ} (h : σ ≤ τ) (x : H) :
    F.evo A (σ + n * P) (τ + n * P) x = F.evo A σ τ x := by
  have h1 : ∀ r, A (r + n * P) = A r := fun r => (show Function.Periodic A P from hP).int_mul n r
  rw [hA.evo_shift _ h]; simp only [h1]

/-- The evolution over `m` periods. -/
theorem Good.evo_pow (hA : F.Good A a) (hP : ∀ r, A (r + P) = A r) (hP0 : 0 < P) (n : ℤ) (m : ℕ) (x : H) :
    F.evo A (n * P) (n * P + m * P) x = ((F.evo A 0 P) ^ m) x := by
  induction m generalizing x with
  | zero => simp [hA.evo_self]
  | succ m ih =>
    have h0 : (0 : ℝ) ≤ m * P := by positivity
    rw [hA.evo_comp (c := n * P + m * P) (by linarith) (by push_cast; linarith), ih, pow_succ']
    have h2 := hA.evo_int hP (n + m) hP0.le (((F.evo A 0 P) ^ m) x)
    have e1 : (0 : ℝ) + ((n + m : ℤ) : ℝ) * P = n * P + m * P := by push_cast; ring
    have e2 : P + ((n + m : ℤ) : ℝ) * P = n * P + ((m + 1 : ℕ) : ℝ) * P := by push_cast; ring
    rw [e1, e2] at h2
    rw [h2]; rfl

/-- The growth bound for all pairs of times. -/
theorem Good.growth (hA : F.Good A a) (hP : ∀ r, A (r + P) = A r) (hP0 : 0 < P) {lam : ℝ} (hlam : 0 < lam)
    (hpow : ∀ r > Real.exp (lam * P), ∃ C : ℝ, ∀ n : ℕ, ‖(F.evo A 0 P) ^ n‖ ≤ C * r ^ n) {β : ℝ} (hβ : lam < β) :
    ∃ C : ℝ, ∀ σ τ, σ ≤ τ → ‖F.evo A σ τ‖ ≤ C * Real.exp (β * (τ - σ)) := by
  obtain ⟨C, hC⟩ := hpow (Real.exp (β * P)) (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hβ hP0))
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  have hβ0 : 0 < β := hlam.trans hβ
  set B := 2 * Real.exp (vRate (F.C * a) * P) with hB
  have hB0 : 0 < B := by positivity
  have hrate := vRate_pos hA.rate_pos
  have hloc : ∀ σ τ, σ ≤ τ → τ - σ ≤ P → ‖F.evo A σ τ‖ ≤ B := fun σ τ h1 h2 => by
    refine (hA.norm_evo_le h1).trans ?_
    rw [hB]; gcongr
  refine ⟨B * C * B + B, fun σ τ hστ => ?_⟩
  have hexp1 : 1 ≤ Real.exp (β * (τ - σ)) := Real.one_le_exp (mul_nonneg hβ0.le (sub_nonneg.2 hστ))
  set m := ⌈σ / P⌉ with hm
  set n := ⌊τ / P⌋ with hn
  have hm1 : σ ≤ m * P := (div_le_iff₀ hP0).1 (Int.le_ceil _)
  have hm2 : (m - 1) * P < σ := (lt_div_iff₀ hP0).1 (by have := Int.ceil_lt_add_one (σ / P); linarith)
  have hn1 : n * P ≤ τ := (le_div_iff₀ hP0).1 (Int.floor_le _)
  have hn2 : τ < (n + 1) * P := (div_lt_iff₀ hP0).1 (Int.lt_floor_add_one _)
  rcases le_or_gt m n with hmn | hmn
  · have hmn' : (m : ℝ) * P ≤ n * P := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hP0.le
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn)
    have hnk : n = m + k := by omega
    have hk' : (n : ℝ) = m + k := by exact_mod_cast hnk
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hA.evo_comp hm1 (hmn'.trans hn1), hA.evo_comp hmn' hn1]
    have e : F.evo A (m * P) (n * P) (F.evo A σ (m * P) x) = ((F.evo A 0 P) ^ k) (F.evo A σ (m * P) x) := by
      rw [← hA.evo_pow hP hP0 m k, hk']; congr 3; ring
    rw [e]
    have h1 := (F.evo A σ (m * P)).le_of_opNorm_le (hloc _ _ hm1 (by linarith)) x
    have h2 := ((F.evo A 0 P) ^ k).le_of_opNorm_le (hC k) (F.evo A σ (m * P) x)
    have h3 := (F.evo A (n * P) τ).le_of_opNorm_le (hloc _ _ hn1 (by linarith)) (((F.evo A 0 P) ^ k) (F.evo A σ (m * P) x))
    have h4 : Real.exp (β * P) ^ k ≤ Real.exp (β * (τ - σ)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (k : ℝ) * P ≤ τ - σ := by
        have : (k : ℝ) * P = n * P - m * P := by rw [hk']; ring
        linarith
      nlinarith
    calc _ ≤ B * ‖((F.evo A 0 P) ^ k) (F.evo A σ (m * P) x)‖ := h3
      _ ≤ B * (C * Real.exp (β * P) ^ k * (B * ‖x‖)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hB0.le
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ B * (C * Real.exp (β * (τ - σ)) * (B * ‖x‖)) := by gcongr
      _ ≤ (B * C * B + B) * Real.exp (β * (τ - σ)) * ‖x‖ := by
          have : 0 ≤ B * Real.exp (β * (τ - σ)) * ‖x‖ := by positivity
          nlinarith
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
    have h2 : τ - σ ≤ P := by nlinarith
    refine (hloc σ τ hστ h2).trans ?_
    have : 0 ≤ B * C * B := by positivity
    nlinarith

end FreeSys

end NoFeller.Spectral
