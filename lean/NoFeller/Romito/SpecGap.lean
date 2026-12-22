-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.SpecGrad

@[expose] public section

/-!
# The eigenvalues are at least one, and Poincaré's inequality
-/

namespace NoFeller.Rom

open MeasureTheory Set Filter NoFeller.Evt NoFeller.Stp
open scoped ENNReal NNReal Topology ContDiff Real

theorem ev_ge_one (p : (Fin 3 → ℤ) × Bool × Fin 3) : 1 ≤ ev p := by
  unfold ev
  split_ifs with h
  · exact le_rfl
  · have h1 : ∃ i, p.1 i ≠ 0 := by
      by_contra h2
      push Not at h2
      refine h ?_
      ext i
      simp [freq, latt, h2 i]
    obtain ⟨i, hi⟩ := h1
    have h2 : (1 : ℝ) ≤ |(p.1 i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have h3 : freq p.1 i = 2 * π * p.1 i := by simp [freq, latt]
    have h4 : |freq p.1 i| ≤ ‖freq p.1‖ := abs_coord_le _ _
    have h5 : (1 : ℝ) ≤ |freq p.1 i| := by
      rw [h3, abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.pi_gt_three]
    exact one_le_pow₀ (h5.trans h4)

/-- The eigenvalue of an eigenfunction that does not vanish is at least one. -/
theorem eig_ge_one {μ : ℝ} (hμ : 0 < μ) {t : testSpace Dom.torusZero} (ht : IsEig μ t) (h0 : qt t ≠ 0) : 1 ≤ μ := by
  have hD : Dom.torusZero ≠ .space := by simp
  by_contra h
  refine h0 (complete rfl hD (qt t) fun p => inner_eig hD hμ.ne' ht (pw_eig hD p) fun h1 => h ?_)
  rw [h1]
  exact ev_ge_one p

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}

theorem Basis.one_le (b : Basis e τ μ) (i : J) : 1 ≤ μ i :=
  eig_ge_one (b.pos i) (b.eig i) (by rw [b.rep i]; exact b.orth.ne_zero i)

/-- Parseval's identity. -/
theorem Basis.hasSum_norm (b : Basis e τ μ) (w : Dom.torusZero.H) : HasSum (fun i => (inner ℝ (e i) w : ℝ) ^ 2) (‖w‖ ^ 2) := by
  have h1 : Tendsto (fun F : Finset J => ‖∑ i ∈ F, (inner ℝ (e i) w : ℝ) • e i‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) :=
    ((b.hasSum w).norm).pow 2
  refine h1.congr fun F => ?_
  rw [← real_inner_self_eq_norm_sq, b.orth.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

/-- Poincaré's inequality. -/
theorem Basis.poincare (b : Basis e τ μ) {w : Dom.torusZero.H} {g : Fin 3 → Dom.torusZero.L2}
    (hg : Dom.torusZero.IsWeakGrad w.1 g) : ‖w‖ ^ 2 ≤ ‖gvec g‖ ^ 2 :=
  hasSum_le (fun i => le_mul_of_one_le_left (sq_nonneg _) (b.one_le i)) (b.hasSum_norm w) (b.hasSum_sq hg)

end NoFeller.Rom
