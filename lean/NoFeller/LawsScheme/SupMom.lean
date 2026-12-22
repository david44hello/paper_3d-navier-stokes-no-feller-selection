-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Moments
import Mathlib

@[expose] public section

/-!
# The supremum in time of the energy

One random variable `YY` bounds the energy at all grid times up to `T` and the integrated dissipation. Its
fourth moment is bounded independently of the parameters of the scheme.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- A step that is over contributes its full increment. -/
theorem trm_full {a : ι → ℕ → Ω → ℝ} {F : Finset ι} {τ : ℝ≥0} {k : ℕ} {t : ℝ≥0} (h : gt τ (k + 1) ≤ t) (ω : Ω) :
    trm W a F τ k t ω = ∑ j ∈ F, a j k ω * dW W τ k ω j := by
  have h' := (gt_mono τ k.le_succ).trans h
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bi, dW, min_eq_right h, min_eq_right h']

/-- The integral at a grid time. -/
theorem elN_grid {a : ι → ℕ → Ω → ℝ} {F : Finset ι} {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) (ω : Ω) :
    elN W a F τ (gt τ k) ω = ∑ i ∈ Finset.range k, ∑ j ∈ F, a j i ω * dW W τ i ω j := by
  rw [elN_eq hτ le_rfl, elS]
  exact Finset.sum_congr rfl fun i hi => trm_full (gt_mono τ (Finset.mem_range.1 hi)) ω

/-- The integral at any time: the finished steps and the running one. -/
theorem elN_split {a : ι → ℕ → Ω → ℝ} {F : Finset ι} {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ≥0) (ω : Ω) :
    elN W a F τ t ω = elN W a F τ (gt τ (idx τ t)) ω + trm W a F τ (idx τ t) t ω := by
  rw [elN_grid hτ, elN, Finset.sum_range_succ]
  congr 1
  refine Finset.sum_congr rfl fun i hi => trm_full ?_ ω
  exact (gt_mono τ (Finset.mem_range.1 hi)).trans (gt_idx_le hτ t)

theorem inner_smul_H (w v : D.H) (r : ℝ) : (inner ℝ w (r • v) : ℝ) = inner ℝ w v * r := by
  change (inner ℝ w.1 (r • v.1) : ℝ) = inner ℝ w.1 v.1 * r
  rw [real_inner_smul_right, mul_comm]

theorem inner_jmp (Φ : Diffusion D ι) (q : Par ι) (w z : D.H) (y : ι → ℝ) :
    (inner ℝ w (jmp Φ q z y) : ℝ) = ∑ j ∈ q.F, inner ℝ w (mollH D q.n (Φ.G (vel q z) j)) * y j := by
  rw [jmp, inner_sum]
  exact Finset.sum_congr rfl fun j _ => inner_smul_H w _ (y j)

/-- **The sum of the energy inequalities.** -/
theorem energy_sum (Φ : Diffusion D ι) {q : Par ι} (hq : Good D q) (h : D.H) (ω : Ω) (k : ℕ) :
    en1 q (zz Φ q h W k ω) + ∑ i ∈ Finset.range k, q.τ * ds q (zz Φ q h W (i + 1) ω)
      ≤ en1 q (zz Φ q h W 0 ω) + 2 * ∑ i ∈ Finset.range k, ∑ j ∈ q.F, aE Φ q h W j i ω * dW W q.τ i ω j
        + 2 * ∑ i ∈ Finset.range k, ‖jmp Φ q (zz Φ q h W i ω) (dW W q.τ i ω)‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    set z := zz Φ q h W k ω with hz
    set y := dW W q.τ k ω with hy
    have h1 := step_energy Φ q hq.small z y
    have h2 : ‖vel q z + jmp Φ q z y‖ ^ 2 = ‖vel q z‖ ^ 2 + 2 * inner ℝ (vel q z) (jmp Φ q z y) + ‖jmp Φ q z y‖ ^ 2 :=
      norm_add_sq_real _ _
    have h3 : (inner ℝ (vel q z) (jmp Φ q z y) : ℝ) = ∑ j ∈ q.F, aE Φ q h W j k ω * y j := inner_jmp Φ q _ z y
    have h4 : zz Φ q h W (k + 1) ω = nxt Φ q z y := rfl
    have h5 : en1 q (nxt Φ q z y) = 1 + ‖vel q (nxt Φ q z y)‖ ^ 2 + q.τ * ds q (nxt Φ q z y) := rfl
    have h6 : en1 q z = 1 + ‖vel q z‖ ^ 2 + q.τ * ds q z := rfl
    rw [h4, h5]
    rw [h2, h3] at h1
    rw [h6] at ih
    linarith

/-- The bound for the energy and the dissipation on `[0, T]`. -/
noncomputable def YY (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖h‖ ^ 2) + (2 * absSup (elN W (aE Φ q h W) q.F q.τ) (fun _ => T) ω
    + 2 * ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (‖jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)‖ ^ 2))

/-- The bound of the fourth moment of `YY`. -/
noncomputable def CY (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : ℝ≥0∞ :=
  16 * (ENNReal.ofReal (1 + ‖h‖ ^ 2) ^ 4 + 16 * (2 ^ 4 * (2 ^ 16 * ((T + 1 : ℝ≥0) ^ 2 * (ENNReal.ofReal (cA Φ) ^ 2 * C1 Φ h T)))
    + 2 ^ 4 * ((T + 1 : ℝ≥0) ^ 4 * (ENNReal.ofReal (cG * cA Φ) ^ 4 * C1 Φ h T))))

theorem CY_lt (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : CY Φ h T < ⊤ := by
  have h1 := lt_top_C1 Φ h T
  have h2 : (((T + 1 : ℝ≥0) : ℝ≥0∞)) < ⊤ := ENNReal.coe_lt_top
  have h3 : ∀ x : ℝ, ENNReal.ofReal x < ⊤ := fun x => ENNReal.ofReal_lt_top
  have two : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n < ⊤ := fun n => ENNReal.pow_lt_top (by simp)
  have s16 : (16 : ℝ≥0∞) < ⊤ := by simp
  unfold CY
  refine ENNReal.mul_lt_top s16 (ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top (h3 _), ENNReal.mul_lt_top s16
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (two 4) (ENNReal.mul_lt_top (two 16) (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top h2) (ENNReal.mul_lt_top (ENNReal.pow_lt_top (h3 _)) h1))), ENNReal.mul_lt_top (two 4)
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top h2) (ENNReal.mul_lt_top (ENNReal.pow_lt_top (h3 _)) h1))⟩)⟩)

theorem ofReal_three {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ENNReal.ofReal (A + 2 * B + 2 * C) = ENNReal.ofReal A + (2 * ENNReal.ofReal B + 2 * ENNReal.ofReal C) := by
  have e2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [add_assoc, ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), e2]

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H)
include hW hq

/-- The bound on almost every path. -/
theorem YY_bound (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ k < nst q T,
    ENNReal.ofReal (en1 q (zz Φ q h W k ω) + ∑ i ∈ Finset.range k, q.τ * ds q (zz Φ q h W (i + 1) ω)) ≤ YY Φ q h W T ω := by
  filter_upwards [elN_cont (a := aE Φ q h W) (F := q.F) hW q.hτ] with ω hc k hk
  have h1 := energy_sum Φ hq h (W := W) ω k
  rw [← elN_grid q.hτ] at h1
  have h2 := le_absSup (τ := fun _ => T) hc (gt_le_of_lt_nst q hk)
  have h3 : en1 q (zz Φ q h W 0 ω) ≤ 1 + ‖h‖ ^ 2 := en1_start q h
  have h4 : 0 ≤ ∑ i ∈ Finset.range k, ‖jmp Φ q (zz Φ q h W i ω) (dW W q.τ i ω)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  set N := elN W (aE Φ q h W) q.F q.τ (gt q.τ k) ω with hN
  have h5 := le_abs_self N
  refine (ENNReal.ofReal_le_ofReal (h1.trans (add_le_add (add_le_add h3
    (mul_le_mul_of_nonneg_left h5 (by norm_num))) le_rfl))).trans ?_
  rw [ofReal_three (by positivity) (abs_nonneg _) h4, ← Real.enorm_eq_ofReal_abs, YY,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  gcongr

/-- **The fourth moment of the bound.** -/
theorem YY_moment (T : ℝ≥0) : AEMeasurable (YY Φ q h W T) P ∧ ∫⁻ ω, YY Φ q h W T ω ^ 4 ∂P ≤ CY Φ h T := by
  have hB : ∀ k < nst q T, ∫⁻ ω, (∑ j ∈ q.F, ‖aE Φ q h W j k ω‖ₑ ^ 2) ^ 2 ∂P ≤ ENNReal.ofReal (cA Φ) ^ 2 * C1 Φ h T := by
    intro k hk
    have h1 : ∀ ω, ∑ j ∈ q.F, ‖aE Φ q h W j k ω‖ₑ ^ 2
        ≤ ENNReal.ofReal (cA Φ) * ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ^ 2 := by
      intro ω
      set u := uu Φ q h W k ω with hu
      have e : ∀ j, aE Φ q h W j k ω = inner ℝ (mollH D q.n u) (Φ.G u j) := fun j => (mollL_symm q.n u.1 (Φ.G u j).1).symm
      simp only [e]
      refine (sum_inner_sq_le Φ q.F (mollH D q.n u) u).trans ?_
      rw [← ENNReal.ofReal_pow (en1_nonneg _ _), ← ENNReal.ofReal_mul (cA_nonneg Φ)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ‖mollH D q.n u‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le q.n u) 2
      have h3 : 1 + ‖u‖ ^ 2 ≤ en1 q (zz Φ q h W k ω) := one_le_en1 q _
      have h4 : 0 ≤ cA Φ := cA_nonneg Φ
      have h5 : ‖u‖ ^ 2 ≤ en1 q (zz Φ q h W k ω) := by linarith
      calc _ ≤ en1 q (zz Φ q h W k ω) * (cA Φ * en1 q (zz Φ q h W k ω)) :=
            mul_le_mul (h2.trans h5) (mul_le_mul_of_nonneg_left h3 h4) (by positivity) (en1_nonneg _ _)
        _ = _ := by ring
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (cA Φ) ^ 2 * ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ^ 4 ∂P := by
          refine lintegral_mono fun ω => (pow_le_pow_left₀ zero_le (h1 ω) 2).trans (le_of_eq ?_)
          ring
      _ = _ := lintegral_const_mul' _ _ (by finiteness)
      _ ≤ _ := mul_le_mul_right (en1_moment hW Φ hq h T hk.le) _
  obtain ⟨m1, h1⟩ := elem_max' hW hq q.F (aE_known hW Φ h) (aE_memLp hW Φ hq h) T hB
  have mJ : ∀ k, Measurable fun ω => ENNReal.ofReal (‖jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)‖ ^ 2) := fun k =>
    ((jmp_meas hW Φ h k).norm.pow_const 2).ennreal_ofReal
  have h2 : ∫⁻ ω, (∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (‖jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)‖ ^ 2)) ^ 4 ∂P
      ≤ (T + 1 : ℝ≥0) ^ 4 * (ENNReal.ofReal (cG * cA Φ) ^ 4 * C1 Φ h T) := by
    refine (lint_sum_pow (by norm_num) (fun k => (mJ k).aemeasurable) fun k hk => jmp_moment hW Φ hq h T hk.le).trans ?_
    calc _ = ((nst q T : ℝ≥0∞) * q.τ) ^ 4 * (ENNReal.ofReal (cG * cA Φ) ^ 4 * C1 Φ h T) := by ring
      _ ≤ _ := by gcongr; exact nst_tau hq.le_one T
  have mS := Finset.measurable_fun_sum (Finset.range (nst q T)) fun k _ => mJ k
  refine ⟨aemeasurable_const.add ((m1.const_mul 2).add (mS.const_mul 2).aemeasurable), ?_⟩
  have h3 : ∀ ω, YY Φ q h W T ω ^ 4 ≤ 16 * (ENNReal.ofReal (1 + ‖h‖ ^ 2) ^ 4
      + 16 * (2 ^ 4 * absSup (elN W (aE Φ q h W) q.F q.τ) (fun _ => T) ω ^ 4
        + 2 ^ 4 * (∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (‖jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)‖ ^ 2)) ^ 4)) := by
    intro ω
    refine (add_pow_four _ _).trans ?_
    gcongr
    refine (add_pow_four _ _).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ,
    mul_one, lintegral_const_mul' _ _ (by finiteness), lintegral_add_left' ((m1.pow_const 4).const_mul _),
    lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness), CY]
  gcongr

end

end NoFeller.Sch
