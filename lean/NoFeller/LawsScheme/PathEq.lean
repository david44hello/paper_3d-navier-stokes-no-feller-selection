-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Proc
import Mathlib

@[expose] public section

/-!
# The error in the weak equation, on one path
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-! ### Fourth roots -/

/-- The fourth root. -/
noncomputable def rt (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (1 / 4 : ℝ)

theorem rt_pow (x : ℝ≥0∞) : rt x ^ 4 = x := by
  rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem le_rt {x y : ℝ≥0∞} (h : x ^ 4 ≤ y) : x ≤ rt y := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : rt y ^ 4 < x ^ 4 := ENNReal.pow_lt_pow_left (by norm_num) hcon
  rw [rt_pow] at h1
  exact absurd h (not_le.2 h1)

/-! ### Sums over the finished steps -/

/-- The integral of a function of the velocity up to the time `t`. -/
theorem timeInt_UU (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (β : D.H → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeInt t (fun r => β (UU Φ q h W r ω)) = ∑ l ∈ Finset.range (idx q.τ t), q.τ * β (uu Φ q h W l ω)
      + β (uu Φ q h W (idx q.τ t) ω) * len q.τ (idx q.τ t) t := by
  rw [timeInt_step q.hτ (c := fun k => β (uu Φ q h W k ω)) (fun r hr => by rw [UU_pos Φ q h hr])
    (lt_gt_idx q.hτ t).le, Finset.sum_range_succ]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [len_of_ge ((gt_mono q.τ (Finset.mem_range.1 hl)).trans (gt_idx_le q.hτ t)), mul_comm]

theorem mollH_symm (n : ℕ) (u v : D.H) : (inner ℝ (mollH D n u) v : ℝ) = inner ℝ u (mollH D n v) := mollL_symm n u.1 v.1

/-- The pairing of a kick: the coefficients of the interface and their errors. -/
theorem inner_kick_split (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (w : D.H → D.H) (k : ℕ) (ω : Ω) :
    (inner ℝ (w (uu Φ q h W k ω)) (jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)) : ℝ)
      = ∑ j ∈ q.F, aw Φ q h W w j k ω * dW W q.τ k ω j
        + ∑ j ∈ q.F, aw Φ q h W (fun u => mollH D q.n (w u) - w u) j k ω * dW W q.τ k ω j := by
  rw [inner_jmp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul]
  congr 1
  simp only [aw]
  rw [← mollH_symm, inner_sub_left]
  change (inner ℝ (mollH D q.n (w (uu Φ q h W k ω))) (Φ.G (uu Φ q h W k ω) j) : ℝ) = _
  ring

theorem step_weak_sum (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {φ : E3 → E3} (hφ : D.IsSolTest φ) (k : ℕ) (ω : Ω) :
    D.pair (uu Φ q h W k ω) φ = D.pair (uu Φ q h W 0 ω) φ
      + ∑ l ∈ Finset.range k, q.τ * D.drift₂ (uu Φ q h W l ω) (adH q (uu Φ q h W l ω)) φ
      + ∑ l ∈ Finset.range k, ∑ j ∈ q.F, aw Φ q h W (fun _ => tf hφ.1) j l ω * dW W q.τ l ω j
      + ∑ l ∈ Finset.range k, ∑ j ∈ q.F, aw Φ q h W (fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) j l ω * dW W q.τ l ω j
      + q.τ * (heatD hφ.1 (uu Φ q h W k ω) - heatD hφ.1 (uu Φ q h W 0 ω)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := step_weak Φ q (zz Φ q h W k ω) (dW W q.τ k ω) hφ
    have h2 : D.pair (jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)) φ
        = ∑ j ∈ q.F, aw Φ q h W (fun _ => tf hφ.1) j k ω * dW W q.τ k ω j
          + ∑ j ∈ q.F, aw Φ q h W (fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) j k ω * dW W q.τ k ω j := by
      rw [pair_tf hφ.1]; exact inner_kick_split Φ q h (fun _ => tf hφ.1) k ω
    have h3 : uu Φ q h W (k + 1) ω = vel q (nxt Φ q (zz Φ q h W k ω) (dW W q.τ k ω)) := rfl
    have h4 : uu Φ q h W k ω = vel q (zz Φ q h W k ω) := rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, h3, h1, h2, ← h4, ih]
    ring

/-- **The discrepancy in the weak equation.** -/
theorem dEq_eq (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {φ : E3 → E3} (hφ : D.IsSolTest φ) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    dEq Φ q h W hφ t ω = inner ℝ (tf hφ.1) (uu Φ q h W 0 ω - h)
      + elN W (aw Φ q h W fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) q.F q.τ (gt q.τ (idx q.τ t)) ω
      + q.τ * (heatD hφ.1 (uu Φ q h W (idx q.τ t) ω) - heatD hφ.1 (uu Φ q h W 0 ω))
      - D.drift₂ (uu Φ q h W (idx q.τ t) ω) (adH q (uu Φ q h W (idx q.τ t) ω)) φ * len q.τ (idx q.τ t) t
      - trm W (aw Φ q h W fun _ => tf hφ.1) q.F q.τ (idx q.τ t) t ω := by
  rw [dEq, timeInt_UU Φ q h (fun u => D.drift₂ u (adH q u) φ), UU_pos Φ q h ht, elN_split q.hτ t, elN_grid q.hτ,
    elN_grid q.hτ, step_weak_sum Φ q h hφ (idx q.τ t) ω, inner_sub_right, ← pair_tf hφ.1, ← pair_tf hφ.1]
  ring

theorem elN_zero {a : ι → ℕ → Ω → ℝ} {F : Finset ι} {τ : ℝ≥0} (hτ : 0 < τ) (ω : Ω) : elN W a F τ 0 ω = 0 := by
  rw [elN_eq hτ (K := 0) (by rw [gt_zero])]; simp [elS]

theorem dEq_zero (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {φ : E3 → E3} (hφ : D.IsSolTest φ) (ω : Ω) :
    dEq Φ q h W hφ 0 ω = 0 := by
  rw [dEq, UU_zero, elN_zero q.hτ, Stp.timeInt_zero]; ring

/-! ### Bounds for the drift -/

/-- The constant of the parameters in the terms of the order `τ`. -/
noncomputable def bq (D : Dom) (q : Par ι) : ℝ := 1 + cR D q.n * q.m + cK D q

theorem one_le_bq (D : Dom) (q : Par ι) : 1 ≤ bq D q := by
  have := mul_nonneg (cR_nonneg D q.n) q.hm
  have := cK_nonneg D q
  unfold bq; linarith

/-- The constant of a test. -/
noncomputable def cφ {φ : E3 → E3} (hφ : D.IsTest φ) : ℝ :=
  ∑ i, ‖(((hφ.fderiv_apply (ej i)).fderiv_apply (ej i)).memLp 2).toLp _‖ + ∑ i, ‖((hφ.fderiv_apply (ej i)).memLp 2).toLp _‖

theorem cφ_nonneg {φ : E3 → E3} (hφ : D.IsTest φ) : 0 ≤ cφ hφ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem heatD_le {φ : E3 → E3} (hφ : D.IsTest φ) (u : D.H) : |heatD hφ u| ≤ cφ hφ * ‖u‖ := by
  have h1 : |heatD hφ u| ≤ ∑ i, ‖(((hφ.fderiv_apply (ej i)).fderiv_apply (ej i)).memLp 2).toLp _‖ * ‖u‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_comm]; exact abs_real_inner_le_norm _ _
  refine h1.trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem drift_le {φ : E3 → E3} (hφ : D.IsTest φ) (q : Par ι) (u : D.H) :
    |D.drift₂ u (adH q u) φ| ≤ cφ hφ * bq D q * ‖u‖ := by
  have hB := mul_nonneg (cR_nonneg D q.n) q.hm
  have hK := cK_nonneg D q
  have h2 : |∑ i, (inner ℝ (mulB D E3 ((adB_adv q u).wt i).bd u.1) (((hφ.fderiv_apply (ej i)).memLp 2).toLp _) : ℝ)|
      ≤ ∑ i, ‖((hφ.fderiv_apply (ej i)).memLp 2).toLp _‖ * (cR D q.n * q.m * ‖u‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_comm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact norm_mulB_le _ (adB_le q u i) u.1
  rw [drift_eq hφ q u]
  refine (abs_add_le _ _).trans ((add_le_add (heatD_le hφ u) h2).trans ?_)
  rw [← Finset.sum_mul]
  have h3 : ∑ i, ‖((hφ.fderiv_apply (ej i)).memLp 2).toLp _‖ ≤ cφ hφ :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h4 := cφ_nonneg hφ
  calc _ ≤ cφ hφ * ‖u‖ + cφ hφ * (cR D q.n * q.m * ‖u‖) := by gcongr
    _ = cφ hφ * (1 + cR D q.n * q.m) * ‖u‖ := by ring
    _ ≤ _ := by gcongr; unfold bq; linarith

/-! ### The bound -/

/-- The terms of the order `τ`, as a sum of fourth powers over the steps. -/
noncomputable def ZZ (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (bq D q * (q.τ * en2 q (zz Φ q h W k ω))) ^ 4

theorem le_ZZ (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {T : ℝ≥0} {k : ℕ} (hk : k < nst q T) (ω : Ω) :
    ENNReal.ofReal (bq D q * (q.τ * en2 q (zz Φ q h W k ω))) ≤ rt (ZZ Φ q h W T ω) :=
  le_rt (Finset.single_le_sum (f := fun k => ENNReal.ofReal (bq D q * (q.τ * en2 q (zz Φ q h W k ω))) ^ 4)
    (fun _ _ => zero_le) (Finset.mem_range.2 hk))

theorem norm_le_en2 (q : Par ι) (z : D.H) : ‖vel q z‖ ≤ en2 q z := by
  have h1 := one_le_en1 q z
  have h2 := ds_nonneg q z
  unfold en2; nlinarith [sq_nonneg (‖vel q z‖ - 1)]

theorem idx_lt_nst (q : Par ι) {t T : ℝ≥0} (ht : t ≤ T) : idx q.τ t < nst q T := Nat.lt_succ_of_le (idx_mono q.hτ ht)

/-- **The error in the weak equation.** -/
theorem eEq_le [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι} (hq : Good D q)
    (h : D.H) {φ : E3 → E3} (hφ : D.IsSolTest φ) (T : ℝ≥0) : ∀ᵐ ω ∂P, eEq Φ q h W φ T ω
      ≤ ENNReal.ofReal (‖tf hφ.1‖ * ‖vel q (mollH D q.n h) - h‖)
        + (absSup (elN W (aw Φ q h W fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) q.F q.τ) (fun _ => T) ω
          + (ENNReal.ofReal (3 * cφ hφ.1) * rt (ZZ Φ q h W T ω) + rt (OS (aw Φ q h W fun _ => tf hφ.1) q W T ω))) := by
  filter_upwards [elN_cont (a := aw Φ q h W fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) (F := q.F) hW q.hτ,
    (osc_bound hW Φ hq h (lin_const (tf hφ.1)) T).1] with ω hc hos
  rw [eEq, dif_pos hφ]
  refine iSup_le fun ⟨t, ht⟩ => ?_
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0; rw [dEq_zero, abs_zero, ENNReal.ofReal_zero]; exact zero_le
  have ht0 : 0 < t := pos_iff_ne_zero.2 h0
  set k := idx q.τ t with hk
  have hkT : k < nst q T := idx_lt_nst q ht
  rw [dEq_eq Φ q h hφ ht0]
  set uk := uu Φ q h W k ω with huk
  set u0 := uu Φ q h W 0 ω with hu0
  set A : ℝ := inner ℝ (tf hφ.1) (u0 - h) with hA
  set N := elN W (aw Φ q h W fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) q.F q.τ (gt q.τ k) ω with hN
  set M := trm W (aw Φ q h W fun _ => tf hφ.1) q.F q.τ k t ω with hM
  set R := q.τ * (heatD hφ.1 uk - heatD hφ.1 u0) - D.drift₂ uk (adH q uk) φ * len q.τ k t with hR
  have hb := one_le_bq D q
  have hb0 : 0 ≤ bq D q := zero_le_one.trans hb
  have hc0 := cφ_nonneg hφ.1
  have e0 : 0 ≤ en2 q (zz Φ q h W k ω) := en2_nonneg _ _
  have e1 : 0 ≤ en2 q (zz Φ q h W 0 ω) := en2_nonneg _ _
  have b1 : |R| ≤ cφ hφ.1 * (2 * (bq D q * (q.τ * en2 q (zz Φ q h W k ω))) + bq D q * (q.τ * en2 q (zz Φ q h W 0 ω))) := by
    have a1 := heatD_le hφ.1 uk
    have a2 := heatD_le hφ.1 u0
    have a3 := drift_le hφ.1 q uk
    have n1 : ‖uk‖ ≤ en2 q (zz Φ q h W k ω) := norm_le_en2 q _
    have n0 : ‖u0‖ ≤ en2 q (zz Φ q h W 0 ω) := norm_le_en2 q _
    have hl : (len q.τ k t : ℝ) ≤ q.τ := by exact_mod_cast len_le k t
    have hl0 : (0 : ℝ) ≤ len q.τ k t := NNReal.coe_nonneg _
    have hτ := q.pos.le
    calc |R| ≤ q.τ * (|heatD hφ.1 uk| + |heatD hφ.1 u0|) + |D.drift₂ uk (adH q uk) φ| * len q.τ k t := by
          refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (by rw [abs_mul, abs_of_nonneg hl0])))
          rw [abs_mul, abs_of_nonneg hτ]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) hτ
      _ ≤ q.τ * (cφ hφ.1 * en2 q (zz Φ q h W k ω) + cφ hφ.1 * en2 q (zz Φ q h W 0 ω))
          + (cφ hφ.1 * bq D q * en2 q (zz Φ q h W k ω)) * q.τ := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
          · exact a3.trans (by gcongr)
      _ ≤ q.τ * (bq D q * (cφ hφ.1 * en2 q (zz Φ q h W k ω)) + bq D q * (cφ hφ.1 * en2 q (zz Φ q h W 0 ω)))
          + (cφ hφ.1 * bq D q * en2 q (zz Φ q h W k ω)) * q.τ := by
          have x1 : cφ hφ.1 * en2 q (zz Φ q h W k ω) ≤ bq D q * (cφ hφ.1 * en2 q (zz Φ q h W k ω)) :=
            le_mul_of_one_le_left (mul_nonneg hc0 e0) hb
          have x2 : cφ hφ.1 * en2 q (zz Φ q h W 0 ω) ≤ bq D q * (cφ hφ.1 * en2 q (zz Φ q h W 0 ω)) :=
            le_mul_of_one_le_left (mul_nonneg hc0 e1) hb
          exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add x1 x2) hτ) le_rfl
      _ = _ := by ring
  have b2 : ENNReal.ofReal |R| ≤ ENNReal.ofReal (3 * cφ hφ.1) * rt (ZZ Φ q h W T ω) := by
    have z1 := le_ZZ Φ q h (W := W) hkT ω
    have z0 := le_ZZ Φ q h (W := W) (k := 0) (T := T) (Nat.succ_pos _) ω
    refine (ENNReal.ofReal_le_ofReal b1).trans ?_
    rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    calc _ ≤ ENNReal.ofReal (cφ hφ.1) * (ENNReal.ofReal 2 * rt (ZZ Φ q h W T ω) + rt (ZZ Φ q h W T ω)) := by gcongr
      _ = _ := by
        have e2 : ENNReal.ofReal 2 = 2 := by norm_num
        have e3 : ENNReal.ofReal 3 = 3 := by norm_num
        rw [e2, e3]; ring
  have b3 : ENNReal.ofReal |A| ≤ ENNReal.ofReal (‖tf hφ.1‖ * ‖vel q (mollH D q.n h) - h‖) :=
    ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
  have b4 : ENNReal.ofReal |N| ≤ absSup (elN W (aw Φ q h W fun _ => mollH D q.n (tf hφ.1) - tf hφ.1) q.F q.τ) (fun _ => T) ω := by
    rw [← Real.enorm_eq_ofReal_abs]; exact le_absSup hc (gt_le_of_lt_nst q hkT)
  have b5 : ENNReal.ofReal |M| ≤ rt (OS (aw Φ q h W fun _ => tf hφ.1) q W T ω) := by
    rw [← Real.enorm_eq_ofReal_abs]; exact le_rt (hos t ht)
  have e : A + N + q.τ * (heatD hφ.1 uk - heatD hφ.1 u0) - D.drift₂ uk (adH q uk) φ * len q.τ k t - M = A + (N + (R + -M)) := by
    rw [hR]; ring
  rw [e]
  have t1 : |A + (N + (R + -M))| ≤ |A| + (|N| + (|R| + |M|)) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))))
    rw [abs_neg]
  refine (ENNReal.ofReal_le_ofReal t1).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity), ENNReal.ofReal_add (abs_nonneg _) (by positivity),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add b3 (add_le_add b4 (add_le_add b2 b5))

end NoFeller.Sch
