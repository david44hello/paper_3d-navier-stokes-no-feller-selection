-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.PathEn
import Mathlib

@[expose] public section

/-!
# The error in the energy inequality: the bound on almost every path
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ} {χ : E3 → ℝ} (hχ : D.IsBddWeight χ)

/-- The largest sum of the quadratic noise. -/
noncomputable def MQ (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  (Finset.range (nst q T)).sup fun k => ENNReal.ofReal |∑ l ∈ Finset.range k, Qn hχ Φ q h W l ω|

/-- The integral of the energy. -/
noncomputable def VV (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * en1 q (zz Φ q h W l ω))

/-- The squares of the jumps. -/
noncomputable def XX (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (nst q T), ENNReal.ofReal (√q.τ * (‖uu Φ q h W (l + 1) ω - uu Φ q h W l ω‖ ^ 2
    + q.τ * (cK D q * ds q (zz Φ q h W l ω))))

theorem norm_start_le (q : Par ι) (h : D.H) : ‖vel q (mollH D q.n h)‖ ≤ ‖h‖ :=
  (norm_res_le q.pos (mollH D q.n h).1).trans (norm_mollH_le q.n h)

theorem wq_sub_add (a b : D.H) : wq hχ a a - wq hχ b b = wq hχ (a - b) (a + b) := by
  have h1 := wq_symm hχ a b
  simp only [← wX_inner] at h1 ⊢
  rw [map_sub, inner_add_right, inner_sub_left, inner_sub_left, h1]; ring

/-- The energy at the start. -/
theorem energy_start (q : Par ι) (h : D.H) : D.energyOn χ (vel q (mollH D q.n h)) - D.energyOn χ h
    ≤ cX hχ * ‖h‖ * ‖vel q (mollH D q.n h) - h‖ := by
  rw [energyOn_wq hχ, energyOn_wq hχ, ← sub_div, wq_sub_add]
  have h1 := (le_abs_self _).trans (wq_abs_le hχ (vel q (mollH D q.n h) - h) (vel q (mollH D q.n h) + h))
  have h2 : ‖vel q (mollH D q.n h) + h‖ ≤ 2 * ‖h‖ := (norm_add_le _ _).trans (by linarith [norm_start_le q h])
  have h3 : 0 ≤ cX hχ * ‖vel q (mollH D q.n h) - h‖ := mul_nonneg (cX_nonneg hχ) (norm_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  linarith

/-- The rests of the steps, summed. -/
theorem sum_Rn (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (ω : Ω) {i k : ℕ} (hik : i ≤ k) :
    ∑ l ∈ Finset.Ico i k, Rn hχ Φ q h W l ω
      = (q.τ * heatF hχ (uu Φ q h W k ω) - q.τ * heatF hχ (uu Φ q h W i ω))
        + (elN W (aw Φ q h W (fun u => mollH D q.n (wX hχ u) - wX hχ u)) q.F q.τ (gt q.τ k) ω
          - elN W (aw Φ q h W (fun u => mollH D q.n (wX hχ u) - wX hχ u)) q.F q.τ (gt q.τ i) ω)
        + (∑ l ∈ Finset.range k, Qn hχ Φ q h W l ω - ∑ l ∈ Finset.range i, Qn hχ Φ q h W l ω)
        + cX' hχ * cA Φ * ((bump q.n).rOut * ∑ l ∈ Finset.Ico i k, q.τ * en1 q (zz Φ q h W l ω))
        + cX hχ * ∑ l ∈ Finset.Ico i k, √q.τ * (‖uu Φ q h W (l + 1) ω - uu Φ q h W l ω‖ ^ 2
            + q.τ * (cK D q * ds q (zz Φ q h W l ω))) := by
  have h1 := ico_shift (fun l => q.τ * heatF hχ (uu Φ q h W l ω)) hik
  rw [elN_grid q.hτ, elN_grid q.hτ, ← Finset.sum_Ico_eq_sub _ hik, ← Finset.sum_Ico_eq_sub _ hik]
  simp only [Rn, Finset.sum_add_distrib, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at h1 ⊢
  linarith

theorem ofReal_sum_ico_le {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) {i k K : ℕ} (hk : k ≤ K) :
    ENNReal.ofReal (∑ l ∈ Finset.Ico i k, f l) ≤ ∑ l ∈ Finset.range K, ENNReal.ofReal (f l) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hf l]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hf l)
  exact Finset.mem_range.2 ((Finset.mem_Ico.1 hl).2.trans_le hk)

theorem dEn_zero (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (ω : Ω) : dEn Φ q h W hχ 0 0 ω = 0 := by
  simp [dEn, timeIntFrom]

/-- The terms of the order `τ` in the energy inequality. -/
theorem tau_terms (Φ : Diffusion D ι) (q : Par ι) (z : D.H) :
    q.τ * |heatF hχ (vel q z)| ≤ cE hχ Φ * (bq D q * (q.τ * en2 q z)) ∧
    q.τ * D.dissipOn χ (vel q z) ≤ cE hχ Φ * (bq D q * (q.τ * en2 q z)) ∧
    q.τ * |FF χ Φ q (vel q z)| ≤ cE hχ Φ * (bq D q * (q.τ * en2 q z)) := by
  have hτ := q.pos.le
  have c1 := cL_nonneg hχ
  have c2 := cX_nonneg hχ
  have c3 := mul_nonneg c2 (cA_nonneg Φ)
  have hb := one_le_bq D q
  have d0 := ds_nonneg q z
  have e0 := en2_nonneg q z
  have e1 := one_le_en1 q z
  have e2 : ‖vel q z‖ ^ 2 ≤ en2 q z := by unfold en2; linarith
  have e3 : ds q z ≤ en2 q z := le_add_of_nonneg_left (en1_nonneg q z)
  have e4 : en2 q z ≤ bq D q * en2 q z := le_mul_of_one_le_left e0 hb
  have k1 : cL hχ ≤ cE hχ Φ := by unfold cE; linarith
  have k2 : cX hχ ≤ cE hχ Φ := by unfold cE; linarith
  have key : ∀ x : ℝ, x ≤ cE hχ Φ * (bq D q * en2 q z) → q.τ * x ≤ cE hχ Φ * (bq D q * (q.τ * en2 q z)) := fun x hx =>
    (mul_le_mul_of_nonneg_left hx hτ).trans (le_of_eq (by ring))
  refine ⟨key _ ((heatF_le hχ _).trans ?_), key _ ((dissipOn_le hχ q z).trans ?_), key _ (FF_le hχ Φ q z)⟩
  · exact mul_le_mul k1 (e2.trans e4) (sq_nonneg _) (cE_nonneg hχ Φ)
  · exact mul_le_mul k2 (e3.trans e4) d0 (cE_nonneg hχ Φ)

/-- **The error in the energy inequality.** -/
theorem eEn_le [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι} (hq : Good D q)
    (h : D.H) (T : ℝ≥0) : ∀ᵐ ω ∂P, eEn Φ q h W χ T ω
      ≤ ENNReal.ofReal (cX hχ * ‖h‖ * ‖vel q (mollH D q.n h) - h‖)
        + (2 * absSup (elN W (aw Φ q h W fun u => mollH D q.n (wX hχ u) - wX hχ u) q.F q.τ) (fun _ => T) ω
          + (ENNReal.ofReal (5 * cE hχ Φ) * rt (ZZ Φ q h W T ω) + (2 * rt (OS (aw Φ q h W (wX hχ)) q W T ω)
            + (2 * MQ hχ Φ q h W T ω + (ENNReal.ofReal (cX' hχ * cA Φ * (bump q.n).rOut) * VV Φ q h W T ω
              + ENNReal.ofReal (cX hχ) * XX Φ q h W T ω))))) := by
  filter_upwards [elN_cont (a := aw Φ q h W fun u => mollH D q.n (wX hχ u) - wX hχ u) (F := q.F) hW q.hτ,
    (osc_bound hW Φ hq h (lin_wX hχ) T).1] with ω hc hos
  rw [eEn, dif_pos hχ]
  refine iSup_le fun ⟨⟨s, t⟩, hst, ht⟩ => ?_
  simp only at hst ht ⊢
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0
    have hs : s = 0 := le_antisymm hst zero_le
    subst hs
    rw [dEn_zero, ENNReal.ofReal_zero]; exact zero_le
  have ht0 : 0 < t := pos_iff_ne_zero.2 h0
  have h1 := dEn_le hχ Φ q h (W := W) hst ht0 ω
  set i := idx q.τ s with hi
  set k := idx q.τ t with hk
  have hik : i ≤ k := idx_mono q.hτ hst
  have hkT : k < nst q T := idx_lt_nst q ht
  have hiT : i < nst q T := hik.trans_lt hkT
  rw [sum_Rn hχ Φ q h ω hik] at h1
  set N := elN W (aw Φ q h W fun u => mollH D q.n (wX hχ u) - wX hχ u) q.F q.τ with hN
  set Tk := trm W (aw Φ q h W (wX hχ)) q.F q.τ k t ω with hTk
  set Ti := trm W (aw Φ q h W (wX hχ)) q.F q.τ i s ω with hTi
  set Sk := ∑ l ∈ Finset.range k, Qn hχ Φ q h W l ω with hSk
  set Si := ∑ l ∈ Finset.range i, Qn hχ Φ q h W l ω with hSi
  set V := ∑ l ∈ Finset.Ico i k, q.τ * en1 q (zz Φ q h W l ω) with hV
  set X := ∑ l ∈ Finset.Ico i k, √q.τ * (‖uu Φ q h W (l + 1) ω - uu Φ q h W l ω‖ ^ 2
    + q.τ * (cK D q * ds q (zz Φ q h W l ω))) with hX
  set zk := bq D q * (q.τ * en2 q (zz Φ q h W k ω)) with hzk
  set zi := bq D q * (q.τ * en2 q (zz Φ q h W i ω)) with hzi
  have hτ := q.pos.le
  have c0 := cE_nonneg hχ Φ
  have hE : D.energyOn χ (uu Φ q h W i ω) - D.energyOn χ (UU Φ q h W s ω)
      ≤ cX hχ * ‖h‖ * ‖vel q (mollH D q.n h) - h‖ := by
    rcases eq_or_ne s 0 with s0 | s0
    · have i0 : i = 0 := by rw [hi, s0]; simp [idx]
      rw [i0, s0, UU_zero]
      exact energy_start hχ q h
    · rw [UU_pos Φ q h (pos_iff_ne_zero.2 s0), sub_self]
      exact mul_nonneg (mul_nonneg (cX_nonneg hχ) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨a1, -, a3⟩ := tau_terms hχ Φ q (zz Φ q h W k ω)
  obtain ⟨b1, b2, b3⟩ := tau_terms hχ Φ q (zz Φ q h W i ω)
  have hu : ∀ l, uu Φ q h W l ω = vel q (zz Φ q h W l ω) := fun _ => rfl
  have a1' : q.τ * heatF hχ (uu Φ q h W k ω) ≤ cE hχ Φ * zk :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hτ).trans a1
  have b1' : -(q.τ * heatF hχ (uu Φ q h W i ω)) ≤ cE hχ Φ * zi := by
    rw [← mul_neg]; exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hτ).trans b1
  have h2 : dEn Φ q h W hχ s t ω ≤ cX hχ * ‖h‖ * ‖vel q (mollH D q.n h) - h‖ + ((|N (gt q.τ k) ω| + |N (gt q.τ i) ω|)
      + ((cE hχ Φ * (2 * zk) + cE hχ Φ * (3 * zi)) + ((|Tk| + |Ti|) + ((|Sk| + |Si|)
        + (cX' hχ * cA Φ * (bump q.n).rOut * V + cX hχ * X))))) := by
    have n1 := le_abs_self (N (gt q.τ k) ω)
    have n2 := neg_le_abs (N (gt q.τ i) ω)
    have n3 := le_abs_self Sk
    have n4 := neg_le_abs Si
    rw [hu k, hu i] at h1
    rw [hu k] at a1'
    rw [hu i] at b1'
    rw [hu i] at hE
    linarith
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  have z1 : ENNReal.ofReal zk ≤ rt (ZZ Φ q h W T ω) := le_ZZ Φ q h hkT ω
  have z2 : ENNReal.ofReal zi ≤ rt (ZZ Φ q h W T ω) := le_ZZ Φ q h hiT ω
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_add_le.trans (add_le_add ?_
      (ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)))))))))))
  · rw [two_mul]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_) <;> rw [← Real.enorm_eq_ofReal_abs]
    · exact le_absSup hc (gt_le_of_lt_nst q hkT)
    · exact le_absSup hc (gt_le_of_lt_nst q hiT)
  · refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul (q := 2 * zk) c0, ENNReal.ofReal_mul (q := 3 * zi) c0,
      ENNReal.ofReal_mul (q := zk) (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (q := zi) (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    have e2 : ENNReal.ofReal 2 = 2 := by norm_num
    have e3 : ENNReal.ofReal 3 = 3 := by norm_num
    have e5 : ENNReal.ofReal 5 = 5 := by norm_num
    rw [e2, e3, e5]
    calc _ ≤ ENNReal.ofReal (cE hχ Φ) * (2 * rt (ZZ Φ q h W T ω)) + ENNReal.ofReal (cE hχ Φ) * (3 * rt (ZZ Φ q h W T ω)) := by
          gcongr
      _ = _ := by ring
  · rw [two_mul]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_) <;> rw [← Real.enorm_eq_ofReal_abs]
    · exact le_rt (hos t ht)
    · exact le_rt (hos s (hst.trans ht))
  · rw [two_mul]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · exact Finset.le_sup (f := fun k => ENNReal.ofReal |∑ l ∈ Finset.range k, Qn hχ Φ q h W l ω|) (Finset.mem_range.2 hkT)
    · exact Finset.le_sup (f := fun k => ENNReal.ofReal |∑ l ∈ Finset.range k, Qn hχ Φ q h W l ω|) (Finset.mem_range.2 hiT)
  · rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (cX'_nonneg hχ) (cA_nonneg Φ)) (bump q.n).rOut_pos.le)]
    gcongr
    exact ofReal_sum_ico_le (fun l => mul_nonneg hτ (en1_nonneg q _)) hkT.le
  · rw [ENNReal.ofReal_mul (cX_nonneg hχ)]
    gcongr
    exact ofReal_sum_ico_le (fun l => mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (sq_nonneg _)
      (mul_nonneg hτ (mul_nonneg (cK_nonneg D q) (ds_nonneg q _))))) hkT.le

end NoFeller.Sch
