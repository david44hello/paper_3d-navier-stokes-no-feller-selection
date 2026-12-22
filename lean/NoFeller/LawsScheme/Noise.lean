-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.SupMom
import Mathlib

@[expose] public section

/-!
# The noise terms of the scheme

All noise terms are integrals with the coefficients `⟨w(u_k), G_j(u_k)⟩` for a continuous map `w` of linear
growth on `H`. The file bounds the supremum of the integral when `w(u_k)` is small, and the oscillation of the
integral inside the steps.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- Continuous maps of linear growth. -/
structure Lin (w : D.H → D.H) (B : ℝ) : Prop where
  cont : Continuous w
  le : ∀ u, ‖w u‖ ≤ B * (1 + ‖u‖)

/-- The coefficients of a noise term. -/
noncomputable def aw (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (w : D.H → D.H) (j : ι) (k : ℕ)
    (ω : Ω) : ℝ := inner ℝ (w (uu Φ q h W k ω)) (Φ.G (uu Φ q h W k ω) j)

open Classical in
/-- The coefficients of one step only. -/
noncomputable def aone (a : ι → ℕ → Ω → ℝ) (k₀ : ℕ) (j : ι) (k : ℕ) (ω : Ω) : ℝ := if k = k₀ then a j k ω else 0

theorem trm_aone_ne {a : ι → ℕ → Ω → ℝ} {F : Finset ι} {τ : ℝ≥0} {k₀ k : ℕ} (hk : k ≠ k₀) (t : ℝ≥0) (ω : Ω) :
    trm W (aone a k₀) F τ k t ω = 0 :=
  Finset.sum_eq_zero fun j _ => by simp only [aone]; rw [if_neg hk, zero_mul]

theorem elN_aone {a : ι → ℕ → Ω → ℝ} {F : Finset ι} {τ : ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    elN W (aone a (idx τ t)) F τ t ω = trm W a F τ (idx τ t) t ω := by
  rw [elN, Finset.sum_eq_single (idx τ t)]
  · exact Finset.sum_congr rfl fun j _ => by simp [aone]
  · intro k _ hk; exact trm_aone_ne hk t ω
  · intro hk; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hk

/-- The fourth powers of the oscillations of the integral inside the steps, summed over the steps. -/
noncomputable def OS (a : ι → ℕ → Ω → ℝ) (q : Par ι) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (nst q T), absSup (elN W (aone a k) q.F q.τ) (fun _ => T) ω ^ 4

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H) {w : D.H → D.H} {B : ℝ} (hw : Lin w B)
include hW

omit [IsProbabilityMeasure P] in
theorem aw_known (hw : Continuous w) (j : ι) (k : ℕ) : StronglyMeasurable[ℱ (gt q.τ k)] (aw Φ q h W w j k) :=
  known hW Φ (q := q) h (β := fun u => inner ℝ (w u) (Φ.G u j)) (hw.inner (cont_G Φ j)) k

include hq in
theorem aw_memLp (hw : Lin w B) (j : ι) (k : ℕ) : MemLp (aw Φ q h W w j k) 4 P :=
  quad_memLp hW Φ hq h (β := fun u => inner ℝ (w u) (Φ.G u j)) (hw.cont.inner (cont_G Φ j)) (inner_G_le Φ hw.le j) k

include hq in
/-- Uniform second moments of the brackets. -/
theorem aw_sq (hw : Lin w B) (T : ℝ≥0) {k : ℕ} (hk : k ≤ nst q T) :
    ∫⁻ ω, (∑ j ∈ q.F, ‖aw Φ q h W w j k ω‖ₑ ^ 2) ^ 2 ∂P ≤ ENNReal.ofReal (2 * B ^ 2 * cA Φ) ^ 2 * C1 Φ h T := by
  have hA := cA_nonneg Φ
  have h1 : ∀ ω, ∑ j ∈ q.F, ‖aw Φ q h W w j k ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * B ^ 2 * cA Φ) * ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ^ 2 := by
    intro ω
    set u := uu Φ q h W k ω with hu
    refine (sum_inner_sq_le Φ q.F (w u) u).trans ?_
    rw [← ENNReal.ofReal_pow (en1_nonneg _ _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 + ‖u‖ ^ 2 ≤ en1 q (zz Φ q h W k ω) := one_le_en1 q _
    have h2 : ‖w u‖ ^ 2 ≤ 2 * B ^ 2 * en1 q (zz Φ q h W k ω) := by
      calc _ ≤ (B * (1 + ‖u‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw.le u) 2
        _ = B ^ 2 * (1 + ‖u‖) ^ 2 := by ring
        _ ≤ B ^ 2 * (2 * (1 + ‖u‖ ^ 2)) := by gcongr; nlinarith [sq_nonneg (1 - ‖u‖)]
        _ ≤ B ^ 2 * (2 * en1 q (zz Φ q h W k ω)) := by gcongr
        _ = _ := by ring
    calc _ ≤ (2 * B ^ 2 * en1 q (zz Φ q h W k ω)) * (cA Φ * en1 q (zz Φ q h W k ω)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hA) (by positivity)
            (mul_nonneg (by positivity) (en1_nonneg _ _))
      _ = _ := by ring
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * B ^ 2 * cA Φ) ^ 2 * ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ^ 4 ∂P := by
        refine lintegral_mono fun ω => (pow_le_pow_left₀ zero_le (h1 ω) 2).trans (le_of_eq ?_)
        ring
    _ = _ := lintegral_const_mul' _ _ (by finiteness)
    _ ≤ _ := mul_le_mul_right (en1_moment hW Φ hq h T hk) _

/-! ### Oscillations -/

include hq in
/-- **The oscillation inside the steps.** -/
theorem osc_bound (hw : Lin w B) (T : ℝ≥0) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, ‖trm W (aw Φ q h W w) q.F q.τ (idx q.τ t) t ω‖ₑ ^ 4 ≤ OS (aw Φ q h W w) q W T ω) ∧
    AEMeasurable (OS (aw Φ q h W w) q W T) P ∧
    ∫⁻ ω, OS (aw Φ q h W w) q W T ω ∂P
      ≤ 2 ^ 16 * ((T + 1 : ℝ≥0) * q.τ * (ENNReal.ofReal (2 * B ^ 2 * cA Φ) ^ 2 * C1 Φ h T)) := by
  classical
  have hm : ∀ k₀ j k, StronglyMeasurable[ℱ (gt q.τ k)] (aone (aw Φ q h W w) k₀ j k) := fun k₀ j k => by
    by_cases hk : k = k₀
    · have e : aone (aw Φ q h W w) k₀ j k = aw Φ q h W w j k := funext fun ω => by simp only [aone]; rw [if_pos hk]
      rw [e]; exact aw_known hW Φ h hw.cont j k
    · have e : aone (aw Φ q h W w) k₀ j k = 0 := funext fun ω => by simp only [aone]; rw [if_neg hk]; rfl
      rw [e]; exact stronglyMeasurable_zero
  have hL : ∀ k₀ j k, MemLp (aone (aw Φ q h W w) k₀ j k) 4 P := fun k₀ j k => by
    by_cases hk : k = k₀
    · have e : aone (aw Φ q h W w) k₀ j k = aw Φ q h W w j k := funext fun ω => by simp only [aone]; rw [if_pos hk]
      rw [e]; exact aw_memLp hW Φ hq h hw j k
    · have e : aone (aw Φ q h W w) k₀ j k = 0 := funext fun ω => by simp only [aone]; rw [if_neg hk]; rfl
      rw [e]; exact MemLp.zero
  have hmax : ∀ k₀ < nst q T, AEMeasurable (absSup (elN W (aone (aw Φ q h W w) k₀) q.F q.τ) fun _ => T) P ∧
      ∫⁻ ω, absSup (elN W (aone (aw Φ q h W w) k₀) q.F q.τ) (fun _ => T) ω ^ 4 ∂P
        ≤ 2 ^ 16 * ((q.τ : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (2 * B ^ 2 * cA Φ) ^ 2 * C1 Φ h T)) := by
    intro k₀ hk₀
    obtain ⟨f, hfp, hf⟩ := exists_integrand hW hq q.F (hm k₀)
    obtain ⟨h1, h2⟩ := elem_max hW q.hτ (hm k₀) (hL k₀) hfp hf T (le_nst q T)
    refine ⟨h1, h2.trans ?_⟩
    gcongr
    refine le_trans ?_ (mul_le_mul_right (aw_sq hW Φ hq h hw T hk₀.le) _)
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun ω => ?_
    rw [Finset.sum_eq_single k₀, mul_comm, mul_pow]
    · have e : ∀ j, aone (aw Φ q h W w) k₀ j k₀ ω = aw Φ q h W w j k₀ ω := fun j => by simp [aone]
      simp only [e]
      gcongr
      exact_mod_cast len_le k₀ T
    · intro k _ hk
      have e : ∀ j, aone (aw Φ q h W w) k₀ j k ω = 0 := fun j => by simp only [aone]; rw [if_neg hk]
      simp [e]
    · intro hk; exact absurd (Finset.mem_range.2 hk₀) hk
  refine ⟨?_, ?_, ?_⟩
  · have hc : ∀ᵐ ω ∂P, ∀ k₀, Continuous fun t => elN W (aone (aw Φ q h W w) k₀) q.F q.τ t ω :=
      ae_all_iff.2 fun k₀ => elN_cont hW q.hτ
    filter_upwards [hc] with ω hω t ht
    have h1 := le_absSup (τ := fun _ => T) (hω (idx q.τ t)) ht
    rw [elN_aone] at h1
    refine (pow_le_pow_left₀ zero_le h1 4).trans ?_
    exact Finset.single_le_sum (f := fun k => absSup (elN W (aone (aw Φ q h W w) k) q.F q.τ) (fun _ => T) ω ^ 4)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le (idx_mono q.hτ ht)))
  · exact Finset.aemeasurable_fun_sum _ fun k hk => (hmax k (Finset.mem_range.1 hk)).1.pow_const 4
  · have e : ∫⁻ ω, OS (aw Φ q h W w) q W T ω ∂P
        = ∑ k ∈ Finset.range (nst q T), ∫⁻ ω, absSup (elN W (aone (aw Φ q h W w) k) q.F q.τ) (fun _ => T) ω ^ 4 ∂P :=
      lintegral_finsetSum' _ fun k hk => (hmax k (Finset.mem_range.1 hk)).1.pow_const 4
    rw [e]
    refine (Finset.sum_le_sum fun k hk => (hmax k (Finset.mem_range.1 hk)).2).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ = 2 ^ 16 * (((nst q T : ℝ≥0∞) * q.τ) * q.τ * (ENNReal.ofReal (2 * B ^ 2 * cA Φ) ^ 2 * C1 Φ h T)) := by ring
      _ ≤ _ := by gcongr; exact nst_tau hq.le_one T

/-! ### Small coefficients -/

include hq in
/-- The energies with the full gradient, summed over the steps. -/
theorem sum_en2 (T : ℝ≥0) : ∀ᵐ ω ∂P,
    ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * en2 q (zz Φ q h W k ω)) ≤ (T + 3 : ℝ≥0) * YY Φ q h W T ω := by
  filter_upwards [YY_bound hW Φ hq h T] with ω hω
  set Y := YY Φ q h W T ω with hY
  have hτ := q.pos
  have hd : ∀ k, 0 ≤ q.τ * ds q (zz Φ q h W k ω) := fun k => mul_nonneg hτ.le (ds_nonneg _ _)
  have h1 : ∀ k < nst q T, ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ≤ Y := fun k hk =>
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hd (i + 1)))).trans (hω k hk)
  have h2 : ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * ds q (zz Φ q h W k ω)) ≤ 2 * Y := by
    rw [nst, Finset.sum_range_succ', two_mul]
    refine add_le_add ?_ ?_
    · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hd (i + 1)]
      exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (en1_nonneg _ _))).trans (hω (idx q.τ T) (Nat.lt_succ_self _))
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (h1 0 (Nat.succ_pos _))
      unfold en1; nlinarith [sq_nonneg ‖vel q (zz Φ q h W 0 ω)‖]
  have h3 : ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * en1 q (zz Φ q h W k ω)) ≤ (T + 1 : ℝ≥0) * Y := by
    calc _ ≤ ∑ _k ∈ Finset.range (nst q T), (q.τ : ℝ≥0∞) * Y := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_coe_nnreal]
          gcongr
          exact h1 k (Finset.mem_range.1 hk)
      _ = (nst q T : ℝ≥0∞) * q.τ * Y := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by gcongr; exact nst_tau hq.le_one T
  calc _ = ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * en1 q (zz Φ q h W k ω))
        + ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * ds q (zz Φ q h W k ω)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ENNReal.ofReal_add (mul_nonneg hτ.le (en1_nonneg _ _)) (hd k), en2, mul_add]
    _ ≤ (T + 1 : ℝ≥0) * Y + 2 * Y := add_le_add h3 h2
    _ = _ := by push_cast; ring

include hq in
/-- **The supremum of a noise term with small coefficients.** -/
theorem small_noise (hw : Lin w B) {ρ : ℝ} (hρ : ∀ z, ‖w (vel q z)‖ ^ 2 ≤ ρ * en2 q z) (T : ℝ≥0) :
    AEMeasurable (absSup (elN W (aw Φ q h W w) q.F q.τ) fun _ => T) P ∧
    ∫⁻ ω, absSup (elN W (aw Φ q h W w) q.F q.τ) (fun _ => T) ω ^ 4 ∂P
      ≤ 2 ^ 16 * (ENNReal.ofReal (ρ * cA Φ) ^ 2 * ((T + 3 : ℝ≥0) ^ 2 * CY Φ h T)) := by
  have hA := cA_nonneg Φ
  have hρ0 : 0 ≤ ρ := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 := hρ 0
    have h2 : 0 < en2 q (0 : D.H) := by
      have := one_le_en1 q (0 : D.H)
      have := ds_nonneg q (0 : D.H)
      unfold en2; nlinarith [sq_nonneg ‖vel q (0 : D.H)‖]
    nlinarith [sq_nonneg ‖w (vel q (0 : D.H))‖]
  obtain ⟨f, hfp, hf⟩ := exists_integrand hW hq q.F (aw_known hW Φ h hw.cont)
  obtain ⟨h1, h2⟩ := elem_max hW q.hτ (aw_known hW Φ h hw.cont) (aw_memLp hW Φ hq h hw) hfp hf T (le_nst q T)
  refine ⟨h1, h2.trans ?_⟩
  gcongr
  obtain ⟨mY, hY⟩ := YY_moment hW Φ hq h T
  have h3 : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range (nst q T), (∑ j ∈ q.F, ‖aw Φ q h W w j k ω‖ₑ ^ 2) * (len q.τ k T : ℝ≥0∞)) ^ 2
      ≤ ENNReal.ofReal (ρ * cA Φ) ^ 2 * ((T + 3 : ℝ≥0) ^ 2 * YY Φ q h W T ω ^ 4) := by
    filter_upwards [YY_bound hW Φ hq h T, sum_en2 hW Φ hq h T] with ω hω hs
    set Y := YY Φ q h W T ω with hYd
    have h4 : ∀ k < nst q T, (∑ j ∈ q.F, ‖aw Φ q h W w j k ω‖ₑ ^ 2) * (len q.τ k T : ℝ≥0∞)
        ≤ ENNReal.ofReal (ρ * cA Φ) * (Y * ENNReal.ofReal (q.τ * en2 q (zz Φ q h W k ω))) := by
      intro k hk
      set z := zz Φ q h W k ω with hz
      have e1 : ENNReal.ofReal (en1 q z) ≤ Y :=
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
          (Finset.sum_nonneg fun i _ => mul_nonneg q.pos.le (ds_nonneg _ _)))).trans (hω k hk)
      have h5 := sum_inner_sq_le Φ q.F (w (vel q z)) (vel q z)
      have h6 : ‖w (vel q z)‖ ^ 2 * (cA Φ * (1 + ‖vel q z‖ ^ 2)) ≤ (ρ * cA Φ) * (en1 q z * en2 q z) := by
        calc _ ≤ (ρ * en2 q z) * (cA Φ * en1 q z) :=
              mul_le_mul (hρ z) (mul_le_mul_of_nonneg_left (one_le_en1 q z) hA) (by positivity)
                (mul_nonneg hρ0 (en2_nonneg q z))
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal ((ρ * cA Φ) * (en1 q z * en2 q z)) * (q.τ : ℝ≥0∞) := by
            gcongr
            · exact h5.trans (ENNReal.ofReal_le_ofReal h6)
            · exact len_le k T
        _ = ENNReal.ofReal (ρ * cA Φ) * (ENNReal.ofReal (en1 q z) * ENNReal.ofReal (q.τ * en2 q z)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (en1_nonneg q z), ENNReal.ofReal_mul q.pos.le,
              ENNReal.ofReal_coe_nnreal]
            ring
        _ ≤ _ := by gcongr
    calc _ ≤ (∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (ρ * cA Φ) * (Y * ENNReal.ofReal (q.τ * en2 q (zz Φ q h W k ω)))) ^ 2 := by
          exact pow_le_pow_left₀ zero_le (Finset.sum_le_sum fun k hk => h4 k (Finset.mem_range.1 hk)) 2
      _ = (ENNReal.ofReal (ρ * cA Φ) * (Y * ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * en2 q (zz Φ q h W k ω)))) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (ENNReal.ofReal (ρ * cA Φ) * (Y * ((T + 3 : ℝ≥0) * Y))) ^ 2 := by gcongr
      _ = _ := by ring
  refine (lintegral_mono_ae h3).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
  gcongr

end

end NoFeller.Sch
