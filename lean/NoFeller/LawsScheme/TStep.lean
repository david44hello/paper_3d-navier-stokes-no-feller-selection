-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Suitable
import Mathlib

@[expose] public section

/-!
# Time integrals of step functions

The grid times are `k τ`. A function of time that is constant on `[k τ, (k+1) τ)` has the integral
`∑ c_k ℓ_k(t)`, where `ℓ_k(t)` is the time that `[0, t]` spends in the step `k`.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The grid times. -/
noncomputable def gt (τ : ℝ≥0) (k : ℕ) : ℝ≥0 := k * τ

/-- The index of the step that contains `r`. -/
noncomputable def idx (τ r : ℝ≥0) : ℕ := ⌊r / τ⌋₊

/-- The time that `[0, t]` spends in the step `k`. -/
noncomputable def len (τ : ℝ≥0) (k : ℕ) (t : ℝ≥0) : ℝ≥0 := min t (gt τ (k + 1)) - min t (gt τ k)

variable {τ : ℝ≥0}

theorem gt_mono (τ : ℝ≥0) : Monotone (gt τ) := fun a b h => by
  unfold gt; gcongr

theorem gt_succ (τ : ℝ≥0) (k : ℕ) : gt τ (k + 1) = gt τ k + τ := by
  unfold gt; push_cast; ring

theorem gt_zero (τ : ℝ≥0) : gt τ 0 = 0 := by simp [gt]

theorem gt_idx_le (hτ : 0 < τ) (r : ℝ≥0) : gt τ (idx τ r) ≤ r := by
  have h := Nat.floor_le (zero_le (a := r / τ))
  unfold gt idx
  calc _ ≤ r / τ * τ := by gcongr
    _ = r := div_mul_cancel₀ r hτ.ne'

theorem lt_gt_idx (hτ : 0 < τ) (r : ℝ≥0) : r < gt τ (idx τ r + 1) := by
  have h := Nat.lt_floor_add_one (r / τ)
  unfold gt idx
  push_cast
  exact (div_lt_iff₀ hτ).1 h

theorem idx_eq (hτ : 0 < τ) {r : ℝ≥0} {k : ℕ} (h1 : gt τ k ≤ r) (h2 : r < gt τ (k + 1)) : idx τ r = k := by
  refine (Nat.floor_eq_iff zero_le).2 ⟨(le_div_iff₀ hτ).2 h1, (div_lt_iff₀ hτ).2 ?_⟩
  unfold gt at h2; push_cast at h2; exact h2

theorem idx_gt (hτ : 0 < τ) (k : ℕ) : idx τ (gt τ k) = k :=
  idx_eq hτ le_rfl (by rw [gt_succ]; exact lt_add_of_pos_right _ hτ)

theorem idx_mono (hτ : 0 < τ) {r s : ℝ≥0} (h : r ≤ s) : idx τ r ≤ idx τ s :=
  Nat.floor_le_floor (by gcongr)

theorem coe_len (k : ℕ) (t : ℝ≥0) : (len τ k t : ℝ) = (min t (gt τ (k + 1)) : ℝ≥0) - (min t (gt τ k) : ℝ≥0) :=
  NNReal.coe_sub (min_le_min_left _ (gt_mono τ k.le_succ))

theorem len_zero_of_le {k : ℕ} {t : ℝ≥0} (h : t ≤ gt τ k) : len τ k t = 0 := by
  rw [len, min_eq_left h, min_eq_left (h.trans (gt_mono τ k.le_succ)), tsub_self]

theorem len_of_ge {k : ℕ} {t : ℝ≥0} (h : gt τ (k + 1) ≤ t) : len τ k t = τ := by
  rw [len, min_eq_right h, min_eq_right ((gt_mono τ k.le_succ).trans h), gt_succ, add_tsub_cancel_left]

theorem len_le (k : ℕ) (t : ℝ≥0) : len τ k t ≤ τ := by
  rcases le_total t (gt τ k) with h | h
  · rw [len_zero_of_le h]; exact zero_le
  · rw [len, min_eq_right h, tsub_le_iff_left, ← gt_succ]; exact min_le_right _ _

theorem sum_len (K : ℕ) (t : ℝ≥0) : ∑ k ∈ Finset.range K, (len τ k t : ℝ) = (min t (gt τ K) : ℝ≥0) := by
  induction K with
  | zero => simp [gt_zero]
  | succ K ih => rw [Finset.sum_range_succ, ih, coe_len]; ring

/-- One step. -/
theorem ae_step (hτ : 0 < τ) (k : ℕ) (t : ℝ≥0) :
    ∀ᵐ r : ℝ ∂(volume.restrict (Ioc ((min t (gt τ k) : ℝ≥0) : ℝ) (min t (gt τ (k + 1)) : ℝ≥0))),
      0 < r.toNNReal ∧ idx τ r.toNNReal = k := by
  have h1 : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), r ≠ (gt τ (k + 1) : ℝ) := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with r hr hne
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (NNReal.coe_nonneg _) hr.1
  have hr1 : r ≤ t := hr.2.trans (NNReal.coe_le_coe.2 (min_le_left _ _))
  have hr2 : r ≤ gt τ (k + 1) := hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))
  have hr3 : (gt τ k : ℝ) < r := by
    rcases le_total t (gt τ k) with h | h
    · rw [min_eq_left h] at hr; exact absurd hr1 (not_le.2 hr.1)
    · rw [min_eq_right h] at hr; exact hr.1
  refine ⟨Real.toNNReal_pos.2 hr0, idx_eq hτ ?_ ?_⟩
  · exact NNReal.le_toNNReal_of_coe_le hr3.le
  · exact (Real.toNNReal_lt_iff_lt_coe hr0.le).2 (lt_of_le_of_ne hr2 hne)

/-- **The integral of a step function.** -/
theorem step_integral (hτ : 0 < τ) {G : ℝ≥0 → ℝ} {c : ℕ → ℝ} (hG : ∀ r, 0 < r → G r = c (idx τ r)) (t : ℝ≥0) (K : ℕ) :
    IntegrableOn (fun r : ℝ => G r.toNNReal) (Ioc (0 : ℝ) (min t (gt τ K) : ℝ≥0)) ∧
    ∫ r in Ioc (0 : ℝ) (min t (gt τ K) : ℝ≥0), G r.toNNReal = ∑ k ∈ Finset.range K, c k * len τ k t := by
  induction K with
  | zero => simp [gt_zero]
  | succ K ih =>
    have hle : ((min t (gt τ K) : ℝ≥0) : ℝ) ≤ (min t (gt τ (K + 1)) : ℝ≥0) :=
      NNReal.coe_le_coe.2 (min_le_min_left _ (gt_mono τ K.le_succ))
    have hu : Ioc (0 : ℝ) (min t (gt τ (K + 1)) : ℝ≥0) = Ioc (0 : ℝ) (min t (gt τ K) : ℝ≥0)
        ∪ Ioc ((min t (gt τ K) : ℝ≥0) : ℝ) (min t (gt τ (K + 1)) : ℝ≥0) :=
      (Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _) hle).symm
    have hae : (fun r : ℝ => G r.toNNReal) =ᵐ[volume.restrict (Ioc ((min t (gt τ K) : ℝ≥0) : ℝ)
        (min t (gt τ (K + 1)) : ℝ≥0))] fun _ => c K := by
      filter_upwards [ae_step hτ K t] with r hr
      rw [hG _ hr.1, hr.2]
    have hi : IntegrableOn (fun r : ℝ => G r.toNNReal) (Ioc ((min t (gt τ K) : ℝ≥0) : ℝ)
        (min t (gt τ (K + 1)) : ℝ≥0)) :=
      (integrable_congr hae).2 (integrableOn_const (by simp) (by simp))
    refine ⟨by rw [hu]; exact ih.1.union hi, ?_⟩
    rw [hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ih.1 hi, ih.2,
      Finset.sum_range_succ, integral_congr_ae hae]
    congr 1
    rw [setIntegral_const, coe_len, Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_comm]

theorem step_integrable (hτ : 0 < τ) {G : ℝ≥0 → ℝ} {c : ℕ → ℝ} (hG : ∀ r, 0 < r → G r = c (idx τ r)) (t : ℝ≥0) :
    IntegrableOn (fun r : ℝ => G r.toNNReal) (Ioc (0 : ℝ) t) := by
  have := (step_integral hτ hG t (idx τ t + 1)).1
  rwa [min_eq_left (lt_gt_idx hτ t).le] at this

theorem timeInt_eq_Ioc (t : ℝ≥0) (G : ℝ≥0 → ℝ) : timeInt t G = ∫ r in Ioc (0 : ℝ) t, G r.toNNReal :=
  integral_Icc_eq_integral_Ioc

theorem timeInt_step (hτ : 0 < τ) {G : ℝ≥0 → ℝ} {c : ℕ → ℝ} (hG : ∀ r, 0 < r → G r = c (idx τ r)) {t : ℝ≥0} {K : ℕ}
    (hK : t ≤ gt τ K) : timeInt t G = ∑ k ∈ Finset.range K, c k * len τ k t := by
  have := (step_integral hτ hG t K).2
  rw [min_eq_left hK] at this
  rw [timeInt_eq_Ioc, this]

theorem timeIntFrom_step (hτ : 0 < τ) {G : ℝ≥0 → ℝ} {c : ℕ → ℝ} (hG : ∀ r, 0 < r → G r = c (idx τ r)) {s t : ℝ≥0}
    (hst : s ≤ t) : timeIntFrom s t G = timeInt t G - timeInt s G := by
  have hu : Ioc (0 : ℝ) t = Ioc (0 : ℝ) s ∪ Ioc (s : ℝ) t :=
    (Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 hst)).symm
  have hi := step_integrable hτ hG t
  rw [timeInt_eq_Ioc, timeInt_eq_Ioc, timeIntFrom, hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (by rw [hu]; exact subset_union_left))
    (hi.mono_set (by rw [hu]; exact subset_union_right))]
  ring

/-- The same for functions with values in `[0, ∞]`. -/
theorem timeLInt_step (hτ : 0 < τ) {G : ℝ≥0 → ℝ≥0∞} {c : ℕ → ℝ≥0∞} (hG : ∀ r, 0 < r → G r = c (idx τ r)) {t : ℝ≥0}
    {K : ℕ} (hK : t ≤ gt τ K) : timeLInt t G = ∑ k ∈ Finset.range K, c k * len τ k t := by
  have key : ∀ K : ℕ, ∫⁻ r in Ioc (0 : ℝ) (min t (gt τ K) : ℝ≥0), G r.toNNReal
      = ∑ k ∈ Finset.range K, c k * len τ k t := by
    intro K
    induction K with
    | zero => simp [gt_zero]
    | succ K ih =>
      have hle : ((min t (gt τ K) : ℝ≥0) : ℝ) ≤ (min t (gt τ (K + 1)) : ℝ≥0) :=
        NNReal.coe_le_coe.2 (min_le_min_left _ (gt_mono τ K.le_succ))
      have hu : Ioc (0 : ℝ) (min t (gt τ (K + 1)) : ℝ≥0) = Ioc (0 : ℝ) (min t (gt τ K) : ℝ≥0)
          ∪ Ioc ((min t (gt τ K) : ℝ≥0) : ℝ) (min t (gt τ (K + 1)) : ℝ≥0) :=
        (Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _) hle).symm
      have hae : (fun r : ℝ => G r.toNNReal) =ᵐ[volume.restrict (Ioc ((min t (gt τ K) : ℝ≥0) : ℝ)
          (min t (gt τ (K + 1)) : ℝ≥0))] fun _ => c K := by
        filter_upwards [ae_step hτ K t] with r hr
        rw [hG _ hr.1, hr.2]
      rw [hu, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ih, Finset.sum_range_succ,
        lintegral_congr_ae hae, setLIntegral_const, Real.volume_Ioc, ← coe_len, ENNReal.ofReal_coe_nnreal]
  have := key K
  rw [min_eq_left hK] at this
  rw [timeLInt, setLIntegral_congr Ioc_ae_eq_Icc.symm, this]

end NoFeller.Sch
