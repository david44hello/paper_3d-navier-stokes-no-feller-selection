-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.ElemIto
import Mathlib

@[expose] public section

/-!
# The quadratic noise

`∑_k ∑_{ij} c^{ij}_k (ΔWⁱ ΔWʲ - δ_ij τ)` with coefficients known at the time `k τ` is a martingale with
continuous paths, so its supremum in time is bounded in probability by its second moment, and the second
moment is the sum of the second moments of the steps.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Evt NoFeller.Exa
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ}

theorem mart_sum {J : Type} [IsFiniteMeasure P] {S : Finset J} {X : J → ℝ≥0 → Ω → ℝ} (h : ∀ j ∈ S, Martingale (X j) ℱ P) :
    Martingale (∑ j ∈ S, X j) ℱ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using martingale_zero ℝ ℱ P
  | insert b S hb ih =>
    rw [Finset.sum_insert hb]
    exact (h b (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eight_eight_four : ENNReal.HolderTriple 8 8 4 := ⟨by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num⟩

variable (W) (c : ι → ι → ℕ → Ω → ℝ) (F : Finset ι) (τ : ℝ≥0)

/-- The quadratic noise of the step `k`. -/
noncomputable def qt (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ p ∈ F ×ˢ F, c p.1 p.2 k ω
  * (bi W p.1 (gt τ k) (gt τ (k + 1)) t ω * bi W p.2 (gt τ k) (gt τ (k + 1)) t ω - dl p.1 p.2 (gt τ k) (gt τ (k + 1)) t)

/-- The quadratic noise of the first `K` steps. -/
noncomputable def QS (K : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ k ∈ Finset.range K, qt W c F τ k t ω

variable {W c F τ}

theorem qt_zero {k : ℕ} {t : ℝ≥0} (h : t ≤ gt τ k) (ω : Ω) : qt W c F τ k t ω = 0 :=
  Finset.sum_eq_zero fun p _ => by
    rw [bi_zero h (gt_mono τ k.le_succ), dl_zero h (gt_mono τ k.le_succ)]; ring

theorem qt_late {k : ℕ} {t : ℝ≥0} (h : gt τ (k + 1) ≤ t) (ω : Ω) : qt W c F τ k t ω = qt W c F τ k (gt τ (k + 1)) ω := by
  have h' := (gt_mono τ k.le_succ).trans h
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [bi, dl, min_eq_right h, min_eq_right h', min_self, min_eq_right (gt_mono τ k.le_succ)]

variable [IsProbabilityMeasure P]

theorem qt_term_memLp (hW : IsCylBrownian ℱ P W) (hc : ∀ i j k, MemLp (c i j k) 4 P) (i j : ι) (k : ℕ) (t : ℝ≥0) :
    MemLp (fun ω => c i j k ω * (bi W i (gt τ k) (gt τ (k + 1)) t ω * bi W j (gt τ k) (gt τ (k + 1)) t ω
      - dl i j (gt τ k) (gt τ (k + 1)) t)) 2 P := by
  haveI := four_two_two
  haveI := eight_eight_four
  have m2 : MemLp (fun ω => bi W i (gt τ k) (gt τ (k + 1)) t ω * bi W j (gt τ k) (gt τ (k + 1)) t ω) 4 P :=
    MemLp.mul (p := 8) (q := 8) (r := 4) (bi_memLp hW _ _ _ t (by simp : (8 : ℝ≥0∞) ≠ ⊤))
      (bi_memLp hW _ _ _ t (by simp : (8 : ℝ≥0∞) ≠ ⊤))
  exact MemLp.mul (p := 4) (q := 4) (r := 2) (hc i j k) (m2.sub (memLp_const _))

theorem qt_memLp (hW : IsCylBrownian ℱ P W) (hc : ∀ i j k, MemLp (c i j k) 4 P) (k : ℕ) (t : ℝ≥0) :
    MemLp (qt W c F τ k t) 2 P := memLp_finsetSum _ fun p _ => qt_term_memLp hW hc p.1 p.2 k t

theorem qt_mart (hW : IsCylBrownian ℱ P W) (hcm : ∀ i j k, StronglyMeasurable[ℱ (gt τ k)] (c i j k))
    (hc : ∀ i j k, MemLp (c i j k) 4 P) (k : ℕ) : Martingale (qt W c F τ k) ℱ P := by
  have hle := gt_mono τ k.le_succ
  have h1 : ∀ p ∈ F ×ˢ F, Martingale (fun t ω => c p.1 p.2 k ω
      * (bi W p.1 (gt τ k) (gt τ (k + 1)) t ω * bi W p.2 (gt τ k) (gt τ (k + 1)) t ω
        - dl p.1 p.2 (gt τ k) (gt τ (k + 1)) t)) ℱ P := fun p _ =>
    mart_mul (bi_mul_mart hW p.1 p.2 hle) (fun t h ω => by rw [bi_zero h hle, dl_zero h hle]; ring) (hcm p.1 p.2 k)
      fun t => (qt_term_memLp hW hc p.1 p.2 k t).integrable one_le_two
  have h2 := mart_sum h1
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
  funext t ω
  simp [qt, Finset.sum_apply]

theorem QS_mart (hW : IsCylBrownian ℱ P W) (hcm : ∀ i j k, StronglyMeasurable[ℱ (gt τ k)] (c i j k))
    (hc : ∀ i j k, MemLp (c i j k) 4 P) (K : ℕ) : Martingale (QS W c F τ K) ℱ P := by
  have h2 := mart_sum (S := Finset.range K) (X := qt W c F τ) fun k _ => qt_mart (F := F) hW hcm hc k
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
  funext t ω
  simp [QS, Finset.sum_apply]

theorem QS_memLp (hW : IsCylBrownian ℱ P W) (hc : ∀ i j k, MemLp (c i j k) 4 P) (K : ℕ) (t : ℝ≥0) :
    MemLp (QS W c F τ K t) 2 P := memLp_finsetSum _ fun k _ => qt_memLp hW hc k t

theorem QS_cont (hW : IsCylBrownian ℱ P W) (K : ℕ) : ∀ᵐ ω ∂P, Continuous fun t => QS W c F τ K t ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ j ∈ F, Continuous fun t => W j t ω :=
    (Finset.eventually_all F).2 fun j _ => brown_cont hW j
  filter_upwards [h1] with ω h
  refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun p hp => ?_
  have hb : ∀ j ∈ F, Continuous fun t => bi W j (gt τ k) (gt τ (k + 1)) t ω := fun j hj =>
    ((h j hj).comp (continuous_id.min continuous_const)).sub ((h j hj).comp (continuous_id.min continuous_const))
  have hd : Continuous fun t => dl p.1 p.2 (gt τ k) (gt τ (k + 1)) t := by
    unfold dl
    split
    · fun_prop
    · exact continuous_const
  have hp' := Finset.mem_product.1 hp
  exact continuous_const.mul (((hb p.1 hp'.1).mul (hb p.2 hp'.2)).sub hd)

theorem QS_at {K k : ℕ} (hk : k ≤ K) (ω : Ω) :
    QS W c F τ K (gt τ k) ω = ∑ l ∈ Finset.range k, qt W c F τ l (gt τ (l + 1)) ω := by
  rw [QS, ← Finset.sum_subset (Finset.range_mono hk) fun l _ hl =>
    qt_zero (gt_mono τ (not_lt.1 fun h => hl (Finset.mem_range.2 h))) ω]
  exact Finset.sum_congr rfl fun l hl => qt_late (gt_mono τ (Finset.mem_range.1 hl)) ω

/-- The second moment is the sum over the steps. -/
theorem QS_sq (hW : IsCylBrownian ℱ P W) (hcm : ∀ i j k, StronglyMeasurable[ℱ (gt τ k)] (c i j k))
    (hc : ∀ i j k, MemLp (c i j k) 4 P) {K : ℕ} {B : ℝ≥0∞}
    (hB : ∀ k < K, ∫⁻ ω, ‖qt W c F τ k (gt τ (k + 1)) ω‖ₑ ^ 2 ∂P ≤ B) {k : ℕ} (hk : k ≤ K) :
    ∫⁻ ω, ‖QS W c F τ K (gt τ k) ω‖ₑ ^ 2 ∂P ≤ k * B := by
  induction k with
  | zero => simp [QS_at (W := W) (c := c) (F := F) (τ := τ) (Nat.zero_le K)]
  | succ k ih =>
    have h1 := mart_incr (QS_mart (F := F) hW hcm hc K) (gt_mono τ k.le_succ) (QS_memLp hW hc K _) (QS_memLp hW hc K _)
    rw [← h1]
    have h2 : ∀ ω, QS W c F τ K (gt τ (k + 1)) ω - QS W c F τ K (gt τ k) ω = qt W c F τ k (gt τ (k + 1)) ω := fun ω => by
      rw [QS_at hk, QS_at ((Nat.le_succ k).trans hk), Finset.sum_range_succ, add_sub_cancel_left]
    simp only [h2]
    calc _ ≤ B + k * B := add_le_add (hB k hk) (ih ((Nat.le_succ k).trans hk))
      _ = _ := by push_cast; ring

/-- **The supremum over the grid times.** -/
theorem QS_sup (hW : IsCylBrownian ℱ P W) (hcm : ∀ i j k, StronglyMeasurable[ℱ (gt τ k)] (c i j k))
    (hc : ∀ i j k, MemLp (c i j k) 4 P) {K : ℕ} {B : ℝ≥0∞}
    (hB : ∀ k < K, ∫⁻ ω, ‖qt W c F τ k (gt τ (k + 1)) ω‖ₑ ^ 2 ∂P ≤ B) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ k ≤ K, l < (∑ i ∈ Finset.range k, qt W c F τ i (gt τ (i + 1)) ω) ^ 2} ≤ K * B / ENNReal.ofReal l := by
  have h1 := doob (J := Unit) {()} (Y := fun _ => QS W c F τ K) (fun _ => QS_mart (F := F) hW hcm hc K)
    ((QS_cont hW K).mono fun ω h _ => h) (gt τ K) hl
  simp only [Finset.sum_singleton] at h1
  refine le_trans (measure_mono ?_) (h1.trans (by gcongr; exact QS_sq hW hcm hc hB le_rfl))
  rintro ω ⟨k, hk, hω⟩
  exact ⟨gt τ k, gt_mono τ hk, by rw [QS_at hk]; exact hω⟩

end NoFeller.Sch
