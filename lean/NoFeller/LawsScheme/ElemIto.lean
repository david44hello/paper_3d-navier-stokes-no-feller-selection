-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.TStep
public import NoFeller.LawsExact.Nice
import Mathlib

@[expose] public section

/-!
# The Itô integral of a step integrand

The integrand is `a^j_k`, known at the time `k τ`, on the step `k`, for finitely many noise directions `j`.
The integral is a finite sum of the martingales `a^j_k (Wʲ(t ∧ (k+1)τ) - Wʲ(t ∧ kτ))`, and so are its products.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Evt NoFeller.Exa
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- **The key lemma.** A martingale that vanishes up to the time `u`, multiplied by a function of the past
at time `u`, is a martingale. -/
theorem mart_mul [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z ℱ P) {u : ℝ≥0}
    (h0 : ∀ t ≤ u, ∀ ω, Z t ω = 0) {c : Ω → ℝ} (hc : StronglyMeasurable[ℱ u] c)
    (hi : ∀ t, Integrable (fun ω => c ω * Z t ω) P) : Martingale (fun t ω => c ω * Z t ω) ℱ P := by
  have hz : ∀ t ≤ u, (fun ω => c ω * Z t ω) = 0 := fun t ht => funext fun ω => by rw [h0 t ht, mul_zero]; rfl
  have pull : ∀ {s t : ℝ≥0}, u ≤ s → s ≤ t → P[fun ω => c ω * Z t ω | ℱ s] =ᵐ[P] fun ω => c ω * Z s ω := by
    intro s t hus hst
    have h1 := condExp_mul_of_stronglyMeasurable_left (hc.mono (ℱ.mono hus)) (hi t) (hZ.integrable t)
    filter_upwards [h1, hZ.condExp_ae_eq hst] with ω a b
    refine a.trans ?_
    rw [Pi.mul_apply, b]
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · rcases le_total t u with h | h
    · change StronglyMeasurable[ℱ t] fun ω => c ω * Z t ω
      rw [hz t h]; exact stronglyMeasurable_zero
    · exact (hc.mono (ℱ.mono h)).mul (hZ.stronglyAdapted t)
  · change P[fun ω => c ω * Z t ω | ℱ s] =ᵐ[P] fun ω => c ω * Z s ω
    rcases le_total u s with h | h
    · exact pull h hst
    · rcases le_total t u with h' | h'
      · rw [hz t h', hz s h, condExp_zero]
      · rw [hz s h]
        have h1 : P[P[fun ω => c ω * Z t ω | ℱ u] | ℱ s] =ᵐ[P] P[fun ω => c ω * Z t ω | ℱ s] :=
          condExp_condExp_of_le (ℱ.mono h) (ℱ.le u)
        have h2 : P[fun ω => c ω * Z t ω | ℱ u] =ᵐ[P] 0 := by
          refine (pull le_rfl h').trans (ae_of_all _ fun ω => ?_)
          exact congrFun (hz u le_rfl) ω
        exact h1.symm.trans ((condExp_congr_ae h2).trans (by rw [condExp_zero]))

theorem two_ne : (2 : ℝ≥0∞) ≠ ⊤ := by simp

theorem four_ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp

/-! ### Increments between two times -/

/-- The increment of `Wʲ` between `u` and `v`, seen at time `t`. -/
def bi (W : ι → ℝ≥0 → Ω → ℝ) (j : ι) (u v t : ℝ≥0) (ω : Ω) : ℝ := W j (min t v) ω - W j (min t u) ω

theorem bi_zero {j : ι} {u v t : ℝ≥0} (h : t ≤ u) (huv : u ≤ v) (ω : Ω) : bi W j u v t ω = 0 := by
  rw [bi, min_eq_left h, min_eq_left (h.trans huv), sub_self]

theorem bi_mart [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (j : ι) (u v : ℝ≥0) :
    Martingale (bi W j u v) ℱ P := (mart_min (brown_mart hW j) v).sub (mart_min (brown_mart hW j) u)

theorem bi_memLp (hW : IsCylBrownian ℱ P W) (j : ι) (u v t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (bi W j u v t) p P := (brown_memLp hW j _ hp).sub (brown_memLp hW j _ hp)

open Classical in
/-- `δ_ij` times the length of the time in `[u, v]` up to `t`. -/
noncomputable def dl (i j : ι) (u v t : ℝ≥0) : ℝ := if i = j then ((min t v : ℝ≥0) : ℝ) - (min t u : ℝ≥0) else 0

theorem dl_zero {i j : ι} {u v t : ℝ≥0} (h : t ≤ u) (huv : u ≤ v) : dl i j u v t = 0 := by
  unfold dl
  rw [min_eq_left h, min_eq_left (h.trans huv), sub_self]; split <;> rfl

open Classical in
theorem brown_cross' [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (i j : ι) :
    Martingale (fun t ω => W i t ω * W j t ω - if i = j then (t : ℝ) else 0) ℱ P := by
  have h := brown_cross hW i j
  have e : (fun (t : ℝ≥0) (ω : Ω) => W i t ω * W j t ω - timeInt t fun _ => if i = j then (1 : ℝ) else 0)
      = fun t ω => W i t ω * W j t ω - if i = j then (t : ℝ) else 0 := by
    funext t ω
    rw [timeInt_const]
    split <;> simp
  rwa [e] at h

/-- The past value times an increment. -/
theorem past_mart [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (i j : ι) {u v : ℝ≥0} (huv : u ≤ v) :
    Martingale (fun t ω => W i u ω * bi W j u v t ω) ℱ P :=
  mart_mul (bi_mart hW j u v) (fun _ h ω => bi_zero h huv ω) (hW.adapted i u) fun t =>
    (brown_memLp hW i u two_ne).integrable_mul (bi_memLp hW j u v t two_ne)

/-- Products of increments over the same interval. -/
theorem bi_mul_mart [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (i j : ι) {u v : ℝ≥0} (huv : u ≤ v) :
    Martingale (fun t ω => bi W i u v t ω * bi W j u v t ω - dl i j u v t) ℱ P := by
  have h1 := (((mart_min (brown_cross' hW i j) v).sub (mart_min (brown_cross' hW i j) u)).sub
    (past_mart hW i j huv)).sub (past_mart hW j i huv)
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h1
  funext t ω
  simp only [Pi.sub_apply, bi, dl]
  rcases le_total t u with h | h
  · simp only [min_eq_left h, min_eq_left (h.trans huv)]
    split <;> ring
  · simp only [min_eq_right h]
    split <;> ring

/-- The increment times the whole motion. -/
theorem bi_brown_mart [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (i j : ι) {u v : ℝ≥0} (huv : u ≤ v) :
    Martingale (fun t ω => bi W j u v t ω * W i t ω - dl j i u v t) ℱ P := by
  -- after the time `v` the increment is frozen
  have hZ : Martingale (fun t ω => W i t ω - W i (min t v) ω) ℱ P := (brown_mart hW i).sub (mart_min (brown_mart hW i) v)
  have h1 : Martingale (fun t ω => bi W j u v v ω * (W i t ω - W i (min t v) ω)) ℱ P :=
    mart_mul hZ (fun t h ω => by rw [min_eq_left h, sub_self]) ((bi_mart hW j u v).stronglyAdapted v) fun t =>
      (bi_memLp hW j u v v two_ne).integrable_mul
        ((brown_memLp hW i t two_ne).sub (brown_memLp hW i _ two_ne))
  have h2 := (h1.add (bi_mul_mart hW j i huv)).add (past_mart hW i j huv)
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
  funext t ω
  simp only [Pi.add_apply, bi]
  rcases le_total t u with h | h
  · simp only [min_eq_left h, min_eq_left (h.trans huv)]; ring
  · rcases le_total t v with h' | h'
    · simp only [min_eq_right h, min_eq_left h', min_self]; ring
    · simp only [min_eq_right h, min_eq_right h', min_self, min_eq_right huv]; ring

/-! ### The integral -/

section elem

variable (W) (a : ι → ℕ → Ω → ℝ) (F : Finset ι) (τ : ℝ≥0)

/-- The part of the integral that belongs to the step `k`. -/
noncomputable def trm (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ j ∈ F, a j k ω * bi W j (gt τ k) (gt τ (k + 1)) t ω

/-- The integral. -/
noncomputable def elN (t : ℝ≥0) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (idx τ t + 1), trm W a F τ k t ω

/-- The sum of the first `K` steps. -/
noncomputable def elS (K : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ k ∈ Finset.range K, trm W a F τ k t ω

variable {W a F τ}

theorem trm_zero {k : ℕ} {t : ℝ≥0} (h : t ≤ gt τ k) (ω : Ω) : trm W a F τ k t ω = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [bi_zero h (gt_mono τ k.le_succ), mul_zero]

theorem elN_eq (hτ : 0 < τ) {t : ℝ≥0} {K : ℕ} (hK : t ≤ gt τ K) (ω : Ω) : elN W a F τ t ω = elS W a F τ K t ω := by
  have key : ∀ {m n : ℕ}, m ≤ n → t ≤ gt τ m → elS W a F τ n t ω = elS W a F τ m t ω := by
    intro m n hmn hm
    refine (Finset.sum_subset (Finset.range_mono hmn) fun k _ hk => ?_).symm
    exact trm_zero (hm.trans (gt_mono τ (not_lt.1 fun h => hk (Finset.mem_range.2 h)))) ω
  have h1 : t ≤ gt τ (idx τ t + 1) := (lt_gt_idx hτ t).le
  change elS W a F τ (idx τ t + 1) t ω = _
  rcases le_total K (idx τ t + 1) with h | h
  · exact key h hK
  · exact (key h h1).symm

variable [IsProbabilityMeasure P]

theorem trm_mart (hW : IsCylBrownian ℱ P W) (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) (k : ℕ) : Martingale (trm W a F τ k) ℱ P := by
  have h1 : ∀ j ∈ F, Martingale (fun t ω => a j k ω * bi W j (gt τ k) (gt τ (k + 1)) t ω) ℱ P := fun j _ =>
    mart_mul (bi_mart hW j _ _) (fun _ h ω => bi_zero h (gt_mono τ k.le_succ) ω) (ham j k) fun t =>
      ((ha j k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul (bi_memLp hW j _ _ t two_ne)
  have h2 := martingale_finsetSum h1
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
  funext t ω
  simp [trm, Finset.sum_apply]
where
  martingale_finsetSum {J : Type} {S : Finset J} {X : J → ℝ≥0 → Ω → ℝ} (h : ∀ j ∈ S, Martingale (X j) ℱ P) :
      Martingale (∑ j ∈ S, X j) ℱ P := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using martingale_zero ℝ ℱ P
    | insert b S hb ih =>
      rw [Finset.sum_insert hb]
      exact (h b (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem four_two_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num⟩

theorem trm_memLp (hW : IsCylBrownian ℱ P W) (ha : ∀ j k, MemLp (a j k) 4 P) (k : ℕ) (t : ℝ≥0) :
    MemLp (trm W a F τ k t) 2 P := by
  haveI := four_two_two
  refine memLp_finsetSum _ fun j _ => ?_
  exact MemLp.mul (p := 4) (q := 4) (r := 2) (ha j k) (bi_memLp hW j _ _ t four_ne)

/-- A process that agrees up to every time with a martingale is a martingale. -/
theorem mart_of_upto {X : ℝ≥0 → Ω → ℝ} (h : ∀ T, ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P ∧ ∀ t ≤ T, X t = M t) :
    Martingale X ℱ P := by
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · obtain ⟨M, hM, he⟩ := h t
    rw [he t le_rfl]; exact hM.stronglyAdapted t
  · obtain ⟨M, hM, he⟩ := h t
    rw [he t le_rfl, he s hst]; exact hM.condExp_ae_eq hst

/-- The bracket of one step. -/
theorem trm_sq_mart (hW : IsCylBrownian ℱ P W) (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) (k : ℕ) :
    Martingale (fun t ω => trm W a F τ k t ω ^ 2 - (∑ j ∈ F, a j k ω ^ 2) * len τ k t) ℱ P := by
  classical
  haveI := four_two_two
  have hle := gt_mono τ k.le_succ
  have h1 : ∀ p ∈ F ×ˢ F, Martingale (fun t ω => (a p.1 k ω * a p.2 k ω)
      * (bi W p.1 (gt τ k) (gt τ (k + 1)) t ω * bi W p.2 (gt τ k) (gt τ (k + 1)) t ω
        - dl p.1 p.2 (gt τ k) (gt τ (k + 1)) t)) ℱ P := fun p _ => by
    refine mart_mul (bi_mul_mart hW p.1 p.2 hle) (fun t h ω => ?_) ((ham p.1 k).mul (ham p.2 k)) fun t => ?_
    · rw [bi_zero h hle, dl_zero h hle]; ring
    · have m1 : MemLp (fun ω => a p.1 k ω * a p.2 k ω) 2 P := MemLp.mul (p := 4) (q := 4) (r := 2) (ha p.1 k) (ha p.2 k)
      have m2 : MemLp (fun ω => bi W p.1 (gt τ k) (gt τ (k + 1)) t ω * bi W p.2 (gt τ k) (gt τ (k + 1)) t ω) 2 P :=
        MemLp.mul (p := 4) (q := 4) (r := 2) (bi_memLp hW _ _ _ t four_ne) (bi_memLp hW _ _ _ t four_ne)
      exact m1.integrable_mul (m2.sub (memLp_const _))
  have h2 := trm_mart.martingale_finsetSum h1
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
  funext t ω
  have e1 : trm W a F τ k t ω ^ 2 = ∑ p ∈ F ×ˢ F, (a p.1 k ω * a p.2 k ω)
      * (bi W p.1 (gt τ k) (gt τ (k + 1)) t ω * bi W p.2 (gt τ k) (gt τ (k + 1)) t ω) := by
    rw [trm, sq, Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : (∑ j ∈ F, a j k ω ^ 2) * len τ k t = ∑ p ∈ F ×ˢ F, (a p.1 k ω * a p.2 k ω) * dl p.1 p.2 (gt τ k) (gt τ (k + 1)) t := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · simp only [dl, if_true]; rw [coe_len]; ring
    · intro j _ hj; simp only [dl]; rw [if_neg (Ne.symm hj), mul_zero]
    · intro h; exact absurd hi h
  rw [e1, e2, ← Finset.sum_sub_distrib, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Two different steps are orthogonal. -/
theorem trm_cross_mart (hW : IsCylBrownian ℱ P W) (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) {k l : ℕ} (hkl : k < l) :
    Martingale (fun t ω => trm W a F τ k t ω * trm W a F τ l t ω) ℱ P := by
  have h1 := mart_mul (trm_mart (F := F) hW ham ha l) (fun t h ω => trm_zero h ω)
    ((trm_mart (F := F) hW ham ha k).stronglyAdapted (gt τ l)) fun t =>
      (trm_memLp hW ha k _).integrable_mul (trm_memLp hW ha l t)
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h1
  funext t ω
  rcases le_total t (gt τ l) with h | h
  · rw [trm_zero h, mul_zero, mul_zero]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : gt τ (k + 1) ≤ gt τ l := gt_mono τ hkl
    have h3 : gt τ k ≤ gt τ l := gt_mono τ hkl.le
    simp only [bi, min_eq_right h2, min_eq_right h3, min_eq_right (h2.trans h), min_eq_right (h3.trans h)]

/-- The bracket of the sum of the first `K` steps. -/
theorem elS_sq_mart (hW : IsCylBrownian ℱ P W) (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) (K : ℕ) :
    Martingale (fun t ω => elS W a F τ K t ω ^ 2 - ∑ k ∈ Finset.range K, (∑ j ∈ F, a j k ω ^ 2) * len τ k t) ℱ P := by
  induction K with
  | zero =>
    refine (congrArg (fun X => Martingale X ℱ P) ?_).mp (martingale_zero ℝ ℱ P)
    funext t ω; simp [elS]
  | succ K ih =>
    have h1 : Martingale (fun t ω => elS W a F τ K t ω * trm W a F τ K t ω) ℱ P := by
      have h2 := trm_mart.martingale_finsetSum (S := Finset.range K)
        (X := fun k t ω => trm W a F τ k t ω * trm W a F τ K t ω)
        fun k hk => trm_cross_mart hW ham ha (Finset.mem_range.1 hk)
      refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
      funext t ω
      simp [elS, Finset.sum_mul]
    have h3 := (ih.add (trm_sq_mart (F := F) hW ham ha K)).add (h1.smul (2 : ℝ))
    refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h3
    funext t ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, elS, Finset.sum_range_succ]
    ring

open Classical in
theorem elS_brown_mart (hW : IsCylBrownian ℱ P W) (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) (i : ι) (K : ℕ) :
    Martingale (fun t ω => elS W a F τ K t ω * W i t ω
      - ∑ k ∈ Finset.range K, (if i ∈ F then a i k ω else 0) * len τ k t) ℱ P := by
  have hle := fun k : ℕ => gt_mono τ k.le_succ
  have h1 : ∀ p ∈ Finset.range K ×ˢ F, Martingale (fun t ω => a p.2 p.1 ω
      * (bi W p.2 (gt τ p.1) (gt τ (p.1 + 1)) t ω * W i t ω - dl p.2 i (gt τ p.1) (gt τ (p.1 + 1)) t)) ℱ P := by
    intro p _
    refine mart_mul (bi_brown_mart hW i p.2 (hle p.1)) (fun t h ω => ?_) (ham p.2 p.1) fun t => ?_
    · rw [bi_zero h (hle p.1), dl_zero h (hle p.1)]; ring
    · haveI := four_two_two
      have m2 : MemLp (fun ω => bi W p.2 (gt τ p.1) (gt τ (p.1 + 1)) t ω * W i t ω) 2 P :=
        MemLp.mul (p := 4) (q := 4) (r := 2) (bi_memLp hW _ _ _ t four_ne) (brown_memLp hW i t four_ne)
      exact ((ha p.2 p.1).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul (m2.sub (memLp_const _))
  have h2 := trm_mart.martingale_finsetSum h1
  refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
  funext t ω
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_product, elS, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (if i ∈ F then a i k ω else 0) * (len τ k t : ℝ) = ∑ j ∈ F, a j k ω * dl j i (gt τ k) (gt τ (k + 1)) t := by
    split
    · rename_i hi
      rw [Finset.sum_eq_single i]
      · simp only [dl, if_true]; rw [coe_len]
      · intro j _ hj; simp only [dl]; rw [if_neg hj, mul_zero]
      · intro h; exact absurd hi h
    · rename_i hi
      rw [zero_mul]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp only [dl]; rw [if_neg this, mul_zero]
  rw [e, trm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

open Classical in
/-- The integrand belongs to the coefficients `a`. -/
def IsStep (τ : ℝ≥0) (F : Finset ι) (a : ι → ℕ → Ω → ℝ) (f : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ r, 0 < r → ∀ j ω, f j r ω = if j ∈ F then a j (idx τ r) ω else 0

theorem elN_cont (hW : IsCylBrownian ℱ P W) (hτ : 0 < τ) : ∀ᵐ ω ∂P, Continuous fun t => elN W a F τ t ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ j ∈ F, Continuous fun t => W j t ω :=
    (Finset.eventually_all F).2 fun j _ => brown_cont hW j
  filter_upwards [h1] with ω h
  rw [continuous_iff_continuousAt]
  intro t
  have h2 : (fun t => elN W a F τ t ω) =ᶠ[𝓝 t] fun s => elS W a F τ (idx τ t + 1) s ω := by
    filter_upwards [Iio_mem_nhds (lt_gt_idx hτ t)] with s hs
    exact elN_eq hτ (le_of_lt hs) ω
  refine ContinuousAt.congr (Continuous.continuousAt ?_) h2.symm
  refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun j hj => ?_
  have := h j hj
  exact continuous_const.mul ((this.comp (continuous_id.min continuous_const)).sub
    (this.comp (continuous_id.min continuous_const)))

theorem step_cont (hτ : 0 < τ) {G : ℝ≥0 → ℝ} {c : ℕ → ℝ} (hG : ∀ r, 0 < r → G r = c (idx τ r)) :
    Continuous fun t => timeInt t G := by
  rw [continuous_iff_continuousAt]
  intro t
  have h2 : (fun t => timeInt t G) =ᶠ[𝓝 t] fun s => ∑ k ∈ Finset.range (idx τ t + 1), c k * len τ k s := by
    filter_upwards [Iio_mem_nhds (lt_gt_idx hτ t)] with s hs
    exact timeInt_step hτ hG (le_of_lt hs)
  refine ContinuousAt.congr (Continuous.continuousAt ?_) h2.symm
  refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
  simp only [coe_len]
  fun_prop

open Classical in
theorem sum_ind_sq (F : Finset ι) (x : ι → ℝ) : ∑' j, (if j ∈ F then x j else 0) ^ 2 = ∑ j ∈ F, x j ^ 2 := by
  rw [tsum_eq_sum (s := F) fun j hj => by rw [if_neg hj]; ring]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]

open Classical in
theorem sum_ind_enorm (F : Finset ι) (x : ι → ℝ) :
    ∑' j, ‖if j ∈ F then x j else 0‖ₑ ^ 2 = ∑ j ∈ F, ‖x j‖ₑ ^ 2 := by
  rw [tsum_eq_sum (s := F) fun j hj => by rw [if_neg hj]; simp]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]

theorem contLocalMart_of_mart {X : ℝ≥0 → Ω → ℝ} (h : Martingale X ℱ P) (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) :
    IsContLocalMart ℱ P X := ⟨hc, Locally.of_prop h⟩

/-- **The Itô integral of a step integrand.** -/
theorem elem_ito (hW : IsCylBrownian ℱ P W) (hτ : 0 < τ) (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) {f : ι → ℝ≥0 → Ω → ℝ} (hfp : ∀ j, IsProgressive ℱ (f j)) (hf : IsStep τ F a f) :
    IsItoIntegral ℱ P W f (elN W a F τ) := by
  classical
  have hcN := elN_cont (a := a) (F := F) hW hτ
  have hsq : ∀ ω r, 0 < r → ∑' j, f j r ω ^ 2 = ∑ j ∈ F, a j (idx τ r) ω ^ 2 := fun ω r hr => by
    simp only [hf r hr]; exact sum_ind_sq F fun j => a j (idx τ r) ω
  have top : ∀ T : ℝ≥0, T ≤ gt τ (idx τ T + 1) := fun T => (lt_gt_idx hτ T).le
  refine ⟨hfp, ae_of_all _ fun ω T => ?_, ae_of_all _ fun ω => ?_, ?_, fun i => ?_, ?_⟩
  · have h1 : ∀ r, 0 < r → ∑' j, ‖f j r ω‖ₑ ^ 2 = ∑ j ∈ F, ‖a j (idx τ r) ω‖ₑ ^ 2 := fun r hr => by
      simp only [hf r hr]; exact sum_ind_enorm F fun j => a j (idx τ r) ω
    rw [timeLInt_step hτ (c := fun k => ∑ j ∈ F, ‖a j k ω‖ₑ ^ 2) h1 (top T)]
    exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top (ENNReal.sum_lt_top.2 fun j _ => by finiteness)
      (by finiteness)
  · rw [elN_eq hτ (K := 0) (by rw [gt_zero])]; simp [elS]
  · refine contLocalMart_of_mart (mart_of_upto fun T => ⟨elS W a F τ (idx τ T + 1), ?_, fun t ht => ?_⟩) hcN
    · have h2 := trm_mart.martingale_finsetSum (S := Finset.range (idx τ T + 1)) (X := trm W a F τ)
        fun k _ => trm_mart hW ham ha k
      refine (congrArg (fun X => Martingale X ℱ P) ?_).mp h2
      funext t ω; simp [elS]
    · funext ω; exact elN_eq hτ (ht.trans (top T)) ω
  · have hi : ∀ ω r, 0 < r → f i r ω = if i ∈ F then a i (idx τ r) ω else 0 := fun ω r hr => hf r hr i ω
    refine contLocalMart_of_mart (mart_of_upto fun T => ⟨_, elS_brown_mart (F := F) hW ham ha i (idx τ T + 1), fun t ht => ?_⟩) ?_
    · funext ω
      rw [elN_eq hτ (ht.trans (top T)), timeInt_step hτ (c := fun k => if i ∈ F then a i k ω else 0) (hi ω)
        (ht.trans (top T))]
    · filter_upwards [hcN, brown_cont hW i] with ω h1 h2
      exact (h1.mul h2).sub (step_cont hτ (c := fun k => if i ∈ F then a i k ω else 0) (hi ω))
  · refine contLocalMart_of_mart (mart_of_upto fun T => ⟨_, elS_sq_mart (F := F) hW ham ha (idx τ T + 1), fun t ht => ?_⟩) ?_
    · funext ω
      rw [elN_eq hτ (ht.trans (top T)), timeInt_step hτ (c := fun k => ∑ j ∈ F, a j k ω ^ 2) (hsq ω)
        (ht.trans (top T))]
    · filter_upwards [hcN] with ω h1
      exact (h1.pow 2).sub (step_cont hτ (c := fun k => ∑ j ∈ F, a j k ω ^ 2) (hsq ω))

/-- **The maximal inequality for a step integrand.** -/
theorem elem_max [Countable ι] (hW : IsCylBrownian ℱ P W) (hτ : 0 < τ)
    (ham : ∀ j k, StronglyMeasurable[ℱ (gt τ k)] (a j k)) (ha : ∀ j k, MemLp (a j k) 4 P) {f : ι → ℝ≥0 → Ω → ℝ}
    (hfp : ∀ j, IsProgressive ℱ (f j)) (hf : IsStep τ F a f) (T : ℝ≥0) {K : ℕ} (hK : T ≤ gt τ K) :
    AEMeasurable (absSup (elN W a F τ) fun _ => T) P ∧
    ∫⁻ ω, absSup (elN W a F τ) (fun _ => T) ω ^ 4 ∂P
      ≤ 2 ^ 16 * ∫⁻ ω, (∑ k ∈ Finset.range K, (∑ j ∈ F, ‖a j k ω‖ₑ ^ 2) * len τ k T) ^ 2 ∂P := by
  classical
  have B := ito_brk (elem_ito hW hτ ham ha hfp hf)
  refine ⟨aemeas_absSup B (isOpt_const T) fun _ => le_rfl, ?_⟩
  refine (bdg_four B (isOpt_const T) fun _ => le_rfl).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun ω => ?_
  congr 1
  refine timeLInt_step hτ (c := fun k => ∑ j ∈ F, ‖a j k ω‖ₑ ^ 2) (fun r hr => ?_) hK
  simp only [dens, hf r hr]
  exact sum_ind_enorm F fun j => a j (idx τ r) ω

end elem

end NoFeller.Sch
