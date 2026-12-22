-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
import Mathlib

@[expose] public section

/-!
# Rules for quantities that are small in probability, and powers of sums
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section small

variable {Ω : ℕ → Type} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, @Measure (Ω n) (m n)}
  {X Y : ∀ n, Ω n → ℝ≥0∞}

/-- A bound outside events of small probability. -/
theorem small_of_events (A : ∀ n, Set (Ω n)) (hA : Tendsto (fun n => P n (A n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ω ∉ A n → X n ω ≤ Y n ω) (hY : SmallInProb P Y) : SmallInProb P X := by
  intro δ hδ
  have h1 := (hY δ hδ).add hA
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  have h2 : ({ω | δ < X n ω} : Set (Ω n)) ≤ᵐ[P n] {ω | δ < Y n ω} ∪ A n := by
    filter_upwards [hn] with ω hω hx
    by_cases ha : ω ∈ A n
    · exact Or.inr ha
    · exact Or.inl (lt_of_lt_of_le (show δ < X n ω from hx) (hω ha))
  exact (measure_mono_ae h2).trans (measure_union_le _ _)

theorem small_mono (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), X n ω ≤ Y n ω) (hY : SmallInProb P Y) : SmallInProb P X :=
  small_of_events (fun _ => ∅) (by simp) (h.mono fun n hn => hn.mono fun ω hω _ => hω) hY

theorem small_add (hX : SmallInProb P X) (hY : SmallInProb P Y) : SmallInProb P fun n ω => X n ω + Y n ω := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have h1 := (hX _ hδ2).add (hY _ hδ2)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hcon
  have h2 := add_le_add hcon.1 hcon.2
  rw [ENNReal.add_halves] at h2
  exact absurd (show δ < X n ω + Y n ω from hω) (not_lt.2 h2)

theorem small_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (hX : SmallInProb P X) : SmallInProb P fun n ω => c * X n ω := by
  intro δ hδ
  rcases eq_or_ne c 0 with h0 | h0
  · simp [h0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (δ / c) (ENNReal.div_pos hδ.ne' hc)) (fun _ => zero_le) fun n => ?_
  refine measure_mono fun ω hω => ?_
  exact ENNReal.div_lt_of_lt_mul' hω

theorem small_of_mean (hm : ∀ n, AEMeasurable (X n) (P n)) (h : Tendsto (fun n => ∫⁻ ω, X n ω ∂(P n)) atTop (𝓝 0)) :
    SmallInProb P X := by
  intro δ hδ
  rcases eq_or_ne δ ⊤ with h0 | h0
  · simp [h0]
  have h1 := ENNReal.Tendsto.div_const h (b := δ) (Or.inr hδ.ne')
  rw [ENNReal.zero_div] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
  exact (measure_mono fun ω (hω : δ < X n ω) => hω.le).trans (meas_ge_le_lintegral_div (hm n) hδ.ne' h0)

theorem small_of_pow {k : ℕ} (hk : k ≠ 0) (h : SmallInProb P fun n ω => X n ω ^ k) : SmallInProb P X := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (δ ^ k) (ENNReal.pow_pos hδ k))
    (fun _ => zero_le) fun n => measure_mono fun ω (hω : δ < X n ω) => ?_
  exact (ENNReal.pow_lt_pow_left hk hω : δ ^ k < X n ω ^ k)

theorem small_det {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0)) : SmallInProb P fun n _ => c n := by
  intro δ hδ
  have h1 : ∀ᶠ n in atTop, c n < δ := hc.eventually_lt_const hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1] with n hn
  have : {ω : Ω n | δ < c n} = ∅ := by
    ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; exact hn.le
  rw [this, measure_empty]

end small

/-! ### Powers of sums -/

section pow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem sum_pow_le {J : Type*} (S : Finset J) (x : J → ℝ≥0∞) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ S, x i) ^ p ≤ (S.card : ℝ≥0∞) ^ (p - 1) * ∑ i ∈ S, x i ^ p := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow S x (p := p) (by exact_mod_cast hp)
  have e : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hp]; ring
  rw [e] at h
  simpa only [ENNReal.rpow_natCast] using h

/-- The moment of a sum with a uniform bound for the moments of the terms. -/
theorem lint_sum_pow {K p : ℕ} (hp : 1 ≤ p) {x : ℕ → Ω → ℝ≥0∞} (hx : ∀ k, AEMeasurable (x k) P) {B : ℝ≥0∞}
    (hB : ∀ k < K, ∫⁻ ω, x k ω ^ p ∂P ≤ B) :
    ∫⁻ ω, (∑ k ∈ Finset.range K, x k ω) ^ p ∂P ≤ (K : ℝ≥0∞) ^ p * B := by
  calc _ ≤ ∫⁻ ω, (K : ℝ≥0∞) ^ (p - 1) * ∑ k ∈ Finset.range K, x k ω ^ p ∂P := by
        refine lintegral_mono fun ω => ?_
        have := sum_pow_le (Finset.range K) (fun k => x k ω) hp
        rwa [Finset.card_range] at this
    _ = (K : ℝ≥0∞) ^ (p - 1) * ∑ k ∈ Finset.range K, ∫⁻ ω, x k ω ^ p ∂P := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum' _ fun k _ => (hx k).pow_const p]
    _ ≤ (K : ℝ≥0∞) ^ (p - 1) * ∑ _k ∈ Finset.range K, B := by
        gcongr with k hk
        exact hB k (Finset.mem_range.1 hk)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]

theorem add_pow_four (x y : ℝ≥0∞) : (x + y) ^ 4 ≤ 16 * (x ^ 4 + y ^ 4) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ 4 ≤ (y + y) ^ 4 := by gcongr
      _ = 16 * y ^ 4 := by rw [← two_mul, mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (x + y) ^ 4 ≤ (x + x) ^ 4 := by gcongr
      _ = 16 * x ^ 4 := by rw [← two_mul, mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact le_self_add

theorem le_one_add_pow (x : ℝ≥0∞) {p : ℕ} (hp : p ≠ 0) : x ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · exact h.trans le_self_add
  · exact (le_self_pow₀ h hp).trans le_add_self

theorem sq_le_one_add_four (x : ℝ≥0∞) : x ^ 2 ≤ 1 + x ^ 4 := by
  have := le_one_add_pow (x ^ 2) (p := 2) two_ne_zero
  rwa [← pow_mul] at this

theorem mul_sq_le (x y : ℝ≥0∞) : (x * y) ^ 2 ≤ x ^ 4 + y ^ 4 := by
  rcases le_total x y with h | h
  · calc (x * y) ^ 2 ≤ (y * y) ^ 2 := by gcongr
      _ = y ^ 4 := by ring
      _ ≤ _ := le_add_self
  · calc (x * y) ^ 2 ≤ (x * x) ^ 2 := by gcongr
      _ = x ^ 4 := by ring
      _ ≤ _ := le_self_add

end pow

end NoFeller.Sch
