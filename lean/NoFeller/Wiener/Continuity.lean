-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A continuous modification from fourth moments

The case of Kolmogorov's continuity theorem that Brownian motion needs: a real process on `[0, ∞)`
with `E |X s - X t| ^ 4 ≤ M |s - t| ^ 2` has a modification with continuous paths. The proof is the
classical one on the dyadic grids: almost surely, the increments over the grid of width `2⁻ⁿ` are
eventually below `(7/8) ^ n` on each bounded interval, so the values at the grid points below `t`
converge, locally uniformly in `t`, and the limit is continuous.
-/

@[expose] public section

namespace NoFeller.Wiener

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- The point number `k` of the grid of width `2⁻ⁿ`. -/
noncomputable def gridPoint (n k : ℕ) : ℝ≥0 := k / 2 ^ n

/-- The value of `x` at the last point of the grid of width `2⁻ⁿ` that is not after `t`. -/
noncomputable def gridValue (x : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ := x (gridPoint n ⌊t * 2 ^ n⌋₊)

/-- All increments of `x` over the grid of width `2⁻ⁿ` in `[0, N]` are below `ρ ^ n`. -/
def SmallSteps (x : ℝ≥0 → ℝ) (ρ : ℝ) (N n : ℕ) : Prop :=
  ∀ k < N * 2 ^ n, |x (gridPoint n (k + 1)) - x (gridPoint n k)| < ρ ^ n

lemma gridPoint_succ_two_mul (n k : ℕ) : gridPoint (n + 1) (2 * k) = gridPoint n k := by
  rw [gridPoint, gridPoint, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ two_ne_zero]

lemma dist_gridPoint_succ_le (n k : ℕ) :
    dist (gridPoint n (k + 1)) (gridPoint n k) ≤ (2 ^ n)⁻¹ := by
  rw [NNReal.dist_eq, gridPoint, gridPoint]
  push_cast
  rw [← sub_div, add_sub_cancel_left, one_div, abs_of_nonneg (by positivity)]

lemma dist_gridPoint_floor_le (n : ℕ) (t : ℝ≥0) :
    dist (gridPoint n ⌊t * 2 ^ n⌋₊) t ≤ (2 ^ n)⁻¹ := by
  have h1 : ((⌊t * 2 ^ n⌋₊ : ℝ≥0) : ℝ) ≤ t * 2 ^ n := by
    exact_mod_cast Nat.floor_le (zero_le (a := t * 2 ^ n))
  have h2 : (t : ℝ) * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ≥0) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one (t * 2 ^ n)
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  rw [NNReal.dist_eq, gridPoint, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← one_div, ← add_div, le_div_iff₀ h3]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h3, add_mul, inv_mul_cancel₀ h3.ne']
    linarith

lemma floor_le_floor_add_one {n : ℕ} {s t : ℝ≥0} (h : dist s t < (2 ^ n)⁻¹) :
    ⌊s * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ n⌋₊ + 1 := by
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (s : ℝ) * 2 ^ n ≤ t * 2 ^ n + 1 := by
    rw [NNReal.dist_eq] at h
    have h5 := mul_lt_mul_of_pos_right (lt_of_abs_lt h) h3
    rw [inv_mul_cancel₀ h3.ne', sub_mul] at h5
    linarith
  rw [← Nat.floor_add_one zero_le]
  exact Nat.floor_mono (by exact_mod_cast h4)

lemma SmallSteps.abs_sub_le {x : ℝ≥0 → ℝ} {ρ : ℝ} {N n a b : ℕ} (h : SmallSteps x ρ N n)
    (h0 : 0 ≤ ρ) (ha : a < N * 2 ^ n) (hb : b < N * 2 ^ n) (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    |x (gridPoint n a) - x (gridPoint n b)| ≤ ρ ^ n := by
  obtain rfl | rfl | rfl : a = b ∨ a = b + 1 ∨ b = a + 1 := by omega
  · simpa using pow_nonneg h0 n
  · exact (h b hb).le
  · rw [abs_sub_comm]
    exact (h a ha).le

/-- If the increments of a path over the dyadic grids are eventually geometrically small on each
bounded interval, then its values on the grids converge to a continuous path. -/
lemma exists_continuous_limit {x : ℝ≥0 → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (h : ∀ N : ℕ, ∀ᶠ n in atTop, SmallSteps x ρ N n) :
    ∃ y : ℝ≥0 → ℝ, Continuous y ∧ ∀ t, Tendsto (fun n ↦ gridValue x n t) atTop (𝓝 (y t)) := by
  choose n₀ hn₀ using fun N ↦ eventually_atTop.1 (h N)
  have hfloor {N : ℕ} {t : ℝ≥0} (ht : t < N) (n : ℕ) : ⌊t * 2 ^ n⌋₊ < N * 2 ^ n := by
    rw [Nat.floor_lt zero_le]
    push_cast
    exact mul_lt_mul_of_pos_right ht (by positivity)
  -- from one grid to the next, the value moves by at most `ρ ^ n`
  have hsucc {N : ℕ} {t : ℝ≥0} (ht : t < N) {n : ℕ} (hn : n₀ N ≤ n) :
      dist (gridValue x n t) (gridValue x (n + 1) t) ≤ ρ ^ n := by
    have h2 : 2 * ⌊t * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      calc (2 : ℝ≥0) * ⌊t * 2 ^ n⌋₊ ≤ 2 * (t * 2 ^ n) := by gcongr; exact Nat.floor_le zero_le
        _ = t * 2 ^ (n + 1) := by ring
    have h3 : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * ⌊t * 2 ^ n⌋₊ + 2 := by
      rw [Nat.floor_lt zero_le]
      push_cast
      calc t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by ring
        _ < 2 * (⌊t * 2 ^ n⌋₊ + 1) :=
          mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) two_pos
        _ = 2 * ⌊t * 2 ^ n⌋₊ + 2 := by ring
    have h4 := hfloor ht (n + 1)
    rw [gridValue, gridValue, ← gridPoint_succ_two_mul, Real.dist_eq]
    exact ((hn₀ N (n + 1) (by omega)).abs_sub_le h0 (by omega) h4 (by omega) (by omega)).trans
      (pow_le_pow_of_le_one h0 h1.le n.le_succ)
  have hshift {N : ℕ} {t : ℝ≥0} (ht : t < N) {n : ℕ} (hn : n₀ N ≤ n) (m : ℕ) :
      dist (gridValue x (m + n) t) (gridValue x (m + 1 + n) t) ≤ ρ ^ n * ρ ^ m := by
    rw [← pow_add, add_comm n m, add_right_comm m 1 n]
    exact hsucc ht (by omega)
  have hconv (t : ℝ≥0) : ∃ a, Tendsto (fun n ↦ gridValue x n t) atTop (𝓝 a) := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric ρ (ρ ^ n₀ N) h1 (hshift hN le_rfl))
    exact ⟨a, (tendsto_add_atTop_iff_nat (n₀ N)).1 ha⟩
  choose y hy using hconv
  have hlim {N : ℕ} {t : ℝ≥0} (ht : t < N) {n : ℕ} (hn : n₀ N ≤ n) :
      dist (gridValue x n t) (y t) ≤ ρ ^ n / (1 - ρ) := by
    simpa using dist_le_of_le_geometric_of_tendsto₀ ρ (ρ ^ n) h1 (hshift ht hn)
      ((tendsto_add_atTop_iff_nat n).2 (hy t))
  refine ⟨y, continuous_iff_continuousAt.2 fun t ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_, hy⟩
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hsmall : Tendsto (fun n ↦ ρ ^ n * (2 / (1 - ρ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (2 / (1 - ρ) + 1)
  obtain ⟨n, hnε, hn⟩ :=
    ((hsmall.eventually_lt_const hε).and (eventually_ge_atTop (n₀ N))).exists
  have hpos : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
  filter_upwards [Iio_mem_nhds hN, Metric.ball_mem_nhds t hpos] with s hs hst
  have hmid : dist (gridValue x n s) (gridValue x n t) ≤ ρ ^ n :=
    (hn₀ N n hn).abs_sub_le h0 (hfloor hs n) (hfloor hN n) (floor_le_floor_add_one hst)
      (floor_le_floor_add_one (by rwa [dist_comm]))
  calc dist (y s) (y t)
      ≤ dist (y s) (gridValue x n s) + dist (gridValue x n s) (gridValue x n t)
          + dist (gridValue x n t) (y t) := dist_triangle4 _ _ _ _
    _ ≤ ρ ^ n / (1 - ρ) + ρ ^ n + ρ ^ n / (1 - ρ) :=
        add_le_add (add_le_add (by rw [dist_comm]; exact hlim hs hn) hmid) (hlim hN hn)
    _ = ρ ^ n * (2 / (1 - ρ) + 1) := by ring
    _ < ε := hnε

section Modification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {M : ℝ≥0}

/-- Markov's inequality for the increments, with the numbers that the grids need. -/
lemma measure_increment_le (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t, ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P ≤ M * (nndist s t : ℝ≥0∞) ^ 2)
    {n : ℕ} {s t : ℝ≥0} (hst : dist s t ≤ (2 ^ n)⁻¹) :
    P {ω | (7 / 8 : ℝ) ^ n ≤ |X s ω - X t ω|} ≤ ((M * (1024 / 2401) ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hst' : nndist s t ≤ (2 ^ n)⁻¹ := by exact_mod_cast hst
  have hr : (((7 / 8 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 4 ≠ 0 := by simp
  have hnum : ((2 ^ n)⁻¹ : ℝ≥0) ^ 2 / ((7 / 8) ^ n) ^ 4 = (1024 / 2401) ^ n := by
    rw [← inv_pow, pow_right_comm, pow_right_comm (7 / 8 : ℝ≥0), ← div_pow]
    norm_num
  calc P {ω | (7 / 8 : ℝ) ^ n ≤ |X s ω - X t ω|}
      ≤ P {ω | (((7 / 8 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 4 ≤ ‖X s ω - X t ω‖ₑ ^ 4} := by
        refine measure_mono fun ω hω ↦ ?_
        have hω' : (7 / 8 : ℝ≥0) ^ n ≤ ‖X s ω - X t ω‖₊ := by
          rw [← NNReal.coe_le_coe]
          simpa using hω
        exact pow_le_pow_left₀ zero_le (ENNReal.coe_le_coe.2 hω') 4
    _ ≤ (∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P) / (((7 / 8 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 4 :=
        meas_ge_le_lintegral_div (by have := hX s; have := hX t; fun_prop) hr (by finiteness)
    _ ≤ M * (((2 ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 2 / (((7 / 8 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 4 := by
        gcongr
        exact (hM s t).trans (by gcongr)
    _ = ((M * (((2 ^ n)⁻¹ : ℝ≥0) ^ 2 / ((7 / 8) ^ n) ^ 4) : ℝ≥0) : ℝ≥0∞) := by
        have h0 : (((7 / 8) ^ n) ^ 4 : ℝ≥0) ≠ 0 := by positivity
        rw [ENNReal.coe_mul, ENNReal.coe_div h0, mul_div_assoc]
        simp only [ENNReal.coe_pow]
    _ = ((M * (1024 / 2401) ^ n : ℝ≥0) : ℝ≥0∞) := by rw [hnum]

/-- Almost surely, the increments over the grids in `[0, N]` are eventually small. -/
lemma ae_eventually_smallSteps (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t, ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P ≤ M * (nndist s t : ℝ≥0∞) ^ 2) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, SmallSteps (X · ω) (7 / 8) N n := by
  let S (n : ℕ) : Set Ω := ⋃ k ∈ Finset.range (N * 2 ^ n),
    {ω | (7 / 8 : ℝ) ^ n ≤ |X (gridPoint n (k + 1)) ω - X (gridPoint n k) ω|}
  have hS (n : ℕ) : P (S n) ≤ ((M * N * (2048 / 2401) ^ n : ℝ≥0) : ℝ≥0∞) := by
    calc P (S n) ≤ ∑ k ∈ Finset.range (N * 2 ^ n), ((M * (1024 / 2401) ^ n : ℝ≥0) : ℝ≥0∞) :=
          (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
            measure_increment_le hX hM (dist_gridPoint_succ_le n k)
      _ = ((M * N * (2048 / 2401) ^ n : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofNNReal_finsetSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show (2048 / 2401 : ℝ≥0) = 2 * (1024 / 2401) by norm_num, mul_pow]
          congr 1
          push_cast
          ring
  have hsum : ∑' n, P (S n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hS)
    refine ENNReal.tsum_coe_ne_top_iff_summable.2 (Summable.mul_left _ ?_)
    exact NNReal.summable_geometric (by rw [div_lt_one (by norm_num)]; norm_num)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn k hk
  by_contra hcon
  exact hn (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) (not_lt.1 hcon))

/-- For each time `t`, almost surely the values on the grids converge to the value at `t`. -/
lemma ae_tendsto_gridValue (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t, ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P ≤ M * (nndist s t : ℝ≥0∞) ^ 2) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ gridValue (X · ω) n t) atTop (𝓝 (X t ω)) := by
  have hsum : ∑' n : ℕ,
      P {ω | (7 / 8 : ℝ) ^ n ≤ |X (gridPoint n ⌊t * 2 ^ n⌋₊) ω - X t ω|} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦
      measure_increment_le hX hM (dist_gridPoint_floor_le n t))
    refine ENNReal.tsum_coe_ne_top_iff_summable.2 (Summable.mul_left _ ?_)
    exact NNReal.summable_geometric (by rw [div_lt_one (by norm_num)]; norm_num)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [hω] with n hn using (not_le.1 hn).le

/-- **Kolmogorov's continuity theorem**, the case of fourth moments on `[0, ∞)`. -/
theorem exists_continuous_modification (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t, ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P ≤ M * (nndist s t : ℝ≥0∞) ^ 2) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, X t =ᵐ[P] Y t) ∧ ∀ ω, Continuous (Y · ω) := by
  have hpath (ω : Ω) : ∃ y : ℝ≥0 → ℝ, Continuous y ∧
      ((∀ N : ℕ, ∀ᶠ n in atTop, SmallSteps (X · ω) (7 / 8) N n) →
        ∀ t, Tendsto (fun n ↦ gridValue (X · ω) n t) atTop (𝓝 (y t))) := by
    by_cases h : ∀ N : ℕ, ∀ᶠ n in atTop, SmallSteps (X · ω) (7 / 8) N n
    · obtain ⟨y, hy, hlim⟩ := exists_continuous_limit (by norm_num) (by norm_num) h
      exact ⟨y, hy, fun _ ↦ hlim⟩
    · exact ⟨fun _ ↦ 0, continuous_const, fun h' ↦ absurd h' h⟩
  choose y hy hlim using hpath
  refine ⟨fun t ω ↦ y ω t, fun t ↦ ?_, hy⟩
  filter_upwards [ae_all_iff.2 (ae_eventually_smallSteps hX hM), ae_tendsto_gridValue hX hM t]
    with ω h1 h2 using tendsto_nhds_unique h2 (hlim ω h1 t)

end Modification

end NoFeller.Wiener
