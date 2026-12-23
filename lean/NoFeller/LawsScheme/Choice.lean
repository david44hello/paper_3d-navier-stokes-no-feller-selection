-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.MeanB
import Mathlib

@[expose] public section

/-!
# The choice of the parameters

The level `n`, the cut-off `n + 1`, the first `n` noise directions, and a time step so small that it beats
every constant that depends on the level.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

/-- What the limit needs from the parameters. -/
structure SeqOk (Φ : Diffusion D ι) (h : D.H) (Q : ℕ → Par ι) : Prop where
  good : ∀ n, Good D (Q n)
  level : ∀ n, (Q n).n = n
  cut : ∀ n, (Q n).m = n + 1
  dirs : ∀ k, ∀ᶠ n in atTop, k ∈ (Q n).F
  step : ∀ T : ℝ≥0, Tendsto (fun n => ENNReal.ofReal √(Q n).τ * (1 + KK Φ (Q n) h T)) atTop (𝓝 0)
  start : Tendsto (fun n => ‖vel (Q n) (mollH D (Q n).n h) - h‖) atTop (𝓝 0)

/-- Finite sets that exhaust the directions. -/
theorem exists_dirs (ι : Type) [Countable ι] : ∃ F : ℕ → Finset ι, ∀ k, ∀ᶠ n in atTop, k ∈ F n := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have h1 : ∀ n, {i | f i < n}.Finite := fun n => (Set.finite_lt_nat n).preimage hf.injOn
  refine ⟨fun n => (h1 n).toFinset, fun k => ?_⟩
  filter_upwards [eventually_gt_atTop (f k)] with n hn
  exact (h1 n).mem_toFinset.2 hn

theorem tendsto_inv_succ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_mollH (x : D.H) : Tendsto (fun n => ‖mollH D n x - x‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖mollL D n x.1 - x.1‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_mollL x.1)
  exact h1

/-- **The parameters.** -/
theorem exists_seq [Countable ι] (Φ : Diffusion D ι) (h : D.H) : ∃ Q : ℕ → Par ι, SeqOk Φ h Q := by
  obtain ⟨F, hF⟩ := exists_dirs ι
  -- the parameters with an arbitrary time step
  let q : ℕ → {τ : ℝ≥0 // 0 < τ} → Par ι := fun n τ => ⟨n, n + 1, by positivity, F n, τ.1, τ.2⟩
  let one : {τ : ℝ≥0 // 0 < τ} := ⟨1, one_pos⟩
  let a : ℕ → ℝ := fun n => (KK Φ (q n one) h n).toReal + 2 * cK D (q n one) + √(cM D n * ‖h‖ ^ 2)
  have a1 : ∀ n, 0 ≤ (KK Φ (q n one) h n).toReal := fun n => ENNReal.toReal_nonneg
  have a2 : ∀ n, 0 ≤ cK D (q n one) := fun n => cK_nonneg D _
  have a3 : ∀ n, 0 ≤ √(cM D n * ‖h‖ ^ 2) := fun n => Real.sqrt_nonneg _
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) * (1 / (1 + a n))
  have ha : ∀ n, 0 < 1 + a n := fun n => by have := a1 n; have := a2 n; have := a3 n; simp only [a]; linarith
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have s0 : ∀ n, 0 < s n := fun n => mul_pos (one_div_pos.2 (hn n)) (one_div_pos.2 (ha n))
  have key : ∀ n x, 0 ≤ x → x ≤ 1 + a n → s n * x ≤ 1 / ((n : ℝ) + 1) := fun n x _ hx => by
    have h1 : 1 / (1 + a n) * x ≤ 1 := by rw [one_div_mul_eq_div]; exact (div_le_one (ha n)).2 hx
    calc _ = 1 / ((n : ℝ) + 1) * (1 / (1 + a n) * x) := by ring
      _ ≤ 1 / ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left h1 (one_div_pos.2 (hn n)).le
      _ = _ := mul_one _
  have inv1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => (div_le_one (hn n)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have s1 : ∀ n, s n ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have := key n 1 zero_le_one (by have := a1 n; have := a2 n; have := a3 n; simp only [a]; linarith)
    simpa using this
  have sK : ∀ n, s n * (KK Φ (q n one) h n).toReal ≤ 1 / ((n : ℝ) + 1) := fun n =>
    key n _ (a1 n) (by have := a2 n; have := a3 n; simp only [a]; linarith)
  have sc : ∀ n, s n * (2 * cK D (q n one)) ≤ 1 / ((n : ℝ) + 1) := fun n =>
    key n _ (by have := a2 n; linarith) (by have := a1 n; have := a3 n; simp only [a]; linarith)
  have sM : ∀ n, s n * √(cM D n * ‖h‖ ^ 2) ≤ 1 / ((n : ℝ) + 1) := fun n =>
    key n _ (a3 n) (by have := a1 n; have := a2 n; simp only [a]; linarith)
  let t : ℕ → {τ : ℝ≥0 // 0 < τ} := fun n => ⟨(s n).toNNReal ^ 2, pow_pos (Real.toNNReal_pos.2 (s0 n)) 2⟩
  have ht : ∀ n, ((q n (t n)).τ : ℝ) = s n ^ 2 := fun n => by
    change (((s n).toNNReal ^ 2 : ℝ≥0) : ℝ) = _
    push_cast; rw [Real.coe_toNNReal _ (s0 n).le]
  have hs : ∀ n, √((q n (t n)).τ : ℝ) = s n := fun n => by rw [ht, Real.sqrt_sq (s0 n).le]
  have z1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_inv_succ
    rwa [ENNReal.ofReal_zero] at this
  refine ⟨fun n => q n (t n), ⟨fun n => ⟨?_, ?_⟩, fun n => rfl, fun n => rfl, hF, fun T => ?_, ?_⟩⟩
  · -- the time step is small against the transport
    change 2 * ((q n (t n)).τ : ℝ) * cK D (q n one) ≤ 1
    rw [ht]
    have h1 := sc n
    have h2 := (s1 n).trans (inv1 n)
    calc _ = s n * (s n * (2 * cK D (q n one))) := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 (h1.trans (inv1 n)) (mul_nonneg (s0 n).le (by have := a2 n; linarith)) zero_le_one
      _ = 1 := one_mul 1
  · have h2 := (s1 n).trans (inv1 n)
    have h3 : ((q n (t n)).τ : ℝ) ≤ 1 := by rw [ht]; exact pow_le_one₀ (s0 n).le h2
    exact_mod_cast h3
  · -- the constants that depend on the level
    have h1 : ∀ᶠ n : ℕ in atTop, T ≤ n := by
      obtain ⟨m, hm⟩ := exists_nat_ge T
      filter_upwards [eventually_ge_atTop m] with n hn
      exact hm.trans (by exact_mod_cast hn)
    have z2 := z1.add z1
    rw [add_zero] at z2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [h1] with n hn
    rw [hs, mul_add, mul_one]
    refine add_le_add (ENNReal.ofReal_le_ofReal (s1 n)) ?_
    have h2 : KK Φ (q n (t n)) h T ≤ KK Φ (q n one) h n := KK_mono Φ (q n one) h hn
    calc _ ≤ ENNReal.ofReal (s n) * KK Φ (q n one) h n := by gcongr
      _ = ENNReal.ofReal (s n * (KK Φ (q n one) h n).toReal) := by
          rw [ENNReal.ofReal_mul (s0 n).le, ENNReal.ofReal_toReal (KK_lt Φ _ h n).ne]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (sK n)
  · -- the start
    have h2 := tendsto_mollH h
    have h3 := tendsto_inv_succ.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => norm_nonneg _) fun n => ?_
    refine (start_close (q n (t n)) h).trans (add_le_add ?_ le_rfl)
    rw [Real.sqrt_mul (NNReal.coe_nonneg _), hs]
    exact sM n

end NoFeller.Sch
