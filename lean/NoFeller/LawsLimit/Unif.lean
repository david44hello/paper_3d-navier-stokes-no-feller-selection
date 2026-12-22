-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.LoebMart
public import NoFeller.LawsLimit.SqMake

@[expose] public section

/-!
# Uniform convergence of paths along the ultrafilter
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Loeb
open scoped ENNReal NNReal Topology

/-- Uniform convergence on bounded time intervals. -/
def UnifTo (U : Filter ℕ) (g : ℕ → ℝ≥0 → ℝ) (G : ℝ≥0 → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ t ≤ T, |g n t - G t| ≤ ε

theorem UnifTo.tendsto {U : Filter ℕ} {g : ℕ → ℝ≥0 → ℝ} {G : ℝ≥0 → ℝ} (h : UnifTo U g G) (t : ℝ≥0) :
    Tendsto (fun n => g n t) U (𝓝 (G t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h t (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq]
  linarith [hn t le_rfl]

theorem UnifTo.congr {U : Filter ℕ} {g g' : ℕ → ℝ≥0 → ℝ} {G : ℝ≥0 → ℝ} (h : UnifTo U g G)
    (he : ∀ᶠ n in U, ∀ t, g n t = g' n t) : UnifTo U g' G := fun T ε hε => by
  filter_upwards [h T ε hε, he] with n h1 h2 t ht
  rw [← h2 t]; exact h1 t ht

theorem UnifTo.add {U : Filter ℕ} {g g' : ℕ → ℝ≥0 → ℝ} {G G' : ℝ≥0 → ℝ} (h : UnifTo U g G)
    (h' : UnifTo U g' G') : UnifTo U (fun n t => g n t + g' n t) fun t => G t + G' t := fun T ε hε => by
  filter_upwards [h T (ε / 2) (by positivity), h' T (ε / 2) (by positivity)] with n h1 h2 t ht
  have h3 : g n t + g' n t - (G t + G' t) = (g n t - G t) + (g' n t - G' t) := by ring
  rw [h3]
  linarith [abs_add_le (g n t - G t) (g' n t - G' t), h1 t ht, h2 t ht]

/-- The oscillation on bounded time intervals is small uniformly along `U`. -/
def Equi (U : Filter ℕ) (g : ℕ → ℝ≥0 → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in U, ∀ s t, s ≤ t → t ≤ T → t ≤ s + δ →
    |g n t - g n s| ≤ ε

/-- A bounded sequence of numbers converges along an ultrafilter. -/
theorem exists_lim {U : Ultrafilter ℕ} {x : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in U, |x n| ≤ C) :
    ∃ a, Tendsto x U (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map x)
    (le_principal_iff.2 (h.mono fun n hn => abs_le.1 hn))
  exact ⟨a, ha⟩

theorem step_bound {g : ℝ≥0 → ℝ} {T δ : ℝ≥0}
    (h : ∀ s t, s ≤ t → t ≤ T → t ≤ s + δ → |g t - g s| ≤ 1) (k : ℕ) :
    ∀ t ≤ T, t ≤ k * δ → |g t - g 0| ≤ k := by
  induction k with
  | zero =>
    intro t _ ht
    have : t = 0 := le_antisymm (by simpa using ht) zero_le
    simp [this]
  | succ k ih =>
    intro t ht hk
    have h1 := ih (min t (k * δ)) ((min_le_left _ _).trans ht) (min_le_right _ _)
    have h2 := h (min t (k * δ)) t (min_le_left _ _) ht (by
      rcases le_total t (k * δ) with h | h
      · rw [min_eq_left h]; exact le_self_add
      · rw [min_eq_right h]; refine hk.trans (le_of_eq ?_); push_cast; ring)
    have h3 : g t - g 0 = (g t - g (min t (k * δ))) + (g (min t (k * δ)) - g 0) := by ring
    rw [h3]; push_cast
    linarith [abs_add_le (g t - g (min t (k * δ))) (g (min t (k * δ)) - g 0)]

/-- **Bounded equicontinuous paths converge uniformly along an ultrafilter.** -/
theorem exists_unifTo {U : Ultrafilter ℕ} {g : ℕ → ℝ≥0 → ℝ} (h0 : ∃ C, ∀ᶠ n in U, |g n 0| ≤ C)
    (h : Equi U g) : ∃ G : ℝ≥0 → ℝ, Continuous G ∧ UnifTo U g G := by
  obtain ⟨C, hC⟩ := h0
  have hlim : ∀ t, ∃ a, Tendsto (fun n => g n t) U (𝓝 a) := fun t => by
    obtain ⟨δ, hδ, h1⟩ := h t 1 one_pos
    obtain ⟨k, hk⟩ := exists_nat_ge (t / δ)
    refine exists_lim (C := C + k) ?_
    filter_upwards [hC, h1] with n h2 h3
    have h4 := step_bound h3 k t le_rfl (by rwa [div_le_iff₀ hδ] at hk)
    have h5 : g n t = g n 0 + (g n t - g n 0) := by ring
    rw [h5]
    linarith [abs_add_le (g n 0) (g n t - g n 0)]
  choose G hG using hlim
  have hosc : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ (∀ᶠ n in U, ∀ s t, s ≤ t → t ≤ T → t ≤ s + δ →
      |g n t - g n s| ≤ ε) ∧ ∀ s t, s ≤ t → t ≤ T → t ≤ s + δ → |G t - G s| ≤ ε := fun T ε hε => by
    obtain ⟨δ, hδ, h1⟩ := h T ε hε
    refine ⟨δ, hδ, h1, fun s t hst ht hts => ?_⟩
    exact le_of_tendsto ((hG t).sub (hG s)).abs (h1.mono fun n hn => hn s t hst ht hts)
  refine ⟨G, ?_, fun T ε hε => ?_⟩
  · rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, -, h2⟩ := hosc (s + 1) (ε / 2) (by positivity)
    refine ⟨min δ 1, lt_min (by exact_mod_cast hδ) one_pos, fun t ht => ?_⟩
    rw [NNReal.dist_eq, lt_min_iff, abs_lt, abs_lt] at ht
    rw [Real.dist_eq]
    rcases le_total s t with hst | hst
    · have := h2 s t hst (by rw [← NNReal.coe_le_coe]; push_cast; linarith [ht.2.2])
        (by rw [← NNReal.coe_le_coe]; push_cast; linarith [ht.1.2])
      linarith
    · have := h2 t s hst le_self_add (by rw [← NNReal.coe_le_coe]; push_cast; linarith [ht.1.1])
      rw [abs_sub_comm]; linarith
  · obtain ⟨δ, hδ, h1, h2⟩ := hosc T (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_ge (T / δ)
    have h3 : ∀ i ∈ Iic K, ∀ᶠ n in U, |g n (min (i * δ) T) - G (min (i * δ) T)| ≤ ε / 3 := fun i _ => by
      have := (Metric.tendsto_nhds.1 (hG (min (i * δ) T))) (ε / 3) (by positivity)
      exact this.mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le
    filter_upwards [h1, (eventually_all_finite (finite_Iic K)).2 h3] with n hn1 hn2 t ht
    set i := ⌊t / δ⌋₊ with hi
    have h4 : (i : ℝ≥0) * δ ≤ t := by
      rw [← le_div_iff₀ hδ]; exact Nat.floor_le zero_le
    have h5 : t ≤ i * δ + δ := by
      have h6 := (Nat.lt_floor_add_one (t / δ)).le
      rw [div_le_iff₀ hδ] at h6
      refine h6.trans (le_of_eq ?_); ring
    have h7 : i ≤ K := by
      have h8 : (i : ℝ≥0) ≤ K := (Nat.floor_le zero_le).trans ((div_le_div_of_nonneg_right ht zero_le).trans hK)
      exact_mod_cast h8
    have h9 := hn2 i h7
    rw [min_eq_left (h4.trans ht)] at h9
    have h10 := hn1 _ t h4 ht h5
    have h11 := h2 _ t h4 ht h5
    rw [abs_le] at *
    constructor <;> linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]

/-! ### Martingales -/

variable {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}
  {ℱn : ∀ n, Filtration ℝ≥0 (mn n)} {Y f : ∀ n, ℝ≥0 → Ωn n → ℝ}

/-- From the oscillation on a grid to the oscillation. -/
theorem osc_of_grid {g : ℝ≥0 → ℝ} {T δ : ℝ≥0} {J : ℕ} {ε : ℝ} (hδ : 0 < δ) (hJ : T < J * δ)
    (h : ∀ j < J, ∀ r ≤ δ, |g (j * δ + r) - g (j * δ)| ≤ ε) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    (hts : t ≤ s + δ) : |g t - g s| ≤ 3 * ε := by
  set i := ⌊s / δ⌋₊ with hi
  have h1 : (i : ℝ≥0) * δ ≤ s := by rw [← le_div_iff₀ hδ]; exact Nat.floor_le zero_le
  have h2 : s ≤ i * δ + δ := by
    have h6 := (Nat.lt_floor_add_one (s / δ)).le
    rw [div_le_iff₀ hδ] at h6
    refine h6.trans (le_of_eq ?_); ring
  have hin : ∀ {j : ℕ} {q : ℝ≥0}, (j : ℝ≥0) * δ ≤ q → q ≤ T → j < J := fun {j q} h3 h4 => by
    have h5 : (j : ℝ≥0) * δ < J * δ := (h3.trans h4).trans_lt hJ
    exact_mod_cast lt_of_mul_lt_mul_right h5 zero_le
  have hv : ∀ {j : ℕ} {q : ℝ≥0}, (j : ℝ≥0) * δ ≤ q → q ≤ j * δ + δ → q ≤ T → |g q - g (j * δ)| ≤ ε :=
    fun {j q} h3 h4 h5 => by
      have h6 := h j (hin h3 h5) (q - j * δ) (tsub_le_iff_left.2 h4)
      rwa [add_tsub_cancel_of_le h3] at h6
  have hs := hv h1 h2 (hst.trans ht)
  have hε : 0 ≤ ε := (abs_nonneg _).trans hs
  rcases le_total t (i * δ + δ) with h3 | h3
  · have h4 := hv (h1.trans hst) h3 ht
    rw [abs_le] at *
    constructor <;> linarith [hs.1, hs.2, h4.1, h4.2]
  · have h5 : ((i + 1 : ℕ) : ℝ≥0) * δ = i * δ + δ := by push_cast; ring
    have h6 := hv (j := i + 1) (by rw [h5]; exact h3) (by rw [h5]; refine hts.trans ?_; gcongr) ht
    have h7 := h i (hin h1 (hst.trans ht)) δ le_rfl
    rw [h5] at h6
    rw [abs_le] at *
    constructor <;> linarith [hs.1, hs.2, h6.1, h6.2, h7.1, h7.2]

/-- **Martingales with uniformly bounded fourth moments converge uniformly on bounded time intervals.** -/
theorem exists_unif (L : IsLoeb U Pn P) (h : ∀ n, Sq (ℱn n) (Pn n) (Y n) (f n))
    (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (f n r ω) ^ 2) ∂Pn n ≤ C) :
    ∃ M : ℝ≥0 → Om Ωn → ℝ, ∀ᵐ ω ∂P, (Continuous fun t => M t ω) ∧
      UnifTo U (fun n t => Y n t (ω n)) fun t => M t ω := by
  have hPn := L.probn
  have hP := L.prob
  -- the oscillation on a grid
  have h1 : ∀ T m : ℕ, ∀ᵐ ω ∂P, ∃ J : ℕ, ∀ᶠ n in U, ∀ j < J + 1, ∀ r ≤ ((T : ℝ≥0) + 1) / (J + 1),
      |Y n (j * (((T : ℝ≥0) + 1) / (J + 1)) + r) (ω n) - Y n (j * (((T : ℝ≥0) + 1) / (J + 1))) (ω n)|
        ≤ ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
    intro T m
    obtain ⟨C, hC⟩ := hK (T + 1)
    set ε : ℝ≥0 := 1 / ((m : ℝ≥0) + 1) with hεd
    have hε : 0 < ε := by positivity
    set D : ℕ → ∀ n, Set (Ωn n) := fun J n => {ω | ∃ j < J + 1, ∃ r ≤ ((T : ℝ≥0) + 1) / (J + 1),
      (ε : ℝ) < |Y n (j * (((T : ℝ≥0) + 1) / (J + 1)) + r) ω - Y n (j * (((T : ℝ≥0) + 1) / (J + 1))) ω|} with hD
    have h2 : ∀ J, P (box U (D J)) ≤ 4096 * (((((T : ℝ≥0) + 1) / (J + 1) : ℝ≥0) : ℝ≥0∞) * C) / (ε : ℝ≥0∞) ^ 4 := by
      intro J
      refine L.measure_box_le (Eventually.of_forall fun n => ?_)
      refine ((h n).osc (((T : ℝ≥0) + 1) / (J + 1)) (J + 1) hε).trans ?_
      have h3 : ((J + 1 : ℕ) : ℝ≥0) * (((T : ℝ≥0) + 1) / (J + 1)) = T + 1 := by
        push_cast; field_simp
      rw [h3]
      gcongr
      exact hC n
    have h3 : Tendsto (fun J : ℕ => 4096 * (((((T : ℝ≥0) + 1) / (J + 1) : ℝ≥0) : ℝ≥0∞) * C) / (ε : ℝ≥0∞) ^ 4)
        atTop (𝓝 0) := by
      have h4 : Tendsto (fun J : ℕ => ((T : ℝ≥0) + 1) / (J + 1)) atTop (𝓝 0) := by
        have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul ((T : ℝ≥0) + 1)
        simpa [div_eq_mul_inv] using h5
      have h5 : Tendsto (fun J : ℕ => (((((T : ℝ≥0) + 1) / (J + 1) : ℝ≥0) : ℝ≥0∞))) atTop (𝓝 0) := by
        have h6 := ENNReal.tendsto_coe.2 h4
        rwa [ENNReal.coe_zero] at h6
      have h6 := ENNReal.Tendsto.mul_const h5 (b := (C : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
      have h7 := ENNReal.Tendsto.const_mul h6 (a := 4096) (Or.inr (by norm_num))
      have h8 := ENNReal.Tendsto.div_const h7 (b := (ε : ℝ≥0∞) ^ 4) (Or.inr (by simp [hε.ne']))
      simpa using h8
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' h3 fun J => le_trans (measure_mono fun ω hω => ?_) (h2 J)) zero_le'
    simp only [mem_ofPred_eq, not_exists] at hω
    refine (Ultrafilter.eventually_not.2 (hω J)).mono fun n hn => ?_
    push Not at hn
    exact hn
  have h2 : ∀ᵐ ω ∂P, ∀ᶠ n in U, Y n 0 (ω n) = 0 := L.ae_box (Eventually.of_forall fun n => (h n).zero)
  have h3 : ∀ᵐ ω ∂P, ∃ G : ℝ≥0 → ℝ, Continuous G ∧ UnifTo U (fun n t => Y n t (ω n)) G := by
    filter_upwards [ae_all_iff.2 fun T => ae_all_iff.2 (h1 T), h2] with ω hω h0
    refine exists_unifTo ⟨0, h0.mono fun n hn => by simp [hn]⟩ fun T ε hε => ?_
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    obtain ⟨J, hJ⟩ := hω T' m
    refine ⟨((T' : ℝ≥0) + 1) / (J + 1), by positivity, hJ.mono fun n hn s t hst ht hts => ?_⟩
    have h4 := osc_of_grid (g := fun t => Y n t (ω n)) (T := T) (δ := ((T' : ℝ≥0) + 1) / (J + 1)) (J := J + 1)
      (ε := ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ)) (by positivity) (by
        have h5 : ((J + 1 : ℕ) : ℝ≥0) * (((T' : ℝ≥0) + 1) / (J + 1)) = T' + 1 := by push_cast; field_simp
        rw [h5]; exact hT'.trans_lt (lt_add_one _)) hn hst ht hts
    refine h4.trans ?_
    push_cast
    linarith
  classical
  refine ⟨fun t ω => if hω : ∃ G : ℝ≥0 → ℝ, Continuous G ∧ UnifTo U (fun n t => Y n t (ω n)) G
    then hω.choose t else 0, ?_⟩
  filter_upwards [h3] with ω hω
  simp only [hω, ↓reduceDIte]
  exact hω.choose_spec

end NoFeller.Lim
