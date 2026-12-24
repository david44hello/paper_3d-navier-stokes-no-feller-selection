-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.PathEqCurve

@[expose] public section

/-!
# Integration by parts against a weakly continuous path, by Riemann sums

For a weakly continuous path `m` from zero and a differentiable curve `v` in a Hilbert space the sums
`∑ⱼ ⟨m(t ∧ sⱼ₊₁) - m(t ∧ sⱼ), v(sⱼ)⟩` tend to `⟨m(t), v(t)⟩ - ∫₀ᵗ ⟨m, v'⟩`.
-/

namespace NoFeller.Evt

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The grid point `j t₁ / (n + 1)`. -/
noncomputable def grid (t₁ : ℝ≥0) (n j : ℕ) : ℝ≥0 := j * (t₁ / (n + 1))

theorem grid_zero (t₁ : ℝ≥0) (n : ℕ) : grid t₁ n 0 = 0 := by simp [grid]

theorem grid_last (t₁ : ℝ≥0) (n : ℕ) : grid t₁ n (n + 1) = t₁ := by
  unfold grid
  push_cast
  field_simp

theorem grid_mono (t₁ : ℝ≥0) (n : ℕ) : Monotone (grid t₁ n) := fun i j hij => by
  unfold grid; gcongr

theorem grid_lt {t₁ : ℝ≥0} (h : 0 < t₁) {n j : ℕ} (hj : j ≤ n) : grid t₁ n j < t₁ := by
  have h0 : 0 < t₁ / ((n : ℝ≥0) + 1) := by positivity
  calc grid t₁ n j < grid t₁ n (n + 1) := by
        unfold grid
        refine mul_lt_mul_of_pos_right ?_ h0
        exact_mod_cast Nat.lt_succ_of_le hj
    _ = t₁ := grid_last t₁ n

/-- The next grid point, cut off at `t`. -/
noncomputable def next (t₁ t : ℝ≥0) (n : ℕ) (r : ℝ) : ℝ≥0 := min t (grid t₁ n ⌈r / (t₁ / (n + 1))⌉₊)

theorem next_eq {t₁ t : ℝ≥0} (h : 0 < t₁) {n j : ℕ} {r : ℝ}
    (hr : r ∈ Ioc ((min t (grid t₁ n j) : ℝ≥0) : ℝ) (min t (grid t₁ n (j + 1)) : ℝ≥0)) :
    next t₁ t n r = min t (grid t₁ n (j + 1)) := by
  have h0 : (0 : ℝ) < t₁ / (n + 1) := by have : (0 : ℝ) < t₁ := h; positivity
  have h1 : r ≤ t := hr.2.trans (by exact_mod_cast min_le_left _ _)
  have h2 : (grid t₁ n j : ℝ) < r := by
    rcases min_choice t (grid t₁ n j) with h3 | h3
    · have := hr.1; rw [h3] at this; exact absurd h1 (not_le.2 this)
    · have := hr.1; rwa [h3] at this
  have h4 : r ≤ (grid t₁ n (j + 1) : ℝ) := hr.2.trans (by exact_mod_cast min_le_right _ _)
  have h5 : ⌈r / (t₁ / (n + 1))⌉₊ = j + 1 := by
    rw [Nat.ceil_eq_iff (by simp)]
    constructor
    · rw [lt_div_iff₀ h0]
      simpa [grid] using h2
    · rw [div_le_iff₀ h0]
      simpa [grid] using h4
  rw [next, h5]

theorem next_tendsto {t₁ t : ℝ≥0} (h : 0 < t₁) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ t) :
    Tendsto (fun n => next t₁ t n r) atTop (𝓝 r.toNNReal) := by
  have h1 : Tendsto (fun n : ℕ => (t₁ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t₁ : ℝ)
    simpa [div_eq_mul_inv] using this
  have h2 : Tendsto (fun n => ((grid t₁ n ⌈r / (t₁ / (n + 1))⌉₊ : ℝ≥0) : ℝ)) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => r + (t₁ : ℝ) / ((n : ℝ) + 1)) (by simpa using h1.const_add r) (fun n => ?_) fun n => ?_
    all_goals
      have h0 : (0 : ℝ) < t₁ / (n + 1) := by have : (0 : ℝ) < t₁ := h; positivity
      simp only [grid, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
    · rw [← div_le_iff₀ h0]; exact Nat.le_ceil _
    · have h3 := (Nat.ceil_lt_add_one (show 0 ≤ r / ((t₁ : ℝ) / (n + 1)) by positivity)).le
      calc _ ≤ (r / ((t₁ : ℝ) / (n + 1)) + 1) * (t₁ / (n + 1)) := by gcongr
        _ = r + t₁ / (n + 1) := by field_simp
  have h3 : Tendsto (fun n => grid t₁ n ⌈r / (t₁ / (n + 1))⌉₊) atTop (𝓝 r.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal _ hr0]; exact h2
  have h4 := (tendsto_const_nhds (x := t)).min h3
  rwa [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr)] at h4

/-- A curve in `H` on `[0, t₁]` with a bounded weak derivative. -/
structure Curve (t₁ : ℝ≥0) (v v' : ℝ → H) (K : ℝ) : Prop where
  cont : ContinuousOn v (Icc 0 t₁)
  deriv : ∀ w : H, ∀ s ∈ Ioo (0 : ℝ) t₁, HasDerivAt (fun s => (inner ℝ w (v s) : ℝ)) (inner ℝ w (v' s)) s
  bound : ∀ s ∈ Ioo (0 : ℝ) t₁, ‖v' s‖ ≤ K

variable {t₁ : ℝ≥0} {v v' : ℝ → H} {K : ℝ}

theorem Curve.meas (V : Curve t₁ v v' K) (w : H) :
    AEStronglyMeasurable (fun s => (inner ℝ w (v' s) : ℝ)) (volume.restrict (Ioo (0 : ℝ) t₁)) := by
  refine (measurable_deriv fun s => (inner ℝ w (v s) : ℝ)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using (V.deriv w s hs).deriv

theorem Curve.pair_le (V : Curve t₁ v v' K) (w : H) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t₁) :
    ‖(inner ℝ w (v' s) : ℝ)‖ ≤ ‖w‖ * K :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (V.bound s hs) (norm_nonneg _))

theorem Curve.int (V : Curve t₁ v v' K) (w : H) {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ t₁) :
    IntervalIntegrable (fun s => (inner ℝ w (v' s) : ℝ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast hab)]
  have hsub : Ioo (a : ℝ) b ⊆ Ioo 0 t₁ := Ioo_subset_Ioo a.coe_nonneg (by exact_mod_cast hb)
  refine Integrable.of_bound ((V.meas w).mono_set hsub) (‖w‖ * K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using V.pair_le w (hsub hs)

theorem Curve.ftc (V : Curve t₁ v v' K) (w : H) {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ t₁) :
    ∫ s in (a : ℝ)..b, (inner ℝ w (v' s) : ℝ) = inner ℝ w (v b) - inner ℝ w (v a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => (inner ℝ w (v s) : ℝ))
    (by exact_mod_cast hab) ((continuousOn_const.inner V.cont).mono (Icc_subset_Icc a.coe_nonneg
      (by exact_mod_cast hb))) (fun s hs => V.deriv w s ?_) (V.int w hab hb)
  exact ⟨a.coe_nonneg.trans_lt hs.1, hs.2.trans_le (by exact_mod_cast hb)⟩

/-- The pairing with the step path. -/
theorem Curve.step (V : Curve t₁ v v' K) (ht₁ : 0 < t₁) (m : ℝ≥0 → H) {t : ℝ≥0} (ht : t ≤ t₁) (n j : ℕ) :
    IntervalIntegrable (fun r => (inner ℝ (m (next t₁ t n r)) (v' r) : ℝ)) volume
      (min t (grid t₁ n j) : ℝ≥0) (min t (grid t₁ n (j + 1)) : ℝ≥0) := by
  have h1 : min t (grid t₁ n j) ≤ min t (grid t₁ n (j + 1)) :=
    min_le_min le_rfl (grid_mono t₁ n (Nat.le_succ j))
  refine (V.int (m (min t (grid t₁ n (j + 1)))) h1 ((min_le_left _ _).trans ht)).congr ?_
  rw [uIoc_of_le (by exact_mod_cast h1)]
  intro r hr
  simp only
  rw [next_eq ht₁ hr]

theorem Curve.step_int (V : Curve t₁ v v' K) (ht₁ : 0 < t₁) (m : ℝ≥0 → H) {t : ℝ≥0} (ht : t ≤ t₁) (n : ℕ) :
    IntervalIntegrable (fun r => (inner ℝ (m (next t₁ t n r)) (v' r) : ℝ)) volume 0 t := by
  have h7 := IntervalIntegrable.trans_iterate (a := fun j => ((min t (grid t₁ n j) : ℝ≥0) : ℝ)) (n := n + 1)
    fun j _ => V.step ht₁ m ht n j
  simpa [grid_zero, grid_last, ht] using h7

/-- The pairing of a weakly continuous path with the derivative is integrable. -/
theorem Curve.pair_int (V : Curve t₁ v v' K) (ht₁ : 0 < t₁) {m : ℝ≥0 → H}
    (hm : ∀ w, Continuous fun t => (inner ℝ (m t) w : ℝ)) {C : ℝ} (hC : ∀ t ≤ t₁, ‖m t‖ ≤ C) :
    IntegrableOn (fun r : ℝ => (inner ℝ (m r.toNNReal) (v' r) : ℝ)) (Icc 0 t₁) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero_le)
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (V.bound (t₁ / 2) ⟨by positivity, by
    have : (0 : ℝ) < t₁ := ht₁
    linarith⟩)
  refine Integrable.of_bound (C := C * K) ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n r => (inner ℝ (m (next t₁ t₁ n r)) (v' r) : ℝ)) (fun n => ?_) ?_
    · exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le t₁.coe_nonneg).1
        (V.step_int ht₁ m le_rfl n))).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact ((hm (v' r)).tendsto _).comp (next_tendsto ht₁ hr.1.le hr.2.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine (V.pair_le _ hr).trans ?_
    gcongr
    exact hC _ (Real.toNNReal_le_iff_le_coe.2 hr.2.le)

/-- The integrated pairing is continuous in time. -/
theorem Curve.path_cont (V : Curve t₁ v v' K) (ht₁ : 0 < t₁) {m : ℝ≥0 → H}
    (hm : ∀ w, Continuous fun t => (inner ℝ (m t) w : ℝ)) {C : ℝ} (hC : ∀ t ≤ t₁, ‖m t‖ ≤ C) :
    ContinuousOn (fun t : ℝ≥0 => (inner ℝ (m t) (v t) : ℝ)
      - ∫ r in Icc (0 : ℝ) t, inner ℝ (m r.toNNReal) (v' r)) (Icc 0 t₁) := by
  have hmaps : MapsTo (fun t : ℝ≥0 => (t : ℝ)) (Icc 0 t₁) (Icc 0 t₁) := fun t ht =>
    ⟨t.coe_nonneg, by exact_mod_cast ht.2⟩
  refine ContinuousOn.sub (fun t₀ ht₀ => ?_) ?_
  · have hv := (V.cont.comp NNReal.continuous_coe.continuousOn hmaps) t₀ ht₀
    have h1 : Tendsto (fun t : ℝ≥0 => (inner ℝ (m t) (v t - v t₀) : ℝ)) (𝓝[Icc 0 t₁] t₀) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ≥0 => C * ‖v t - v t₀‖) (𝓝[Icc 0 t₁] t₀) (𝓝 0) := by
        have h3 : Tendsto (fun t : ℝ≥0 => v t - v t₀) (𝓝[Icc 0 t₁] t₀) (𝓝 (v t₀ - v t₀)) :=
          Tendsto.sub hv tendsto_const_nhds
        have h4 := h3.norm.const_mul C
        simpa using h4
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC t ht.2) (norm_nonneg _))
    have h5 : Tendsto (fun t : ℝ≥0 => (inner ℝ (m t) (v t₀) : ℝ)) (𝓝[Icc 0 t₁] t₀) (𝓝 (inner ℝ (m t₀) (v t₀))) :=
      ((hm (v t₀)).tendsto t₀).mono_left nhdsWithin_le_nhds
    have h6 := h1.add h5
    rw [zero_add] at h6
    refine h6.congr fun t => ?_
    rw [← inner_add_right, sub_add_cancel]
  · exact (intervalIntegral.continuousOn_primitive_Icc (V.pair_int ht₁ hm hC)).comp
      NNReal.continuous_coe.continuousOn hmaps

/-- **Riemann sums.** -/
theorem riemann_limit {m : ℝ≥0 → H} (hm : ∀ w, Continuous fun t => (inner ℝ (m t) w : ℝ)) (hm0 : m 0 = 0)
    (ht₁ : 0 < t₁) {C : ℝ} (hC : ∀ t ≤ t₁, ‖m t‖ ≤ C) (V : Curve t₁ v v' K) {t : ℝ≥0} (ht : t ≤ t₁) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (inner ℝ (m (min t (grid t₁ n (j + 1))))
        (v (grid t₁ n j)) - inner ℝ (m (min t (grid t₁ n j))) (v (grid t₁ n j)) : ℝ)) atTop
      (𝓝 (inner ℝ (m t) (v t) - ∫ r in Icc (0 : ℝ) t, inner ℝ (m r.toNNReal) (v' r))) := by
  have ht₁' : (0 : ℝ) < t₁ := ht₁
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero_le)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (V.bound (t₁ / 2) ⟨by positivity, by linarith⟩)
  -- the sum as an integral
  set a : ℕ → ℕ → ℝ≥0 := fun n j => min t (grid t₁ n j) with ha
  have ham : ∀ n j, a n j ≤ a n (j + 1) := fun n j => min_le_min le_rfl (grid_mono t₁ n (Nat.le_succ j))
  have hat : ∀ n j, a n j ≤ t₁ := fun n j => (min_le_left _ _).trans ht
  have hcongr : ∀ n j, ∀ r ∈ Ioc (a n j : ℝ) (a n (j + 1)),
      (inner ℝ (m (a n (j + 1))) (v' r) : ℝ) = inner ℝ (m (next t₁ t n r)) (v' r) := by
    intro n j r hr
    rw [next_eq ht₁ hr]
  have ha0 : ∀ n, a n 0 = 0 := fun n => by simp [ha, grid_zero]
  have han : ∀ n, a n (n + 1) = t := fun n => by simp [ha, grid_last, ht]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (inner ℝ (m (a n (j + 1))) (v (grid t₁ n j))
        - inner ℝ (m (a n j)) (v (grid t₁ n j)) : ℝ)
      = inner ℝ (m t) (v t) - ∫ r in (0 : ℝ)..t, inner ℝ (m (next t₁ t n r)) (v' r) := by
    intro n
    have h1 : ∀ j, (inner ℝ (m (a n (j + 1))) (v (grid t₁ n j)) - inner ℝ (m (a n j)) (v (grid t₁ n j)) : ℝ)
        = (inner ℝ (m (a n (j + 1))) (v (a n (j + 1))) - inner ℝ (m (a n j)) (v (a n j)))
          - ∫ r in (a n j : ℝ)..a n (j + 1), inner ℝ (m (next t₁ t n r)) (v' r) := by
      intro j
      have h2 : ∫ r in (a n j : ℝ)..a n (j + 1), (inner ℝ (m (next t₁ t n r)) (v' r) : ℝ)
          = inner ℝ (m (a n (j + 1))) (v (a n (j + 1))) - inner ℝ (m (a n (j + 1))) (v (a n j)) := by
        rw [← V.ftc _ (ham n j) (hat n (j + 1))]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => (hcongr n j r ?_).symm)
        rwa [uIoc_of_le (by exact_mod_cast ham n j)] at hr
      rw [h2]
      rcases le_total (grid t₁ n j) t with h3 | h3
      · have h4 : a n j = grid t₁ n j := min_eq_right h3
        rw [h4]; ring
      · have h4 : a n j = t := min_eq_left h3
        have h5 : a n (j + 1) = t := min_eq_left (h3.trans (grid_mono t₁ n (Nat.le_succ j)))
        rw [h4, h5]; ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j => (inner ℝ (m (a n j)) (v (a n j)) : ℝ)),
      intervalIntegral.sum_integral_adjacent_intervals fun j _ => V.step ht₁ m ht n j, ha0, han, hm0]
    simp [grid_zero, grid_last, ht]
  have h6 : ∫ r in Icc (0 : ℝ) t, (inner ℝ (m r.toNNReal) (v' r) : ℝ)
      = ∫ r in (0 : ℝ)..t, inner ℝ (m r.toNNReal) (v' r) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc]
  rw [h6]
  change Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (inner ℝ (m (a n (j + 1))) (v (grid t₁ n j))
        - inner ℝ (m (a n j)) (v (grid t₁ n j)) : ℝ)) atTop _
  simp only [hsum]
  refine tendsto_const_nhds.sub ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * K)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) (by simp) ?_
  · exact (intervalIntegrable_iff.1 (V.step_int ht₁ m ht n)).1
  · filter_upwards [(Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t)).symm.mem_iff] with r hr hr'
    rw [uIoc_of_le t.coe_nonneg] at hr'
    have h8 := hr.1 hr'
    refine (V.pair_le _ ⟨h8.1, h8.2.trans_le (by exact_mod_cast ht)⟩).trans ?_
    gcongr
    exact hC _ ((min_le_left _ _).trans ht)
  · refine ae_of_all _ fun r hr => ?_
    rw [uIoc_of_le t.coe_nonneg] at hr
    exact ((hm (v' r)).tendsto _).comp (next_tendsto ht₁ hr.1.le hr.2)

end NoFeller.Evt
