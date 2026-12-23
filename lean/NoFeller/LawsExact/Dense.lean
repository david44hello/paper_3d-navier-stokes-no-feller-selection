-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Simple

@[expose] public section

/-!
# Step integrands are dense, and the distance of two Itô integrals

The integrands are continuous functions of a weakly continuous path `u` in `H`. A projection `p` of finite rank makes
the path `p u` continuous in the norm, so the integrand at `p u` is a limit of its values at grid points.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

/-! ### Projections of finite rank -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem countable_basis [SecondCountableTopology H] {w : Set H} (b : HilbertBasis w ℝ H) : Countable w := by
  have h1 : Pairwise fun i j : w => 1 ≤ dist (b i) (b j) := by
    intro i j hij
    have h2 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w => Metric.ball (b i) (1 / 2)) (fun i j hij => ?_)
    (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact Metric.ball_disjoint_ball (by linarith [h1 hij])

/-- The projection on finitely many elements of an orthonormal basis. -/
noncomputable def proj {w : Set H} (b : HilbertBasis w ℝ H) (s : Finset w) (v : H) : H :=
  ∑ i ∈ s, (inner ℝ (b i) v : ℝ) • b i

theorem proj_norm {w : Set H} (b : HilbertBasis w ℝ H) (s : Finset w) (v : H) : ‖proj b s v‖ ≤ ‖v‖ := by
  have h1 : (inner ℝ (proj b s v) (proj b s v) : ℝ) = inner ℝ (proj b s v) v := by
    have h2 : ∀ x : H, (inner ℝ (proj b s v) x : ℝ) = ∑ i ∈ s, (inner ℝ (b i) v : ℝ) * inner ℝ (b i) x := fun x => by
      rw [proj, sum_inner]
      exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
    rw [h2, h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [proj, b.orthonormal.inner_right_sum _ hi]
  have h3 := real_inner_le_norm (proj b s v) v
  rw [← h1, real_inner_self_eq_norm_mul_norm] at h3
  by_contra h4
  have h5 : 0 < ‖proj b s v‖ := (norm_nonneg v).trans_lt (not_le.1 h4)
  nlinarith

theorem proj_cont {w : Set H} (b : HilbertBasis w ℝ H) (s : Finset w) : Continuous (proj b s) :=
  continuous_finsetSum _ fun i _ => (continuous_const.inner continuous_id).smul continuous_const

theorem proj_tendsto {w : Set H} (b : HilbertBasis w ℝ H) (v : H) :
    Tendsto (fun s => proj b s v) atTop (𝓝 v) := by
  have h := b.hasSum_repr v
  simp only [b.repr_apply_apply] at h
  exact h

theorem proj_path {X : Type*} [TopologicalSpace X] {w : Set H} (b : HilbertBasis w ℝ H) (s : Finset w) {u : X → H}
    (h : ∀ v, Continuous fun t => (inner ℝ (u t) v : ℝ)) : Continuous fun t => proj b s (u t) := by
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [real_inner_comm (u _) (b i)]
  exact (h (b i)).smul continuous_const

end Hilbert

/-- The cut-off of a number at the level `c`. -/
noncomputable def clip (c x : ℝ) : ℝ := max (-c) (min x c)

theorem clip_cont (c : ℝ) : Continuous (clip c) := continuous_const.max (continuous_id.min continuous_const)

theorem clip_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clip c x| ≤ c :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_abs_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clip c x| ≤ |x| := by
  refine abs_le.2 ⟨?_, max_le (by linarith [abs_nonneg x]) ((min_le_left _ _).trans (le_abs_self x))⟩
  rcases le_total x c with h | h
  · exact (neg_abs_le x).trans (le_max_of_le_right (by rw [min_eq_left h]))
  · exact (neg_nonpos.2 (abs_nonneg x)).trans (le_max_of_le_right (by rw [min_eq_right h]; exact hc))

theorem clip_eq {c x : ℝ} (h : |x| ≤ c) : clip c x = x := by
  rw [abs_le] at h
  rw [clip, min_eq_left h.2, max_eq_right h.1]

/-! ### Step functions along a grid -/

theorem exists_cell (t : ℕ → ℝ≥0) {n : ℕ} {r : ℝ} (h0 : (t 0 : ℝ) < r) (h1 : r ≤ t n) :
    ∃ l < n, r ∈ Ioc (t l : ℝ) (t (l + 1)) := by
  induction n with
  | zero => exact absurd h1 (not_le.2 h0)
  | succ n ih =>
    rcases le_or_gt r (t n) with h | h
    · obtain ⟨l, hl, hr⟩ := ih h
      exact ⟨l, hl.trans (Nat.lt_succ_self n), hr⟩
    · exact ⟨n, Nat.lt_succ_self n, h, h1⟩

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ} {f f' : ι → ℝ≥0 → Ω → ℝ} {Y Y' : ℝ≥0 → Ω → ℝ}

theorem stepH_at {t : ℕ → ℝ≥0} (hm : Monotone t) {g : ι → ℕ → Ω → ℝ} {n l : ℕ} (hl : l < n) {r : ℝ}
    (hr : r ∈ Ioc (t l : ℝ) (t (l + 1))) (k : ι) (ω : Ω) : stepH t g n k (r, ω) = g k l ω := by
  unfold stepH
  rw [Finset.sum_eq_single l]
  · simp [hr]
  · intro j _ hj
    rw [indicator_of_notMem, zero_mul]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hj with h | h
    · have h3 : (t (j + 1) : ℝ) ≤ t l := by exact_mod_cast hm h
      exact absurd hr.1 (not_lt.2 (h2.trans h3))
    · have h3 : (t (l + 1) : ℝ) ≤ t j := by exact_mod_cast hm h
      exact absurd (hr.2.trans h3) (not_le.2 h1)
  · exact fun h => absurd (Finset.mem_range.2 hl) h

theorem grid_step (T : ℝ≥0) (n l : ℕ) : (grid T n (l + 1) : ℝ) = grid T n l + T / (n + 1) := by
  simp only [grid]
  push_cast
  ring

/-- The step functions of a continuous path converge at positive times. -/
theorem stepH_tendsto {G : ℝ≥0 → Ω → ℝ} {ω : Ω} (hG : Continuous fun t => G t ω) {T : ℝ≥0} {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) T) (g : ℕ → ι → ℕ → Ω → ℝ) (k : ι) (hg : ∀ n l, g n k l ω = G (grid T n l) ω) :
    Tendsto (fun n => stepH (grid T n) (g n) (n + 1) k (r, ω)) atTop (𝓝 (G r.toNNReal ω)) := by
  choose l hl hlr using fun n : ℕ => exists_cell (grid T n) (n := n + 1) (r := r)
    (by rw [grid_zero]; exact hr.1) (by rw [grid_last]; exact hr.2)
  have h1 : ∀ n, stepH (grid T n) (g n) (n + 1) k (r, ω) = G (grid T n (l n)) ω := fun n => by
    rw [stepH_at (grid_mono T n) (hl n) (hlr n), hg]
  simp only [h1]
  have h2 : Tendsto (fun n => grid T n (l n)) atTop (𝓝 r.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal _ hr.1.le]
    have h3 : Tendsto (fun n : ℕ => r - (T : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
      have h5 : Tendsto (fun n : ℕ => (T : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using h4
      simpa using h5.const_sub r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_) fun n => (hlr n).1.le
    have h4 := (hlr n).2
    rw [grid_step] at h4
    linarith
  exact (hG.tendsto _).comp h2

/-! ### Approximation of the integrand -/

/-- The integrand is a limit of bounded step integrands. -/
def Appr (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (f : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ (K : Finset ι) (n : ℕ) (t : ℕ → ℝ≥0) (g : ι → ℕ → Ω → ℝ) (c : ℝ), StepData ℱ t g c ∧
    (∀ k ∉ K, ∀ l ω, g k l ω = 0) ∧ t n ≤ T ∧ ∫⁻ p, ∑' k, ‖onR f k p - stepH t g n k p‖ₑ ^ 2 ∂(tP P T) ≤ ε

theorem enorm_sub_sq (a b c : ℝ) : ‖a - c‖ₑ ^ 2 ≤ 2 * ‖a - b‖ₑ ^ 2 + 2 * ‖b - c‖ₑ ^ 2 := by
  have h1 : (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by nlinarith [sq_nonneg ((a - b) - (b - c))]
  have e : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by rw [enorm_sq, Real.norm_eq_abs, sq_abs]
  rw [e, e, e, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

theorem enorm_sq_tendsto {a : ℕ → ℝ} {x : ℝ} (h : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => ‖x - a n‖ₑ ^ 2) atTop (𝓝 0) := by
  have h4 := ((ENNReal.continuous_pow 2).tendsto _).comp (h.const_sub x).enorm
  simpa [Function.comp_def] using h4

/-- **The distance of two Itô integrals.** -/
theorem ito_dist [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (N : Nice ℱ P W f Y)
    (N' : Nice ℱ P W f' Y') {T : ℝ≥0} (hA : Appr ℱ P T f) :
    ∫⁻ ω, ‖Y T ω - Y' T ω‖ₑ ^ 2 ∂P ≤ 4 * ∫⁻ p, ∑' k, ‖onR f k p - onR f' k p‖ₑ ^ 2 ∂(tP P T) := by
  set X : ℝ≥0∞ := ∫⁻ p, ∑' k, ‖onR f k p - onR f' k p‖ₑ ^ 2 ∂(tP P T) with hX
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ≥0∞) < ε / 6 := ENNReal.div_pos (by exact_mod_cast hε.ne') (by simp)
  obtain ⟨K, n, t, g, c, hG, hK, hT, hle⟩ := hA (ε / 6) hε'
  have e1 := step_err hW N hG hK n hT
  have e2 := step_err hW N' hG hK n hT
  have hm : Measurable fun p => ∑' k, ‖onR f k p - onR f' k p‖ₑ ^ 2 :=
    meas_tsum_sq fun k => (onR_meas N.prog k).sub (onR_meas N'.prog k)
  have hm2 : Measurable fun p => ∑' k, ‖onR f k p - stepH t g n k p‖ₑ ^ 2 :=
    meas_tsum_sq fun k => (onR_meas N.prog k).sub (stepH_meas hG n k)
  have h2 : ∫⁻ p, ∑' k, ‖onR f' k p - stepH t g n k p‖ₑ ^ 2 ∂(tP P T) ≤ 2 * X + 2 * (ε / 6) := by
    calc _ ≤ ∫⁻ p, (2 * ∑' k, ‖onR f k p - onR f' k p‖ₑ ^ 2 + 2 * ∑' k, ‖onR f k p - stepH t g n k p‖ₑ ^ 2) ∂(tP P T) := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun k => ?_
          refine (enorm_sub_sq _ (onR f k p) _).trans ?_
          rw [enorm_sub_rev (onR f' k p)]
      _ = 2 * X + 2 * ∫⁻ p, ∑' k, ‖onR f k p - stepH t g n k p‖ₑ ^ 2 ∂(tP P T) := by
          rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul _ hm, lintegral_const_mul _ hm2]
      _ ≤ _ := by gcongr
  have hS : AEMeasurable (stepS W t g K n) P := (stepS_memLp hW hG n).aestronglyMeasurable.aemeasurable
  have hY : AEMeasurable (Y T) P := (N.memLp T).aestronglyMeasurable.aemeasurable
  calc ∫⁻ ω, ‖Y T ω - Y' T ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ‖Y T ω - stepS W t g K n ω‖ₑ ^ 2 + 2 * ‖Y' T ω - stepS W t g K n ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (enorm_sub_sq _ (stepS W t g K n ω) _).trans ?_
        rw [enorm_sub_rev (stepS W t g K n ω)]
    _ = 2 * ∫⁻ ω, ‖Y T ω - stepS W t g K n ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖Y' T ω - stepS W t g K n ω‖ₑ ^ 2 ∂P := by
        have hm3 : AEMeasurable (fun ω => 2 * ‖Y T ω - stepS W t g K n ω‖ₑ ^ 2) P :=
          ((hY.sub hS).enorm.pow_const 2).const_mul 2
        rw [lintegral_add_left' hm3, lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ ≤ 2 * (ε / 6) + 2 * (2 * X + 2 * (ε / 6)) := by
        rw [e1, e2]; gcongr
    _ = 4 * X + 6 * (ε / 6) := by ring
    _ = 4 * X + ε := by rw [ENNReal.mul_div_cancel (by simp) (by simp)]

/-! ### Continuous functions of a weakly continuous path -/

variable {D : Dom}

/-- A weakly continuous progressive path with fourth moments. -/
structure Path4 (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (u : ℝ≥0 → Ω → D.H) : Prop where
  prog : IsProgressive ℱ u
  weak : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ)
  eight : ∀ T : ℝ≥0, ∫⁻ p, ‖u p.1.toNNReal p.2‖ₑ ^ 8 ∂(tP P T) < ⊤

theorem Path4.meas {u : ℝ≥0 → Ω → D.H} (hu : Path4 ℱ P u) : Measurable fun p : ℝ × Ω => u p.1.toNNReal p.2 :=
  (prog_measurable hu.prog).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem Path4.four [IsProbabilityMeasure P] {u : ℝ≥0 → Ω → D.H} (hu : Path4 ℱ P u) (T : ℝ≥0) :
    ∫⁻ p, ‖u p.1.toNNReal p.2‖ₑ ^ 4 ∂(tP P T) < ⊤ := by
  have h1 : ∀ x : ℝ≥0∞, x ^ 4 ≤ 1 + x ^ 8 := fun x => by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  refine (lintegral_mono fun p => h1 _).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
  exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, hu.eight T⟩

/-- Continuous integrands of quadratic growth. -/
structure Quad (F : ι → D.H → ℝ) (c : ℝ≥0) : Prop where
  cont : ∀ k, Continuous (F k)
  growth : ∀ k v, |F k v| ≤ c * (1 + ‖v‖ ^ 2)

theorem prog_comp {u : ℝ≥0 → Ω → D.H} (hu : IsProgressive ℱ u) {β : D.H → ℝ} (hβ : Continuous β) :
    IsProgressive ℱ fun r ω => β (u r ω) := fun s => hβ.measurable.comp (hu s)

/-- **Density of step integrands.** -/
theorem appr_of_path [IsProbabilityMeasure P] {u : ℝ≥0 → Ω → D.H} (hu : Path4 ℱ P u) {F : ι → D.H → ℝ}
    {c₀ : ℝ≥0} (hF : Quad F c₀) (T : ℝ≥0) [Countable ι]
    (hsum : ∫⁻ p, ∑' k, ‖onR (fun k r ω => F k (u r ω)) k p‖ₑ ^ 2 ∂(tP P T) ≠ ⊤) :
    Appr ℱ P T fun k r ω => F k (u r ω) := by
  classical
  intro ε hε
  have hε0 := hε.ne'
  set f : ι → ℝ≥0 → Ω → ℝ := fun k r ω => F k (u r ω) with hf
  haveI := completeSpace_H D
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ D.H
  haveI := countable_basis b
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset w))
  have hum := hu.meas
  have hfp : ∀ k, IsProgressive ℱ (f k) := fun k => prog_comp hu.prog (hF.cont k)
  have hfm : ∀ k, Measurable (onR f k) := fun k => onR_meas hfp k
  -- the truncated integrand
  set β : ι → ℕ → D.H → ℝ := fun k m v => clip m (F k (proj b (s m) v)) with hβ
  have hβc : ∀ k m, Continuous (β k m) := fun k m => (clip_cont _).comp ((hF.cont k).comp (proj_cont b _))
  have hβl : ∀ k m v, |β k m v| ≤ m := fun k m v => clip_le m.cast_nonneg _
  have hae : ∀ᵐ p ∂(tP P T), (p.1 ∈ Ioc (0 : ℝ) T) ∧
      ∀ v : D.H, Continuous fun t => (inner ℝ (u t p.2) v : ℝ) := by
    have h1 : ∀ᵐ p ∂(tP P T), p.1 ∈ Ioc (0 : ℝ) T := by
      have h2 : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) T)), r ∈ Ioc (0 : ℝ) T := by
        rw [← restrict_Ioc_eq_restrict_Icc]
        exact ae_restrict_mem measurableSet_Ioc
      exact Measure.quasiMeasurePreserving_fst.ae h2
    have h3 : ∀ᵐ p ∂(tP P T), ∀ v : D.H, Continuous fun t => (inner ℝ (u t p.2) v : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae hu.weak
    filter_upwards [h1, h3] with p a1 a2 using ⟨a1, a2⟩
  -- first approximation
  have lim1 : ∀ k, Tendsto (fun m => ∫⁻ p, ‖onR f k p - β k m (u p.1.toNNReal p.2)‖ₑ ^ 2 ∂(tP P T)) atTop (𝓝 0) := by
    intro k
    have h := tendsto_lintegral_of_dominated_convergence (μ := tP P T)
      (F := fun m p => ‖onR f k p - β k m (u p.1.toNNReal p.2)‖ₑ ^ 2) (f := fun _ => 0)
      (fun p => 8 * (c₀ : ℝ≥0∞) ^ 2 * (1 + ‖u p.1.toNNReal p.2‖ₑ ^ 4))
      (fun m => ((hfm k).sub ((hβc k m).measurable.comp hum)).enorm.pow_const 2) (fun m => ae_of_all _ fun p => ?_) ?_
      (ae_of_all _ fun p => ?_)
    · simpa using h
    · set v := u p.1.toNNReal p.2 with hv
      have h1 : |F k v - β k m v| ≤ 2 * (c₀ * (1 + ‖v‖ ^ 2)) := by
        have h2 : |β k m v| ≤ c₀ * (1 + ‖v‖ ^ 2) := by
          refine (clip_abs_le m.cast_nonneg _).trans ((hF.growth k _).trans ?_)
          gcongr
          exact proj_norm b _ v
        refine (abs_sub _ _).trans ?_
        linarith [hF.growth k v]
      have h3 : (F k v - β k m v) ^ 2 ≤ 8 * (c₀ : ℝ) ^ 2 * (1 + ‖v‖ ^ 4) := by
        rw [← sq_abs]
        calc |F k v - β k m v| ^ 2 ≤ (2 * (c₀ * (1 + ‖v‖ ^ 2))) ^ 2 := by gcongr
          _ = 4 * (c₀ : ℝ) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 := by ring
          _ ≤ 4 * (c₀ : ℝ) ^ 2 * (2 * (1 + ‖v‖ ^ 4)) := by
              gcongr
              nlinarith [sq_nonneg (1 - ‖v‖ ^ 2)]
          _ = _ := by ring
      change ‖F k v - β k m v‖ₑ ^ 2 ≤ 8 * (c₀ : ℝ≥0∞) ^ 2 * (1 + ‖v‖ₑ ^ 4)
      rw [enorm_sq, Real.norm_eq_abs, sq_abs]
      refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm,
        ENNReal.ofReal_pow NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
      norm_num
    · rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left measurable_const]
      exact ENNReal.mul_ne_top (by finiteness) (ENNReal.add_ne_top.2 ⟨by simp, (hu.four T).ne⟩)
    · set v := u p.1.toNNReal p.2 with hv
      have h1 : Tendsto (fun m => F k (proj b (s m) v)) atTop (𝓝 (F k v)) :=
        ((hF.cont k).tendsto v).comp ((proj_tendsto b v).comp hs)
      have h2 : ∀ᶠ m : ℕ in atTop, β k m v = F k (proj b (s m) v) := by
        obtain ⟨M, hM⟩ := h1.norm.bddAbove_range
        filter_upwards [eventually_ge_atTop ⌈M⌉₊] with m hm
        refine clip_eq ((hM ⟨m, rfl⟩).trans ((Nat.le_ceil M).trans (by exact_mod_cast hm)))
      have h3 : Tendsto (fun m => β k m v) atTop (𝓝 (F k v)) := h1.congr' (h2.mono fun m hm => hm.symm)
      exact enorm_sq_tendsto h3
  -- the finite set of directions
  have hsum' : ∑' k, ∫⁻ p, ‖onR f k p‖ₑ ^ 2 ∂(tP P T) ≠ ⊤ := by
    rwa [← lintegral_tsum fun k => ((hfm k).enorm.pow_const 2).aemeasurable]
  have hε3 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε0
  obtain ⟨K, hK⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hsum').eventually (ge_mem_nhds hε3)).exists
  have hε4 : (0 : ℝ≥0∞) < ε / 2 / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε3.ne').ne'
  have limK : Tendsto (fun m => ∑ k ∈ K, ∫⁻ p, ‖onR f k p - β k m (u p.1.toNNReal p.2)‖ₑ ^ 2 ∂(tP P T)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum K fun k _ => lim1 k
  obtain ⟨m, hm⟩ := (limK.eventually (ge_mem_nhds hε4)).exists
  -- the steps
  set g : ℕ → ι → ℕ → Ω → ℝ := fun n k l ω => if k ∈ K then β k m (u (grid T n l) ω) else 0 with hg
  have hG : ∀ n, StepData ℱ (grid T n) (g n) m := fun n => by
    refine ⟨grid_mono T n, fun k l => ?_, fun k l ω => ?_⟩
    · by_cases hk : k ∈ K
      · simp only [hg, hk, if_true]
        exact (hβc k m).measurable.comp (hu.prog.adapted _)
      · simp only [hg, hk, if_false]
        exact measurable_const
    · by_cases hk : k ∈ K
      · simp only [hg, hk, if_true]; exact hβl k m _
      · simp only [hg, hk, if_false, abs_zero]; exact m.cast_nonneg
  have lim2 : ∀ k ∈ K, Tendsto (fun n => ∫⁻ p, ‖β k m (u p.1.toNNReal p.2)
      - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2 ∂(tP P T)) atTop (𝓝 0) := by
    intro k hk
    have h := tendsto_lintegral_of_dominated_convergence (μ := tP P T)
      (F := fun n p => ‖β k m (u p.1.toNNReal p.2) - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal ((2 * m) ^ 2))
      (fun n => (((hβc k m).measurable.comp hum).sub (stepH_meas (hG n) _ k)).enorm.pow_const 2) (fun n => ?_) ?_ ?_
    · simpa using h
    · filter_upwards [hae] with p hp
      obtain ⟨l, hl, hr⟩ := exists_cell (grid T n) (n := n + 1) (r := p.1) (by rw [grid_zero]; exact hp.1.1)
        (by rw [grid_last]; exact hp.1.2)
      have h1 : stepH (grid T n) (g n) (n + 1) k p = g n k l p.2 := stepH_at (grid_mono T n) hl hr k p.2
      rw [h1, enorm_sq, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      refine (abs_sub _ _).trans ?_
      linarith [hβl k m (u p.1.toNNReal p.2), (hG n).bdd k l p.2]
    · simp only [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · filter_upwards [hae] with p hp
      have h1 : Continuous fun t => β k m (u t p.2) :=
        (clip_cont _).comp ((hF.cont k).comp (proj_path b (s m) hp.2))
      have h2 := stepH_tendsto (G := fun t ω => β k m (u t ω)) h1 hp.1 g k fun n l => by simp only [hg, hk, if_true]
      exact enorm_sq_tendsto h2
  have limK2 : Tendsto (fun n => ∑ k ∈ K, ∫⁻ p, ‖β k m (u p.1.toNNReal p.2)
      - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2 ∂(tP P T)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum K fun k hk => lim2 k hk
  obtain ⟨n, hn⟩ := (limK2.eventually (ge_mem_nhds hε4)).exists
  refine ⟨K, n + 1, grid T n, g n, m, hG n, fun k hk l ω => by simp only [hg, hk, if_false], (grid_last T n).le, ?_⟩
  have h0 : ∀ k ∉ K, ∀ p, stepH (grid T n) (g n) (n + 1) k p = 0 := fun k hk p =>
    Finset.sum_eq_zero fun l _ => by simp only [hg, hk, if_false, mul_zero]
  have hm5 : ∀ k, AEMeasurable (fun p => ‖onR f k p - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2) (tP P T) := fun k =>
    (((hfm k).sub (stepH_meas (hG n) _ k)).enorm.pow_const 2).aemeasurable
  rw [lintegral_tsum hm5, ← ENNReal.sum_add_tsum_compl K]
  have t1 : ∑ k ∈ K, ∫⁻ p, ‖onR f k p - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2 ∂(tP P T) ≤ ε / 2 := by
    calc _ ≤ ∑ k ∈ K, (2 * ∫⁻ p, ‖onR f k p - β k m (u p.1.toNNReal p.2)‖ₑ ^ 2 ∂(tP P T)
          + 2 * ∫⁻ p, ‖β k m (u p.1.toNNReal p.2) - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2 ∂(tP P T)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hm1 : Measurable fun p : ℝ × Ω => ‖onR f k p - β k m (u p.1.toNNReal p.2)‖ₑ ^ 2 :=
            ((hfm k).sub ((hβc k m).measurable.comp hum)).enorm.pow_const 2
          rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
            ← lintegral_add_left (hm1.const_mul 2)]
          exact lintegral_mono fun p => enorm_sub_sq _ _ _
      _ ≤ 2 * (ε / 2 / 2 / 2) + 2 * (ε / 2 / 2 / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
      _ = ε / 2 := by
          rw [ENNReal.mul_div_cancel (by simp) (by simp), ENNReal.add_halves]
  have t2 : ∑' k : ↥((K : Set ι)ᶜ), ∫⁻ p, ‖onR f k p - stepH (grid T n) (g n) (n + 1) k p‖ₑ ^ 2 ∂(tP P T) ≤ ε / 2 := by
    refine le_trans (le_of_eq (tsum_congr fun k => ?_)) hK
    refine lintegral_congr fun p => ?_
    rw [h0 k.1 (fun h => k.2 h), sub_zero]
  exact (add_le_add t1 t2).trans (le_of_eq (ENNReal.add_halves ε))

end NoFeller.Exa
