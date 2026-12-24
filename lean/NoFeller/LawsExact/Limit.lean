-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Dense
public import NoFeller.LawsExact.Moment

@[expose] public section

/-!
# Limits of Itô integrals

If the integrands `Fⱼ(u)` converge to `F(u)` with a bound in `ℓ²`, then the integrals converge along a subsequence,
at all times, to an Itô integral of `F(u)`.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

/-! ### Limits of continuous paths -/

theorem path_lim {y : ℕ → ℝ≥0 → ℝ} (hc : ∀ j, Continuous (y j))
    (h : ∃ J : ℕ, ∀ j ≥ J, ∀ t ≤ (j : ℝ≥0), |y (j + 1) t - y j t| ≤ (1 / 2) ^ j) :
    ∃ z, Continuous z ∧ ∀ t, Tendsto (fun j => y j t) atTop (𝓝 (z t)) := by
  obtain ⟨J, hJ⟩ := h
  have hd : ∀ (T : ℕ) (t : ℝ≥0), t ≤ T → ∀ n, dist (y (n + max J T) t) (y (n + 1 + max J T) t)
      ≤ (1 / 2) ^ max J T * (1 / 2 : ℝ) ^ n := by
    intro T t ht n
    have h1 := hJ (n + max J T) ((le_max_left _ _).trans le_add_self) t
      (ht.trans (by exact_mod_cast (le_max_right J T).trans le_add_self))
    rw [dist_comm, Real.dist_eq, ← pow_add, add_comm (max J T) n, show n + 1 + max J T = n + max J T + 1 by ring]
    exact h1
  have hex : ∀ t, ∃ z, Tendsto (fun j => y j t) atTop (𝓝 z) := by
    intro t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) _ (by norm_num) (hd T t hT))
    exact ⟨z, (tendsto_add_atTop_iff_nat (max J T)).1 hz⟩
  choose z hz using hex
  refine ⟨z, continuous_iff_continuousAt.2 fun t₀ => ?_, hz⟩
  obtain ⟨T, hT⟩ := exists_nat_gt t₀
  have hu : TendstoUniformlyOn (fun n => y (n + max J T)) z atTop (Iio (T : ℝ≥0)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ max J T * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
        ((1 / 2 : ℝ) ^ max J T)).div_const (1 - 1 / 2)
      simpa using this
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_comm]
    refine lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) _ (by norm_num) (hd T t (le_of_lt ht)) ?_ n) hn
    exact (tendsto_add_atTop_iff_nat (max J T)).2 (hz t)
  have h2 : ContinuousOn z (Iio (T : ℝ≥0)) := hu.continuousOn (Frequently.of_forall fun n => (hc _).continuousOn)
  exact h2.continuousAt (isOpen_Iio.mem_nhds hT)

/-- The integral up to `t` is continuous in `t`. -/
theorem timeInt_cont {g : ℝ≥0 → ℝ} (hg : ∀ T : ℕ, IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 T)) :
    Continuous fun t => timeInt t g := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨T, hT⟩ := exists_nat_gt t₀
  have h1 := (intervalIntegral.continuousOn_primitive_Icc (hg T)).comp (s := Iio (T : ℝ≥0))
    NNReal.continuous_coe.continuousOn fun t ht => ⟨t.coe_nonneg, by exact_mod_cast le_of_lt ht⟩
  exact ContinuousOn.continuousAt (f := fun t => timeInt t g) h1 (isOpen_Iio.mem_nhds hT)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ} {D : Dom}

/-! ### Sums over the directions -/

theorem tsum_enorm_eq {x a : ι → ℝ} (ha : Summable a) (h : ∀ k, x k ^ 2 ≤ a k) :
    ∑' k, ‖x k‖ₑ ^ 2 = ENNReal.ofReal (∑' k, x k ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (ha.of_nonneg_of_le (fun _ => sq_nonneg _) h)]
  exact tsum_congr fun k => by rw [enorm_sq, Real.norm_eq_abs, sq_abs]

/-- The convergence of integrands. -/
structure FConv (Fn : ℕ → ι → D.H → ℝ) (F : ι → D.H → ℝ) (c : ℝ≥0) : Prop where
  quadn : ∀ j, Quad (Fn j) c
  quad : Quad F c
  dom : ∀ v, ∃ a : ι → ℝ, Summable a ∧ (∀ j k, Fn j k v ^ 2 ≤ a k) ∧ ∀ k, F k v ^ 2 ≤ a k
  sizen : ∀ j v, ∑' k, ‖Fn j k v‖ₑ ^ 2 ≤ c * (1 + ‖v‖ₑ ^ 4)
  size : ∀ v, ∑' k, ‖F k v‖ₑ ^ 2 ≤ c * (1 + ‖v‖ₑ ^ 4)
  lim : ∀ k v, Tendsto (fun j => Fn j k v) atTop (𝓝 (F k v))

variable {Fn : ℕ → ι → D.H → ℝ} {F : ι → D.H → ℝ} {c : ℝ≥0}

theorem FConv.lim_sq (h : FConv Fn F c) (v : D.H) :
    Tendsto (fun j => ∑' k, ‖Fn j k v‖ₑ ^ 2) atTop (𝓝 (∑' k, ‖F k v‖ₑ ^ 2)) := by
  obtain ⟨a, ha, h1, h2⟩ := h.dom v
  simp only [fun j => tsum_enorm_eq ha (h1 j), tsum_enorm_eq ha h2]
  refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_tsum_of_dominated_convergence ha
    (fun k => (h.lim k v).pow 2) (Eventually.of_forall fun j k => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact h1 j k

theorem FConv.lim_diff (h : FConv Fn F c) (v : D.H) :
    Tendsto (fun j => ∑' k, ‖Fn j k v - F k v‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, ha, h1, h2⟩ := h.dom v
  have h3 : ∀ j k, (Fn j k v - F k v) ^ 2 ≤ 4 * a k := fun j k => by
    nlinarith [h1 j k, h2 k, sq_nonneg (Fn j k v + F k v)]
  have h4 := ha.mul_left 4
  simp only [fun j => tsum_enorm_eq h4 (h3 j)]
  have h5 : Tendsto (fun j => ∑' k, (Fn j k v - F k v) ^ 2) atTop (𝓝 (∑' k : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence h4 (fun k => ?_) (Eventually.of_forall fun j k => ?_)
    · have := ((h.lim k v).sub_const (F k v)).pow 2
      simpa using this
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact h3 j k
  rw [tsum_zero] at h5
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h5

theorem FConv.diff_le (h : FConv Fn F c) (j : ℕ) (v : D.H) :
    ∑' k, ‖Fn j k v - F k v‖ₑ ^ 2 ≤ 4 * (c * (1 + ‖v‖ₑ ^ 4)) := by
  calc ∑' k, ‖Fn j k v - F k v‖ₑ ^ 2 ≤ ∑' k, (2 * ‖Fn j k v‖ₑ ^ 2 + 2 * ‖F k v‖ₑ ^ 2) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have := enorm_sub_sq (Fn j k v) 0 (F k v)
        simpa using this
    _ = 2 * ∑' k, ‖Fn j k v‖ₑ ^ 2 + 2 * ∑' k, ‖F k v‖ₑ ^ 2 := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ 2 * (c * (1 + ‖v‖ₑ ^ 4)) + 2 * (c * (1 + ‖v‖ₑ ^ 4)) := by gcongr; exacts [h.sizen j v, h.size v]
    _ = _ := by ring

/-! ### The brackets -/

theorem domG_pow_le (c : ℝ≥0) (x : ℝ≥0∞) : ((c : ℝ≥0∞) * (1 + x ^ 4)) ^ 2 ≤ 4 * (c : ℝ≥0∞) ^ 2 * (1 + x ^ 8) := by
  have h2 : (1 + x ^ 4) ≤ 2 * max 1 (x ^ 4) := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h3 : max 1 (x ^ 4) ^ 2 ≤ 1 + x ^ 8 := by
    rcases le_total 1 (x ^ 4) with h | h
    · rw [max_eq_right h, ← pow_mul]; exact le_add_self
    · rw [max_eq_left h, one_pow]; exact le_self_add
  calc ((c : ℝ≥0∞) * (1 + x ^ 4)) ^ 2 ≤ (c * (2 * max 1 (x ^ 4))) ^ 2 := by gcongr
    _ = 4 * (c : ℝ≥0∞) ^ 2 * max 1 (x ^ 4) ^ 2 := by ring
    _ ≤ _ := by gcongr

section brackets

variable [Countable ι] [IsProbabilityMeasure P] {u : ℝ≥0 → Ω → D.H} (hu : Path4 ℱ P u)

/-- The common bound for the bracket densities. -/
noncomputable def domG (c : ℝ≥0) (u : ℝ≥0 → Ω → D.H) (r : ℝ≥0) (ω : Ω) : ℝ≥0∞ := c * (1 + ‖u r ω‖ₑ ^ 4)

include hu

omit [Countable ι] [IsProbabilityMeasure P] in
theorem domG_meas (c : ℝ≥0) : Measurable fun p : ℝ × Ω => domG c u p.1.toNNReal p.2 :=
  ((hu.meas.enorm.pow_const 4).const_add 1).const_mul _

omit [Countable ι] [IsProbabilityMeasure P] in
theorem domG_unc (c : ℝ≥0) : Measurable (Function.uncurry (domG c u)) :=
  (((prog_measurable hu.prog).enorm.pow_const 4).const_add 1).const_mul _

omit [Countable ι] in
theorem domG_sq_int (c T : ℝ≥0) : ∫⁻ p, domG c u p.1.toNNReal p.2 ^ 2 ∂(tP P T) < ⊤ := by
  have h2 : ∫⁻ p, 4 * (c : ℝ≥0∞) ^ 2 * (1 + ‖u p.1.toNNReal p.2‖ₑ ^ 8) ∂(tP P T) < ⊤ := by
    have hc4 : 4 * (c : ℝ≥0∞) ^ 2 ≠ ⊤ := by finiteness
    rw [lintegral_const_mul' _ _ hc4, lintegral_add_left (f := fun _ => (1 : ℝ≥0∞)) measurable_const]
    refine ENNReal.mul_lt_top hc4.lt_top (ENNReal.add_lt_top.2 ⟨?_, hu.eight T⟩)
    rw [lintegral_const, one_mul]
    exact measure_lt_top _ _
  exact (lintegral_mono fun p => domG_pow_le c _).trans_lt h2

omit [Countable ι] in
theorem domG_sq (c T : ℝ≥0) : ∫⁻ ω, (timeLInt T fun r => domG c u r ω) ^ 2 ∂P < ⊤ := by
  have hr : ∀ ω, Measurable fun r : ℝ => domG c u r.toNNReal ω := fun ω => by
    have h0 : Measurable fun r : ℝ => (r, ω) := measurable_id.prodMk measurable_const
    exact (((hu.meas.comp h0).enorm.pow_const 4).const_add 1).const_mul (c : ℝ≥0∞)
  have hm : Measurable fun p : ℝ × Ω => domG c u p.1.toNNReal p.2 ^ 2 := (domG_meas hu c).pow_const 2
  have h1 := domG_sq_int hu c T
  rw [lintegral_tP T hm] at h1
  refine lt_of_le_of_lt (lintegral_mono fun ω => timeLInt_sq_le (hr ω) T) ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  exact ENNReal.mul_lt_top (by simp) h1

omit [Countable ι] in
theorem domG_fin (c T : ℝ≥0) : ∫⁻ p, domG c u p.1.toNNReal p.2 ∂(tP P T) < ⊤ := by
  rw [lintegral_tP T (domG_meas hu c)]
  exact lintegral_lt_of_sq (domG_sq hu c T)

omit [Countable ι] in
theorem domG_ae (c : ℝ≥0) : ∀ᵐ ω ∂P, ∀ T : ℕ, timeLInt T (fun r => domG c u r ω) < ⊤ := by
  refine ae_all_iff.2 fun T => ?_
  have hm : Measurable fun ω => timeLInt (T : ℝ≥0) fun r => domG c u r ω :=
    measurable_timeLInt_at (domG_unc hu c) (ρ := fun _ => (T : ℝ≥0)) measurable_const
  exact ae_lt_top hm (lintegral_lt_of_sq (domG_sq hu c T)).ne

omit [Countable ι] in
/-- The first coordinate bound on one path. -/
theorem quad_int {F : ι → D.H → ℝ} (hF : Quad F c) : ∀ᵐ ω ∂P, ∀ T : ℕ,
    IntegrableOn (fun r : ℝ => (c : ℝ) * (1 + ‖u r.toNNReal ω‖ ^ 2)) (Icc 0 T) := by
  filter_upwards [domG_ae hu 1] with ω h T
  have hur : Measurable fun r : ℝ => u r.toNNReal ω := hu.meas.comp (measurable_id.prodMk measurable_const)
  refine Integrable.const_mul (f := fun r : ℝ => 1 + ‖u r.toNNReal ω‖ ^ 2) ?_ _
  refine ⟨((hur.norm.pow_const 2).const_add 1).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (show (2 : ℝ≥0∞) < ⊤ by simp) (h T))
  rw [timeLInt, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun r => ?_
  have h1 : ∀ x : ℝ≥0∞, 1 + x ^ 2 ≤ 2 * (1 + x ^ 4) := fun x => by
    rcases le_total x 1 with h | h
    · calc 1 + x ^ 2 ≤ 1 + 1 := by gcongr; exact pow_le_one₀ zero_le h
        _ ≤ 2 * (1 + x ^ 4) := by rw [one_add_one_eq_two]; exact le_mul_of_one_le_right zero_le le_self_add
    · calc 1 + x ^ 2 ≤ 1 + x ^ 4 := by gcongr <;> first | exact h | norm_num
        _ ≤ 2 * (1 + x ^ 4) := le_mul_of_one_le_left zero_le (by norm_num)
  have h2 : ‖(1 : ℝ) + ‖u r.toNNReal ω‖ ^ 2‖ₑ = 1 + ‖u r.toNNReal ω‖ₑ ^ 2 := by
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_add zero_le_one (by positivity), ← enorm_sq]; simp
  rw [h2, domG, ENNReal.coe_one, one_mul]
  exact h1 _

end brackets

/-- **Limits of Itô integrals.** -/
theorem ito_limit [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) {u : ℝ≥0 → Ω → D.H}
    (hu : Path4 ℱ P u) (hc : FConv Fn F c) {Nn : ℕ → ℝ≥0 → Ω → ℝ}
    (I : ∀ j, IsItoIntegral ℱ P W (fun k r ω => Fn j k (u r ω)) (Nn j)) :
    ∃ (φ : ℕ → ℕ) (N : ℝ≥0 → Ω → ℝ), StrictMono φ ∧ IsItoIntegral ℱ P W (fun k r ω => F k (u r ω)) N ∧
      ∀ᵐ ω ∂P, ∀ t, Tendsto (fun j => Nn (φ j) t ω) atTop (𝓝 (N t ω)) := by
  set f : ℕ → ι → ℝ≥0 → Ω → ℝ := fun j k r ω => Fn j k (u r ω) with hf
  set f₀ : ι → ℝ≥0 → Ω → ℝ := fun k r ω => F k (u r ω) with hf₀
  have hdj : ∀ j r ω, dens (f j) r ω ≤ domG c u r ω := fun j r ω => hc.sizen j _
  have hd0 : ∀ r ω, dens f₀ r ω ≤ domG c u r ω := fun r ω => hc.size _
  have hf₀p : ∀ k, IsProgressive ℱ (f₀ k) := fun k => prog_comp hu.prog (hc.quad.cont k)
  set B : ℝ≥0 → ℝ≥0∞ := fun T => ∫⁻ ω, (timeLInt T fun r => domG c u r ω) ^ 2 ∂P with hB
  have hBt : ∀ T, B T < ⊤ := domG_sq hu c
  have hbj : ∀ j T, ∫⁻ ω, (timeLInt T fun r => dens (f j) r ω) ^ 2 ∂P ≤ B T := fun j T =>
    lintegral_mono fun ω => pow_le_pow_left' (lintegral_mono fun r => hdj j _ ω) 2
  choose Y hY hYe using fun j => ito_nice hW (I j) fun T => (hbj j T).trans_lt (hBt T)
  -- the distances
  set δ : ℕ → ℝ≥0 → ℝ≥0∞ := fun j T => ∫⁻ p, ∑' k, ‖onR (f j) k p - onR f₀ k p‖ₑ ^ 2 ∂(tP P T) with hδ
  have hmj : ∀ j k, Measurable (onR (f j) k) := fun j k => onR_meas (hY j).prog k
  have hm0 : ∀ k, Measurable (onR f₀ k) := fun k => onR_meas hf₀p k
  have hδ0 : ∀ T, Tendsto (fun j => δ j T) atTop (𝓝 0) := by
    intro T
    have h := tendsto_lintegral_of_dominated_convergence (μ := tP P T)
      (F := fun j p => ∑' k, ‖onR (f j) k p - onR f₀ k p‖ₑ ^ 2) (f := fun _ => 0)
      (fun p => 4 * domG c u p.1.toNNReal p.2) (fun j => meas_tsum_sq fun k => (hmj j k).sub (hm0 k))
      (fun j => ae_of_all _ fun p => hc.diff_le j _) ?_ (ae_of_all _ fun p => hc.lim_diff _)
    · simpa using h
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) (domG_fin hu c T).ne
  have hdist : ∀ i j T, ∫⁻ ω, ‖Y i T ω - Y j T ω‖ₑ ^ 2 ∂P ≤ 8 * δ i T + 8 * δ j T := by
    intro i j T
    have hA : Appr ℱ P T (f i) := by
      refine appr_of_path hu (hc.quadn i) T (ne_top_of_le_ne_top (domG_fin hu c T).ne ?_)
      exact lintegral_mono fun p => hdj i _ _
    refine (ito_dist hW (hY i) (hY j) hA).trans ?_
    have h1 : ∫⁻ p, ∑' k, ‖onR (f i) k p - onR (f j) k p‖ₑ ^ 2 ∂(tP P T) ≤ 2 * δ i T + 2 * δ j T := by
      have hm1 : Measurable fun p => ∑' k, ‖onR (f i) k p - onR f₀ k p‖ₑ ^ 2 :=
        meas_tsum_sq fun k => (hmj i k).sub (hm0 k)
      calc _ ≤ ∫⁻ p, (2 * ∑' k, ‖onR (f i) k p - onR f₀ k p‖ₑ ^ 2 + 2 * ∑' k, ‖onR (f j) k p - onR f₀ k p‖ₑ ^ 2)
            ∂(tP P T) := by
            refine lintegral_mono fun p => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum fun k => ?_
            refine (enorm_sub_sq _ (onR f₀ k p) _).trans ?_
            rw [enorm_sub_rev (onR f₀ k p)]
        _ = _ := by
            rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul' _ _ (by simp),
              lintegral_const_mul' _ _ (by simp)]
    calc _ ≤ 4 * (2 * δ i T + 2 * δ j T) := by gcongr
      _ = _ := by ring
  -- a fast subsequence
  set η : ℕ → ℝ≥0∞ := fun j => 16⁻¹ * 8⁻¹ ^ j with hη
  have hη0 : ∀ j, 0 < η j := fun j => ENNReal.mul_pos (by simp) (pow_ne_zero _ (by simp))
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' (P := fun j k => ∀ i ≥ k, δ i j ≤ η j) fun j => by
    obtain ⟨a, ha⟩ := eventually_atTop.1 ((hδ0 j).eventually (ge_mem_nhds (hη0 j)))
    exact ⟨a, fun k hk i hi => ha i (hk.trans hi)⟩
  have hstep : ∀ j : ℕ, ∫⁻ ω, ‖Y (φ (j + 1)) j ω - Y (φ j) j ω‖ₑ ^ 2 ∂P ≤ 8⁻¹ ^ j := by
    intro j
    refine (hdist _ _ _).trans ?_
    calc 8 * δ (φ (j + 1)) j + 8 * δ (φ j) j ≤ 8 * η j + 8 * η j := by
          gcongr
          · exact hφ' j _ (hφ.monotone (Nat.le_succ j))
          · exact hφ' j _ le_rfl
      _ = 16 * 16⁻¹ * 8⁻¹ ^ j := by rw [hη]; ring
      _ = 8⁻¹ ^ j := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  -- the paths
  have hYc : ∀ᵐ ω ∂P, ∀ j, Continuous fun t => Y j t ω := ae_all_iff.2 fun j => (hY j).brk.mart.1
  have hbad : ∀ j : ℕ, P {ω | ∃ t ≤ (j : ℝ≥0), ((1 / 2 : ℝ) ^ j) ^ 2 < (Y (φ (j + 1)) t ω - Y (φ j) t ω) ^ 2}
      ≤ 2⁻¹ ^ j := by
    intro j
    have h1 := doob (P := P) (ℱ := ℱ) (Finset.univ : Finset Unit) (Y := fun _ t ω => Y (φ (j + 1)) t ω - Y (φ j) t ω)
      (fun _ => (hY _).mart.sub (hY _).mart)
      (by filter_upwards [hYc] with ω h _ using (h _).sub (h _)) (j : ℝ≥0) (l := ((1 / 2 : ℝ) ^ j) ^ 2) (by positivity)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    refine h1.trans ?_
    have h2 : ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) = 4⁻¹ ^ j := by
      rw [← pow_mul, mul_comm, pow_mul, ENNReal.ofReal_pow (by norm_num)]
      congr 1
      rw [show ((1 / 2 : ℝ) ^ 2) = 4⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h2, ENNReal.div_le_iff (pow_ne_zero _ (by simp)) (by finiteness), ← mul_pow]
    refine (hstep j).trans (le_of_eq ?_)
    congr 1
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hBC : ∀ᵐ ω ∂P, ∃ J : ℕ, ∀ j ≥ J, ∀ t ≤ (j : ℝ≥0), |Y (φ (j + 1)) t ω - Y (φ j) t ω| ≤ (1 / 2) ^ j := by
    have h1 : ∑' j : ℕ, P {ω | ∃ t ≤ (j : ℝ≥0), ((1 / 2 : ℝ) ^ j) ^ 2 < (Y (φ (j + 1)) t ω - Y (φ j) t ω) ^ 2} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
      rw [ENNReal.tsum_geometric]
      simp
    have h2 := measure_limsup_atTop_eq_zero h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω h3
    rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at h3
    obtain ⟨J, hJ⟩ := h3
    refine ⟨J, fun j hj t ht => ?_⟩
    have h4 := hJ j hj
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at h4
    exact abs_le_of_sq_le_sq (h4 t ht) (by positivity)
  have hlim : ∀ᵐ ω ∂P, ∃ z, Continuous z ∧ ∀ t, Tendsto (fun j => Y (φ j) t ω) atTop (𝓝 (z t)) := by
    filter_upwards [hYc, hBC] with ω h1 h2
    exact path_lim (y := fun j t => Y (φ j) t ω) (fun j => h1 _) h2
  set N : ℝ≥0 → Ω → ℝ := fun t ω => limsup (fun j => Y (φ j) t ω) atTop with hN
  have hNl : ∀ᵐ ω ∂P, (Continuous fun t => N t ω) ∧ ∀ t, Tendsto (fun j => Y (φ j) t ω) atTop (𝓝 (N t ω)) := by
    filter_upwards [hlim] with ω ⟨z, h1, h2⟩
    have h3 : ∀ t, N t ω = z t := fun t => (h2 t).limsup_eq
    simp only [h3]
    exact ⟨h1, h2⟩
  -- moments
  have hY4 : ∀ j t, ∫⁻ ω, ‖Y j t ω‖ₑ ^ 4 ∂P ≤ 2 ^ 16 * B t := by
    intro j t
    refine le_trans (lintegral_mono_ae ?_) ((bdg_four (hY j).brk (isOpt_const t) (T := t) fun _ => le_rfl).trans ?_)
    · filter_upwards [(hY j).brk.mart.1] with ω h
      gcongr
      exact le_absSup (τ := fun _ => t) h le_rfl
    · gcongr; exact hbj j t
  have sq_four : ∀ x : ℝ≥0∞, x ^ 2 ≤ 1 + x ^ 4 := fun x => by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  have hYm : ∀ j t, AEMeasurable (Y j t) P := fun j t => ((hY j).mart.integrable t).1.aemeasurable
  have hY2 : ∀ j t, ∫⁻ ω, ‖Y j t ω‖ₑ ^ 2 ∂P ≤ 1 + 2 ^ 16 * B t := fun j t => by
    refine (lintegral_mono fun ω => sq_four _).trans ?_
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    gcongr
    exact hY4 j t
  have hAfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, timeLInt t (fun r => domG c u r ω) < ⊤ := by
    filter_upwards [domG_ae hu c] with ω h t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    exact (timeLInt_mono_time hT).trans_lt (h T)
  have hdm : ∀ (f' : ι → ℝ≥0 → Ω → ℝ), (∀ k, IsProgressive ℱ (f' k)) → ∀ ω,
      Measurable fun r : ℝ => dens f' r.toNNReal ω := fun f' h ω =>
    (dens_meas h).comp (measurable_real_toNNReal.prodMk measurable_const)
  -- the integrated brackets converge
  have hAl : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun j => timeInt t fun r => ∑' k, f (φ j) k r ω ^ 2) atTop
      (𝓝 (timeInt t fun r => ∑' k, f₀ k r ω ^ 2)) := by
    filter_upwards [hAfin] with ω h t
    have e1 : ∀ j, timeInt t (fun r => ∑' k, f j k r ω ^ 2) = (timeLInt t fun r => dens (f j) r ω).toReal := fun j =>
      timeInt_dens (hY j).prog ((lintegral_mono fun r => hdj j _ ω).trans_lt (h t))
    have e2 := timeInt_dens hf₀p ((lintegral_mono fun r : ℝ => hd0 r.toNNReal ω).trans_lt (h t))
    simp only [e1]
    rw [e2]
    refine (ENNReal.tendsto_toReal ((lintegral_mono fun r : ℝ => hd0 r.toNNReal ω).trans_lt (h t)).ne).comp ?_
    exact tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Icc (0 : ℝ) t))
      (F := fun j r => dens (f (φ j)) r.toNNReal ω) (f := fun r => dens f₀ r.toNNReal ω) (fun r => domG c u r.toNNReal ω)
      (fun j => hdm _ (hY _).prog ω) (fun j => ae_of_all _ fun r => hdj _ _ ω) (h t).ne
      (ae_of_all _ fun r => (hc.lim_sq _).comp hφ.tendsto_atTop)
  have hcoord : ∀ᵐ ω ∂P, ∀ T : ℕ, IntegrableOn (fun r : ℝ => (c : ℝ) * (1 + ‖u r.toNNReal ω‖ ^ 2)) (Icc 0 T) :=
    quad_int hu hc.quad
  have hur : ∀ ω, Measurable fun r : ℝ => u r.toNNReal ω := fun ω => hu.meas.comp (measurable_id.prodMk measurable_const)
  have hCl : ∀ᵐ ω ∂P, ∀ k t, Tendsto (fun j => timeInt t fun r => f (φ j) k r ω) atTop
      (𝓝 (timeInt t fun r => f₀ k r ω)) := by
    filter_upwards [hcoord] with ω h k t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    refine tendsto_integral_of_dominated_convergence _
      (fun j => (((hc.quadn _).cont k).measurable.comp (hur ω)).aestronglyMeasurable)
      ((h T).mono_set (Icc_subset_Icc_right (by exact_mod_cast hT)))
      (fun j => ae_of_all _ fun r => (hc.quadn _).growth k _)
      (ae_of_all _ fun r => (hc.lim k _).comp hφ.tendsto_atTop)
  -- the three martingales
  have m1 : Martingale N ℱ P := mart_limit (fun j => (hY (φ j)).mart) (K := fun t => 1 + 2 ^ 16 * B t)
    (fun t => ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by finiteness) (hBt t)⟩) (fun j t => hY2 _ t)
    (Z := N) fun t => by filter_upwards [hNl] with ω h using h.2 t
  have hNm : ∀ t, Measurable[ℱ t] (N t) := fun t => (m1.1 t).measurable
  have two_sq : ∀ a b : ℝ, ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := fun a b => by
    have := enorm_sub_sq a 0 b
    simpa using this
  have m2 : Martingale (fun t ω => N t ω ^ 2 - timeInt t fun r => ∑' k, f₀ k r ω ^ 2) ℱ P := by
    have hb : ∀ j t, ∫⁻ ω, ‖Y j t ω ^ 2 - timeInt t fun r => ∑' k, f j k r ω ^ 2‖ₑ ^ 2 ∂P
        ≤ 2 * (2 ^ 16 * B t) + 2 * B t := by
      intro j t
      have h1 : ∀ᵐ ω ∂P, ‖Y j t ω ^ 2 - timeInt t fun r => ∑' k, f j k r ω ^ 2‖ₑ ^ 2
          ≤ 2 * ‖Y j t ω‖ₑ ^ 4 + 2 * (timeLInt t fun r => dens (f j) r ω) ^ 2 := by
        filter_upwards [hAfin] with ω h
        have h2 : timeLInt t (fun r => dens (f j) r ω) < ⊤ :=
          (lintegral_mono fun r : ℝ => hdj j r.toNNReal ω).trans_lt (h t)
        refine (two_sq _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [enorm_pow, ← pow_mul]
        · rw [timeInt_dens (hY j).prog h2, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2.ne]
      refine (lintegral_mono_ae h1).trans ?_
      rw [lintegral_add_left' (((hYm j t).enorm.pow_const 4).const_mul 2), lintegral_const_mul' _ _ (by simp),
        lintegral_const_mul' _ _ (by simp)]
      gcongr
      · exact hY4 j t
      · exact hbj j t
    refine mart_congr (mart_limit (fun j => (hY (φ j)).sq) (K := fun t => 2 * (2 ^ 16 * B t) + 2 * B t) (fun t => ?_)
      (fun j t => hb _ t) (Z := fun t ω => N t ω ^ 2 - timeInt t fun r => ∑' k, f₀ k r ω ^ 2) fun t => ?_)
      (fun t => ((hNm t).pow_const 2).sub (adapted_timeInt (sq_prog hf₀p) t)) fun t => ?_
    · have := (hBt t).ne
      exact lt_top_iff_ne_top.2 (by finiteness)
    · filter_upwards [hNl, hAl] with ω h1 h2 using ((h1.2 t).pow 2).sub (h2 t)
    · filter_upwards [hNl, hAl] with ω h1 h2 using (((h1.2 t).pow 2).sub (h2 t)).limsup_eq.symm
  have m3 : ∀ k, Martingale (fun t ω => N t ω * W k t ω - timeInt t fun r => f₀ k r ω) ℱ P := by
    intro k
    set V : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ ω, ‖W k t ω‖ₑ ^ 4 ∂P with hV
    have hVt : ∀ t, V t < ⊤ := fun t => by
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((brown_four hW k t).trans_lt (by finiteness))
      filter_upwards [brown_cont hW k] with ω h
      gcongr
      exact le_absSup (τ := fun _ => t) h le_rfl
    have hWm : ∀ t, Measurable (W k t) := fun t => (hW.adapted k t).measurable.mono (ℱ.le t) le_rfl
    have hb : ∀ j t, ∫⁻ ω, ‖Y j t ω * W k t ω - timeInt t fun r => f j k r ω‖ₑ ^ 2 ∂P
        ≤ 2 * (2 ^ 16 * B t + V t) + 2 * (4 * ((t : ℝ≥0∞) ^ 2 + B t)) := by
      intro j t
      have h1 : ∀ᵐ ω ∂P, ‖Y j t ω * W k t ω - timeInt t fun r => f j k r ω‖ₑ ^ 2
          ≤ 2 * (‖Y j t ω‖ₑ ^ 4 + ‖W k t ω‖ₑ ^ 4)
            + 2 * (4 * ((t : ℝ≥0∞) ^ 2 + (timeLInt t fun r => dens (f j) r ω) ^ 2)) := by
        filter_upwards [hAfin] with ω h
        have h2 : timeLInt t (fun r => dens (f j) r ω) < ⊤ :=
          (lintegral_mono fun r : ℝ => hdj j r.toNNReal ω).trans_lt (h t)
        refine (two_sq _ _).trans ?_
        gcongr
        · rw [enorm_mul, mul_pow]
          rcases le_total ‖Y j t ω‖ₑ ‖W k t ω‖ₑ with h3 | h3
          · calc _ ≤ ‖W k t ω‖ₑ ^ 2 * ‖W k t ω‖ₑ ^ 2 := by gcongr
              _ = ‖W k t ω‖ₑ ^ 4 := by ring
              _ ≤ _ := le_add_self
          · calc _ ≤ ‖Y j t ω‖ₑ ^ 2 * ‖Y j t ω‖ₑ ^ 2 := by gcongr
              _ = ‖Y j t ω‖ₑ ^ 4 := by ring
              _ ≤ _ := le_self_add
        · have h4 := timeInt_coord_le k h2
          have h5 : ‖timeInt t fun r => f j k r ω‖ₑ ≤ t + timeLInt t fun r => dens (f j) r ω := by
            rw [Real.enorm_eq_ofReal_abs]
            refine (ENNReal.ofReal_le_ofReal h4).trans ?_
            rw [ENNReal.ofReal_add t.coe_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2.ne, ENNReal.ofReal_coe_nnreal]
          refine (pow_le_pow_left' h5 2).trans ?_
          have h6 : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := fun x y => by
            have h7 : x + y ≤ 2 * max x y := by
              rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
            refine (pow_le_pow_left' h7 2).trans ?_
            rw [mul_pow]
            norm_num
            gcongr
            rcases le_total x y with h | h
            · rw [max_eq_right h]; exact le_add_self
            · rw [max_eq_left h]; exact le_self_add
          exact h6 _ _
      refine (lintegral_mono_ae h1).trans ?_
      have a1 : AEMeasurable (fun ω => ‖Y j t ω‖ₑ ^ 4) P := (hYm j t).enorm.pow_const 4
      have a2 : AEMeasurable (fun ω => 2 * (‖Y j t ω‖ₑ ^ 4 + ‖W k t ω‖ₑ ^ 4)) P :=
        (a1.add ((hWm t).enorm.pow_const 4).aemeasurable).const_mul 2
      rw [lintegral_add_left' a2, lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
        lintegral_const_mul' _ _ (by simp), lintegral_add_left' a1, lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
      gcongr
      · exact hY4 j t
      · exact hbj j t
    refine mart_congr (mart_limit (fun j => (hY (φ j)).cross k)
      (K := fun t => 2 * (2 ^ 16 * B t + V t) + 2 * (4 * ((t : ℝ≥0∞) ^ 2 + B t))) (fun t => ?_)
      (fun j t => hb _ t) (Z := fun t ω => N t ω * W k t ω - timeInt t fun r => f₀ k r ω) fun t => ?_)
      (fun t => ((hNm t).mul (hW.adapted k t).measurable).sub (adapted_timeInt (hf₀p k) t)) fun t => ?_
    · have h1 := (hBt t).ne
      have h2 := (hVt t).ne
      exact lt_top_iff_ne_top.2 (by finiteness)
    · filter_upwards [hNl, hCl] with ω h1 h2 using ((h1.2 t).mul_const _).sub (h2 k t)
    · filter_upwards [hNl, hCl] with ω h1 h2 using (((h1.2 t).mul_const _).sub (h2 k t)).limsup_eq.symm
  refine ⟨φ, N, hφ, ⟨hf₀p, ?_, ?_, ⟨?_, Locally.of_prop m1⟩, fun k => ⟨?_, Locally.of_prop (m3 k)⟩,
    ⟨?_, Locally.of_prop m2⟩⟩, ?_⟩
  · filter_upwards [hAfin] with ω h T using (lintegral_mono fun r : ℝ => hd0 r.toNNReal ω).trans_lt (h T)
  · filter_upwards [hNl, ae_all_iff.2 fun j => (hY j).brk.zero] with ω h1 h2
    have h3 := h1.2 0
    simp only [h2] at h3
    exact (tendsto_nhds_unique tendsto_const_nhds h3).symm
  · filter_upwards [hNl] with ω h using h.1
  · filter_upwards [hNl, brown_cont hW k, hcoord] with ω h1 h2 h3
    refine (h1.1.mul h2).sub (timeInt_cont fun T => ?_)
    exact (h3 T).mono' ((hc.quad.cont k).measurable.comp (hur ω)).aestronglyMeasurable
      (ae_of_all _ fun r => hc.quad.growth k _)
  · filter_upwards [hNl, hAfin] with ω h1 h2
    refine (h1.1.pow 2).sub (timeInt_cont fun T => ?_)
    have h3 := (lintegral_mono fun r : ℝ => hd0 r.toNNReal ω).trans_lt (h2 T)
    have h4 := integrable_toReal_of_lintegral_ne_top (μ := volume.restrict (Icc (0 : ℝ) T))
      (hdm f₀ hf₀p ω).aemeasurable (by simpa [timeLInt] using h3.ne)
    exact h4.congr (ae_of_all _ fun r => (sq_tsum_toReal _).symm)
  · filter_upwards [hNl, ae_all_iff.2 hYe] with ω h1 h2 t
    simpa only [h2] using h1.2 t

end NoFeller.Exa
