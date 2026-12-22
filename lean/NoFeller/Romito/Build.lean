-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.End

@[expose] public section

/-!
# Heat-subtracted solutions with additive noise satisfy the energy inequality in the mean
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}

section coefficient

variable {ι : Type} {Φ : Diffusion Dom.torusZero ι}

theorem brk_const (hΦ : Φ.IsAdditive) (φ : E3 → E3) (v : Dom.torusZero.H) : brk Φ φ v = brk Φ φ 0 := by
  unfold brk; rw [hΦ v 0]

theorem brk_sum (b : Basis e τ μ) (F : Finset J) : ∑ i ∈ F, brk Φ (τ i).1 0 ≤ ‖Φ.G 0‖ ^ 2 := by
  have h := brk_sum_le (Φ := Φ) b.orth b.rep F 0
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => brk_nonneg Φ _ _, enorm_sq'] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h

end coefficient

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- A process with almost surely weakly continuous paths has a jointly measurable version. -/
theorem exists_weak_mod (b : Basis e τ μ) {z : ℝ≥0 → Ω → Dom.torusZero.H} (hz : ∀ t, Measurable (z t))
    (hc : ∀ᵐ ω ∂P, ∀ w, Continuous fun t => inner ℝ (z t ω) w) : ∃ z' : ℝ≥0 → Ω → Dom.torusZero.H,
      Measurable (Function.uncurry z') ∧ ∀ᵐ ω ∂P, ∀ t, z' t ω = z t ω := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  set z' : ℝ≥0 → Ω → Dom.torusZero.H := fun t ω => if ω ∈ N then 0 else z t ω with hz'
  have hcont : ∀ i ω, Continuous fun t => (inner ℝ (e i) (z' t ω) : ℝ) := fun i ω => by
    by_cases h : ω ∈ N
    · simpa [hz', h] using continuous_const
    · simp only [hz', h, ite_false]
      have h1 : ∀ w, Continuous fun t => inner ℝ (z t ω) w := by
        by_contra h1
        exact h (hN h1)
      simp only [real_inner_comm _ (e i)]
      exact h1 (e i)
  have hme : ∀ i t, Measurable fun ω => (inner ℝ (e i) (z' t ω) : ℝ) := fun i t =>
    (continuous_const.inner continuous_id : Continuous fun w : Dom.torusZero.H => (inner ℝ (e i) w : ℝ)).measurable.comp
      (Measurable.ite hNm measurable_const (hz t))
  have hco : ∀ i, Measurable fun p : ℝ≥0 × Ω => (inner ℝ (e i) (z' p.1 p.2) : ℝ) := fun i =>
    measurable_uncurry_of_continuous_of_measurable (hcont i) (hme i)
  refine ⟨z', ?_, ?_⟩
  · have := separable_L2 Dom.torusZero
    have : SecondCountableTopology Dom.torusZero.H := TopologicalSpace.Subtype.secondCountableTopology _
    refine measurable_of_tendsto_metrizable
      (f := fun n (p : ℝ≥0 × Ω) => ∑ i ∈ seqF J n, (inner ℝ (e i) (z' p.1 p.2) : ℝ) • e i) (fun n => ?_) ?_
    · exact Finset.measurable_fun_sum _ fun i _ => (hco i).smul_const _
    · rw [tendsto_pi_nhds]
      intro p
      exact (b.hasSum (z' p.1 p.2)).comp (seqF_tendsto J)
  · filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω t
    simp only [hz']
    rw [ite_eq_right hω]

/-- **The second moment of the dissipation of `z`.** -/
theorem dissip_sq [IsProbabilityMeasure P] (b : Basis e τ μ) {c : J → ℝ} {M : J → ℝ≥0 → Ω → ℝ}
    {z : ℝ≥0 → Ω → Dom.torusZero.H} (hz : Measurable (Function.uncurry z)) (hM : ∀ i, Sq ℱ P (M i) fun _ _ => c i)
    (hc : ∀ᵐ ω ∂P, ∀ w, Continuous fun t => inner ℝ (z t ω) w)
    (hez : ∀ i, ∀ᵐ ω ∂P, ∀ t, inner ℝ (e i) (z t ω) = -μ i * timeInt t (fun r => inner ℝ (e i) (z r ω)) + M i t ω)
    {G : ℝ} (hG : ∀ F : Finset J, ∑ i ∈ F, c i ≤ G) (hc0 : ∀ i, 0 ≤ c i) (t : ℝ≥0) :
    ∫⁻ ω, Dom.torusZero.dissip (z t ω) ^ 2 ∂P ≤ (91 * ENNReal.ofReal G) ^ 2 := by
  have hm : ∀ i, Measurable fun ω => (inner ℝ (e i) (z t ω) : ℝ) := fun i =>
    (continuous_const.inner continuous_id : Continuous fun w : Dom.torusZero.H => (inner ℝ (e i) w : ℝ)).measurable.comp
      (hz.comp (measurable_const.prodMk measurable_id))
  simp only [b.dissip_eq]
  refine (sum_sq (b := fun i => 91 * ENNReal.ofReal (c i))
    (fun i => (((hm i).pow_const 2).const_mul (μ i)).ennreal_ofReal.aemeasurable) fun i => ?_).trans ?_
  · have h1 := coord_four (hM i) (b.pos i) (z := fun r ω => inner ℝ (e i) (z r ω)) (by
      filter_upwards [hc, hez i] with ω h2 h3
      refine ⟨?_, h3⟩
      simp only [real_inner_comm _ (e i)]
      exact h2 (e i)) t
    have hμ : ENNReal.ofReal (μ i ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by have := b.pos i; positivity)).ne'
    have h2 : ∀ x : ℝ, ENNReal.ofReal (μ i * x ^ 2) ^ 2 = ENNReal.ofReal (μ i ^ 2) * ‖x‖ₑ ^ 4 := fun x => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (by have := b.pos i; positivity),
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
      ring
    simp only [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (μ i ^ 2) * ∫⁻ ω, ‖(inner ℝ (e i) (z t ω) : ℝ)‖ₑ ^ 4 ∂P
        ≤ ENNReal.ofReal (μ i ^ 2) * (8192 * ENNReal.ofReal (c i) ^ 2 / ENNReal.ofReal (μ i ^ 2)) := by gcongr
      _ = 8192 * ENNReal.ofReal (c i) ^ 2 := ENNReal.mul_div_cancel hμ ENNReal.ofReal_ne_top
      _ ≤ 91 ^ 2 * ENNReal.ofReal (c i) ^ 2 := by gcongr; norm_num
      _ = _ := (mul_pow _ _ _).symm
  · rw [ENNReal.tsum_mul_left]
    gcongr
    refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hc0 i]
    exact ENNReal.ofReal_le_ofReal (hG F)

theorem lap_pair (b : Basis e τ μ) (i : J) (v : Dom.torusZero.H) :
    Dom.torusZero.pair v (lap3 (τ i).1) = -μ i * inner ℝ (e i) v := by
  have h1 : ∀ x, lap3 (τ i).1 x = (-μ i) • (τ i).1 x := b.eig i
  have h2 := pair_eq_qt v (τ i)
  rw [b.rep i, real_inner_comm] at h2
  rw [← h2]
  unfold Dom.pair
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [h1, real_inner_smul_right]

theorem pair_e (b : Basis e τ μ) (i : J) (v : Dom.torusZero.H) :
    Dom.torusZero.pair v (τ i).1 = inner ℝ (e i) v := by
  rw [pair_eq_qt, b.rep i, real_inner_comm]

section solution

variable {ι : Type} {Φ : Diffusion Dom.torusZero ι} {h : Dom.torusZero.H} {u : ℝ≥0 → Ω → Dom.torusZero.H}

/-- The noise of one coordinate is a square integrable martingale with constant bracket density. -/
theorem noise_sq [IsProbabilityMeasure P] (hΦ : Φ.IsAdditive) (b : Basis e τ μ) (i : J)
    (hN : ∃ N : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, N 0 ω = 0) ∧ IsContLocalMart ℱ P N ∧
      IsContLocalMart ℱ P (fun t ω => N t ω ^ 2
        - timeInt t fun r => ∑' k, Dom.torusZero.pair (Φ.G (u r ω) k) (τ i).1 ^ 2) ∧
      ∀ᵐ ω ∂P, ∀ t, Dom.torusZero.pair (u t ω) (τ i).1
        = Dom.torusZero.pair h (τ i).1 + timeInt t (fun r => Dom.torusZero.drift (u r ω) (τ i).1) + N t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Sq ℱ P Y (fun _ _ => brk Φ (τ i).1 0) ∧ ∀ᵐ ω ∂P, ∀ t,
      inner ℝ (e i) (u t ω) = inner ℝ (e i) h + timeInt t (fun r => Dom.torusZero.drift (u r ω) (τ i).1) + Y t ω := by
  obtain ⟨N, h0, hN, hB, hn⟩ := hN
  have e1 : (fun (t : ℝ≥0) ω => N t ω ^ 2 - timeInt t fun r => ∑' k, Dom.torusZero.pair (Φ.G (u r ω) k) (τ i).1 ^ 2)
      = fun t ω => N t ω ^ 2 - timeInt t fun _ => brk Φ (τ i).1 0 := by
    funext t ω
    congr 2
    funext r
    exact brk_const hΦ _ _
  rw [e1] at hB
  obtain ⟨Y, hY, hYe⟩ := exists_sq (f := fun _ _ => brk Φ (τ i).1 0) h0 hN hB (fun _ _ => brk_nonneg Φ _ _)
    (fun _ => measurable_const) (fun T => by
      simp only [timeLInt_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hYe, hn] with ω h1 h2 t
  rw [h1, ← pair_e b, h2 t, pair_e b]

/-- One coordinate of the linear equation on one path. -/
theorem z_coord (b : Basis e τ μ) (i : J) {u z : ℝ≥0 → Dom.torusZero.H} {m : ℝ≥0 → ℝ}
    (hz : ∀ t, Dom.torusZero.pair (z t) (τ i).1 = timeInt t (fun r => Dom.torusZero.pair (z r) (lap3 (τ i).1))
      + (Dom.torusZero.pair (u t) (τ i).1 - Dom.torusZero.pair h (τ i).1
        - timeInt t fun r => Dom.torusZero.drift (u r) (τ i).1))
    (hm : ∀ t, inner ℝ (e i) (u t) = inner ℝ (e i) h + timeInt t (fun r => Dom.torusZero.drift (u r) (τ i).1) + m t)
    (t : ℝ≥0) : inner ℝ (e i) (z t) = -μ i * timeInt t (fun r => inner ℝ (e i) (z r)) + m t := by
  have h4 := hz t
  simp only [lap_pair b, pair_e b] at h4
  have h5 : timeInt t (fun r => -μ i * inner ℝ (e i) (z r)) = -μ i * timeInt t fun r => inner ℝ (e i) (z r) :=
    integral_const_mul _ _
  rw [h4, h5, hm t]
  ring

end solution

theorem timeLInt_mean {g : ℝ≥0 → Ω → ℝ≥0∞} [SFinite P] (hg : Measurable (Function.uncurry g)) {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ∀ r, ∫⁻ ω, g r ω ∂P ≤ B) (T : ℝ≥0) : ∫⁻ ω, timeLInt T (fun r => g r ω) ∂P < ⊤ := by
  have hj : Measurable fun p : Ω × ℝ => g p.2.toNNReal p.1 :=
    hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  simp only [timeLInt]
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine (lintegral_mono fun r : ℝ => h r.toNNReal).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hB (measure_lt_top _ _)

theorem z4_fin [IsProbabilityMeasure P] (b : Basis e τ μ) {c : J → ℝ} {M : J → ℝ≥0 → Ω → ℝ}
    {z : ℝ≥0 → Ω → Dom.torusZero.H} (hz : Measurable (Function.uncurry z)) (hM : ∀ i, Sq ℱ P (M i) fun _ _ => c i)
    (hc : ∀ᵐ ω ∂P, ∀ w, Continuous fun t => inner ℝ (z t ω) w)
    (hez : ∀ i, ∀ᵐ ω ∂P, ∀ t, inner ℝ (e i) (z t ω) = -μ i * timeInt t (fun r => inner ℝ (e i) (z r ω)) + M i t ω)
    {G : ℝ} (hG : ∀ F : Finset J, ∑ i ∈ F, c i ≤ G) (hc0 : ∀ i, 0 ≤ c i) (T : ℝ≥0) :
    ∫⁻ ω, timeLInt T (fun r => Dom.torusZero.dissip (z r ω) ^ 2) ∂P < ⊤ := by
  have hB : (91 * ENNReal.ofReal G) ^ 2 < ⊤ := ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  have hg : Measurable (Function.uncurry fun (r : ℝ≥0) ω => Dom.torusZero.dissip (z r ω) ^ 2) :=
    ((measurable_dissip _).comp hz).pow_const 2
  exact timeLInt_mean hg hB (dissip_sq b hz hM hc hez hG hc0) T

theorem z4_ae {z : ℝ≥0 → Ω → Dom.torusZero.H} (hz : Measurable (Function.uncurry z))
    (h : ∀ T, ∫⁻ ω, timeLInt T (fun r => Dom.torusZero.dissip (z r ω) ^ 2) ∂P < ⊤) :
    ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => Dom.torusZero.dissip (z r ω) ^ 2) < ⊤ := by
  have h1 : ∀ n : ℕ, ∀ᵐ ω ∂P, timeLInt (n : ℝ≥0) (fun r => Dom.torusZero.dissip (z r ω) ^ 2) < ⊤ := fun n => by
    refine ae_lt_top ?_ (h n).ne
    exact measurable_timeLInt_at (a := fun r ω => Dom.torusZero.dissip (z r ω) ^ 2)
      (((measurable_dissip _).comp hz).pow_const 2) (measurable_const (a := (n : ℝ≥0)))
  filter_upwards [ae_all_iff.2 h1] with ω h2 T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (timeLInt_mono_time hn).trans_lt (h2 n)

/-- **A heat-subtracted solution with additive noise has the structure `SubSol`.** -/
theorem exists_subsol {ι : Type} {Φ : Diffusion Dom.torusZero ι} (hΦ : Φ.IsAdditive)
    {h : Dom.torusZero.H} (X : WeakSol Φ h Ω) (hX : X.IsHeatSubtracted) (b : Basis e τ μ) :
    letI := X.mΩ
    ∃ (z : ℝ≥0 → Ω → Dom.torusZero.H) (M : J → ℝ≥0 → Ω → ℝ),
      SubSol X.ℱ X.P h e τ μ (fun i => brk Φ (τ i).1 0) X.u z M := by
  letI := X.mΩ
  haveI := X.prob
  obtain ⟨z₀, hzm, hz1, hz2, S, h0S, -, hbal⟩ := hX
  have hN := fun i => noise_sq hΦ b i (X.equation (τ i).1 (τ i).2)
  choose M hM hMe using hN
  obtain ⟨z, hz, hze⟩ := exists_weak_mod (P := X.P) b hzm (hz1.mono fun ω h1 => h1.2.1)
  have hzc : ∀ᵐ ω ∂X.P, ∀ w, Continuous fun t => inner ℝ (z t ω) w := by
    filter_upwards [hze, hz1] with ω h1 h2 w
    simp only [h1]
    exact h2.2.1 w
  have hez : ∀ i, ∀ᵐ ω ∂X.P, ∀ t, inner ℝ (e i) (z t ω)
      = -μ i * timeInt t (fun r => inner ℝ (e i) (z r ω)) + M i t ω := fun i => by
    filter_upwards [hze, hz1, hMe i] with ω h1 h2 h3 t
    simp only [h1]
    exact z_coord b i (u := fun r => X.u r ω) (z := fun r => z₀ r ω) (h2.2.2 (τ i).1 (τ i).2) h3 t
  have hz4 := z4_fin b hz hM hzc hez (brk_sum b) fun i => brk_nonneg Φ _ _
  have hbal' : ∀ᵐ ω ∂X.P, ∀ n, Dom.torusZero.balance (fun r => X.u r ω - z₀ r ω) (fun r => z₀ r ω)
      (TopologicalSpace.denseSeq ℝ≥0 n) ≤ Dom.torusZero.balance (fun r => X.u r ω - z₀ r ω) (fun r => z₀ r ω) 0 :=
    ae_all_iff.2 fun n => hbal 0 h0S _ zero_le
  refine ⟨z, M, prog_measurable X.progressive, fun r => X.progressive.adapted r, hz, ?_, hM, hMe, hez, hz4⟩
  filter_upwards [hze, hz1, hz2, X.weakCont, X.initial, X.gradient, z4_ae hz hz4, hbal', hzc]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h10 : (fun r => z r ω) = fun r => z₀ r ω := funext h1
  refine ⟨h4, h9, h5, ?_, h6, h7, fun T => ?_, fun n => ?_⟩
  · simp only [h1, h2.1]
  · simp only [h1]
    exact (h3 T).2
  · simp only [h1]
    exact h8 n

/-- **Romito's class is contained in the class of stopped-energy solutions, for additive noise.** -/
theorem isStopped {ι : Type} [Countable ι] {Φ : Diffusion Dom.torusZero ι} (hΦ : Φ.IsAdditive)
    {h : Dom.torusZero.H} (X : WeakSol Φ h Ω) (hX : X.IsHeatSubtracted) : X.IsStopped := by
  letI := X.mΩ
  haveI := X.prob
  obtain ⟨J, e, τ, μ, h1, h2, h3, h4, h5⟩ := exists_eigenbasis
  have b : Basis e τ μ := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨z, M, S⟩ := exists_subsol hΦ X hX b
  rintro σ hσ ⟨T, hT⟩
  have hσo : IsOpt X.ℱ σ := fun t => by
    have := hσ.measurableSet_lt t
    simpa only [WithTop.coe_lt_coe] using this
  have h6 := S.mean b X.progressive hσo hT (sq_nonneg ‖Φ.G 0‖) (brk_sum b)
  have iσ : Integrable (fun ω => (σ ω : ℝ)) X.P :=
    Integrable.of_bound hσo.measurable.coe_nnreal_real.aestronglyMeasurable (T : ℝ) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (σ ω).coe_nonneg]
      exact_mod_cast hT ω)
  have h7 : ∫⁻ ω, timeLInt (σ ω) (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P
      = ENNReal.ofReal (‖Φ.G 0‖ ^ 2 * ∫ ω, (σ ω : ℝ) ∂X.P) := by
    have : ∀ r ω, Φ.G (X.u r ω) = Φ.G 0 := fun r ω => hΦ _ _
    simp only [this, timeLInt_const]
    rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.ofReal_mul (sq_nonneg _), ← enorm_sq',
      ofReal_integral_eq_lintegral_ofReal iσ (ae_of_all _ fun ω => (σ ω).coe_nonneg)]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [h7]
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  have h8 : ∀ ω, ‖X.u (σ ω) ω‖ₑ ^ 2 + 2 * timeLInt (σ ω) (fun r => Dom.torusZero.dissip (X.u r ω))
      = 2 * (‖X.u (σ ω) ω‖ₑ ^ 2 / 2 + timeLInt (σ ω) fun r => Dom.torusZero.dissip (X.u r ω)) := fun ω => by
    rw [mul_add, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  simp only [h8]
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have h9 : 0 ≤ ∫ ω, (σ ω : ℝ) ∂X.P := integral_nonneg fun ω => (σ ω).coe_nonneg
  calc 2 * ∫⁻ ω, (‖X.u (σ ω) ω‖ₑ ^ 2 / 2 + timeLInt (σ ω) fun r => Dom.torusZero.dissip (X.u r ω)) ∂X.P
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖h‖ ^ 2 / 2 + ‖Φ.G 0‖ ^ 2 * (∫ ω, (σ ω : ℝ) ∂X.P) / 2) := by
        rw [ENNReal.ofReal_ofNat]; gcongr
    _ = ENNReal.ofReal (‖h‖ ^ 2 + ‖Φ.G 0‖ ^ 2 * ∫ ω, (σ ω : ℝ) ∂X.P) := by
        rw [← ENNReal.ofReal_mul two_pos.le]; congr 1; ring
    _ = _ := by rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← enorm_sq']

end NoFeller.Rom
