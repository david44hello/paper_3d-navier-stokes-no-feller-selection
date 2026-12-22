-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Drive
public import NoFeller.LocalEvent.Incr

@[expose] public section

/-!
# The driving path as a square integrable martingale in `H`
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {D : Dom} {ι : Type} {Φ : Diffusion D ι}

/-- What is used of a weak solution whose coefficient has a finite mean square. -/
structure NoiseSol (Φ : Diffusion D ι) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (h : D.H)
    (u : ℝ≥0 → Ω → D.H) : Prop where
  prog : IsProgressive ℱ u
  weak : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => inner ℝ (u t ω) v
  initial : ∀ᵐ ω ∂P, u 0 ω = h
  mart : ∀ φ, D.IsSolTest φ → ∃ N : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, N 0 ω = 0) ∧ IsContLocalMart ℱ P N ∧
      IsContLocalMart ℱ P (fun t ω => N t ω ^ 2 - timeInt t fun r => brk Φ φ (u r ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, noise h (fun r => u r ω) φ t = N t ω
  fin : ∀ T, ∫⁻ ω, timeLInt T (fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ∂P < ⊤

/-- `E ∫ₛᵗ |G(u)|²`. -/
noncomputable def mass (Φ : Diffusion D ι) (P : Measure Ω) (u : ℝ≥0 → Ω → D.H) (s t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ r in Ioc (s : ℝ) t, ‖Φ.G (u r.toNNReal ω)‖ₑ ^ 2) ∂P

variable {h : D.H} {u : ℝ≥0 → Ω → D.H}

theorem mass_lt (S : NoiseSol Φ P ℱ h u) (s t : ℝ≥0) : mass Φ P u s t < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (S.fin t)
  exact lintegral_mono_set fun r hr => ⟨s.coe_nonneg.trans hr.1.le, hr.2⟩

/-! ### The brackets -/

theorem enorm_sq' {F : Type*} [SeminormedAddCommGroup F] (x : F) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem enormG_sum (v : D.H) : ‖Φ.G v‖ₑ ^ 2 = ∑' k, ‖Φ.G v k‖ₑ ^ 2 := by
  have hs : HasSum (fun k => ‖Φ.G v k‖ ^ 2) (‖Φ.G v‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) (Φ.G v)
    simpa using this
  simp only [enorm_sq']
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]

theorem brk_eq (φ : testSpace D) (v : D.H) :
    ENNReal.ofReal (brk Φ φ.1 v) = ∑' k, ENNReal.ofReal ((inner ℝ (Φ.G v k) (qt φ) : ℝ) ^ 2) := by
  have hs : HasSum (fun k => ‖Φ.G v k‖ ^ 2) (‖Φ.G v‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) (Φ.G v)
    simpa using this
  have h1 : Summable fun k => (inner ℝ (Φ.G v k) (qt φ) : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hs.summable.mul_right (‖qt φ‖ ^ 2))
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  unfold brk
  simp only [pair_eq_qt]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1

theorem brk_le_qt (φ : testSpace D) (v : D.H) :
    ENNReal.ofReal (brk Φ φ.1 v) ≤ ‖qt φ‖ₑ ^ 2 * ‖Φ.G v‖ₑ ^ 2 := by
  rw [brk_eq, enormG_sum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [enorm_sq', enorm_sq', ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs, mul_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

variable {J : Set ℕ} {e : J → D.H} {τ : J → testSpace D} {ψ : ℕ → testSpace D}

/-- Bessel's inequality for the brackets of an orthonormal family. -/
theorem brk_sum_le (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i) (s : Finset J) (v : D.H) :
    ∑ i ∈ s, ENNReal.ofReal (brk Φ (τ i).1 v) ≤ ‖Φ.G v‖ₑ ^ 2 := by
  simp only [brk_eq, hτ]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, enormG_sum]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, enorm_sq']
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := he.sum_inner_products_le (Φ.G v k) (s := s)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

/-! ### The tested noise -/

variable [Countable ι] [IsProbabilityMeasure P]

theorem brk_fin (S : NoiseSol Φ P ℱ h u) (φ : testSpace D) (T : ℝ≥0) :
    ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (brk Φ φ.1 (u r ω))) ∂P < ⊤ := by
  have hc : ‖qt φ‖ₑ ^ 2 ≠ ⊤ := by finiteness
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hc.lt_top (S.fin T))
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  simp only [timeLInt]
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun r => brk_le_qt φ _

/-- The tested noise is a square integrable martingale. -/
theorem noise_mart (S : NoiseSol Φ P ℱ h u) (φ : testSpace D) : ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y ℱ P ∧
    (∀ᵐ ω ∂P, ∀ t, Y t ω = noise h (fun r => u r ω) φ.1 t) ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
    ∀ s t, s ≤ t → ∫⁻ ω, ‖Y t ω - Y s ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (∫⁻ r in Ioc (s : ℝ) t, ENNReal.ofReal (brk Φ φ.1 (u r.toNNReal ω))) ∂P := by
  obtain ⟨N, h0, hN, hB, hn⟩ := S.mart φ.1 φ.2
  have hf0 : ∀ (r : ℝ≥0) ω, 0 ≤ brk Φ φ.1 (u r ω) := fun r ω => brk_nonneg Φ φ.1 _
  have hfm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => brk Φ φ.1 (u r ω)) :=
    (measurable_brk Φ φ.2.1).comp (prog_measurable S.prog)
  obtain ⟨Y, hY, hYe⟩ := exists_mart_version h0 hN hB hf0 hfm (brk_fin S φ)
  refine ⟨Y, hY, ?_, ?_, fun s t hst => incr_le h0 hN hB hf0 hfm (brk_fin S φ) hY hYe hst⟩
  · filter_upwards [hYe, hn] with ω h1 h2 t
    rw [h1, h2]
  · filter_upwards [hYe, h0] with ω h1 h2
    rw [h1, h2]

theorem noise_mart_le (φ : testSpace D) (s t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ r in Ioc (s : ℝ) t, ENNReal.ofReal (brk Φ φ.1 (u r.toNNReal ω))) ∂P
      ≤ ‖qt φ‖ₑ ^ 2 * mass Φ P u s t := by
  have hc : ‖qt φ‖ₑ ^ 2 ≠ ⊤ := by finiteness
  unfold mass
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  simp only
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun r => brk_le_qt φ _

theorem tonelli_sum {J : Type*} (μ : Measure ℝ) [SFinite μ] (s : Finset J) {g : J → Ω → ℝ → ℝ≥0∞}
    (hg : ∀ i, Measurable fun p : Ω × ℝ => g i p.1 p.2) :
    ∑ i ∈ s, ∫⁻ ω, (∫⁻ r, g i ω r ∂μ) ∂P = ∫⁻ ω, (∫⁻ r, ∑ i ∈ s, g i ω r ∂μ) ∂P := by
  rw [← lintegral_finsetSum s fun i _ => (hg i).lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  exact (lintegral_finsetSum s fun i _ => (hg i).comp (measurable_const.prodMk measurable_id)).symm

/-- The noise of an orthonormal family of tests exceeds `l` with probability at most `E ∫|G(u)|² / l`. -/
theorem family_prob (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (T : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ T, ∃ s : Finset J, l < ∑ i ∈ s, noise h (fun r => u r ω) (τ i).1 t ^ 2}
      ≤ mass Φ P u 0 T / ENNReal.ofReal l := by
  choose Y hY hYe hY0 hYi using fun i => noise_mart S (τ i)
  have hae : ∀ᵐ ω ∂P, (∀ v : D.H, Continuous fun t => inner ℝ (u t ω) v) ∧
      ∀ i t, Y i t ω = noise h (fun r => u r ω) (τ i).1 t := by
    filter_upwards [S.weak, ae_all_iff.2 hYe] with ω h1 h2 using ⟨h1, h2⟩
  have hc : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => Y i t ω := by
    filter_upwards [hae] with ω ⟨h1, h2⟩ i
    simp only [h2]
    exact noise_continuous h h1 (τ i)
  have hsum : ∀ s : Finset J, ∑ i ∈ s, ∫⁻ ω, ‖Y i T ω‖ₑ ^ 2 ∂P ≤ mass Φ P u 0 T := by
    intro s
    have hm : ∀ i, Measurable fun p : Ω × ℝ => ENNReal.ofReal (brk Φ (τ i).1 (u p.2.toNNReal p.1)) :=
      fun i => (((measurable_brk Φ (τ i).2.1).comp (prog_measurable S.prog)).comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
    calc ∑ i ∈ s, ∫⁻ ω, ‖Y i T ω‖ₑ ^ 2 ∂P
        ≤ ∑ i ∈ s, ∫⁻ ω, (∫⁻ r in Ioc ((0 : ℝ≥0) : ℝ) T,
            ENNReal.ofReal (brk Φ (τ i).1 (u r.toNNReal ω))) ∂P := by
          refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq (lintegral_congr_ae ?_))
            (hYi i 0 T zero_le)
          filter_upwards [hY0 i] with ω h1
          rw [h1, sub_zero]
      _ = ∫⁻ ω, (∫⁻ r in Ioc ((0 : ℝ≥0) : ℝ) T,
            ∑ i ∈ s, ENNReal.ofReal (brk Φ (τ i).1 (u r.toNNReal ω))) ∂P := by
          exact tonelli_sum (P := P) (volume.restrict (Ioc ((0 : ℝ≥0) : ℝ) T)) s
            (g := fun i ω r => ENNReal.ofReal (brk Φ (τ i).1 (u r.toNNReal ω))) hm
      _ ≤ mass Φ P u 0 T := lintegral_mono fun ω => lintegral_mono fun r => brk_sum_le he hτ s _
  have hE : {ω | ∃ t ≤ T, ∃ s : Finset J, l < ∑ i ∈ s, noise h (fun r => u r ω) (τ i).1 t ^ 2}
      ≤ᵐ[P] ⋃ s : Finset J, {ω | ∃ t ≤ T, l < ∑ i ∈ s, Y i t ω ^ 2} := by
    filter_upwards [hae] with ω ⟨_, h2⟩
    rintro ⟨t, ht, s, h3⟩
    refine mem_iUnion.2 ⟨s, t, ht, ?_⟩
    simpa only [h2] using h3
  refine (measure_mono_ae hE).trans ?_
  have hdir : Directed (· ⊆ ·) fun s : Finset J => {ω | ∃ t ≤ T, l < ∑ i ∈ s, Y i t ω ^ 2} := by
    refine Monotone.directed_le fun s s' hss => ?_
    rintro ω ⟨t, ht, h3⟩
    exact ⟨t, ht, h3.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hss fun _ _ _ => sq_nonneg _)⟩
  rw [hdir.measure_iUnion]
  refine iSup_le fun s => (doob s hY hc T hl).trans ?_
  gcongr
  exact hsum s

/-- A test with zero solenoidal part has no noise. -/
theorem noise_null (S : NoiseSol Φ P ℱ h u) {χ : testSpace D} (hχ : qt χ = 0) :
    ∀ᵐ ω ∂P, ∀ t, noise h (fun r => u r ω) χ.1 t = 0 := by
  obtain ⟨Y, hY, hYe, hY0, hYi⟩ := noise_mart S χ
  have h1 : ∀ t, ∀ᵐ ω ∂P, Y t ω = 0 := by
    intro t
    have h2 := (hYi 0 t zero_le).trans (noise_mart_le (P := P) (u := u) χ 0 t)
    have h0 : ‖qt χ‖ₑ ^ 2 = 0 := by rw [enorm_sq', norm_eq_zero.2 hχ]; simp
    rw [h0] at h2
    have h3 : ∫⁻ ω, ‖Y t ω - Y 0 ω‖ₑ ^ 2 ∂P = 0 := le_antisymm (h2.trans (by simp)) zero_le
    have h4 := (lintegral_eq_zero_iff' (((hY.integrable t).1.sub (hY.integrable 0).1).enorm.pow_const 2)).1 h3
    filter_upwards [h4, hY0] with ω h5 h6
    simpa [h6] using h5
  filter_upwards [S.weak, hYe, ae_all_iff.2 fun n => h1 (TopologicalSpace.denseSeq ℝ≥0 n)] with ω h2 h3 h4
  have h5 := (noise_continuous h h2 χ).ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    (continuous_const (y := (0 : ℝ))) (by
      rintro _ ⟨n, rfl⟩
      simp only
      rw [← h3, h4])
  exact fun t => congrFun h5 t

/-- Almost every path has a driving path in `H`. -/
theorem ae_drivePath (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) :
    ∀ᵐ ω ∂P, DrivePath h e τ ψ fun r => u r ω := by
  choose c hc using fun n => Finsupp.mem_span_range_iff_exists_finsupp.1 (hψ n)
  have h1 : ∀ᵐ ω ∂P, ∀ n t,
      noise h (fun r => u r ω) (ψ n - (c n).sum fun i a => a • τ i).1 t = 0 := by
    refine ae_all_iff.2 fun n => noise_null S ?_
    rw [map_sub, map_finsuppSum, ← hc n, sub_eq_zero]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_smul, hτ]
  have h2 : ∀ T : ℕ, ∀ᵐ ω ∂P, ∃ l : ℝ, ∀ t ≤ (T : ℝ≥0), ∀ s : Finset J,
      ∑ i ∈ s, noise h (fun r => u r ω) (τ i).1 t ^ 2 ≤ l := by
    intro T
    have h3 : ∀ n : ℕ, P {ω | ¬ ∃ l : ℝ, ∀ t ≤ (T : ℝ≥0), ∀ s : Finset J,
        ∑ i ∈ s, noise h (fun r => u r ω) (τ i).1 t ^ 2 ≤ l} ≤ mass Φ P u 0 T * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      refine (measure_mono fun ω hω => ?_).trans ((family_prob S he hτ T (l := ((n + 1 : ℕ) : ℝ))
        (by positivity)).trans ?_)
      · by_contra h4
        refine hω ⟨((n + 1 : ℕ) : ℝ), fun t ht s => ?_⟩
        by_contra h5
        exact h4 ⟨t, ht, s, not_le.1 h5⟩
      · rw [ENNReal.ofReal_natCast, div_eq_mul_inv]
    have h4 : Tendsto (fun n : ℕ => mass Φ P u 0 T * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have h5 := ENNReal.Tendsto.const_mul (a := mass Φ P u 0 T)
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr (mass_lt S 0 T).ne)
      simpa using h5
    exact le_antisymm (ge_of_tendsto' h4 h3) zero_le
  filter_upwards [S.weak, h1, ae_all_iff.2 h2] with ω h3 h4 h5
  refine ⟨h3, h5, fun n t => ⟨c n, (hc n).symm, ?_⟩⟩
  obtain ⟨Λ, hΛ⟩ := exists_noiseL h h3 t
  have h6 := h4 n t
  rw [← hΛ, map_sub, map_finsuppSum, sub_eq_zero, hΛ] at h6
  rw [h6]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [map_smul, hΛ, smul_eq_mul]

/-! ### The driving process -/

/-- The pairing of the driving process with a vector is a square integrable martingale. -/
theorem drive_mart (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) (v : D.H) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y ℱ P ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = inner ℝ (drive h e τ (fun r => u r ω) t) v) ∧
      ∀ s t, s ≤ t → ∫⁻ ω, ‖Y t ω - Y s ω‖ₑ ^ 2 ∂P ≤ ‖v‖ₑ ^ 2 * mass Φ P u s t := by
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  set φ : ℕ → testSpace D := fun n => ∑ i ∈ s n, (inner ℝ (e i) v : ℝ) • τ i with hφ
  have hq : ∀ n, ‖qt (φ n)‖ₑ ^ 2 ≤ ‖v‖ₑ ^ 2 := by
    intro n
    have h1 : qt (φ n) = ∑ i ∈ s n, (inner ℝ (e i) v : ℝ) • e i := by
      rw [hφ, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hτ]
    rw [enorm_sq', enorm_sq']
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ‖qt (φ n)‖ ^ 2 = ∑ i ∈ s n, ‖(inner ℝ (e i) v : ℝ)‖ ^ 2 := by
      rw [h1]
      have h3 := he.inner_sum (fun i => (inner ℝ (e i) v : ℝ)) (fun i => (inner ℝ (e i) v : ℝ)) (s n)
      rw [real_inner_self_eq_norm_sq] at h3
      refine h3.trans (Finset.sum_congr rfl fun i _ => ?_)
      simp [sq]
    rw [h2]
    exact he.sum_inner_products_le v
  choose Y hY hYe hY0 hYi using fun n => noise_mart S (φ n)
  have hinc : ∀ n a b, a ≤ b → ∫⁻ ω, ‖Y n b ω - Y n a ω‖ₑ ^ 2 ∂P ≤ ‖v‖ₑ ^ 2 * mass Φ P u a b := by
    intro n a b hab
    refine (hYi n a b hab).trans ((noise_mart_le (φ n) a b).trans ?_)
    exact mul_le_mul' (hq n) le_rfl
  have hgood : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => Y n t ω) atTop
      (𝓝 (inner ℝ (drive h e τ (fun r => u r ω) t) v)) := by
    filter_upwards [ae_drivePath S he hτ hψ, ae_all_iff.2 hYe] with ω h1 h2 t
    have h3 := (h1.inner_hasSum he t v).comp hs
    refine h3.congr fun n => ?_
    obtain ⟨Λ, hΛ⟩ := exists_noiseL h h1.weak t
    rw [h2 n t, ← hΛ, hφ, map_sum]
    simp only [Function.comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hΛ, smul_eq_mul, mul_comm]
  have hb : ∀ n t, ∫⁻ ω, ‖Y n t ω‖ₑ ^ 2 ∂P ≤ ‖v‖ₑ ^ 2 * mass Φ P u 0 t := by
    intro n t
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hinc n 0 t zero_le)
    filter_upwards [hY0 n] with ω h1
    rw [h1, sub_zero]
  have hvt : ‖v‖ₑ ^ 2 ≠ ⊤ := by finiteness
  have hYl : ∀ᵐ ω ∂P, ∀ t, limsup (fun n => Y n t ω) atTop
      = inner ℝ (drive h e τ (fun r => u r ω) t) v := by
    filter_upwards [hgood] with ω h1 t using (h1 t).limsup_eq
  refine ⟨_, mart_limit hY (fun t => ENNReal.mul_lt_top hvt.lt_top (mass_lt S 0 t)) hb
    (Z := fun t ω => inner ℝ (drive h e τ (fun r => u r ω) t) v) fun t => ?_, hYl, fun a b hab => ?_⟩
  · filter_upwards [hgood] with ω h1 using h1 t
  · refine lintegral_sq_le_of_tendsto (F := fun n ω => Y n b ω - Y n a ω)
      (fun n => ((hY n).integrable b).1.sub ((hY n).integrable a).1) (fun n => hinc n a b hab) ?_
    filter_upwards [hgood, hYl] with ω h1 h2
    rw [h2, h2]
    exact (h1 b).sub (h1 a)

/-- The driving process exceeds `l` with probability at most `E ∫|G(u)|² / l`. -/
theorem drive_prob (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) (T : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ T, l < ‖drive h e τ (fun r => u r ω) t‖ ^ 2} ≤ mass Φ P u 0 T / ENNReal.ofReal l := by
  refine (measure_mono_ae ?_).trans (family_prob S he hτ T hl)
  filter_upwards [ae_drivePath S he hτ hψ] with ω h1
  rintro ⟨t, ht, h2⟩
  obtain ⟨s, hs⟩ := ((h1.norm_sq he t).eventually_const_lt h2).exists
  exact ⟨t, ht, s, hs⟩

end NoFeller.Evt
