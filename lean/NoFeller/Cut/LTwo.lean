-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Core

@[expose] public section

/-!
# Square integrable functions: tools
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

section Norm

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {F : Type*} [NormedAddCommGroup F]

theorem memLp_of_le {g : X → F} {N : ℝ} (h : eLpNorm g 2 μ ≤ ENNReal.ofReal N) : MemLp g 2 μ :=
  memLp_iff.2 (h.trans_lt ENNReal.ofReal_lt_top)

theorem lintegral_sq_le {g : X → F} {N : ℝ} (hN : 0 ≤ N) (h : eLpNorm g 2 μ ≤ ENNReal.ofReal N) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (N ^ 2) := by
  have hm := (memLp_of_le h).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm] at h
  have h1 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h1
  simp only [ENNReal.toReal_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at h1
  rw [ENNReal.ofReal_rpow_of_nonneg hN zero_le_two] at h1
  simpa using h1

theorem eLpNorm_of_lintegral {g : X → F} (hm : AEStronglyMeasurable g μ) {N : ℝ} (hN : 0 ≤ N)
    (h : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (N ^ 2)) : eLpNorm g 2 μ ≤ ENNReal.ofReal N := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  have h1 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ ≤ ENNReal.ofReal (N ^ 2) := by simpa using h
  refine (ENNReal.rpow_le_rpow h1 (by simp)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by simp)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
  simp

theorem integrable_sq_of {g : X → F} (h : MemLp g 2 μ) : Integrable (fun x => ‖g x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

theorem integral_sq_le {g : X → F} {N : ℝ} (hN : 0 ≤ N) (h : eLpNorm g 2 μ ≤ ENNReal.ofReal N) :
    ∫ x, ‖g x‖ ^ 2 ∂μ ≤ N ^ 2 := by
  have h1 := integrable_sq_of (memLp_of_le h)
  have h2 := lintegral_sq_le hN h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    h1.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h2)
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem eLpNorm_of_integral {g : X → F} (hm : AEStronglyMeasurable g μ) {N : ℝ} (hN : 0 ≤ N)
    (hi : Integrable (fun x => ‖g x‖ ^ 2) μ) (h : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ N ^ 2) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal N := by
  refine eLpNorm_of_lintegral hm hN ?_
  have h1 := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)] at h1
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem eLpNorm_add_ofReal {f g : X → F} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : eLpNorm f 2 μ ≤ ENNReal.ofReal M) (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal N) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ ENNReal.ofReal (M + N) := by
  rw [ENNReal.ofReal_add hM hN]
  exact (eLpNorm_add_le (f := f) (g := g) one_le_two).trans (add_le_add hf hg)

theorem eLpNorm_sub_ofReal {f g : X → F} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : eLpNorm f 2 μ ≤ ENNReal.ofReal M) (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal N) :
    eLpNorm (fun x => f x - g x) 2 μ ≤ ENNReal.ofReal (M + N) := by
  rw [ENNReal.ofReal_add hM hN]
  exact (eLpNorm_sub_le (f := f) (g := g) one_le_two).trans (add_le_add hf hg)

end Norm

/-! ### A supremum bound by two derivatives in `L²` -/

theorem abs_integral_mul_le {R : ℝ} {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hoff : ∀ z, R < ‖z‖ → f z = 0) {M N : ℝ} (hM : 0 ≤ M)
    (h1 : ∫ z in closedBall 0 R, f z ^ 2 ≤ M ^ 2) (hN : 0 ≤ N)
    (h2 : ∫ z in closedBall 0 R, g z ^ 2 ≤ N ^ 2) : |∫ z, f z * g z| ≤ M * N := by
  have e : ∫ z, f z * g z = ∫ z in closedBall 0 R, f z * g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hoff z (by simpa using hz), zero_mul]).symm
  rw [e]
  have h3 := norm_integral_le_integral_norm (μ := volume.restrict (closedBall (0 : E3) R))
    fun z => f z * g z
  simp only [Real.norm_eq_abs, abs_mul] at h3
  refine (h3.trans (cs_ball hf hg)).trans ?_
  exact mul_le_mul (Real.sqrt_le_iff.2 ⟨hM, h1⟩) (Real.sqrt_le_iff.2 ⟨hN, h2⟩)
    (Real.sqrt_nonneg _) hM

theorem sup_bound : ∃ C, 0 < C ∧ ∀ {f : E3 → ℝ} {N N' : ℝ}, ContDiff ℝ ∞ f → 0 ≤ N → 0 ≤ N' →
    eLpNorm f 2 volume ≤ ENNReal.ofReal N → eLpNorm (lap f) 2 volume ≤ ENNReal.ofReal N' →
    ∀ x, |f x| ≤ C * (N + N') := by
  obtain ⟨C1, hC1, h1⟩ := nk_bounds
  obtain ⟨C2, hC2, h2⟩ := kap_bounds
  set I := ∫ z in closedBall (0 : E3) 1, (‖z‖⁻¹) ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => by positivity
  have hv := vB_nonneg
  refine ⟨C1 * √I + C2 * √vB + 1, by positivity, ?_⟩
  intro f N N' hf hN hN' hfN hlN x
  -- translate
  set F : E3 → ℝ := fun z => f (z - -x) with hF
  have hFs : ContDiff ℝ ∞ F := hf.comp (contDiff_id.sub contDiff_const)
  have sq : ∀ {g : E3 → ℝ} {N : ℝ}, 0 ≤ N → eLpNorm g 2 volume ≤ ENNReal.ofReal N →
      ∫ z in closedBall (0 : E3) 1, g (z - -x) ^ 2 ≤ N ^ 2 := by
    intro g N hN h
    have h3 := integral_sq_le hN h
    have h4 := integrable_sq_of (memLp_of_le h)
    simp only [Real.norm_eq_abs, sq_abs] at h3 h4
    refine (setIntegral_le_integral (h4.comp_sub_right (-x))
      (Eventually.of_forall fun z => by positivity)).trans ?_
    rwa [integral_sub_right_eq_self (fun z => g z ^ 2)]
  have b1 : ∀ T, 1 ≤ T → |∫ z, nk 1 T z * lap F z| ≤ C1 * √I * N' := by
    intro T hT
    have hT0 : 0 < T := by linarith
    refine abs_integral_mul_le (R := 1) (cc_nk one_pos T).smooth.continuous
      (smooth_lap hFs).continuous (nk_off one_pos T) (by positivity) ?_ hN' ?_
    · rw [mul_pow, Real.sq_sqrt hI0, hI, ← integral_const_mul]
      refine integral_mono_ae (intOn_ball ((cc_nk one_pos T).smooth.continuous.pow 2))
        ((intOn_inv_sq 1).const_mul _) ?_
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with z hz
      have h3 := (h1 1 T one_pos hT0 (by linarith) z).1
      have h4 := wt_le_inv (T := T) hz
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by gcongr)) 2
    · simp only [hF, lap_sub_right]
      exact sq hN' hlN
  have b2 : ∀ T, 1 ≤ T → |∫ z, kap 1 T z * F z| ≤ C2 * √vB * N := by
    intro T hT
    have hT0 : 0 < T := by linarith
    refine abs_integral_mul_le (R := 1) (smooth_kap 1 T).continuous hFs.continuous
      (kap_off one_pos T) (by positivity) ?_ hN (sq hN hfN)
    have h3 := ball_bound zero_le_one (f := fun z => kap 1 T z ^ 2) (C := C2 ^ 2) fun z _ => by
      rw [abs_pow]
      have := (h2 1 T one_pos hT0 (by linarith) z).1
      simp only [inv_one, one_pow, mul_one] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine ((le_abs_self _).trans h3).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hv]; ring
  have e : ∀ T, ∫ z, cutR 1 z * Gk T z * F z
      = (∫ z, kap 1 T z * F z) - ∫ z, nk 1 T z * lap F z := by
    intro T
    have h3 := ibp_lap hFs (cc_nk one_pos T)
    have h4 : ∫ z, nk 1 T z * lap F z = ∫ z, lap F z * nk 1 T z :=
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    have h5 : Integrable fun z => kap 1 T z * F z := by
      simpa only [mul_comm] using integrable_mul_cc hFs.continuous (cc_kap one_pos T)
    rw [h4, ← h3, ← integral_sub h5 (integrable_mul_cc hFs.continuous (cc_nk one_pos T).lap)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [lap_nk]; ring
  have fin := le_of_tendsto (tendsto_cut_Gk one_pos hFs.continuous).abs (b := C2 * √vB * N
      + C1 * √I * N') (by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (b2 T hT) (b1 T hT)))
  have e0 : F 0 = f x := by simp [hF]
  rw [e0] at fin
  refine fin.trans ?_
  have p1 : 0 ≤ C1 * √I * N := by positivity
  have p2 : 0 ≤ C2 * √vB * N' := by positivity
  nlinarith

/-! ### Uniform tails of a continuous periodic family -/

theorem tail_tendsto {F : Type*} [NormedAddCommGroup F] {g : E3 → F} (h : MemLp g 2 volume) :
    Tendsto (fun n : ℕ => ∫ y in {y : E3 | (n : ℝ) ≤ ‖y‖}, ‖g y‖ ^ 2) atTop (𝓝 0) := by
  have h1 := integrable_sq_of h
  have h2 := tendsto_setIntegral_of_antitone (μ := (volume : Measure E3))
    (s := fun n : ℕ => {y : E3 | (n : ℝ) ≤ ‖y‖}) (f := fun y => ‖g y‖ ^ 2)
    (fun n => measurableSet_le measurable_const measurable_norm)
    (fun m n hmn y hy => by
      rw [mem_ofPred_eq] at hy ⊢; exact le_trans (by exact_mod_cast hmn) hy) ⟨0, h1.integrableOn⟩
  have h3 : ⋂ n : ℕ, {y : E3 | (n : ℝ) ≤ ‖y‖} = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact absurd (mem_iInter.1 hy n) (not_le.2 hn)
  rwa [h3, setIntegral_empty] at h2

/-- The tail of a square integrable field. -/
theorem exists_tail {F : Type*} [NormedAddCommGroup F] {g : E3 → F} (h : MemLp g 2 volume)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧
      eLpNorm g 2 (volume.restrict {y : E3 | r ≤ ‖y‖}) ≤ ENNReal.ofReal ε := by
  obtain ⟨n, hn⟩ := (((tail_tendsto h).eventually_le_const
    (show (0 : ℝ) < ε ^ 2 by positivity)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast hn.2, eLpNorm_of_integral (h.aestronglyMeasurable.restrict) hε.le
    (integrable_sq_of h).integrableOn hn.1⟩

/-- A periodic family that is continuous in `L²` is bounded in `L²` and has uniform tails. -/
theorem periodic_L2 {F : Type*} [NormedAddCommGroup F] {W : ℝ → E3 → F} {P : ℝ} (hP : 0 < P)
    (hper : ∀ τ, W (τ + P) = W τ) (hm : ∀ τ, MemLp (W τ) 2 volume)
    (hc : ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y => W τ y - W τ₀ y) 2 volume) (𝓝 τ₀) (𝓝 0)) :
    (∃ N, 0 ≤ N ∧ ∀ τ, eLpNorm (W τ) 2 volume ≤ ENNReal.ofReal N) ∧
      ∀ ε, 0 < ε → ∃ r, 0 < r ∧ ∀ τ,
        eLpNorm (W τ) 2 (volume.restrict {y : E3 | r ≤ ‖y‖}) ≤ ENNReal.ofReal ε := by
  have red : ∀ τ, ∃ τ' ∈ Icc 0 P, W τ = W τ' := fun τ => by
    obtain ⟨τ', h1, h2⟩ := (show Function.Periodic W P from hper).exists_mem_Ico₀ hP τ
    exact ⟨τ', Ico_subset_Icc_self h1, h2⟩
  have near : ∀ τ₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ τ in 𝓝 τ₀,
      eLpNorm (fun y => W τ y - W τ₀ y) 2 volume ≤ ENNReal.ofReal ε := fun τ₀ ε hε =>
    (hc τ₀).eventually_le_const (ENNReal.ofReal_pos.2 hε)
  constructor
  · have h := isCompact_Icc (a := (0 : ℝ)) (b := P) |>.induction_on
      (p := fun s => ∃ N, 0 ≤ N ∧ ∀ τ ∈ s, eLpNorm (W τ) 2 volume ≤ ENNReal.ofReal N)
      ⟨0, le_rfl, by simp⟩ (fun s t hst ⟨N, h0, h⟩ => ⟨N, h0, fun τ hτ => h τ (hst hτ)⟩)
      (fun s t ⟨N, h0, h⟩ ⟨N', h0', h'⟩ => ⟨N + N', by positivity, fun τ hτ => by
        rcases hτ with hτ | hτ
        · exact (h τ hτ).trans (ENNReal.ofReal_le_ofReal (by linarith))
        · exact (h' τ hτ).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩)
      (fun τ₀ _ => by
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (near τ₀ 1 one_pos),
          1 + (eLpNorm (W τ₀) 2 volume).toReal, by positivity, fun τ hτ => ?_⟩
        have h1 := eLpNorm_add_ofReal (μ := (volume : Measure E3)) zero_le_one
          ENNReal.toReal_nonneg hτ (ENNReal.ofReal_toReal (memLp_iff.1 (hm τ₀)).ne).symm.le
        simpa using h1)
    obtain ⟨N, h0, h1⟩ := h
    exact ⟨N, h0, fun τ => by obtain ⟨τ', h2, h3⟩ := red τ; rw [h3]; exact h1 τ' h2⟩
  · intro ε hε
    have mono : ∀ {r r' : ℝ} (τ), r ≤ r' → eLpNorm (W τ) 2 (volume.restrict {y : E3 | r' ≤ ‖y‖})
        ≤ eLpNorm (W τ) 2 (volume.restrict {y : E3 | r ≤ ‖y‖}) := fun τ h =>
      eLpNorm_mono_measure _ (Measure.restrict_mono (fun y hy => le_trans h hy) le_rfl)
    have h := isCompact_Icc (a := (0 : ℝ)) (b := P) |>.induction_on
      (p := fun s => ∃ r, 0 < r ∧ ∀ τ ∈ s,
        eLpNorm (W τ) 2 (volume.restrict {y : E3 | r ≤ ‖y‖}) ≤ ENNReal.ofReal ε)
      ⟨1, one_pos, by simp⟩ (fun s t hst ⟨N, h0, h⟩ => ⟨N, h0, fun τ hτ => h τ (hst hτ)⟩)
      (fun s t ⟨r, h0, h⟩ ⟨r', h0', h'⟩ => ⟨max r r', lt_max_of_lt_left h0, fun τ hτ => by
        rcases hτ with hτ | hτ
        · exact (mono τ (le_max_left _ _)).trans (h τ hτ)
        · exact (mono τ (le_max_right _ _)).trans (h' τ hτ)⟩)
      (fun τ₀ _ => by
        obtain ⟨r, hr, h1⟩ := exists_tail (hm τ₀) (half_pos hε)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (near τ₀ (ε / 2) (half_pos hε)), r, hr,
          fun τ hτ => ?_⟩
        have h2 := eLpNorm_add_ofReal (half_pos hε).le (half_pos hε).le
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hτ) h1
        simpa using h2)
    obtain ⟨r, h0, h1⟩ := h
    exact ⟨r, h0, fun τ => by obtain ⟨τ', h2, h3⟩ := red τ; rw [h3]; exact h1 τ' h2⟩

end NoFeller.Cut
