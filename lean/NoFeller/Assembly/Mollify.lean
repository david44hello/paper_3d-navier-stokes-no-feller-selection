-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Periodize

@[expose] public section

/-!
# Mollification on the domain
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology Convolution

instance (D : Dom) : SigmaFinite D.vol := by
  cases D
  · exact inferInstanceAs (SigmaFinite (volume : Measure E3))
  · exact inferInstanceAs (SigmaFinite ((volume : Measure E3).restrict cube))
  · exact inferInstanceAs (SigmaFinite ((volume : Measure E3).restrict cube))

theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have h1 : ∫⁻ x, (f * fun _ => (1 : ℝ≥0∞) : α → ℝ≥0∞) x ∂μ = ∫⁻ x, f x ∂μ := by simp
  rw [h1] at h
  calc _ ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ _, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        simp [mul_comm]

theorem Dom.measurable_ext (D : Dom) (u : D.L2) : StronglyMeasurable (D.ext u) := by
  have h := Lp.stronglyMeasurable u
  cases D
  · exact h
  · exact h.comp_measurable measurable_wrap3
  · exact h.comp_measurable measurable_wrap3

theorem Dom.ext_periodic (D : Dom) (hD : D ≠ .space) {G : Type*} (f : E3 → G) (k : Fin 3 → ℤ) (x : E3) :
    D.ext f (x + latt k) = D.ext f x := by
  cases D
  · exact absurd rfl hD
  · exact congrArg f (wrap3_add_latt x k)
  · exact congrArg f (wrap3_add_latt x k)

/-- The square integral of the extended field over a small ball. -/
noncomputable def Dom.loc (D : Dom) (u : D.L2) (x : E3) : ℝ≥0∞ :=
  ∫⁻ y in Metric.ball (0 : E3) (1 / 2), ‖D.ext u (x - y)‖ₑ ^ 2

theorem ball_subset_cube : Metric.ball (0 : E3) (1 / 2) ⊆ cube := fun x hx i => by
  have := abs_lt.1 ((abs_coord_le x i).trans_lt (mem_ball_zero_iff.1 hx))
  exact ⟨this.1.le, this.2⟩

theorem lintegral_ball_neg (F : E3 → ℝ≥0∞) (r : ℝ) :
    ∫⁻ y in Metric.ball (0 : E3) r, F (-y) = ∫⁻ y in Metric.ball (0 : E3) r, F y := by
  have h := (Measure.measurePreserving_neg (volume : Measure E3)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg E3).measurableEmbedding F (Metric.ball 0 r)
  rw [← h]
  congr 2
  ext x; simp

theorem Dom.loc_le (D : Dom) (u : D.L2) (x : E3) : D.loc u x ≤ ‖u‖ₑ ^ 2 := by
  have tor : ∀ (hD : D ≠ .space) (hv : D.vol = volume.restrict cube), D.loc u x ≤ ‖u‖ₑ ^ 2 := by
    intro hD hv
    have h1 := lintegral_ball_neg (fun y => ‖D.ext u (x + y)‖ₑ ^ 2) (1 / 2)
    simp only [← sub_eq_add_neg] at h1
    rw [Dom.loc, h1]
    refine (lintegral_mono_set ball_subset_cube).trans ?_
    have h2 := lintegral_cube_shift (F := fun y => ‖D.ext u y‖ₑ ^ 2)
      (fun k y => by simp only [D.ext_periodic hD]) x
    simp only [add_comm x]
    rw [h2, D.enorm_sq, ← hv]
    refine (lintegral_congr_ae ?_).le
    filter_upwards [D.ext_ae u] with y hy
    rw [hy]
  cases D
  · rw [Dom.enorm_sq]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    exact (lintegral_sub_left_eq_self (fun y : E3 => ‖u y‖ₑ ^ 2) x).le
  · exact tor (by simp) rfl
  · exact tor (by simp) rfl

theorem Dom.lintegral_ext_sub (D : Dom) (u : D.L2) (y : E3) :
    ∫⁻ x, ‖D.ext u (x - y)‖ₑ ^ 2 ∂D.vol = ‖u‖ₑ ^ 2 := by
  have h : ‖D.tr (-y) u‖ₑ ^ 2 = ‖u‖ₑ ^ 2 := by
    rw [← ofReal_norm_eq_enorm, (D.tr (-y)).norm_map, ofReal_norm_eq_enorm]
  rw [← h, D.enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [D.tr_ae (-y) u] with x hx
  rw [hx, sub_eq_add_neg]

theorem Dom.measurable_loc (D : Dom) (u : D.L2) :
    Measurable fun p : E3 × E3 => ‖D.ext u (p.1 - p.2)‖ₑ ^ 2 :=
  ((D.measurable_ext u).comp_measurable (measurable_fst.sub measurable_snd)).enorm.pow_const 2

theorem Dom.lintegral_loc (D : Dom) (u : D.L2) :
    ∫⁻ x, D.loc u x ∂D.vol = volume (Metric.ball (0 : E3) (1 / 2)) * ‖u‖ₑ ^ 2 := by
  unfold Dom.loc
  rw [lintegral_lintegral_swap (D.measurable_loc u).aemeasurable]
  simp only [D.lintegral_ext_sub, lintegral_const, Measure.restrict_apply_univ, mul_comm]

theorem Dom.locallyIntegrable_ext (D : Dom) (u : D.L2) : LocallyIntegrable (D.ext u) volume := by
  intro x
  refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩
  have fin : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball x (1 / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  refine MemLp.integrable (q := 2) one_le_two ?_
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)
    (D.measurable_ext u).aestronglyMeasurable).2 ?_
  have h : ∫⁻ z in Metric.ball x (1 / 2), ‖D.ext u z‖ₑ ^ 2 = D.loc u x := by
    have h1 := (Measure.measurePreserving_sub_left (volume : Measure E3) x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖D.ext u z‖ₑ ^ 2)
      (Metric.ball x (1 / 2))
    rw [← h1, Dom.loc]
    congr 2
    ext z; simp
  have h2 : ∀ z, ‖D.ext u z‖ₑ ^ (2 : ℝ≥0∞).toReal = ‖D.ext u z‖ₑ ^ 2 := fun z => by simp
  simp only [h2, h]
  exact (D.loc_le u x).trans_lt (by finiteness)

/-- The basic bound for convolutions with a bounded kernel of small support. -/
theorem Dom.conv_bound (D : Dom) (u : D.L2) {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] E3 →L[ℝ] F) {k : E3 → G} {M : ℝ}
    (hM : ∀ t, ‖k t‖ ≤ M) (hk : Function.support k ⊆ Metric.ball 0 (1 / 2)) (x : E3) :
    ‖(k ⋆[L, volume] D.ext u) x‖ₑ ^ 2
      ≤ (‖L‖ₑ * ENNReal.ofReal M) ^ 2 * volume (Metric.ball (0 : E3) (1 / 2)) * D.loc u x := by
  have m : Measurable fun t => ‖D.ext u (x - t)‖ₑ :=
    ((D.measurable_ext u).comp_measurable (measurable_const.sub measurable_id)).enorm
  have h1 : ‖(k ⋆[L, volume] D.ext u) x‖ₑ
      ≤ (‖L‖ₑ * ENNReal.ofReal M) * ∫⁻ t in Metric.ball (0 : E3) (1 / 2), ‖D.ext u (x - t)‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul _ m, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Metric.ball (0 : E3) (1 / 2)
    · rw [indicator_of_mem ht]
      calc _ ≤ ‖L (k t)‖ₑ * ‖D.ext u (x - t)‖ₑ := (L (k t)).le_opNorm_enorm _
        _ ≤ (‖L‖ₑ * ‖k t‖ₑ) * ‖D.ext u (x - t)‖ₑ := by gcongr; exact L.le_opNorm_enorm _
        _ ≤ _ := by
            gcongr
            rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hM t)
    · have : k t = 0 := by
        by_contra h; exact ht (hk h)
      simp [this]
  calc _ ≤ ((‖L‖ₑ * ENNReal.ofReal M) * ∫⁻ t in Metric.ball (0 : E3) (1 / 2), ‖D.ext u (x - t)‖ₑ) ^ 2 := by
        gcongr
    _ ≤ (‖L‖ₑ * ENNReal.ofReal M) ^ 2 * (volume (Metric.ball (0 : E3) (1 / 2)) * D.loc u x) := by
        rw [mul_pow]
        gcongr
        refine (sq_lintegral_le m.aemeasurable).trans ?_
        rw [Measure.restrict_apply_univ]; rfl
    _ = _ := by ring

theorem Dom.conv_const_lt_top {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] E3 →L[ℝ] F) (M : ℝ) :
    (‖L‖ₑ * ENNReal.ofReal M) ^ 2 * volume (Metric.ball (0 : E3) (1 / 2)) < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top))
    Metric.isBounded_ball.measure_lt_top

theorem Dom.conv_bounded (D : Dom) (u : D.L2) {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] E3 →L[ℝ] F) {k : E3 → G} {M : ℝ}
    (hM : ∀ t, ‖k t‖ ≤ M) (hk : Function.support k ⊆ Metric.ball 0 (1 / 2)) :
    ∃ C : ℝ, ∀ x, ‖(k ⋆[L, volume] D.ext u) x‖ ≤ C := by
  set A := (‖L‖ₑ * ENNReal.ofReal M) ^ 2 * volume (Metric.ball (0 : E3) (1 / 2)) * ‖u‖ₑ ^ 2 with hA
  have fin : A < ⊤ := ENNReal.mul_lt_top (Dom.conv_const_lt_top L M) (by finiteness)
  refine ⟨1 + A.toReal, fun x => ?_⟩
  have h : ‖(k ⋆[L, volume] D.ext u) x‖ₑ ^ 2 ≤ A :=
    (D.conv_bound u L hM hk x).trans (by rw [hA]; gcongr; exact D.loc_le u x)
  have h2 : ‖(k ⋆[L, volume] D.ext u) x‖ ^ 2 ≤ A.toReal := by
    have := ENNReal.toReal_mono fin.ne h
    simpa using this
  nlinarith [sq_nonneg (‖(k ⋆[L, volume] D.ext u) x‖ - 1), norm_nonneg ((k ⋆[L, volume] D.ext u) x)]

theorem Dom.conv_memLp (D : Dom) (u : D.L2) {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] E3 →L[ℝ] F) {k : E3 → G} {M : ℝ}
    (hM : ∀ t, ‖k t‖ ≤ M) (hk : Function.support k ⊆ Metric.ball 0 (1 / 2))
    (hm : AEStronglyMeasurable (k ⋆[L, volume] D.ext u) D.vol) :
    MemLp (k ⋆[L, volume] D.ext u) 2 D.vol := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) hm).2 ?_
  have h2 : ∀ z, ‖(k ⋆[L, volume] D.ext u) z‖ₑ ^ (2 : ℝ≥0∞).toReal
      = ‖(k ⋆[L, volume] D.ext u) z‖ₑ ^ 2 := fun z => by simp
  simp only [h2]
  refine (lintegral_mono fun x => D.conv_bound u L hM hk x).trans_lt ?_
  have m : Measurable (D.loc u) := (D.measurable_loc u).lintegral_prod_right'
  rw [lintegral_const_mul _ m, D.lintegral_loc]
  exact ENNReal.mul_lt_top (Dom.conv_const_lt_top L M)
    (ENNReal.mul_lt_top Metric.isBounded_ball.measure_lt_top (by finiteness))

/-! ### The mollified field -/

/-- `J u = ∫ φ(y) u(· - y) dy`, as an element of `L²`. -/
noncomputable def Dom.moll (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) : D.L2 :=
  ∫ y, φ.normed volume y • D.tr (-y) u

/-- The smooth representative of `J u`. -/
noncomputable def Dom.mollRep (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) : E3 → E3 :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D.ext u

theorem Dom.integrable_moll (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) :
    Integrable fun y => φ.normed volume y • D.tr (-y) u :=
  Continuous.integrable_of_hasCompactSupport
    (φ.continuous_normed.smul ((D.continuous_tr u).comp continuous_neg))
    φ.hasCompactSupport_normed.smul_right

theorem Dom.mollRep_contDiff (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) :
    ContDiff ℝ ∞ (D.mollRep φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed (D.locallyIntegrable_ext u)

theorem Dom.mollRep_periodic (D : Dom) (hD : D ≠ .space) (φ : ContDiffBump (0 : E3)) (u : D.L2)
    (k : Fin 3 → ℤ) (x : E3) : D.mollRep φ u (x + latt k) = D.mollRep φ u x := by
  simp only [Dom.mollRep, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [show x + latt k - t = x - t + latt k by abel, D.ext_periodic hD]

theorem bump_bounded (φ : ContDiffBump (0 : E3)) : ∃ M, ∀ t, ‖φ.normed volume t‖ ≤ M :=
  φ.hasCompactSupport_normed.exists_bound_of_continuous φ.continuous_normed

theorem bump_fderiv_bounded (φ : ContDiffBump (0 : E3)) :
    ∃ M, ∀ t, ‖fderiv ℝ (φ.normed volume) t‖ ≤ M :=
  (φ.hasCompactSupport_normed.fderiv ℝ).exists_bound_of_continuous
    ((φ.contDiff_normed (n := 1)).continuous_fderiv (by simp))

theorem bump_support {φ : ContDiffBump (0 : E3)} (h : φ.rOut < 1 / 2) :
    tsupport (φ.normed (volume : Measure E3)) ⊆ Metric.ball 0 (1 / 2) := by
  rw [φ.tsupport_normed_eq]; exact Metric.closedBall_subset_ball h

theorem Dom.fderiv_mollRep (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) :
    fderiv ℝ (D.mollRep φ u) = fderiv ℝ (φ.normed volume)
      ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E3, volume] D.ext u := by
  ext1 x
  exact (φ.hasCompactSupport_normed.hasFDerivAt_convolution_left _ (φ.contDiff_normed (n := 1))
    (D.locallyIntegrable_ext u) x).fderiv

theorem Dom.mollRep_memLp (D : Dom) {φ : ContDiffBump (0 : E3)} (h : φ.rOut < 1 / 2) (u : D.L2) :
    MemLp (D.mollRep φ u) 2 D.vol := by
  obtain ⟨M, hM⟩ := bump_bounded φ
  exact D.conv_memLp u _ hM ((subset_tsupport _).trans (bump_support h))
    (D.mollRep_contDiff φ u).continuous.aestronglyMeasurable

theorem Dom.fderiv_mollRep_memLp (D : Dom) {φ : ContDiffBump (0 : E3)} (h : φ.rOut < 1 / 2)
    (u : D.L2) : MemLp (fderiv ℝ (D.mollRep φ u)) 2 D.vol := by
  obtain ⟨M, hM⟩ := bump_fderiv_bounded φ
  have c : Continuous (fderiv ℝ (D.mollRep φ u)) :=
    (D.mollRep_contDiff φ u).continuous_fderiv (by simp)
  rw [D.fderiv_mollRep] at c ⊢
  exact D.conv_memLp u _ hM ((subset_tsupport _).trans
    ((tsupport_fderiv_subset ℝ).trans (bump_support h))) c.aestronglyMeasurable

theorem Dom.mollRep_bounded (D : Dom) {φ : ContDiffBump (0 : E3)} (h : φ.rOut < 1 / 2) (u : D.L2) :
    ∃ C, ∀ x, ‖D.mollRep φ u x‖ ≤ C ∧ ‖fderiv ℝ (D.mollRep φ u) x‖ ≤ C := by
  obtain ⟨M, hM⟩ := bump_bounded φ
  obtain ⟨M', hM'⟩ := bump_fderiv_bounded φ
  obtain ⟨C, hC⟩ := D.conv_bounded u (ContinuousLinearMap.lsmul ℝ ℝ) hM
    ((subset_tsupport _).trans (bump_support h))
  obtain ⟨C', hC'⟩ := D.conv_bounded u ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3) hM'
    ((subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans (bump_support h)))
  refine ⟨max C C', fun x => ⟨(hC x).trans (le_max_left _ _), ?_⟩⟩
  rw [D.fderiv_mollRep]
  exact (hC' x).trans (le_max_right _ _)

/-- The product that is integrated in the proof that `mollRep` represents `moll`. -/
theorem Dom.integrable_pairing (D : Dom) (φ : ContDiffBump (0 : E3)) (u v : D.L2) :
    Integrable (Function.uncurry fun x y => φ.normed volume y * inner ℝ (v x) (D.ext u (x - y)))
      (D.vol.prod volume) := by
  have m1 : StronglyMeasurable fun p : E3 × E3 => D.ext u (p.1 - p.2) :=
    (D.measurable_ext u).comp_measurable (measurable_fst.sub measurable_snd)
  have m2 : StronglyMeasurable fun p : E3 × E3 => v p.1 :=
    (Lp.stronglyMeasurable v).comp_measurable measurable_fst
  have m3 : Measurable fun p : E3 × E3 => φ.normed volume p.2 :=
    φ.continuous_normed.measurable.comp measurable_snd
  refine ⟨(m3.stronglyMeasurable.mul (m2.inner m1)).aestronglyMeasurable, ?_⟩
  have m4 : Measurable fun p : E3 × E3 => ‖φ.normed volume p.2‖ₑ
      * (‖v p.1‖ₑ ^ 2 + ‖D.ext u (p.1 - p.2)‖ₑ ^ 2) :=
    m3.enorm.mul ((m2.enorm.pow_const 2).add (m1.enorm.pow_const 2))
  have step : ∀ p : E3 × E3, ‖Function.uncurry
      (fun x y => φ.normed volume y * inner ℝ (v x) (D.ext u (x - y))) p‖ₑ
      ≤ ‖φ.normed volume p.2‖ₑ * (‖v p.1‖ₑ ^ 2 + ‖D.ext u (p.1 - p.2)‖ₑ ^ 2) := fun p => by
    simp only [Function.uncurry, enorm_mul]
    gcongr
    have h : ‖(inner ℝ (v p.1) (D.ext u (p.1 - p.2)) : ℝ)‖
        ≤ ‖v p.1‖ ^ 2 + ‖D.ext u (p.1 - p.2)‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖v p.1‖ - ‖D.ext u (p.1 - p.2)‖), sq_nonneg (‖v p.1‖),
        sq_nonneg ‖D.ext u (p.1 - p.2)‖]
    simp only [← ofReal_norm_eq_enorm]
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_mono step).trans_lt ?_
  rw [lintegral_prod_symm _ m4.aemeasurable]
  have inner_eq : ∀ y, ∫⁻ x, ‖φ.normed volume y‖ₑ * (‖v x‖ₑ ^ 2 + ‖D.ext u (x - y)‖ₑ ^ 2) ∂D.vol
      = ‖φ.normed volume y‖ₑ * (‖v‖ₑ ^ 2 + ‖u‖ₑ ^ 2) := fun y => by
    rw [lintegral_const_mul' _ _ enorm_ne_top,
      lintegral_add_left ((Lp.stronglyMeasurable v).enorm.pow_const 2), D.lintegral_ext_sub,
      ← D.enorm_sq]
  simp only [inner_eq]
  rw [lintegral_mul_const' _ _ (by finiteness)]
  exact ENNReal.mul_lt_top φ.integrable_normed.2 (by finiteness)

theorem Dom.moll_ae (D : Dom) {φ : ContDiffBump (0 : E3)} (h : φ.rOut < 1 / 2) (u : D.L2) :
    D.moll φ u =ᵐ[D.vol] D.mollRep φ u := by
  have key : D.moll φ u = (D.mollRep_memLp h u).toLp _ := by
    refine ext_inner_left ℝ fun v => ?_
    have h1 : inner ℝ v (D.moll φ u) = ∫ y, ∫ x, φ.normed volume y
        * inner ℝ (v x) (D.ext u (x - y)) ∂D.vol := by
      rw [Dom.moll, ← integral_inner (D.integrable_moll φ u)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [D.tr_ae (-y) u] with x hx
      rw [hx, sub_eq_add_neg]
    rw [h1, L2.inner_def, ← integral_integral_swap (D.integrable_pairing φ u v)]
    refine integral_congr_ae ?_
    filter_upwards [(D.mollRep_memLp h u).coeFn_toLp] with x hx
    rw [hx]
    have ex : Integrable fun y => φ.normed volume y • D.ext u (x - y) :=
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed (D.locallyIntegrable_ext u) x
    have e : D.mollRep φ u x = ∫ y, φ.normed volume y • D.ext u (x - y) := rfl
    rw [e, ← integral_inner ex]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [inner_smul_right]
  rw [key]
  exact (D.mollRep_memLp h u).coeFn_toLp

end NoFeller
