-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Field
public import NoFeller.LawsLimit.TimeInt
public import NoFeller.LawsScheme.TransCalc
public import NoFeller.Assembly.Density
public import NoFeller.Stopped.BlowHilb

@[expose] public section

/-!
# Mollification and local compactness
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-! ### Translations and weak gradients -/

theorem tr_single_le {u : D.L2} {g : D.L2} {v : E3}
    (h : HasDerivAt (fun s : ℝ => D.tr (s • v) u) g 0) (s : ℝ) : ‖D.tr (s • v) u - u‖ ≤ ‖g‖ * |s| := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => D.tr (s • v) u) (D.tr (s • v) g) s := fun s => by
    have h2 : (fun r : ℝ => D.tr (r • v) u) = fun r => D.tr (s • v) (D.tr ((r - s) • v) u) := by
      funext r
      rw [D.tr_tr, ← add_smul]; congr 2; ring_nf
    rw [h2]
    have h3 : HasDerivAt (fun r : ℝ => D.tr ((r - s) • v) u) g s := by
      have h4 := HasDerivAt.comp_sub_const (f := fun r : ℝ => D.tr (r • v) u) (x := s) (a := s) (f' := g)
        (by simpa using h)
      exact h4
    exact ((D.tr (s • v)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h3)
  have h2 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => D.tr (s • v) u) (f' := fun s => D.tr (s • v) g) (C := ‖g‖)
    (fun s _ => (h1 s).hasDerivWithinAt) (fun s _ => ((D.tr (s • v)).norm_map g).le) (mem_univ 0) (mem_univ s)
  simp only [zero_smul, D.tr_zero, sub_zero, Real.norm_eq_abs] at h2
  exact h2

theorem abs_comp_le (y : E3) (i : Fin 3) : |y i| ≤ ‖y‖ := by
  have := EuclideanSpace.norm_eq y
  rw [← Real.norm_eq_abs, this]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- The modulus of continuity of translations. -/
theorem tr_sub_le {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (y : E3) :
    ‖D.tr y u - u‖ ≤ ‖y‖ * ∑ i, ‖g i‖ := by
  have h1 : ∀ i : Fin 3, ‖D.tr (y i • Stp.ej i) u - u‖ ≤ ‖g i‖ * |y i| := fun i =>
    tr_single_le (NoFeller.Sch.tder_of_weakGrad h i) (y i)
  have h2 : ∀ a b : E3, ‖D.tr (a + b) u - u‖ ≤ ‖D.tr a u - u‖ + ‖D.tr b u - u‖ := fun a b => by
    have h3 : D.tr (a + b) u - u = D.tr a (D.tr b u - u) + (D.tr a u - u) := by
      rw [map_sub, D.tr_tr]; abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [(D.tr a).norm_map, add_comm]
  have hy : y = (y 0 • Stp.ej 0 + y 1 • Stp.ej 1) + y 2 • Stp.ej 2 := by
    ext j; fin_cases j <;> simp [Stp.ej]
  rw [Finset.mul_sum, Fin.sum_univ_three]
  conv_lhs => rw [hy]
  have hb : ∀ i, ‖g i‖ * |y i| ≤ ‖y‖ * ‖g i‖ := fun i => by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_comp_le y i) (norm_nonneg _)
  refine (h2 _ _).trans (add_le_add ((h2 _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (h1 0).trans (hb 0)
  · exact (h1 1).trans (hb 1)
  · exact (h1 2).trans (hb 2)

/-- Mollification is close to the identity on `H¹`. -/
theorem moll_sub_sq_le (φ : ContDiffBump (0 : E3)) (u : D.H) :
    ‖D.moll φ u.1 - u.1‖ₑ ^ 2 ≤ ENNReal.ofReal (3 * φ.rOut ^ 2) * D.dissip u := by
  by_cases hu : D.dissip u < ⊤
  · obtain ⟨g, hg, hgd⟩ := exists_weakGrad hu
    have h1 : ‖D.moll φ u.1 - u.1‖ ≤ φ.rOut * ∑ i, ‖g i‖ := D.norm_moll_sub_le φ u.1 fun y hy => by
      refine (tr_sub_le hg (-y)).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right hy.le (Finset.sum_nonneg fun i _ => norm_nonneg _)
    have h2 : ‖D.moll φ u.1 - u.1‖ ^ 2 ≤ 3 * φ.rOut ^ 2 * ∑ i, ‖g i‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      rw [mul_pow, mul_comm (3 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (‖g 0‖ - ‖g 1‖), sq_nonneg (‖g 0‖ - ‖g 2‖), sq_nonneg (‖g 1‖ - ‖g 2‖)]
    rw [hgd, sum_sq_eq, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h2
  · rw [not_lt_top_iff.1 hu, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by have := φ.rOut_pos; positivity)).ne']
    exact le_top

/-! ### The mollified field at a point -/

/-- Functions that agree almost everywhere have translates that agree almost everywhere near zero. -/
theorem ext_ae_ball {f g : E3 → E3} (h : ∀ᵐ x ∂D.vol, f x = g x) (x : E3) :
    ∀ᵐ t ∂((volume : Measure E3).restrict (Metric.ball 0 (1 / 2))), D.ext f (x - t) = D.ext g (x - t) := by
  have h1 : ∀ᵐ z ∂D.vol, f (D.shift x z) = g (D.shift x z) :=
    (D.measurePreserving_shift x).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ z ∂((volume : Measure E3).restrict (Metric.ball 0 (1 / 2))),
      f (D.shift x z) = g (D.shift x z) := by
    refine ae_mono ?_ h1
    rw [vol_eq]
    exact Measure.restrict_mono (ball_subset_cell D) le_rfl
  have h3 : MeasurePreserving (fun z : E3 => -z) ((volume : Measure E3).restrict (Metric.ball 0 (1 / 2)))
      ((volume : Measure E3).restrict (Metric.ball 0 (1 / 2))) := by
    have h4 := (Measure.measurePreserving_neg (volume : Measure E3)).restrict_preimage
      (measurableSet_ball (x := (0 : E3)) (ε := 1 / 2))
    have h5 : (fun z : E3 => -z) ⁻¹' Metric.ball 0 (1 / 2) = Metric.ball 0 (1 / 2) := by ext z; simp
    have h6 : (Neg.neg : E3 → E3) ⁻¹' Metric.ball 0 (1 / 2) = Metric.ball 0 (1 / 2) := h5
    rw [h6] at h4
    exact h4
  filter_upwards [h3.quasiMeasurePreserving.ae h2] with t ht
  have h7 : x - t = -t + x := by abel
  rw [h7, D.ext_add, D.ext_add]
  exact ht

variable {φ : ContDiffBump (0 : E3)}

theorem mollRep_integrable (φ : ContDiffBump (0 : E3)) (u : D.L2) (x : E3) :
    Integrable fun y => φ.normed volume y • D.ext u (x - y) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed (D.locallyIntegrable_ext u) x

theorem mollRep_eq (φ : ContDiffBump (0 : E3)) (u : D.L2) (x : E3) :
    D.mollRep φ u x = ∫ y, φ.normed volume y • D.ext u (x - y) := rfl

theorem mollRep_congr (h : φ.rOut < 1 / 2) {u : D.L2} {f : E3 → E3} (hf : ∀ᵐ x ∂D.vol, u x = f x) (x : E3) :
    D.mollRep φ u x = ∫ y, φ.normed volume y • D.ext f (x - y) := by
  rw [mollRep_eq]
  have h1 := ae_imp_of_ae_restrict (ext_ae_ball hf x)
  refine integral_congr_ae ?_
  filter_upwards [h1] with t ht
  by_cases h2 : t ∈ Metric.ball (0 : E3) (1 / 2)
  · simp only [ht h2]
  · have h3 : φ.normed (volume : Measure E3) t = 0 := by
      by_contra h4
      exact h2 (bump_support h (subset_tsupport _ h4))
    simp only [h3, zero_smul]

/-- The value of the mollified field at a point as a bounded functional. -/
theorem exists_mollL (h : φ.rOut < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, ∃ L : D.L2 →L[ℝ] E3,
    (∀ u, L u = D.mollRep φ u x) ∧ ∀ u, ‖D.mollRep φ u x‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM⟩ := bump_bounded φ
  set A : ℝ≥0∞ := (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3)‖ₑ * ENNReal.ofReal M) ^ 2
    * volume (Metric.ball (0 : E3) (1 / 2)) with hA
  have hAt : A < ⊤ := Dom.conv_const_lt_top _ M
  have hb : ∀ x (u : D.L2), ‖D.mollRep φ u x‖ ≤ √A.toReal * ‖u‖ := fun x u => by
    have h1 := (D.conv_bound u (ContinuousLinearMap.lsmul ℝ ℝ) hM
      ((subset_tsupport _).trans (bump_support h)) x).trans (mul_le_mul_right (D.loc_le u x) _)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top hAt (by simp)).ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact h2
  refine ⟨√A.toReal, Real.sqrt_nonneg _, fun x => ?_⟩
  have hadd : ∀ u v : D.L2, D.mollRep φ (u + v) x = D.mollRep φ u x + D.mollRep φ v x := fun u v => by
    rw [mollRep_congr h (Lp.coeFn_add u v) x, mollRep_eq, mollRep_eq,
      ← integral_add (mollRep_integrable φ u x) (mollRep_integrable φ v x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : ∀ z, D.ext (⇑u + ⇑v) z = D.ext u z + D.ext v z := fun z => by cases D <;> rfl
    simp only [h1, smul_add]
  have hsmul : ∀ (c : ℝ) (u : D.L2), D.mollRep φ (c • u) x = c • D.mollRep φ u x := fun c u => by
    rw [mollRep_congr h (Lp.coeFn_smul c u) x, mollRep_eq, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : ∀ z, D.ext (c • ⇑u) z = c • D.ext u z := fun z => by cases D <;> rfl
    simp only [h1]
    rw [smul_comm]
  exact ⟨LinearMap.mkContinuous ⟨⟨fun u => D.mollRep φ u x, hadd⟩, hsmul⟩ _ (hb x), fun u => rfl, hb x⟩

/-- Weak convergence gives pointwise convergence of the mollified fields. -/
theorem mollRep_tendsto (h : φ.rOut < 1 / 2) {w : ℕ → D.H} (hw : ∀ e : D.H,
    Tendsto (fun n => (inner ℝ (w n) e : ℝ)) atTop (𝓝 0)) (x : E3) :
    Tendsto (fun n => D.mollRep φ (w n).1 x) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_mollL (D := D) h
  obtain ⟨L, hL, -⟩ := hC x
  have h1 : ∀ i : Fin 3, Tendsto (fun n => D.mollRep φ (w n).1 x i) atTop (𝓝 0) := fun i => by
    let l : D.H →L[ℝ] ℝ := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ) ∘L L) ∘L D.sol.subtypeL
    have h2 : ∀ n, D.mollRep φ (w n).1 x i = inner ℝ (w n) ((InnerProductSpace.toDual ℝ D.H).symm l) := fun n => by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      change _ = (L (w n).1) i
      rw [hL]
    simp only [h2]
    exact hw _
  have h2 : Tendsto (fun n => (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => D.mollRep φ (w n).1 x i) atTop
      (𝓝 ((EuclideanSpace.equiv (Fin 3) ℝ).symm 0)) :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp (tendsto_pi_nhds.2 h1)
  rw [map_zero] at h2
  exact h2

/-! ### Mass in a ball -/

/-- `∫_{B_R} |w|²`. -/
noncomputable def bsq (D : Dom) (R : ℝ) (w : D.L2) : ℝ≥0∞ := ∫⁻ x in Metric.ball (0 : E3) R, ‖w x‖ₑ ^ 2 ∂D.vol

theorem bsq_eq (R : ℝ) (w : D.L2) :
    bsq D R w = ‖LpToLpRestrictCLM E3 E3 ℝ D.vol 2 (Metric.ball 0 R) w‖ₑ ^ 2 := by
  rw [enorm_sq_Lp, bsq]
  refine lintegral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Metric.ball (0 : E3) R) w] with x hx
  rw [hx]

theorem continuous_bsq (R : ℝ) : Continuous (bsq D R) := by
  have h : bsq D R = fun w => ‖LpToLpRestrictCLM E3 E3 ℝ D.vol 2 (Metric.ball 0 R) w‖ₑ ^ 2 := funext (bsq_eq R)
  rw [h]
  exact (ENNReal.continuous_pow 2).comp (ContinuousLinearMap.continuous _).enorm

theorem bsq_le (R : ℝ) (w : D.L2) : bsq D R w ≤ ‖w‖ₑ ^ 2 := by
  rw [Stp.enorm_sq_L2]; exact setLIntegral_le_lintegral _ _

theorem bsq_add_le (R : ℝ) (v w : D.L2) : bsq D R (v + w) ≤ 2 * bsq D R v + 2 * bsq D R w := by
  rw [bsq_eq, bsq_eq, bsq_eq, map_add]; exact enorm_add_sq_le _ _

/-- Mollification as a bounded operator. -/
theorem continuous_moll (φ : ContDiffBump (0 : E3)) : Continuous (D.moll φ) := by
  have hsub : ∀ u v : D.L2, D.moll φ u - D.moll φ v = D.moll φ (u - v) := fun u v => by
    rw [Dom.moll, Dom.moll, Dom.moll, ← integral_sub (D.integrable_moll φ u) (D.integrable_moll φ v)]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [map_sub, smul_sub])
  have hle : ∀ u : D.L2, ‖D.moll φ u‖ ≤ 3 * ‖u‖ := fun u => by
    have h1 := D.norm_moll_sub_le_two φ u
    have h2 : D.moll φ u = (D.moll φ u - u) + u := by abel
    rw [h2]; linarith [norm_add_le (D.moll φ u - u) u]
  refine (LipschitzWith.of_dist_le_mul (K := 3) fun u v => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, hsub]; exact hle _

theorem continuous_bsq_moll (φ : ContDiffBump (0 : E3)) (R : ℝ) :
    Continuous fun u : D.H => bsq D R (D.moll φ u.1) :=
  (continuous_bsq R).comp ((continuous_moll φ).comp continuous_subtype_val)

/-- The mollified fields at one time. -/
theorem bsq_moll_tendsto (m : ℕ) (R : ℝ) {M : ℝ≥0} {w : ℕ → D.H} (hM : ∀ n, ‖w n‖ ≤ M)
    (hw : ∀ e : D.H, Tendsto (fun n => (inner ℝ (w n) e : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => bsq D R (D.moll (bump m) (w n).1)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_mollL (D := D) (bump_lt m)
  have h1 : ∀ n, bsq D R (D.moll (bump m) (w n).1)
      = ∫⁻ x in Metric.ball (0 : E3) R, ‖D.mollRep (bump m) (w n).1 x‖ₑ ^ 2 ∂D.vol := fun n => by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [D.moll_ae (bump_lt m) (w n).1] with x hx
    rw [hx]
  have h2 : ∫⁻ _ in Metric.ball (0 : E3) R, (0 : ℝ≥0∞) ∂D.vol = 0 := by simp
  have h5 : ∀ n x, ‖D.mollRep (bump m) (w n).1 x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * M) ^ 2 := fun n x => by
    obtain ⟨-, -, h3⟩ := hC x
    refine pow_le_pow_left₀ zero_le' ?_ 2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h3 _).trans (mul_le_mul_of_nonneg_left (hM n) hC0))
  simp only [h1]
  rw [← h2]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (C * M) ^ 2)
    (fun n => ((D.mollRep_contDiff (bump m) (w n).1).continuous.measurable.enorm.pow_const 2))
    (fun n => Eventually.of_forall (h5 n)) ?_ (Eventually.of_forall fun x => ?_)
  · rw [lintegral_const, Measure.restrict_apply_univ]
    refine (ENNReal.mul_lt_top (by finiteness) ?_).ne
    exact ((vol_le D) _).trans_lt Metric.isBounded_ball.measure_lt_top
  · have h4 := ((ENNReal.continuous_pow 2).tendsto _).comp (mollRep_tendsto (bump_lt m) hw x).enorm
    rw [enorm_zero, zero_pow two_ne_zero] at h4
    exact h4

theorem bsq_moll_le (m : ℕ) (R : ℝ) {M : ℝ≥0} {u : D.H} (h : ‖u‖ ≤ M) :
    bsq D R (D.moll (bump m) u.1) ≤ 9 * (M : ℝ≥0∞) ^ 2 := by
  refine (bsq_le R _).trans ?_
  have h3 := D.norm_moll_sub_le_two (bump m) u.1
  have h5 : ‖u.1‖ ≤ M := h
  have h4 : ‖D.moll (bump m) u.1‖ ≤ 3 * M := by
    have h6 : D.moll (bump m) u.1 = (D.moll (bump m) u.1 - u.1) + u.1 := by abel
    rw [h6]
    linarith [norm_add_le (D.moll (bump m) u.1 - u.1) u.1]
  have h7 : ‖D.moll (bump m) u.1‖ₑ ≤ 3 * M := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]; norm_num
  calc _ ≤ (3 * (M : ℝ≥0∞)) ^ 2 := pow_le_pow_left₀ zero_le' h7 2
    _ = _ := by ring

/-- The mollified paths. -/
theorem moll_strong {T : ℝ≥0} {w : ℕ → ℝ≥0 → D.H} (hm : ∀ n, Measurable (w n)) {M : ℝ≥0}
    (hM : ∀ n, ∀ r ≤ T, ‖w n r‖ ≤ M)
    (hw : ∀ r ≤ T, ∀ e : D.H, Tendsto (fun n => (inner ℝ (w n r) e : ℝ)) atTop (𝓝 0)) (R : ℝ) (m : ℕ) :
    Tendsto (fun n => timeLInt T fun r => bsq D R (D.moll (bump m) (w n r).1)) atTop (𝓝 0) := by
  have h2 : ∫⁻ _ in Icc (0 : ℝ) T, (0 : ℝ≥0∞) = 0 := by simp
  rw [← h2]
  unfold timeLInt
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (9 * (M : ℝ≥0∞) ^ 2)) (fun n => ?_)
    (fun n => ?_) ?_ ?_
  · exact ((continuous_bsq_moll (bump m) R).measurable.comp
      ((hm n).comp measurable_real_toNNReal)).aemeasurable
  · exact (ae_restrict_mem measurableSet_Icc).mono fun r hr => bsq_moll_le m R (hM n _ (toNN_le hr))
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    finiteness
  · exact (ae_restrict_mem measurableSet_Icc).mono fun r hr =>
      bsq_moll_tendsto m R (fun n => hM n _ (toNN_le hr)) (hw _ (toNN_le hr))

theorem bsq_split (m : ℕ) (R : ℝ) (u : D.H) : bsq D R u.1 ≤ 2 * bsq D R (D.moll (bump m) u.1)
    + ENNReal.ofReal (6 * (bump m).rOut ^ 2) * D.dissip u := by
  have h2 := bsq_add_le R (D.moll (bump m) u.1) (u.1 - D.moll (bump m) u.1)
  rw [add_sub_cancel] at h2
  refine h2.trans (add_le_add le_rfl ?_)
  have h3 := moll_sub_sq_le (bump m) u
  rw [enorm_sub_rev] at h3
  calc 2 * bsq D R (u.1 - D.moll (bump m) u.1) ≤ 2 * ‖u.1 - D.moll (bump m) u.1‖ₑ ^ 2 := by
        gcongr; exact bsq_le R _
    _ ≤ 2 * (ENNReal.ofReal (3 * (bump m).rOut ^ 2) * D.dissip u) := by gcongr
    _ = _ := by
        rw [← mul_assoc, two_mul_ofReal, ← mul_assoc]; norm_num

/-- **Local compactness in space-time.** -/
theorem local_strong {T : ℝ≥0} {w : ℕ → ℝ≥0 → D.H} (hm : ∀ n, Measurable (w n)) {M K : ℝ≥0}
    (hM : ∀ n, ∀ r ≤ T, ‖w n r‖ ≤ M) (hK : ∀ n, timeLInt T (fun r => D.dissip (w n r)) ≤ K)
    (hw : ∀ r ≤ T, ∀ e : D.H, Tendsto (fun n => (inner ℝ (w n r) e : ℝ)) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => timeLInt T fun r => bsq D R (w n r).1) atTop (𝓝 0) := by
  -- the error of the mollification
  have herr : ∀ m n, timeLInt T (fun r => bsq D R (w n r).1)
      ≤ 2 * (timeLInt T fun r => bsq D R (D.moll (bump m) (w n r).1))
        + ENNReal.ofReal (6 * (bump m).rOut ^ 2) * K := fun m n => by
    refine (timeLInt_mono_fun fun r _ => bsq_split m R (w n r)).trans ?_
    have h1 : Measurable fun r => 2 * bsq D R (D.moll (bump m) (w n r).1) :=
      ((continuous_bsq_moll (bump m) R).measurable.comp (hm n)).const_mul _
    rw [timeLInt_add_fun h1, timeLInt_const_mul (by norm_num), timeLInt_const_mul ENNReal.ofReal_ne_top]
    exact add_le_add le_rfl (mul_le_mul_right (hK n) _)
  have h1 : Tendsto (fun m => 6 * (bump m).rOut ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_bump.pow 2).const_mul 6
  refine tendsto_zero_of_small (B := K) ENNReal.coe_ne_top fun η hη => ?_
  obtain ⟨m, hm'⟩ := (h1.eventually (gt_mem_nhds (NNReal.coe_pos.2 hη))).exists
  refine ⟨_, tendsto_const_mul_zero (moll_strong hm hM hw R m) (c := 2) (by norm_num),
    Eventually.of_forall fun n => (herr m n).trans ?_⟩
  rw [add_comm]
  refine add_le_add (mul_le_mul_left ?_ _) le_rfl
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hm'.le

end NoFeller.Lim
