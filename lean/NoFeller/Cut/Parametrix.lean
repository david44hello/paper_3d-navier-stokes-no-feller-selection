-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Weight

@[expose] public section

/-!
# The truncated Newton kernel

`nk R T` is the smoothed Newton kernel cut off at radius `R`. Its Laplacian is a smooth function
`kap R T` of size `R⁻³`, supported in a shell of radius `R`, minus a truncated heat kernel.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

/-- A fixed cutoff. -/
noncomputable def bump : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cutoff at radius `R`: one for `|z| ≤ R/2`, zero for `|z| ≥ R`. -/
noncomputable def cutR (R : ℝ) (z : E3) : ℝ := bump (R⁻¹ • z)

theorem cc_bump : Cc bump := ⟨bump.contDiff, bump.hasCompactSupport⟩

theorem smooth_cutR (R : ℝ) : ContDiff ℝ ∞ (cutR R) := cc_bump.smooth.comp (contDiff_const_smul _)

theorem cutR_nonneg (R : ℝ) (z : E3) : 0 ≤ cutR R z := bump.nonneg

theorem cutR_le_one (R : ℝ) (z : E3) : cutR R z ≤ 1 := bump.le_one

theorem cutR_one {R : ℝ} (hR : 0 < R) {z : E3} (hz : ‖z‖ ≤ R / 2) : cutR R z = 1 := by
  refine bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
  change ‖R⁻¹ • z‖ ≤ 1 / 2
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
  linarith

theorem cutR_zero {R : ℝ} (hR : 0 < R) {z : E3} (hz : R ≤ ‖z‖) : cutR R z = 0 := by
  refine bump.zero_of_le_dist ?_
  change 1 ≤ dist (R⁻¹ • z) 0
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← div_eq_inv_mul]
  exact (one_le_div hR).2 hz

theorem cutR_neg (R : ℝ) (z : E3) : cutR R (-z) = cutR R z := by
  rw [cutR, smul_neg]; exact bump.neg _

/-- A function that vanishes off the closed ball has its support there. -/
theorem tsupport_ball {f : E3 → ℝ} {R : ℝ} (h : ∀ z, R < ‖z‖ → f z = 0) :
    tsupport f ⊆ closedBall 0 R :=
  closure_minimal (fun y hy => by
    by_contra h'
    exact hy (h y (by simpa using h'))) isClosed_closedBall

theorem compact_of_ball {f : E3 → ℝ} {R : ℝ} (h : ∀ z, R < ‖z‖ → f z = 0) : HasCompactSupport f :=
  (isCompact_closedBall (0 : E3) R).of_isClosed_subset (isClosed_tsupport f) (tsupport_ball h)

theorem dd_zero_off {f : E3 → ℝ} {R : ℝ} (h : ∀ z, R < ‖z‖ → f z = 0) (i : Fin 3) :
    ∀ z, R < ‖z‖ → dd i f z = 0 := fun z hz => dd_eq_zero (fun h' => by
  have := mem_closedBall_zero_iff.1 (tsupport_ball h h')
  linarith) i

theorem lap_zero_off {f : E3 → ℝ} {R : ℝ} (h : ∀ z, R < ‖z‖ → f z = 0) :
    ∀ z, R < ‖z‖ → lap f z = 0 := fun z hz => lap_eq_zero fun h' => by
  have := mem_closedBall_zero_iff.1 (tsupport_ball h h')
  linarith

theorem dd_zero_in {f : E3 → ℝ} {c r : ℝ} (h : ∀ z, ‖z‖ < r → f z = c) (i : Fin 3) :
    ∀ z, ‖z‖ < r → dd i f z = 0 := fun z hz => by
  have : f =ᶠ[𝓝 z] fun _ => c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
    exact h y (mem_ball_zero_iff.1 hy)
  rw [dd_congr this, dd_const]

/-- The truncated kernel. -/
noncomputable def nk (R T : ℝ) (z : E3) : ℝ := cutR R z * Wk 0 T z

theorem nk_off {R : ℝ} (hR : 0 < R) (T : ℝ) : ∀ z, R < ‖z‖ → nk R T z = 0 := fun z hz => by
  rw [nk, cutR_zero hR hz.le, zero_mul]

theorem cc_nk {R : ℝ} (hR : 0 < R) (T : ℝ) : Cc (nk R T) :=
  ⟨(smooth_cutR R).mul (smooth_Wk 0 T), compact_of_ball (nk_off hR T)⟩

theorem Wk_neg (m : ℕ) (T : ℝ) (z : E3) : Wk m T (-z) = Wk m T z := by
  simp only [Wk, hW, norm_neg]

theorem nk_neg (R T : ℝ) (z : E3) : nk R T (-z) = nk R T z := by
  rw [nk, cutR_neg, Wk_neg, nk]

/-- The shell part of the Laplacian of the kernel. -/
noncomputable def kap (R T : ℝ) (z : E3) : ℝ :=
  lap (cutR R) z * Wk 0 T z + 2 * ∑ i, dd i (cutR R) z * dd i (Wk 0 T) z

theorem lap_nk (R T : ℝ) (z : E3) : lap (nk R T) z = kap R T z - cutR R z * Gk T z := by
  have h : lap (nk R T) z = _ := congrFun (lap_mul (smooth_cutR R) (smooth_Wk 0 T)) z
  rw [h, lap_Wk, kap]; ring

theorem smooth_kap (R T : ℝ) : ContDiff ℝ ∞ (kap R T) :=
  ((smooth_lap (smooth_cutR R)).mul (smooth_Wk 0 T)).add (contDiff_const.mul
    (ContDiff.sum fun i _ => (smooth_dd (smooth_cutR R) i).mul (smooth_dd (smooth_Wk 0 T) i)))

theorem cutR_off {R : ℝ} (hR : 0 < R) : ∀ z, R < ‖z‖ → cutR R z = 0 :=
  fun _ hz => cutR_zero hR hz.le

theorem cutR_in {R : ℝ} (hR : 0 < R) : ∀ z, ‖z‖ < R / 2 → cutR R z = 1 :=
  fun _ hz => cutR_one hR hz.le

theorem lap_zero_in {f : E3 → ℝ} {c r : ℝ} (h : ∀ z, ‖z‖ < r → f z = c) :
    ∀ z, ‖z‖ < r → lap f z = 0 := fun z hz =>
  Finset.sum_eq_zero fun i _ => dd_zero_in (dd_zero_in h i) i z hz

theorem kap_off {R : ℝ} (hR : 0 < R) (T : ℝ) : ∀ z, R < ‖z‖ → kap R T z = 0 := fun z hz => by
  rw [kap, lap_zero_off (cutR_off hR) z hz]
  simp [dd_zero_off (cutR_off hR) _ z hz]

theorem kap_in {R : ℝ} (hR : 0 < R) (T : ℝ) : ∀ z, ‖z‖ < R / 2 → kap R T z = 0 := fun z hz => by
  rw [kap, lap_zero_in (cutR_in hR) z hz]
  simp [dd_zero_in (cutR_in hR) _ z hz]

theorem cc_kap {R : ℝ} (hR : 0 < R) (T : ℝ) : Cc (kap R T) :=
  ⟨smooth_kap R T, compact_of_ball (kap_off hR T)⟩

/-! ### Scaled bounds -/

theorem cutR_gr (N : ℕ) : ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T →
    Gr (wt T) N 0 (cutR R) C := by
  obtain ⟨C, hC, h⟩ := dilate_gr N 0 cc_bump fun z hz => bump.zero_of_le_dist (by
    rw [dist_zero_right]; exact hz.le)
  refine ⟨C, hC, fun R T hR hT hRT => ?_⟩
  have h1 := h R T hR hT hRT
  simp only [pow_zero, one_mul] at h1
  exact h1

theorem nk_gr (N : ℕ) : ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T →
    Gr (wt T) N 1 (nk R T) C := by
  obtain ⟨C1, hC1, h1⟩ := cutR_gr N
  obtain ⟨C2, hC2, h2⟩ := Wk_gr N 0
  refine ⟨2 ^ N * (C1 * C2), by positivity, fun R T hR hT hRT => ?_⟩
  have h := (h1 R T hR hT hRT).mul (wt_pos hT) (h2 T hT) (smooth_cutR R) (smooth_Wk 0 T)
  exact h

theorem kap_gr (N : ℕ) : ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T →
    Gr (wt T) N 3 (kap R T) C := by
  obtain ⟨C1, hC1, h1⟩ := cutR_gr (N + 2)
  obtain ⟨C2, hC2, h2⟩ := Wk_gr (N + 1) 0
  refine ⟨2 ^ N * ((∑ _i : Fin 3, C1) * C2) + |2| * ∑ _i : Fin 3, 2 ^ N * (C1 * C2), by positivity,
    fun R T hR hT hRT => ?_⟩
  have hw := fun z => (wt_pos hT z).le
  have sc := smooth_cutR R
  have sw := smooth_Wk 0 T
  have g1 := h1 R T hR hT hRT
  have g2 := h2 T hT
  have a1 : Gr (wt T) N 2 (lap (cutR R)) (∑ _i : Fin 3, C1) :=
    Gr.sum hw Finset.univ (fun i => (g1.dd i).dd i) fun i => smooth_dd (smooth_dd sc i) i
  have a2 : Gr (wt T) N (2 + 1) (fun z => lap (cutR R) z * Wk 0 T z) _ :=
    a1.mul (wt_pos hT) g2.pred (smooth_lap sc) sw
  have a3 : ∀ i, Gr (wt T) N (1 + 2) (fun z => dd i (cutR R) z * dd i (Wk 0 T) z) _ := fun i =>
    ((g1.dd i).pred).mul (wt_pos hT) (g2.dd i) (smooth_dd sc i) (smooth_dd sw i)
  have s3 : ∀ i, ContDiff ℝ ∞ fun z => dd i (cutR R) z * dd i (Wk 0 T) z := fun i =>
    (smooth_dd sc i).mul (smooth_dd sw i)
  have a4 := (Gr.sum hw Finset.univ a3 s3).const_mul (ContDiff.sum fun i _ => s3 i) 2
  exact a2.add a4 ((smooth_lap sc).mul sw) (contDiff_const.mul (ContDiff.sum fun i _ => s3 i))

/-- Bounds for the shell part: every derivative costs `R⁻¹`. -/
theorem kap_bounds : ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T → ∀ z,
    |kap R T z| ≤ C * R⁻¹ ^ 3 ∧ (∀ i, |dd i (kap R T) z| ≤ C * R⁻¹ ^ 4) ∧
      |lap (kap R T) z| ≤ C * R⁻¹ ^ 5 := by
  obtain ⟨C, hC, h⟩ := kap_gr 2
  refine ⟨3 * 2 ^ 5 * C, by positivity, fun R T hR hT hRT z => ?_⟩
  have g := h R T hR hT hRT
  have hin := kap_in hR T
  rcases lt_or_ge ‖z‖ (R / 2) with hz | hz
  · rw [hin z hz, lap_zero_in hin z hz, abs_zero]
    refine ⟨by positivity, fun i => ?_, by positivity⟩
    rw [dd_zero_in hin i z hz, abs_zero]; positivity
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hw : wt T z ≤ 2 * R⁻¹ := by
      refine (wt_le_inv hz0).trans ?_
      have := inv_anti₀ (by positivity) hz
      rwa [inv_div, div_eq_mul_inv] at this
    have hw0 := (wt_pos hT z).le
    have hR' : 0 < R⁻¹ := inv_pos.2 hR
    have key : ∀ a : ℕ, a ≤ 5 → C * wt T z ^ a ≤ 2 ^ 5 * C * R⁻¹ ^ a := fun a ha => by
      calc C * wt T z ^ a ≤ C * (2 * R⁻¹) ^ a := by gcongr
        _ = 2 ^ a * C * R⁻¹ ^ a := by rw [mul_pow]; ring
        _ ≤ 2 ^ 5 * C * R⁻¹ ^ a := by gcongr; norm_num
    refine ⟨(g.bound z).trans ((key 3 (by norm_num)).trans ?_),
      fun i => ((g.dd i).bound z).trans ((key 4 (by norm_num)).trans ?_), ?_⟩
    · have : 0 ≤ 2 ^ 5 * C * R⁻¹ ^ 3 := by positivity
      linarith
    · have : 0 ≤ 2 ^ 5 * C * R⁻¹ ^ 4 := by positivity
      linarith
    · calc |lap (kap R T) z| ≤ ∑ i, |dd i (dd i (kap R T)) z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, 2 ^ 5 * C * R⁻¹ ^ 5 := Finset.sum_le_sum fun i _ =>
            (((g.dd i).dd i).bound z).trans (key 5 le_rfl)
        _ = 3 * 2 ^ 5 * C * R⁻¹ ^ 5 := by simp; ring

/-! ### The limit `T → ∞` -/

/-- The gradient of the truncated Newton kernel. -/
noncomputable def dnk (R : ℝ) (i : Fin 3) (z : E3) : ℝ :=
  dd i (cutR R) z * Winf 0 z + cutR R z * (z i * Winf 1 z)

/-- The shell part for the Newton kernel. -/
noncomputable def kapI (R : ℝ) (z : E3) : ℝ :=
  lap (cutR R) z * Winf 0 z + 2 * ∑ i, dd i (cutR R) z * (z i * Winf 1 z)

theorem dd_nk (R T : ℝ) (i : Fin 3) (z : E3) :
    dd i (nk R T) z = dd i (cutR R) z * Wk 0 T z + cutR R z * (z i * Wk 1 T z) := by
  have h : dd i (nk R T) z = _ := congrFun (dd_mul (smooth_cutR R) (smooth_Wk 0 T) i) z
  rw [h, dd_Wk]

theorem tendsto_dd_nk (R : ℝ) (i : Fin 3) {z : E3} (hz : z ≠ 0) :
    Tendsto (fun T => dd i (nk R T) z) atTop (𝓝 (dnk R i z)) := by
  simp only [dd_nk]
  exact ((tendsto_Wk 0 hz).const_mul _).add (((tendsto_Wk 1 hz).const_mul _).const_mul _)

theorem tendsto_kap {R : ℝ} (hR : 0 < R) (z : E3) :
    Tendsto (fun T => kap R T z) atTop (𝓝 (kapI R z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : ‖(0 : E3)‖ < R / 2 := by rw [norm_zero]; positivity
    have : kapI R 0 = 0 := by
      rw [kapI, lap_zero_in (cutR_in hR) 0 h0]; simp
    rw [this]
    simp only [kap_in hR _ 0 h0]
    exact tendsto_const_nhds
  · simp only [kap, dd_Wk]
    exact ((tendsto_Wk 0 hz).const_mul _).add ((tendsto_finsetSum _ fun i _ =>
      ((tendsto_Wk 1 hz).const_mul _).const_mul _).const_mul _)

theorem measurable_Winf (m : ℕ) : Measurable (Winf m) := by
  unfold Winf; fun_prop

theorem measurable_dnk (R : ℝ) (i : Fin 3) : Measurable (dnk R i) := by
  have h1 := (smooth_dd (smooth_cutR R) i).continuous.measurable
  have h2 := (smooth_cutR R).continuous.measurable
  have h3 := (smooth_coord i).continuous.measurable
  exact (h1.mul (measurable_Winf 0)).add (h2.mul (h3.mul (measurable_Winf 1)))

theorem measurable_kapI (R : ℝ) : Measurable (kapI R) := by
  have h1 := fun i => (smooth_dd (smooth_cutR R) i).continuous.measurable
  have h2 := (smooth_lap (smooth_cutR R)).continuous.measurable
  have h3 := fun i => (smooth_coord i).continuous.measurable
  refine (h2.mul (measurable_Winf 0)).add ((Finset.measurable_sum _ fun i _ => ?_).const_mul 2)
  exact (h1 i).mul ((h3 i).mul (measurable_Winf 1))

/-- The order of the arguments `R T` for which the scaled bounds hold. -/
theorem eventually_ok {R : ℝ} (hR : 0 < R) : ∀ᶠ T : ℝ in atTop, 0 < T ∧ 1 ≤ R * T := by
  filter_upwards [eventually_ge_atTop R⁻¹, eventually_gt_atTop 0] with T h1 h2
  exact ⟨h2, by rwa [inv_le_iff_one_le_mul₀' hR] at h1⟩

/-- Bounds for the kernel and its first three derivatives. -/
theorem nk_bounds : ∃ C, 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T → ∀ z,
    |nk R T z| ≤ C * wt T z ∧ (∀ i, |dd i (nk R T) z| ≤ C * wt T z ^ 2) ∧
      (∀ i j, |dd i (dd j (nk R T)) z| ≤ C * wt T z ^ 3) ∧
      ∀ i j k, |dd i (dd j (dd k (nk R T))) z| ≤ C * wt T z ^ 4 := by
  obtain ⟨C, hC, h⟩ := nk_gr 3
  refine ⟨C, hC, fun R T hR hT hRT z => ?_⟩
  have g := h R T hR hT hRT
  exact ⟨by simpa using g.bound z, fun i => (g.dd i).bound z,
    fun i j => ((g.dd j).dd i).bound z, fun i j k => (((g.dd k).dd j).dd i).bound z⟩

theorem dnk_bound : ∃ C, 0 < C ∧ ∀ R, 0 < R → ∀ i z, |dnk R i z| ≤ C * (‖z‖⁻¹) ^ 2 := by
  obtain ⟨C, hC, h⟩ := nk_bounds
  refine ⟨C, hC, fun R hR i z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : ‖(0 : E3)‖ < R / 2 := by rw [norm_zero]; positivity
    simp [dnk, dd_zero_in (cutR_in hR) i 0 h0]
  · refine le_of_tendsto (tendsto_dd_nk R i hz).abs ?_
    filter_upwards [eventually_ok hR] with T hT
    refine ((h R T hR hT.1 hT.2 z).2.1 i).trans ?_
    have := wt_le_inv (T := T) hz
    have := (wt_pos hT.1 z).le
    gcongr

theorem dnk_off {R : ℝ} (hR : 0 < R) (i : Fin 3) : ∀ z, R < ‖z‖ → dnk R i z = 0 := fun z hz => by
  rw [dnk, dd_zero_off (cutR_off hR) i z hz, cutR_off hR z hz]; ring

theorem kapI_bound : ∃ C, 0 < C ∧ ∀ R, 0 < R → ∀ z, |kapI R z| ≤ C * R⁻¹ ^ 3 := by
  obtain ⟨C, hC, h⟩ := kap_bounds
  refine ⟨C, hC, fun R hR z => le_of_tendsto (tendsto_kap hR z).abs ?_⟩
  filter_upwards [eventually_ok hR] with T hT
  exact (h R T hR hT.1 hT.2 z).1

theorem kapI_off {R : ℝ} (hR : 0 < R) : ∀ z, R < ‖z‖ → kapI R z = 0 := fun z hz => by
  rw [kapI, lap_zero_off (cutR_off hR) z hz]
  simp [dd_zero_off (cutR_off hR) _ z hz]

theorem intOn_inv_sq (r : ℝ) : IntegrableOn (fun z : E3 => (‖z‖⁻¹) ^ 2) (closedBall 0 r) := by
  have h := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure E3)) (E := E3)
    (f := fun z : E3 => (‖z‖⁻¹) ^ 2) (C := 1) (α := 2) (r := r + 1)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _), inv_pow]
      norm_cast)
    (by fun_prop)
  exact h.mono_set (closedBall_subset_ball (by linarith))

theorem intOn_dnk {R : ℝ} (hR : 0 < R) (i : Fin 3) : IntegrableOn (dnk R i) (closedBall 0 R) := by
  obtain ⟨C, hC, h⟩ := dnk_bound
  exact ((intOn_inv_sq R).const_mul C).mono' (measurable_dnk R i).aestronglyMeasurable
    (Eventually.of_forall fun z => h R hR i z)

theorem intOn_kapI {R : ℝ} (hR : 0 < R) : IntegrableOn (kapI R) (closedBall 0 R) := by
  obtain ⟨C, hC, h⟩ := kapI_bound
  exact (integrableOn_const (μ := volume) (C := C * R⁻¹ ^ 3)
    (isCompact_closedBall (0 : E3) R).measure_lt_top.ne).mono'
    (measurable_kapI R).aestronglyMeasurable (Eventually.of_forall fun z => h R hR z)

/-- The truncated heat kernels converge to the point mass. -/
theorem tendsto_cut_Gk {R : ℝ} (hR : 0 < R) {F : E3 → ℝ} (hF : Continuous F) :
    Tendsto (fun T => ∫ z, cutR R z * Gk T z * F z) atTop (𝓝 (F 0)) := by
  have h0 : ∀ x : E3, 0 ≤ Gk 1 x := Gk_nonneg zero_le_one
  have hdec : Tendsto (fun x : E3 => ‖x‖ ^ Module.finrank ℝ E3 * Gk 1 x)
      (Bornology.cobounded E3) (𝓝 0) := by
    rw [finrank_euclideanSpace_fin]
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop (E := E3)) |>.atTop_mul_const
        (show (0 : ℝ) < 1 / 4 by norm_num))
    have h2 := h1.const_mul (cW / 2 * 16)
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun x => by have := h0 x; positivity) ?_ h2
    filter_upwards [(tendsto_norm_cobounded_atTop (E := E3)).eventually_ge_atTop 1] with x hx
    have hc := cW_pos
    simp only [Function.comp, Gk]
    have e1 : -(1 ^ 2 * ‖x‖ ^ 2) / 4 = -(‖x‖ ^ 2 * (1 / 4)) := by ring
    rw [e1]
    have h3 : ‖x‖ ^ 3 ≤ ‖x‖ ^ 4 := pow_le_pow_right₀ hx (by norm_num)
    have h4 := (Real.exp_pos (-(‖x‖ ^ 2 * (1 / 4)))).le
    calc ‖x‖ ^ 3 * (cW / 2 * 1 ^ 3 * Real.exp (-(‖x‖ ^ 2 * (1 / 4))))
        ≤ ‖x‖ ^ 4 * (cW / 2 * 1 ^ 3 * Real.exp (-(‖x‖ ^ 2 * (1 / 4)))) := by gcongr
      _ = cW / 2 * 16 * ((‖x‖ ^ 2 * (1 / 4)) ^ 2 * Real.exp (-(‖x‖ ^ 2 * (1 / 4)))) := by ring
  have hint : Integrable fun z => cutR R z * F z :=
    ((smooth_cutR R).continuous.mul hF).integrable_of_hasCompactSupport
      (compact_of_ball (cutR_off hR)).mul_right
  have h := tendsto_integral_comp_smul_smul_of_integrable (μ := (volume : Measure E3)) h0
    (integral_Gk one_pos) hdec hint (((smooth_cutR R).continuous.mul hF).continuousAt)
  simp only [cutR_one hR (z := 0) (by rw [norm_zero]; positivity), one_mul] at h
  refine h.congr fun T => integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Gk, finrank_euclideanSpace_fin, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring_nf

/-- The parametrix identity: `f = -div (∇n * f) + κ * f` at a point. -/
theorem parametrix {R : ℝ} (hR : 0 < R) {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∑ i, ∫ z in closedBall 0 R, dnk R i z * dd i F z
      = F 0 - ∫ z in closedBall 0 R, kapI R z * F z := by
  obtain ⟨C1, hC1, h1⟩ := nk_bounds
  obtain ⟨C2, hC2, h2⟩ := kap_bounds
  have hK := isCompact_closedBall (0 : E3) R
  have off : ∀ {k G : E3 → ℝ}, (∀ z, R < ‖z‖ → k z = 0) →
      ∫ z in closedBall 0 R, k z * G z = ∫ z, k z * G z := fun h =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [h z (by simpa using hz), zero_mul]
  have e : ∀ T, ∑ i, ∫ z in closedBall 0 R, dd i (nk R T) z * dd i F z
      = (∫ z, cutR R z * Gk T z * F z) - ∫ z in closedBall 0 R, kap R T z * F z := by
    intro T
    have e1 : ∀ i, ∫ z in closedBall 0 R, dd i (nk R T) z * dd i F z
        = -∫ z, dd i (dd i (nk R T)) z * F z := fun i => by
      rw [off (dd_zero_off (nk_off hR T) i)]
      exact ibp' ((cc_nk hR T).dd i) hF i
    simp only [e1]
    rw [off (kap_off hR T), Finset.sum_neg_distrib,
      ← integral_finsetSum _ fun i _ => by
        simpa only [mul_comm] using integrable_mul_cc hF.continuous (((cc_nk hR T).dd i).dd i),
      ← integral_sub, ← integral_neg]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have := lap_nk R T z
      simp only [← Finset.sum_mul]
      change -(lap (nk R T) z * F z) = _
      rw [this]; ring
    · exact (((smooth_cutR R).continuous.mul (smooth_Gk T).continuous).mul
        hF.continuous).integrable_of_hasCompactSupport
          (compact_of_ball (R := R) fun z hz => by simp [cutR_off hR z hz])
    · simpa only [mul_comm] using integrable_mul_cc hF.continuous (cc_kap hR T)
  have l1 : Tendsto (fun T => ∑ i, ∫ z in closedBall 0 R, dd i (nk R T) z * dd i F z) atTop
      (𝓝 (∑ i, ∫ z in closedBall 0 R, dnk R i z * dd i F z)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (smooth_dd hF i).continuous.continuousOn
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => C1 * (‖z‖⁻¹) ^ 2 * |M|) ?_ ?_ (((intOn_inv_sq R).const_mul C1).mul_const _) ?_
    · exact Eventually.of_forall fun T => (((smooth_dd (cc_nk hR T).smooth i).continuous.mul
        (smooth_dd hF i).continuous)).aestronglyMeasurable
    · filter_upwards [eventually_ok hR] with T hT
      have hz0 : ∀ᵐ z ∂volume.restrict (closedBall (0 : E3) R), z ≠ 0 :=
        ae_restrict_of_ae (Measure.ae_ne volume 0)
      filter_upwards [hz0, ae_restrict_mem hK.measurableSet] with z hz hzK
      rw [norm_mul]
      refine mul_le_mul ?_ ((hM z hzK).trans (le_abs_self M)) (norm_nonneg _) (by positivity)
      refine ((h1 R T hR hT.1 hT.2 z).2.1 i).trans ?_
      have := wt_le_inv (T := T) hz
      have := (wt_pos hT.1 z).le
      gcongr
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with z hz
      exact (tendsto_dd_nk R i hz).mul_const _
  have l2 : Tendsto (fun T => ∫ z in closedBall 0 R, kap R T z * F z) atTop
      (𝓝 (∫ z in closedBall 0 R, kapI R z * F z)) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => C2 * R⁻¹ ^ 3 * |M|) ?_ ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
    · exact Eventually.of_forall fun T =>
        ((smooth_kap R T).continuous.mul hF.continuous).aestronglyMeasurable
    · filter_upwards [eventually_ok hR] with T hT
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
      rw [norm_mul]
      exact mul_le_mul (h2 R T hR hT.1 hT.2 z).1 ((hM z hzK).trans (le_abs_self M))
        (norm_nonneg _) (by positivity)
    · exact Eventually.of_forall fun z => (tendsto_kap hR z).mul_const _
  refine tendsto_nhds_unique l1 ?_
  simp only [e]
  exact (tendsto_cut_Gk hR hF.continuous).sub l2

end NoFeller.Cut
