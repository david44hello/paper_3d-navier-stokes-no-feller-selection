-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.DualBound

@[expose] public section

/-!
# The time derivative of the potential, tested: the limit of the kernel
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-- Convolution with the truncated heat kernel is a contraction in the supremum norm. -/
theorem cE_sup {R T M : ℝ} (hT : 0 < T) {f : E3 → ℝ} (hM : ∀ x, |f x| ≤ M)
    (x : E3) : |cvs R (fun z => cutR R z * Gk T z) f x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
    (f := fun z => cutR R z * Gk T z * f (x - z))
    (((integrable_Gk hT).integrableOn (s := closedBall 0 R)).mul_const M)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (cutR_nonneg R z)
        (Gk_nonneg hT.le z))]
      exact mul_le_mul (mul_le_of_le_one_left (Gk_nonneg hT.le z) (cutR_le_one R z)) (hM _)
        (abs_nonneg _) (Gk_nonneg hT.le z))
  rw [integral_mul_const] at h
  refine h.trans ?_
  have h2 : ∫ z in closedBall (0 : E3) R, Gk T z ≤ 1 := by
    rw [← integral_Gk hT]
    exact setIntegral_le_integral (integrable_Gk hT)
      (Eventually.of_forall fun z => Gk_nonneg hT.le z)
  calc (∫ z in closedBall (0 : E3) R, Gk T z) * M ≤ 1 * M := by gcongr
    _ = M := one_mul M

theorem cE_tendsto {R : ℝ} (hR : 0 < R) {f : E3 → ℝ} (hf : Continuous f) (x : E3) :
    Tendsto (fun T => cvs R (fun z => cutR R z * Gk T z) f x) atTop (𝓝 (f x)) := by
  have hc : Continuous fun z => f (x - z) := hf.comp (by fun_prop)
  have h := tendsto_cut_Gk hR hc
  rw [sub_zero] at h
  refine h.congr fun T => ?_
  exact (cvs_eq_integral (fun z hz => by rw [cutR_off hR z hz, zero_mul]) x).symm

/-- Pairings with the mollified function converge. -/
theorem cE_pair {R : ℝ} (hR : 0 < R) {v f : E3 → ℝ} (hv : Continuous v) (hf : Cc f)
    (hoff : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun T => ∫ x, v x * cvs R (fun z => cutR R z * Gk T z) f x) atTop
      (𝓝 (∫ x, v x * f x)) := by
  have cE : ∀ T, Cc fun z => cutR R z * Gk T z := fun T => cc_cutmul hR (smooth_Gk T)
  have e : ∀ T, ∫ x, v x * cvs R (fun z => cutR R z * Gk T z) f x
      = ∫ x in closedBall 0 (2 * R), v x * cvs R (fun z => cutR R z * Gk T z) f x := fun T =>
    off_ball (cvs_off hoff)
  have e2 : ∫ x, v x * f x = ∫ x in closedBall 0 (2 * R), v x * f x :=
    off_ball fun x hx => hoff x (by linarith)
  obtain ⟨M, hM⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  obtain ⟨V, hV⟩ := (isCompact_closedBall (0 : E3) (2 * R)).exists_bound_of_continuousOn
    hv.continuousOn
  simp only [e, e2]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => |V| * M) ?_ ?_
    (integrableOn_const (isCompact_closedBall (0 : E3) (2 * R)).measure_lt_top.ne) ?_
  · exact Eventually.of_forall fun T =>
      (hv.mul (smooth_cvs (intOn_cc (cE T)) hf.smooth).continuous).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with T hT
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul ((hV x hx).trans (le_abs_self V)) (cE_sup hT hM x)
      (norm_nonneg _) (abs_nonneg _)
  · exact Eventually.of_forall fun x => (cE_tendsto hR hf.smooth.continuous x).const_mul _

theorem Fn_tendsto {R : ℝ} (hR : 0 < R) {v : Fin 3 → E3 → ℝ} {p : Fin 3 → Fin 3 → E3 → ℝ}
    {Y : Fin 3 → E3 → ℝ} (hv : ∀ i, Continuous (v i)) (hp : ∀ i l, Continuous (p i l))
    (hY : ∀ i, Cc (Y i)) (hoff : ∀ i x, R < ‖x‖ → Y i x = 0) :
    Tendsto (fun T => Fn v p (fun i => cvs R (fun z => cutR R z * Gk T z) (Y i))) atTop
      (𝓝 (Fn v p Y)) := by
  have cE : ∀ T, IntegrableOn (fun z => cutR R z * Gk T z) (closedBall 0 R) := fun T =>
    intOn_cc (cc_cutmul hR (smooth_Gk T))
  have e1 : ∀ T i, lap (cvs R (fun z => cutR R z * Gk T z) (Y i))
      = cvs R (fun z => cutR R z * Gk T z) (lap (Y i)) := by
    intro T i; funext x
    have h1 : ∀ j, dd j (cvs R (fun z => cutR R z * Gk T z) (Y i))
        = cvs R (fun z => cutR R z * Gk T z) (dd j (Y i)) := fun j =>
      funext (dd_cvs (cE T) (hY i).smooth j)
    have h2 : lap (Y i) = fun y => ∑ j, dd j (dd j (Y i)) y := rfl
    rw [h2, cvs_sum (cE T) (fun j => (((hY i).dd j).dd j).smooth.continuous) x]
    exact Finset.sum_congr rfl fun j _ => by rw [h1, dd_cvs (cE T) ((hY i).dd j).smooth]
  have e2 : ∀ T i l, dd l (cvs R (fun z => cutR R z * Gk T z) (Y i))
      = cvs R (fun z => cutR R z * Gk T z) (dd l (Y i)) := fun T i l =>
    funext (dd_cvs (cE T) (hY i).smooth l)
  simp only [Fn, e1, e2]
  exact (tendsto_finsetSum _ fun i _ => cE_pair hR (hv i) (hY i).lap (lap_zero_off (hoff i))).add
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
      cE_pair hR (hp i l) ((hY i).dd l) (dd_zero_off (hoff i) l))

/-- The pairing with the gradient of the kernel converges. -/
theorem dn_pair {R : ℝ} (hR : 0 < R) {f w : E3 → ℝ} (hf : Continuous f)
    (hoff : ∀ x, R < ‖x‖ → f x = 0) (hw : ContDiff ℝ ∞ w) (i : Fin 3) :
    Tendsto (fun T => ∫ x, f x * cvs R (dd i (nk R T)) w x) atTop
      (𝓝 (∫ x, f x * cvs R (dnk R i) w x)) := by
  obtain ⟨C, hC, h1⟩ := nk_bounds
  have hN := cN2_nonneg
  have hK := isCompact_closedBall (0 : E3) R
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : E3) (2 * R)).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  have off : ∀ {g : E3 → ℝ}, ∫ x, f x * g x = ∫ x in closedBall 0 R, f x * g x := fun {g} =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hoff z (by simpa using hz), zero_mul]).symm
  have inner1 : ∀ x ∈ closedBall (0 : E3) R, ∀ z ∈ closedBall (0 : E3) R, ‖w (x - z)‖ ≤ |W| := by
    intro x hx z hz
    refine (hW _ ?_).trans (le_abs_self W)
    rw [mem_closedBall_zero_iff] at hx hz ⊢
    linarith [norm_sub_le x z]
  have ptw : ∀ T, 0 < T → 1 ≤ R * T → ∀ᵐ z ∂volume.restrict (closedBall (0 : E3) R),
      ‖dd i (nk R T) z‖ ≤ C * (‖z‖⁻¹) ^ 2 := by
    intro T hT hRT
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with z hz
    refine ((h1 R T hR hT hRT z).2.1 i).trans ?_
    have := wt_le_inv (T := T) hz
    have := (wt_pos hT z).le
    gcongr
  simp only [off]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f x‖ * (C * (cN2 * R) * |W|)) ?_ ?_ ((intOn_ball hf.norm).mul_const _) ?_
  · exact Eventually.of_forall fun T => (hf.mul (smooth_cvs (intOn_cc ((cc_nk hR T).dd i))
      hw).continuous).aestronglyMeasurable
  · filter_upwards [eventually_ok hR] with T hT
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
      (f := fun z => dd i (nk R T) z * w (x - z)) (((intOn_inv_sq R).const_mul C).mul_const |W|) (by
        filter_upwards [ptw T hT.1 hT.2, ae_restrict_mem hK.measurableSet] with z hz hz2
        rw [norm_mul]
        exact mul_le_mul hz (inner1 x hx z hz2) (norm_nonneg _) (by positivity))
    rw [integral_mul_const, integral_const_mul, integral_inv_sq hR] at h2
    exact h2
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => C * (‖z‖⁻¹) ^ 2 * |W|) ?_ ?_ (((intOn_inv_sq R).const_mul C).mul_const _) ?_
    · exact Eventually.of_forall fun T => (((cc_nk hR T).dd i).smooth.continuous.mul
        (hw.continuous.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards [eventually_ok hR] with T hT
      filter_upwards [ptw T hT.1 hT.2, ae_restrict_mem hK.measurableSet] with z hz hz2
      rw [norm_mul]
      exact mul_le_mul hz (inner1 x hx z hz2) (norm_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with z hz
      exact (tendsto_dd_nk R i hz).mul_const _

/-- The pairing of the truncated Newton potential. -/
noncomputable def SI (R : ℝ) (w φ : Fin 3 → E3 → ℝ) : ℝ :=
  -∑ i, ∑ j, ∫ x, thet R φ i j x * (cvs R (dnk R i) (w j) x - cvs R (dnk R j) (w i) x)

theorem ST_tendsto {R : ℝ} (hR : 0 < R) {w φ : Fin 3 → E3 → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : Tendsto (fun T => ST R T w φ) atTop (𝓝 (SI R w φ)) := by
  have ct := cc_thet hφ hR (R := R)
  have key : ∀ (k k' : E3 → ℝ), IntegrableOn k (closedBall 0 R) → IntegrableOn k' (closedBall 0 R) →
      ∀ i j a b, ∫ x, thet R φ i j x * (cvs R k (w a) x - cvs R k' (w b) x)
        = (∫ x, thet R φ i j x * cvs R k (w a) x) - ∫ x, thet R φ i j x * cvs R k' (w b) x := by
    intro k k' hk hk' i j a b
    have i1 : ∀ {k : E3 → ℝ} (a), IntegrableOn k (closedBall 0 R) →
        Integrable fun x => thet R φ i j x * cvs R k (w a) x := fun a hk => by
      simpa only [mul_comm] using integrable_mul_cc (smooth_cvs hk (hw a)).continuous (ct i j)
    simp only [mul_sub]
    exact integral_sub (i1 a hk) (i1 b hk')
  have hn := fun T i => intOn_cc (R := R) ((cc_nk hR T).dd i)
  simp only [ST, SI, key _ _ (hn _ _) (hn _ _), key _ _ (intOn_dnk hR _) (intOn_dnk hR _)]
  refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).neg
  exact (dn_pair hR (ct i j).smooth.continuous (thet_off hR i j) (hw j) i).sub
    (dn_pair hR (ct i j).smooth.continuous (thet_off hR i j) (hw i) j)

/-- **The estimate for the tested time derivative of the potential.** -/
theorem dual_bound {R : ℝ} (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {C H t : ℝ} {u : Fin 3 → ℝ → E3 → ℝ}
    {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ} {φ : Fin 3 → E3 → ℝ}, FlowB u q C → TestB R φ H →
    t ∈ Ioc (0 : ℝ) 1 → |SI R (fun i => dt (u i) t) φ
      - Fn (fun i => u i t) (fun i l => q i l t) (Yc R φ)| ≤ K * (C * H) := by
  obtain ⟨K, hK, h⟩ := rest_bound hR
  refine ⟨K, hK, ?_⟩
  intro C H t u q φ b bφ ht
  have ht0 : 0 < t := ht.1
  have l1 := ST_tendsto hR (fun i => b.flow.dt_smooth i ht0) bφ.smooth
  have l2 := Fn_tendsto hR (fun i => ((b.flow.smooth i).slice ht0).continuous)
    (fun i l => ((b.flow.qsmooth i l).slice ht0).continuous) (cc_Yc bφ.smooth hR)
    (Yc_off (φ := φ) hR)
  refine le_of_tendsto (l1.sub l2).abs ?_
  filter_upwards [eventually_ok hR] with T hT using h b bφ ht hT.1 hT.2

end NoFeller.Cut
