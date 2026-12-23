-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Ints

@[expose] public section

/-!
# The pointwise estimate of a flow at time one

The equation is tested with `curl curl` of a truncated backward heat potential. The result bounds the
value at the centre of a ball by data in this ball only.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

variable {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}

theorem dt_sub_right (F : ℝ → E3 → ℝ) (x₀ : E3) (t : ℝ) (x : E3) :
    dt (fun t x => F t (x - x₀)) t x = dt F t (x - x₀) := rfl

theorem Flow.translate (h : Flow u q) (x₀ : E3) :
    Flow (fun i t x => u i t (x - x₀)) (fun i l t x => q i l t (x - x₀)) where
  smooth i := (h.smooth i).sub_right x₀
  qsmooth i l := (h.qsmooth i l).sub_right x₀
  div t ht x := by simpa only [dd_sub_right] using h.div t ht (x - x₀)
  eq t ht Φ hΦ hd := by
    have h1 := h.eq t ht (fun i x => Φ i (x - -x₀)) (fun i => (hΦ i).sub_right _) (fun x => by
      simpa only [dd_sub_right] using hd (x - -x₀))
    simp only [dd_sub_right, lap_sub_right] at h1
    have key : ∀ f g : E3 → ℝ, ∫ x, f (x - x₀) * g x = ∫ x, f x * g (x - -x₀) := fun f g => by
      rw [← integral_sub_right_eq_self (fun x => f x * g (x - -x₀)) x₀]
      simp
    simp only [dt_sub_right, key]
    exact h1

theorem JS.dt_lap {I : Set ℝ} {F : ℝ → E3 → ℝ} (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I)
    (x : E3) : Cut.dt (fun s => Cut.lap (F s)) t x = Cut.lap (Cut.dt F t) x := by
  have h1 : ∀ i, HasDerivAt (fun r => Cut.dd i (Cut.dd i (F r)) x)
      (Cut.dd i (Cut.dd i (Cut.dt F t)) x) t := fun i => by
    have h2 := ((hF.dd hI i).dd hI i).hasDerivAt hI ht x
    rw [(hF.dd hI i).dt_dd hI ht i x] at h2
    have h3 : Cut.dt (fun s => Cut.dd i (F s)) t = Cut.dd i (Cut.dt F t) :=
      funext fun y => hF.dt_dd hI ht i y
    rwa [h3] at h2
  exact (HasDerivAt.fun_sum fun i _ => h1 i).deriv

/-- The tested quantity. -/
noncomputable def Jf (u : Fin 3 → ℝ → E3 → ℝ) (k : Fin 3) (R H s : ℝ) : ℝ :=
  ∫ x, u k s x * -lap (nk R (bT H s)) x

/-- Its time derivative. -/
noncomputable def Jd (u : Fin 3 → ℝ → E3 → ℝ) (q : Fin 3 → Fin 3 → ℝ → E3 → ℝ) (k : Fin 3)
    (R H s : ℝ) : ℝ :=
  -(∫ x, u k s x * lap (kap R (bT H s)) x)
    + ∑ i, ∑ l, ∫ x, q i l s x * dd l (cct k (nk R (bT H s)) i) x

theorem js_nk_bT (R H : ℝ) : JS (Ioo 0 H) fun s => nk R (bT H s) :=
  (js_nk R).comp_time ((smooth_bT H).mono fun _ hs => hs.2) fun _ _ => mem_univ _

theorem Flow.js_J (h : Flow u q) (k : Fin 3) (R H : ℝ) :
    JS (Ioo 0 H) fun s x => u k s x * -lap (nk R (bT H s)) x :=
  ((h.smooth k).mono fun _ hs => hs.1).mul ((js_nk_bT R H).lap isOpen_Ioo).neg

theorem J_off {R : ℝ} (hR : 0 < R) (k : Fin 3) (H : ℝ) :
    ∀ s ∈ Ioo 0 H, ∀ x ∉ closedBall (0 : E3) R, u k s x * -lap (nk R (bT H s)) x = 0 :=
  fun s _ x hx => by
    rw [lap_zero_off (nk_off hR _) x (by simpa using hx)]; ring

theorem Flow.dt_J (h : Flow u q) (k : Fin 3) {R H s : ℝ} (hR : 0 < R) (hs : s ∈ Ioo 0 H) :
    ∫ x, dt (fun s x => u k s x * -lap (nk R (bT H s)) x) s x = Jd u q k R H s := by
  have ho : IsOpen (Ioo 0 H) := isOpen_Ioo
  have hu : JS (Ioo 0 H) (u k) := (h.smooth k).mono fun _ hs => hs.1
  have hn := js_nk_bT R H
  have hus : Continuous (u k s) := (hu.slice hs).continuous
  have hdu : Continuous (dt (u k) s) := (h.dt_smooth k hs.1).continuous
  set T := bT H s with hT
  have e : ∀ x, dt (fun s x => u k s x * -lap (nk R (bT H s)) x) s x
      = -(dt (u k) s x * lap (nk R T) x) + (-(u k s x * lap (kap R T) x)
        + u k s x * lap (lap (nk R T)) x) := fun x => by
    have h1 : dt (fun s => nk R (bT H s)) s = fun z => kap R T z - lap (nk R T) z :=
      funext fun z => dt_nk_bT hs.2 z
    have h2 : dt (fun s x => -lap (nk R (bT H s)) x) s x
        = -(lap (kap R T) x - lap (lap (nk R T)) x) := by
      have h3 : dt (fun s x => -lap (nk R (bT H s)) x) s x
          = -dt (fun s => lap (nk R (bT H s))) s x := by
        simp only [dt]; exact deriv.fun_neg
      rw [h3, hn.dt_lap ho hs, h1]
      have := congrFun (lap_sub (smooth_kap R T) (smooth_lap (cc_nk hR T).smooth)) x
      rw [this]
    rw [hu.dt_mul ho (hn.lap ho).neg hs, h2]; ring
  simp only [e]
  rw [integral_add, integral_add, integral_neg, integral_neg, h.test hs.1 k (cc_nk hR T), Jd]
  · ring
  · exact (integrable_mul_cc hus (cc_kap hR T).lap).neg
  · exact integrable_mul_cc hus (cc_nk hR T).lap.lap
  · exact (integrable_mul_cc hdu (cc_nk hR T).lap).neg
  · exact (integrable_mul_cc hus (cc_kap hR T).lap).neg.add
      (integrable_mul_cc hus (cc_nk hR T).lap.lap)

theorem Flow.hasDerivAt_J (h : Flow u q) (k : Fin 3) {R H s : ℝ} (hR : 0 < R)
    (hs : s ∈ Ioo 0 H) : HasDerivAt (Jf u k R H) (Jd u q k R H s) s := by
  rw [← h.dt_J k hR hs]
  exact (h.js_J k R H).hasDerivAt_integral isOpen_Ioo (isCompact_closedBall 0 R) (J_off hR k H) hs

theorem Flow.continuousOn_Jd (h : Flow u q) (k : Fin 3) {R H : ℝ} (hR : 0 < R) :
    ContinuousOn (Jd u q k R H) (Ioo 0 H) := by
  have h1 := ((h.js_J k R H).dt isOpen_Ioo).continuousOn_integral isOpen_Ioo
    (isCompact_closedBall 0 R) (JS.dt_support isOpen_Ioo (J_off hR k H))
  exact h1.congr fun s hs => (h.dt_J k hR hs).symm

/-! ### Estimates on a ball -/

/-- The volume of the unit ball. -/
noncomputable def vB : ℝ := (volume : Measure E3).real (ball 0 1)

theorem vB_nonneg : 0 ≤ vB := measureReal_nonneg

theorem off_ball {R : ℝ} {f g : E3 → ℝ} (hg : ∀ z, R < ‖z‖ → g z = 0) :
    ∫ z, f z * g z = ∫ z in closedBall 0 R, f z * g z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [hg z (by simpa using hz), mul_zero]).symm

theorem ball_bound {R : ℝ} (hR : 0 ≤ R) {f : E3 → ℝ} {C : ℝ}
    (h : ∀ z ∈ closedBall (0 : E3) R, |f z| ≤ C) :
    |∫ z in closedBall 0 R, f z| ≤ C * (R ^ 3 * vB) := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0 : E3) R) (f := f)
    (C := C) measure_closedBall_lt_top h
  rwa [volume_closedBall R hR] at this

theorem memLp_ball {R : ℝ} {f : E3 → ℝ} (hf : Continuous f) (p : ENNReal) :
    MemLp f p (volume.restrict (closedBall 0 R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : E3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz using hC z hz)

theorem intOn_ball {R : ℝ} {f : E3 → ℝ} (hf : Continuous f) : IntegrableOn f (closedBall 0 R) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)

/-- Cauchy--Schwarz on a ball. -/
theorem cs_ball {R : ℝ} {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ z in closedBall 0 R, |f z| * |g z|
      ≤ √(∫ z in closedBall 0 R, f z ^ 2) * √(∫ z in closedBall 0 R, g z ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (closedBall (0 : E3) R))
    (p := 2) (q := 2) (by constructor <;> norm_num) (f := fun z => |f z|) (g := fun z => |g z|)
    (Eventually.of_forall fun z => abs_nonneg _) (Eventually.of_forall fun z => abs_nonneg _)
    (memLp_ball hf.abs _) (memLp_ball hg.abs _)
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

theorem abs_ball {R : ℝ} (hR : 0 ≤ R) {f : E3 → ℝ} (hf : Continuous f) :
    ∫ z in closedBall 0 R, |f z| ≤ √(∫ z in closedBall 0 R, f z ^ 2) * √(R ^ 3 * vB) := by
  have h := cs_ball (R := R) hf (continuous_const (y := (1 : ℝ)))
  simpa [volume_closedBall R hR, vB] using h

/-- The weight integral with a factor in `L⁴`. -/
theorem weight_L4 {R h : ℝ} (hh : 0 < h) {g : E3 → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    {A : ℝ} (hA : 0 ≤ A) (h4 : ∫ z in closedBall 0 R, g z ^ 4 ≤ A ^ 4) :
    ∫ z in closedBall 0 R, (h + ‖z‖ ^ 2) ^ (-2 : ℝ) * g z
      ≤ Iw (8 / 3) ^ (3 / 4 : ℝ) * h ^ (-(7 / 8) : ℝ) * A := by
  have hK : Continuous fun z : E3 => (h + ‖z‖ ^ 2) ^ (-2 : ℝ) :=
    (by fun_prop : Continuous fun z : E3 => h + ‖z‖ ^ 2).rpow_const fun z =>
      Or.inl (by positivity)
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (closedBall (0 : E3) R))
    (p := 4 / 3) (q := 4) (by constructor <;> norm_num)
    (f := fun z => (h + ‖z‖ ^ 2) ^ (-2 : ℝ)) (g := g)
    (Eventually.of_forall fun z => by positivity) (Eventually.of_forall hg0)
    (memLp_ball hK _) (memLp_ball hg _)
  refine h1.trans ?_
  have e1 : ∀ z : E3, ((h + ‖z‖ ^ 2) ^ (-2 : ℝ)) ^ (4 / 3 : ℝ) = (h + ‖z‖ ^ 2) ^ (-(8 / 3) : ℝ) :=
    fun z => by rw [← Real.rpow_mul (by positivity)]; norm_num
  have e2 : ∀ z : E3, g z ^ (4 : ℝ) = g z ^ 4 := fun z => by norm_cast
  simp only [e1, e2]
  have i1 : ∫ z in closedBall (0 : E3) R, (h + ‖z‖ ^ 2) ^ (-(8 / 3) : ℝ)
      ≤ Iw (8 / 3) * h ^ (-(7 / 6) : ℝ) := by
    rw [show (-(7 / 6) : ℝ) = 3 / 2 - 8 / 3 by norm_num, ← integral_weight hh]
    exact setIntegral_le_integral (integrable_weight hh (by norm_num))
      (Eventually.of_forall fun z => by positivity)
  have i2 : (∫ z in closedBall (0 : E3) R, (h + ‖z‖ ^ 2) ^ (-(8 / 3) : ℝ)) ^ (1 / (4 / 3) : ℝ)
      ≤ Iw (8 / 3) ^ (3 / 4 : ℝ) * h ^ (-(7 / 8) : ℝ) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun z => by positivity) i1 (by norm_num)).trans ?_
    rw [Real.mul_rpow (Iw_nonneg _) (by positivity), ← Real.rpow_mul hh.le]
    norm_num
  have i3 : (∫ z in closedBall 0 R, g z ^ 4) ^ (1 / 4 : ℝ) ≤ A := by
    refine (Real.rpow_le_rpow (integral_nonneg fun z => by positivity) h4 (by norm_num)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
    norm_num
  exact mul_le_mul i2 i3 (Real.rpow_nonneg (integral_nonneg fun z => by positivity) _)
    (mul_nonneg (Real.rpow_nonneg (Iw_nonneg _) _) (by positivity))

theorem weight_L1 {R h : ℝ} (hh : 0 < h) :
    ∫ z in closedBall (0 : E3) R, (h + ‖z‖ ^ 2) ^ (-2 : ℝ) ≤ Iw 2 * h ^ (-(1 / 2) : ℝ) := by
  rw [show (-(1 / 2) : ℝ) = 3 / 2 - 2 by norm_num, ← integral_weight hh]
  exact setIntegral_le_integral (integrable_weight hh (by norm_num))
    (Eventually.of_forall fun z => by positivity)

theorem wt_pow_four {T : ℝ} (z : E3) : wt T z ^ 4 = (T⁻¹ ^ 2 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
  have h : 0 ≤ T⁻¹ ^ 2 + ‖z‖ ^ 2 := by positivity
  rw [wt, inv_pow, show √(T⁻¹ ^ 2 + ‖z‖ ^ 2) ^ 4 = (√(T⁻¹ ^ 2 + ‖z‖ ^ 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt h, Real.rpow_neg h]
  norm_cast

theorem inv_bT {H s : ℝ} (hs : s < H) : (bT H s)⁻¹ ^ 2 = H - s := by
  rw [bT, inv_inv, Real.sq_sqrt (sub_pos.2 hs).le]

theorem one_le_mul_bT {R H s : ℝ} (hR : 2 ≤ R) (hs : s < H) (hH : H - s ≤ 2) : 1 ≤ R * bT H s := by
  have h1 : 0 < √(H - s) := Real.sqrt_pos.2 (sub_pos.2 hs)
  have h2 : √(H - s) ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [bT, ← div_eq_mul_inv, one_le_div h1]
  linarith

/-- The bound for the third derivatives of the test. -/
theorem cct_bound {C R T : ℝ} (hR : 0 < R) (hb : ∀ z, ∀ i j k, |dd i (dd j (dd k (nk R T))) z|
    ≤ C * wt T z ^ 4) (k i l : Fin 3) (z : E3) :
    |dd l (cct k (nk R T) i) z| ≤ 4 * C * wt T z ^ 4 := by
  have hm := cc_nk hR T
  have e : dd l (cct k (nk R T) i) z
      = dd l (dd i (dd k (nk R T))) z - (if i = k then 1 else 0) * dd l (lap (nk R T)) z := by
    have h1 := congrFun (dd_sub (smooth_dd (smooth_dd hm.smooth k) i)
      ((contDiff_const (c := if i = k then (1 : ℝ) else 0)).mul (smooth_lap hm.smooth)) l) z
    have h2 := congrFun (dd_const_mul (smooth_lap hm.smooth) (if i = k then (1 : ℝ) else 0) l) z
    change dd l (fun y => _) z = _
    rw [← h2]; exact h1
  have h3 : dd l (lap (nk R T)) z = ∑ j, dd l (dd j (dd j (nk R T))) z :=
    congrFun (dd_sum _ (fun j => smooth_dd (smooth_dd hm.smooth j) j) l) z
  have h4 : |dd l (lap (nk R T)) z| ≤ 3 * (C * wt T z ^ 4) := by
    rw [h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |dd l (dd j (dd j (nk R T))) z| ≤ ∑ _j : Fin 3, C * wt T z ^ 4 :=
          Finset.sum_le_sum fun j _ => hb z l j j
      _ = 3 * (C * wt T z ^ 4) := by simp
  have h5 : |(if i = k then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  rw [e]
  calc |dd l (dd i (dd k (nk R T))) z - (if i = k then 1 else 0) * dd l (lap (nk R T)) z|
      ≤ |dd l (dd i (dd k (nk R T))) z| + |(if i = k then (1 : ℝ) else 0)|
          * |dd l (lap (nk R T)) z| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ C * wt T z ^ 4 + 1 * (3 * (C * wt T z ^ 4)) :=
        add_le_add (hb z l i k) (mul_le_mul h5 h4 (abs_nonneg _) zero_le_one)
    _ = 4 * C * wt T z ^ 4 := by ring

end NoFeller.Cut
