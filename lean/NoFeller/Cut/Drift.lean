-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Conv
public import NoFeller.Cut.HeatOne

@[expose] public section

/-!
# The time derivative of a smooth average of a flow is bounded

The average at radius `R` is compared with the average at a large radius `L`. The difference is
tested by a solenoidal field with compact support, and the average at radius `L` is `O(1/L)`.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}

/-- Off the ball of radius `r` the power `|z|⁻⁴` is dominated by the integrable weight. -/
theorem inv_four_le {r : ℝ} (hr : 0 < r) {z : E3} (hz : r ≤ ‖z‖) :
    ‖z‖⁻¹ ^ 4 ≤ (1 + r⁻¹ ^ 2) ^ 2 * Pm z := by
  have hz0 : 0 < ‖z‖ := hr.trans_le hz
  have h1 : 1 ≤ r⁻¹ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]; refine one_le_pow₀ ?_
    rw [← div_eq_inv_mul, one_le_div hr]; exact hz
  have h2 : 1 + ‖z‖ ^ 2 ≤ (1 + r⁻¹ ^ 2) * ‖z‖ ^ 2 := by linarith
  rw [Pm_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖z‖⁻¹ ^ 4 * (1 + ‖z‖ ^ 2) ^ 2 ≤ ‖z‖⁻¹ ^ 4 * ((1 + r⁻¹ ^ 2) * ‖z‖ ^ 2) ^ 2 := by gcongr
    _ = (1 + r⁻¹ ^ 2) ^ 2 := by field_simp

/-- The integrable weight against the singular powers. -/
theorem Pm_powers : ∃ K, 0 < K ∧ ∀ y : E3,
    Integrable (fun x => Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2)) ∧
      ∫ x, Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) ≤ K := by
  have hP : 0 ≤ ∫ w, Pm w := integral_nonneg fun w => (Pm_pos w).le
  have hN := cN2_nonneg
  refine ⟨2 * cN2 + 2 * (∫ w, Pm w) + 1 + ∫ w, Pm w, by positivity, fun y => ?_⟩
  have iP : Integrable fun x => Pm (y - x) := integrable_Pm.comp_sub_left y
  have i1 : Integrable ((closedBall (0 : E3) 1).indicator fun x => 2 * (‖x‖⁻¹) ^ 2) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2 ((intOn_inv_sq 1).const_mul 2)
  have h0 : ∀ x : E3, 0 ≤ Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := fun x => by
    have := (Pm_pos (y - x)).le; positivity
  have hle : ∀ x : E3, Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2)
      ≤ (closedBall (0 : E3) 1).indicator (fun x => 2 * (‖x‖⁻¹) ^ 2) x + 2 * Pm (y - x) := by
    intro x
    have hp := (Pm_pos (y - x)).le
    have hp1 := Pm_le_one (y - x)
    have hn : 0 ≤ ‖x‖⁻¹ := by positivity
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [norm_zero, inv_zero]
      have := indicator_nonneg (s := closedBall (0 : E3) 1) (f := fun x : E3 => 2 * (‖x‖⁻¹) ^ 2)
        (fun x _ => by positivity) 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      linarith
    have hx : 0 < ‖x‖ := norm_pos_iff.2 hx0
    by_cases h : x ∈ closedBall (0 : E3) 1
    · rw [indicator_of_mem h]
      have h1 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx).2 (mem_closedBall_zero_iff.1 h)
      have h2 : ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2 ≤ 2 * ‖x‖⁻¹ ^ 2 := by nlinarith
      calc Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) ≤ 1 * (2 * ‖x‖⁻¹ ^ 2) := by gcongr
        _ ≤ _ := by linarith
    · rw [indicator_of_notMem h, zero_add]
      rw [mem_closedBall_zero_iff, not_le] at h
      have h1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
      have h2 : ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2 ≤ 2 := by nlinarith
      calc Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) ≤ Pm (y - x) * 2 := by gcongr
        _ = _ := mul_comm _ _
  have hm : AEStronglyMeasurable (fun x => Pm (y - x) * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2)) volume :=
    ((continuous_Pm.comp (by fun_prop)).measurable.mul (by fun_prop)).aestronglyMeasurable
  have i2 := i1.add (iP.const_mul 2)
  refine ⟨i2.mono' hm (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x), ?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall h0) i2 (Eventually.of_forall hle)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i1 (iP.const_mul 2), integral_indicator isClosed_closedBall.measurableSet,
    integral_const_mul, integral_const_mul, integral_inv_sq one_pos,
    integral_sub_left_eq_self (fun z => Pm z) volume y]
  linarith

/-- The test kernel. -/
noncomputable def mLR (L R T : ℝ) (z : E3) : ℝ := nk L T z - nk R T z

theorem cc_mLR {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (T : ℝ) : Cc (mLR L R T) :=
  (cc_nk hL T).sub (cc_nk hR T)

theorem mLR_in {L R : ℝ} (hR : 0 < R) (hLR : R ≤ L) (T : ℝ) :
    ∀ z, ‖z‖ < R / 2 → mLR L R T z = 0 := fun z hz => by
  rw [mLR, nk, nk, cutR_in hR z hz, cutR_in (hR.trans_le hLR) z (by linarith), sub_self]

/-- The fourth and third derivatives of the test kernel. -/
theorem mLR_bounds : ∃ C, 0 < C ∧ ∀ {L R T : ℝ}, 0 < R → R ≤ L → 0 < T → 1 ≤ R * T → ∀ z,
    |lap (lap (mLR L R T)) z| ≤ C * R⁻¹ * ((1 + (R / 2)⁻¹ ^ 2) ^ 2 * Pm z) ∧
      ∀ k i l, |dd l (cct k (mLR L R T) i) z| ≤ C * ((1 + (R / 2)⁻¹ ^ 2) ^ 2 * Pm z) := by
  obtain ⟨C, hC, h⟩ := nk_gr 4
  refine ⟨36 * C, by positivity, ?_⟩
  intro L R T hR hLR hT hRT z
  have hL : 0 < L := hR.trans_le hLR
  have hLT : 1 ≤ L * T := hRT.trans (mul_le_mul_of_nonneg_right hLR hT.le)
  have g : Gr (wt T) 4 1 (mLR L R T) (C + C) :=
    (h L T hL hT hLT).sub (h R T hR hT hRT) (cc_nk hL T).smooth (cc_nk hR T).smooth
  have hm := cc_mLR hL hR T
  have hin := mLR_in hR hLR T
  have hPm := Pm_pos z
  rcases lt_or_ge ‖z‖ (R / 2) with hz | hz
  · rw [lap_zero_in (lap_zero_in hin) z hz, abs_zero]
    refine ⟨by positivity, fun k i l => ?_⟩
    have h0 : ∀ z, ‖z‖ < R / 2 → cct k (mLR L R T) i z = 0 := fun z hz => by
      rw [cct, dd_zero_in (dd_zero_in hin k) i z hz, lap_zero_in hin z hz]; ring
    rw [dd_zero_in h0 l z hz, abs_zero]; positivity
  · have hr2 : 0 < R / 2 := by positivity
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hr2.trans_le hz)
    have h4 := inv_four_le hr2 hz
    have hw := wt_le_inv (T := T) hz0
    have hw0 := (wt_pos hT z).le
    have w4 : wt T z ^ 4 ≤ (1 + (R / 2)⁻¹ ^ 2) ^ 2 * Pm z := le_trans (by gcongr) h4
    have w5 : wt T z ^ 5 ≤ 2 * R⁻¹ * ((1 + (R / 2)⁻¹ ^ 2) ^ 2 * Pm z) := by
      have h5 : wt T z ≤ 2 * R⁻¹ := by
        refine hw.trans ?_
        have := inv_anti₀ hr2 hz
        rwa [inv_div, div_eq_mul_inv] at this
      calc wt T z ^ 5 = wt T z * wt T z ^ 4 := by ring
        _ ≤ (2 * R⁻¹) * ((1 + (R / 2)⁻¹ ^ 2) ^ 2 * Pm z) := by gcongr
    set X := (1 + (R / 2)⁻¹ ^ 2) ^ 2 * Pm z
    have hX : 0 ≤ X := by positivity
    constructor
    · have e : ∀ i j, |dd i (dd i (dd j (dd j (mLR L R T)))) z| ≤ (C + C) * wt T z ^ 5 :=
        fun i j => ((((g.dd j).dd j).dd i).dd i).bound z
      have e1 : lap (lap (mLR L R T)) z = ∑ i, ∑ j, dd i (dd i (dd j (dd j (mLR L R T)))) z := by
        have h6 : lap (mLR L R T) = fun y => ∑ j, dd j (dd j (mLR L R T)) y := rfl
        rw [h6, lap_sum _ fun j => smooth_dd (smooth_dd hm.smooth j) j]
        simp only [lap]
        exact Finset.sum_comm
      rw [e1]
      calc |∑ i, ∑ j, dd i (dd i (dd j (dd j (mLR L R T)))) z|
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (C + C) * wt T z ^ 5 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => e i j))
        _ = 18 * C * wt T z ^ 5 := by simp; ring
        _ ≤ 18 * C * (2 * R⁻¹ * X) := by gcongr
        _ = 36 * C * R⁻¹ * X := by ring
    · intro k i l
      have e : ∀ a b c, |dd a (dd b (dd c (mLR L R T))) z| ≤ (C + C) * wt T z ^ 4 :=
        fun a b c => (((g.dd c).dd b).dd a).bound z
      have e1 : dd l (cct k (mLR L R T) i) z = dd l (dd i (dd k (mLR L R T))) z
          - (if i = k then 1 else 0) * ∑ j, dd l (dd j (dd j (mLR L R T))) z := by
        have h1 := congrFun (dd_sub (smooth_dd (smooth_dd hm.smooth k) i)
          ((contDiff_const (c := if i = k then (1 : ℝ) else 0)).mul (smooth_lap hm.smooth)) l) z
        have h2 := congrFun (dd_const_mul (smooth_lap hm.smooth)
          (if i = k then (1 : ℝ) else 0) l) z
        have h3 : dd l (lap (mLR L R T)) z = ∑ j, dd l (dd j (dd j (mLR L R T))) z :=
          congrFun (dd_sum _ (fun j => smooth_dd (smooth_dd hm.smooth j) j) l) z
        change dd l (fun y => _) z = _
        rw [← h3, ← h2]; exact h1
      have e2 : |∑ j, dd l (dd j (dd j (mLR L R T))) z| ≤ 3 * ((C + C) * wt T z ^ 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => e l j j).trans
          (le_of_eq (by simp)))
      have e3 : |(if i = k then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      rw [e1]
      calc _ ≤ |dd l (dd i (dd k (mLR L R T))) z| + |(if i = k then (1 : ℝ) else 0)|
            * |∑ j, dd l (dd j (dd j (mLR L R T))) z| := by rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (C + C) * wt T z ^ 4 + 1 * (3 * ((C + C) * wt T z ^ 4)) :=
            add_le_add (e l i k) (mul_le_mul e3 e2 (abs_nonneg _) zero_le_one)
        _ = 8 * C * wt T z ^ 4 := by ring
        _ ≤ 8 * C * X := by gcongr
        _ ≤ 36 * C * X := by nlinarith [mul_nonneg hC.le hX]

/-- The bounds of a flow that are used for the defect. -/
structure FlowB (u : Fin 3 → ℝ → E3 → ℝ) (q : Fin 3 → Fin 3 → ℝ → E3 → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  flow : Flow u q
  size : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, x ≠ 0 → |u i t x| ≤ C * ‖x‖⁻¹
  qsize : ∀ i l, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, x ≠ 0 → |q i l t x| ≤ C * ‖x‖⁻¹ ^ 2

/-- The difference of two averages of `∂_t u`. -/
theorem avg_diff : ∀ {R : ℝ}, 0 < R → ∃ K, 0 < K ∧ ∀ {C : ℝ} {u : Fin 3 → ℝ → E3 → ℝ}
    {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}, FlowB u q C → ∀ {L t : ℝ}, R ≤ L → t ∈ Ioc (0 : ℝ) 1 →
    ∀ k y, |avgs R (fun i => dt (u i) t) k y - avgs L (fun i => dt (u i) t) k y| ≤ K * C := by
  intro R hR
  obtain ⟨C1, hC1, h1⟩ := mLR_bounds
  obtain ⟨K1, hK1, hP⟩ := Pm_powers
  set A := (1 + (R / 2)⁻¹ ^ 2) ^ 2 with hA
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  refine ⟨C1 * R⁻¹ * A * K1 + 9 * (C1 * A * K1), by positivity, ?_⟩
  intro C u q b L t hLR ht k y
  have hC := b.nonneg
  have ht0 : 0 < t := ht.1
  have hL : 0 < L := hR.trans_le hLR
  have hu : ∀ i, ContDiff ℝ ∞ (u i t) := fun i => (b.flow.smooth i).slice ht0
  have hq : ∀ i l, ContDiff ℝ ∞ (q i l t) := fun i l => (b.flow.qsmooth i l).slice ht0
  have hdu : ∀ i, ContDiff ℝ ∞ (dt (u i) t) := fun i => b.flow.dt_smooth i ht0
  obtain ⟨iP, hP1⟩ := hP y
  -- a pairing with a translated kernel
  have pair : ∀ {p G : E3 → ℝ} {c : ℝ}, 0 ≤ c → (∀ x, x ≠ 0 → |p x| ≤ C * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2)) →
      (∀ z, |G z| ≤ c * (A * Pm z)) → |∫ x, p x * G (y - x)| ≤ c * A * K1 * C := by
    intro p G c hc hp hG
    have h3 := norm_integral_le_of_norm_le (f := fun x => p x * G (y - x))
      (iP.const_mul (c * A * C)) (by
        filter_upwards [Measure.ae_ne volume (0 : E3)] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have hPm := (Pm_pos (y - x)).le
        calc |p x| * |G (y - x)| ≤ (C * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2)) * (c * (A * Pm (y - x))) :=
              mul_le_mul (hp x hx) (hG _) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    rw [integral_const_mul] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_left hP1 (by positivity)).trans (le_of_eq (by ring)))
  have pu : ∀ i x, x ≠ 0 → |u i t x| ≤ C * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := fun i x hx =>
    (b.size i t ht x hx).trans (mul_le_mul_of_nonneg_left (by
      have : 0 ≤ ‖x‖⁻¹ ^ 2 := by positivity
      linarith) hC)
  have pq : ∀ i l x, x ≠ 0 → |q i l t x| ≤ C * (‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := fun i l x hx =>
    (b.qsize i l t ht x hx).trans (mul_le_mul_of_nonneg_left (by
      have : 0 ≤ ‖x‖⁻¹ := by positivity
      linarith) hC)
  -- the estimate for finite `T`
  have step : ∀ T, 0 < T → 1 ≤ R * T → |∫ x, dt (u k) t x * lap (mLR L R T) (y - x)|
      ≤ (C1 * R⁻¹ * A * K1 + 9 * (C1 * A * K1)) * C := by
    intro T hT hRT
    have hm := cc_mLR hL hR T
    have hM : Cc fun x => mLR L R T (y - x) := hm.sub_left y
    have e1 : lap (fun x => mLR L R T (y - x)) = fun x => lap (mLR L R T) (y - x) :=
      lap_sub_left hm.smooth y
    have e2 : lap (fun x => lap (mLR L R T) (y - x)) = fun x => lap (lap (mLR L R T)) (y - x) :=
      lap_sub_left hm.lap.smooth y
    have e3 : ∀ i, cct k (fun x => mLR L R T (y - x)) i = fun x => cct k (mLR L R T) i (y - x) := by
      intro i; funext x
      have h4 : dd k (fun x => mLR L R T (y - x)) = fun x => -dd k (mLR L R T) (y - x) :=
        dd_sub_left hm.smooth y k
      simp only [cct, e1, h4, dd_neg, dd_sub_left (smooth_dd hm.smooth k), neg_neg]
    have e4 : ∀ i l, dd l (cct k (fun x => mLR L R T (y - x)) i)
        = fun x => -dd l (cct k (mLR L R T) i) (y - x) := fun i l => by
      rw [e3]; exact dd_sub_left (hm.cct k i).smooth y l
    have h4 := b.flow.test ht0 k hM
    simp only [e1, e2, e4] at h4
    have b1 := pair (p := u k t) (G := lap (lap (mLR L R T))) (c := C1 * R⁻¹) (by positivity) (pu k)
      fun z => (h1 hR hLR hT hRT z).1
    have b2 : ∀ i l, |∫ x, q i l t x * -dd l (cct k (mLR L R T) i) (y - x)| ≤ C1 * A * K1 * C :=
      fun i l => pair (G := fun z => -dd l (cct k (mLR L R T) i) z) hC1.le (pq i l) fun z => by
        rw [abs_neg]; exact (h1 hR hLR hT hRT z).2 k i l
    have b3 : |∑ i, ∑ l, ∫ x, q i l t x * -dd l (cct k (mLR L R T) i) (y - x)|
        ≤ 9 * (C1 * A * K1 * C) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => b2 i l)).trans
        (le_of_eq ?_))
      simp; ring
    rw [← abs_neg, h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add b1 b3).trans (le_of_eq (by ring))
  -- the limit
  have hw : Continuous fun z => dt (u k) t (y - z) := (hdu k).continuous.comp (by fun_prop)
  have shell : ∀ {ρ : ℝ}, 0 < ρ → Tendsto (fun T => ∫ z, kap ρ T z * dt (u k) t (y - z)) atTop
      (𝓝 (avgs ρ (fun i => dt (u i) t) k y)) := by
    intro ρ hρ
    obtain ⟨C2, hC2, h2⟩ := kap_bounds
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) ρ).exists_bound_of_continuousOn hw.continuousOn
    have e5 : ∀ T, ∫ z, kap ρ T z * dt (u k) t (y - z)
        = ∫ z in closedBall 0 ρ, kap ρ T z * dt (u k) t (y - z) := fun T =>
      (cvs_eq_integral (R := ρ) (k := kap ρ T) (f := dt (u k) t) (kap_off hρ T) y).symm
    simp only [e5]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C2 * ρ⁻¹ ^ 3 * |M|) ?_ ?_
      (integrableOn_const (isCompact_closedBall (0 : E3) ρ).measure_lt_top.ne) ?_
    · exact Eventually.of_forall fun T =>
        ((smooth_kap ρ T).continuous.mul hw).aestronglyMeasurable
    · filter_upwards [eventually_ok hρ] with T hT
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hzK
      rw [norm_mul]
      exact mul_le_mul (h2 ρ T hρ hT.1 hT.2 z).1 ((hM z hzK).trans (le_abs_self M))
        (norm_nonneg _) (by positivity)
    · exact Eventually.of_forall fun z => (tendsto_kap hρ z).mul_const _
  have e6 : ∀ T, ∫ x, dt (u k) t x * lap (mLR L R T) (y - x)
      = ((∫ z, kap L T z * dt (u k) t (y - z)) - ∫ z, cutR L z * Gk T z * dt (u k) t (y - z))
        - ((∫ z, kap R T z * dt (u k) t (y - z))
          - ∫ z, cutR R z * Gk T z * dt (u k) t (y - z)) := by
    intro T
    have i1 : ∀ {ρ : ℝ}, 0 < ρ → Integrable fun z => kap ρ T z * dt (u k) t (y - z) := fun hρ => by
      simpa only [mul_comm] using integrable_mul_cc hw (cc_kap hρ T)
    have i2 : ∀ {ρ : ℝ}, 0 < ρ → Integrable fun z => cutR ρ z * Gk T z * dt (u k) t (y - z) :=
      fun {ρ} hρ => (((smooth_cutR ρ).continuous.mul (smooth_Gk T).continuous).mul
        hw).integrable_of_hasCompactSupport (compact_of_ball (R := ρ) fun z hz => by
          simp [cutR_off hρ z hz])
    rw [← integral_sub (i1 hL) (i2 hL), ← integral_sub (i1 hR) (i2 hR),
      ← integral_sub (integrable_sub2 (i1 hL) (i2 hL)) (integrable_sub2 (i1 hR) (i2 hR)),
      ← integral_sub_left_eq_self (fun x => dt (u k) t x * lap (mLR L R T) (y - x)) volume y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e7 : lap (mLR L R T) z = lap (nk L T) z - lap (nk R T) z :=
      congrFun (lap_sub (cc_nk hL T).smooth (cc_nk hR T).smooth) z
    simp only [sub_sub_cancel, e7, lap_nk]; ring
  have lim : Tendsto (fun T => ∫ x, dt (u k) t x * lap (mLR L R T) (y - x)) atTop
      (𝓝 ((avgs L (fun i => dt (u i) t) k y - dt (u k) t (y - 0))
        - (avgs R (fun i => dt (u i) t) k y - dt (u k) t (y - 0)))) := by
    simp only [e6]
    exact ((shell hL).sub (tendsto_cut_Gk hL hw)).sub ((shell hR).sub (tendsto_cut_Gk hR hw))
  have fin := le_of_tendsto lim.abs (by
    filter_upwards [eventually_ok hR] with T hT using step T hT.1 hT.2)
  rw [sub_sub_sub_cancel_right, abs_sub_comm] at fin
  exact fin

/-- **The average of `∂_t u` is bounded.** -/
theorem avg_dt_bound {R : ℝ} (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {C : ℝ} {u : Fin 3 → ℝ → E3 → ℝ}
    {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}, FlowB u q C → ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
    ∀ k y, |avgs R (fun i => dt (u i) t) k y| ≤ K * C := by
  obtain ⟨K, hK, h⟩ := avg_diff hR
  obtain ⟨K2, hK2, h2⟩ := avgs_bound
  refine ⟨K, hK, ?_⟩
  intro C u q b t ht k y
  have hC := b.nonneg
  have hj := b.flow.smooth
  have ja : ∀ {ρ : ℝ}, 0 < ρ → JS (Ioi 0) (avg ρ u k) := fun hρ => js_avg isOpen_Ioi hρ hj k
  have hda : ∀ {ρ : ℝ}, 0 < ρ → ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r => avg ρ u k r y) (avgs ρ (fun i => dt (u i) s) k y) s := by
    intro ρ hρ s hs
    have h3 := (ja hρ).hasDerivAt isOpen_Ioi hs y
    rwa [avg, dt_cv isOpen_Ioi (intOn_kapI hρ) (hj k) hs] at h3
  -- Lipschitz in time
  have lip : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      |avg R u k s y - avg R u k r y| ≤ K * C * |s - r| := by
    intro s hs r hr
    have step : ∀ L, R ≤ L → ‖y‖ ≤ L →
        |avg R u k s y - avg R u k r y| ≤ K * C * |s - r| + 2 * (K2 * C * L⁻¹) := by
      intro L hLR hyL
      have hL : 0 < L := hR.trans_le hLR
      have a1 : ∀ s ∈ Ioc (0 : ℝ) 1, |avg L u k s y| ≤ K2 * C * L⁻¹ := fun s hs =>
        (h2 (v := fun i => u i s) hL hC (fun i => (hj i).slice hs.1) (fun i => b.size i s hs) k y
          hyL).1
      have a2 := (convex_Ioc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => avg R u k s y - avg L u k s y) (C := K * C)
        (fun s hs => ((hda hR s hs.1).sub (hda hL s hs.1)).hasDerivWithinAt)
        (fun s hs => h b hLR hs k y) hr hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at a2
      have a3 : avg R u k s y - avg R u k r y
          = (avg R u k s y - avg L u k s y - (avg R u k r y - avg L u k r y))
            + (avg L u k s y - avg L u k r y) := by ring
      rw [a3]
      refine (abs_add_le _ _).trans (add_le_add a2 ((abs_sub _ _).trans ?_))
      linarith [a1 s hs, a1 r hr]
    have l1 : Tendsto (fun L : ℝ => K * C * |s - r| + 2 * (K2 * C * L⁻¹)) atTop
        (𝓝 (K * C * |s - r|)) := by
      have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (K2 * C)).const_mul 2 |>.const_add
        (K * C * |s - r|)
      simpa using this
    refine ge_of_tendsto l1 ?_
    filter_upwards [eventually_ge_atTop R, eventually_ge_atTop ‖y‖] with L h3 h4 using step L h3 h4
  have h3 := (hda hR t ht.1).hasFDerivAt.le_of_lip' (C := K * C) (by positivity) (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact lip s ⟨hs.1, hs.2.le⟩ t ⟨ht.1, ht.2.le⟩)
  simpa using h3

end NoFeller.Cut
