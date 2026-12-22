-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Defect

@[expose] public section

/-!
# The defect of the localized field, tested
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {R : ℝ} {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}

/-- The equation of the localized field, tested with `φ`. -/
noncomputable def RR (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (t : ℝ) (φ : Fin 3 → E3 → ℝ) : ℝ :=
  (∑ i, ∫ x, (dt (Vt R u i) t x - lap (Vt R u i t) x) * φ i x)
    - ∑ i, ∑ l, ∫ x, Vt R u i t x * Vt R u l t x * dd l (φ i) x

/-- The first part: the time derivative. -/
theorem part_dt (hR : 0 < R) {w φ : Fin 3 → E3 → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hd : ∀ x, ∑ i, dd i (w i) x = 0) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ∑ i, ∫ x, Vs R w i x * φ i x
      = SI R w φ - ∑ i, ∑ j, ∫ x, thet R φ i j x * homs (avgs R w) i j x := by
  have hhs : ∀ i j, ContDiff ℝ ∞ (homs (avgs R w) i j) := fun i j =>
    (js_hom isOpen_univ (js_space (smooth_avgs hR hw)) i j).slice (mem_univ 0)
  have cF : ∀ i j, Cc fun x => cutR R x * pots R w i j x := fun i j =>
    cc_cutmul hR (smooth_pots hR hw i j)
  have ct := cc_thet hφ hR (R := R)
  have cN : ∀ a c, Continuous (cvs R (dnk R a) (w c)) := fun a c =>
    (smooth_cvs (intOn_dnk hR a) (hw c)).continuous
  have e1 : ∀ i, ∫ x, Vs R w i x * φ i x = ∑ j, -∫ x, thet R φ i j x * pots R w i j x := by
    intro i
    have e2 : ∀ x, Vs R w i x * φ i x = ∑ j, φ i x * dd j (fun x => cutR R x * pots R w i j x) x :=
      fun x => by rw [Vs_eq hR hw hd, ← Finset.mul_sum, mul_comm]
    simp only [e2]
    rw [integral_finsetSum _ fun j _ => integrable_mul_cc (hφ i).continuous ((cF i j).dd j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ibp (hφ i) (cF i j) j]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [thet]; ring)
  have e3 : ∀ i j, ∫ x, thet R φ i j x * pots R w i j x
      = (∫ x, thet R φ i j x * (cvs R (dnk R i) (w j) x - cvs R (dnk R j) (w i) x))
        + ∫ x, thet R φ i j x * homs (avgs R w) i j x := by
    intro i j
    have i1 : Integrable fun x => thet R φ i j x
        * (cvs R (dnk R i) (w j) x - cvs R (dnk R j) (w i) x) := by
      have hdc : Continuous fun x => cvs R (dnk R i) (w j) x - cvs R (dnk R j) (w i) x :=
        (cN i j).sub (cN j i)
      simpa only [mul_comm] using integrable_mul_cc hdc (ct i j)
    have i2 : Integrable fun x => thet R φ i j x * homs (avgs R w) i j x := by
      simpa only [mul_comm] using integrable_mul_cc (hhs i j).continuous (ct i j)
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [pots_eq]; ring)
  simp only [e1, e3, SI, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- The second part: the Laplacian. -/
theorem part_lap (hR : 0 < R) {v φ : Fin 3 → E3 → ℝ} (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : Fin 3) :
    (∫ x, v i x * lap (Yc R φ i) x) - ∫ x, lap (Vs R v i) x * φ i x
      = (∫ x, (lap (cutR R) x * φ i x + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) * v i x)
        - ∑ j, ∫ x, dd j (cutR R) x * pots R v i j x * lap (φ i) x := by
  have sc := smooth_cutR R
  have hvc := (hv i).continuous
  have hl : Continuous (lap (φ i)) := (smooth_lap (hφ i)).continuous
  have cY := cc_Yc hφ hR (R := R) i
  have c1 : Cc fun x => cutR R x * v i x := cc_cutmul hR (hv i)
  have c2 : ∀ j, Cc fun x => dd j (cutR R) x * pots R v i j x := fun j =>
    cc_ddcutmul hR (smooth_pots hR hv i j) j
  have i1 : Integrable fun x => cutR R x * v i x * lap (φ i) x := by
    simpa only [mul_comm] using integrable_mul_cc hl c1
  have i2 : ∀ j, Integrable fun x => dd j (cutR R) x * pots R v i j x * lap (φ i) x := fun j => by
    simpa only [mul_comm] using integrable_mul_cc hl (c2 j)
  have e1 : ∫ x, lap (Vs R v i) x * φ i x = (∫ x, cutR R x * v i x * lap (φ i) x)
      + ∑ j, ∫ x, dd j (cutR R) x * pots R v i j x * lap (φ i) x := by
    have h1 := ibp_lap (hφ i) (cc_Vs hR hv i)
    have e2 : ∫ x, lap (Vs R v i) x * φ i x = ∫ x, φ i x * lap (Vs R v i) x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e2, h1, ← integral_finsetSum _ fun j _ => i2 j, ← integral_add i1
      (integrable_finsetSum _ fun j _ => i2 j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Vs, ← Finset.sum_mul]; ring
  have e3 : ∀ x, lap (Yc R φ i) x = lap (cutR R) x * φ i x
      + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x + cutR R x * lap (φ i) x := fun x =>
    congrFun (lap_mul sc (hφ i)) x
  have i3 : Integrable fun x => v i x * lap (Yc R φ i) x := integrable_mul_cc hvc cY.lap
  have e4 : ∫ x, (lap (cutR R) x * φ i x + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) * v i x
      = (∫ x, v i x * lap (Yc R φ i) x) - ∫ x, cutR R x * v i x * lap (φ i) x := by
    rw [← integral_sub i3 i1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [e3]; ring
  rw [e1, e4]; ring

/-- The flux: the difference of the localized flux and the product of the localized field. -/
theorem part_flux (hR : 0 < R) : ∃ D, 0 < D ∧ ∀ {C H E : ℝ} {v φ : Fin 3 → E3 → ℝ}
    {p : Fin 3 → Fin 3 → E3 → ℝ}, 0 ≤ C → 0 ≤ E → (∀ i, ContDiff ℝ ∞ (v i)) →
    (∀ i l, ContDiff ℝ ∞ (p i l)) → (∀ i x, x ≠ 0 → |v i x| ≤ C * ‖x‖⁻¹) →
    (∀ i l x, x ≠ 0 → |p i l x| ≤ C * ‖x‖⁻¹ ^ 2) → TestB R φ H →
    (∀ i l, eLpNorm (fun x => v i x * v l x - p i l x) 2 volume ≤ ENNReal.ofReal E) → ∀ i l,
    |∫ x, (cutR R x * p i l x - Vs R v i x * Vs R v l x) * dd l (φ i) x|
      ≤ (E + D * (C + C ^ 2)) * H := by
  obtain ⟨K5, hK5, h5⟩ := Vs_size
  have hv0 := vB_nonneg
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have sc := smooth_cutR R
  refine ⟨(4 * R⁻¹ ^ 2 + (K5 * (2 * R⁻¹)) ^ 2) * √(R ^ 3 * vB) + 1, by positivity, ?_⟩
  intro C H E v φ p hC hE svs sps hvs hps bφ he i l
  have hH := bφ.nonneg
  have hφ := bφ.smooth
  have hVc : ∀ i, Continuous (Vs R v i) := fun i => (cc_Vs hR svs i).smooth.continuous
  have shell : ∀ {x : E3}, R / 2 ≤ ‖x‖ → x ≠ 0 ∧ ‖x‖⁻¹ ≤ 2 * R⁻¹ := fun {x} hx => by
    refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
    have := inv_anti₀ (by positivity) hx
    rwa [inv_div, div_eq_mul_inv] at this
  set G : E3 → ℝ := fun x => cutR R x * p i l x - Vs R v i x * Vs R v l x with hG
  set e : E3 → ℝ := fun x => v i x * v l x - p i l x with hedef
  have hGc : Continuous G := (sc.continuous.mul (sps i l).continuous).sub ((hVc i).mul (hVc l))
  have goff : ∀ x, R < ‖x‖ → G x = 0 := fun x hx => by
    simp only [hG]; rw [cutR_off hR x hx, Vs_off hR v i x hx]; ring
  set c := (4 * R⁻¹ ^ 2 + (K5 * (2 * R⁻¹)) ^ 2) * (C + C ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have pt : ∀ x, ‖G x‖ ≤ ‖|e x| + (closedBall (0 : E3) R).indicator (fun _ => c) x‖ := by
    intro x
    have hi : 0 ≤ (closedBall (0 : E3) R).indicator (fun _ => c) x :=
      indicator_nonneg (fun _ _ => hc0) x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    rcases lt_or_ge ‖x‖ (R / 2) with h6 | h6
    · have : G x = -e x := by
        change cutR R x * p i l x - Vs R v i x * Vs R v l x = -(v i x * v l x - p i l x)
        rw [Vs_core hR v i h6, Vs_core hR v l h6, cutR_in hR x h6]; ring
      rw [this, abs_neg]; linarith
    · rcases lt_or_ge R ‖x‖ with h7 | h7
      · rw [goff x h7, abs_zero]; positivity
      · obtain ⟨hx0, hx1⟩ := shell h6
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 h7)]
        have c1 : |cutR R x * p i l x| ≤ C * (4 * R⁻¹ ^ 2) := by
          rw [abs_mul, abs_of_nonneg (cutR_nonneg R x)]
          calc cutR R x * |p i l x| ≤ 1 * (C * (2 * R⁻¹) ^ 2) := by
                refine mul_le_mul (cutR_le_one R x) ((hps i l x hx0).trans ?_) (abs_nonneg _)
                  zero_le_one
                gcongr
            _ = _ := by ring
        have c2 : ∀ i, |Vs R v i x| ≤ K5 * (2 * R⁻¹) * C := fun i => by
          refine ((h5 hR hC svs hvs i x).2 hx0).trans ?_
          calc K5 * C * ‖x‖⁻¹ ≤ K5 * C * (2 * R⁻¹) := by gcongr
            _ = _ := by ring
        have c3 : |Vs R v i x * Vs R v l x| ≤ (K5 * (2 * R⁻¹)) ^ 2 * C ^ 2 := by
          rw [abs_mul]
          calc |Vs R v i x| * |Vs R v l x| ≤ (K5 * (2 * R⁻¹) * C) * (K5 * (2 * R⁻¹) * C) :=
                mul_le_mul (c2 i) (c2 l) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have c4 : |G x| ≤ c := by
          refine (abs_sub _ _).trans ((add_le_add c1 c3).trans ?_)
          rw [hc]
          have q1 : 0 ≤ 4 * R⁻¹ ^ 2 * C ^ 2 := by positivity
          have q2 : 0 ≤ (K5 * (2 * R⁻¹)) ^ 2 * C := by positivity
          nlinarith
        linarith [abs_nonneg (e x)]
  have n1 : eLpNorm (fun x => |e x|) 2 volume ≤ ENNReal.ofReal E := by
    refine (eLpNorm_mono (memLp_of_le (he i l)).aestronglyMeasurable.norm fun x => ?_).trans
      (he i l)
    simp
  have n2 : eLpNorm ((closedBall (0 : E3) R).indicator fun _ => c) 2 volume
      ≤ ENNReal.ofReal (c * √(R ^ 3 * vB)) :=
    eL_ball (aestronglyMeasurable_const.indicator isClosed_closedBall.measurableSet) hR.le hc0
      (fun x hx => by
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx), Real.norm_of_nonneg hc0])
      (fun x hx => indicator_of_notMem (by simpa using hx) _)
  have n3 : eLpNorm G 2 volume ≤ ENNReal.ofReal (E + c * √(R ^ 3 * vB)) :=
    (eLpNorm_mono hGc.aestronglyMeasurable pt).trans
      (eLpNorm_add_ofReal hE (by positivity) n1 n2)
  refine (pairB hGc (smooth_dd (hφ i) l).continuous goff (by positivity) hH n3
    (bφ.grad i l)).trans ?_
  have hz : 0 ≤ (C + C ^ 2) * H := by positivity
  rw [hc]; nlinarith

theorem defect_arith {K3 D1 D2 D3 D4 D5 C H E X : ℝ} (r0 : 0 ≤ K3) (r1 : 0 ≤ D1) (r2 : 0 ≤ D2)
    (r3 : 0 ≤ D3) (r4 : 0 ≤ D4) (r5 : 0 ≤ D5) (hC : 0 ≤ C) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (fin : X ≤ (K3 + D1 + D2 + D3 + D4) * (C * H) + 9 * ((E + D5 * (C + C ^ 2)) * H)) :
    X ≤ (K3 + D1 + D2 + D3 + D4 + 9 * (1 + D5)) * ((C + C ^ 2 + E) * H) := by
  refine fin.trans ?_
  have q0 : 0 ≤ C * H := by positivity
  have q1 : 0 ≤ C ^ 2 * H := by positivity
  have q2 : 0 ≤ E * H := by positivity
  have s0 : 0 ≤ K3 + D1 + D2 + D3 + D4 := by positivity
  have s1 : (K3 + D1 + D2 + D3 + D4) * (C * H)
      ≤ (K3 + D1 + D2 + D3 + D4) * ((C + C ^ 2 + E) * H) := by
    refine mul_le_mul_of_nonneg_left ?_ s0; nlinarith
  have s2 : (E + D5 * (C + C ^ 2)) * H ≤ (1 + D5) * ((C + C ^ 2 + E) * H) := by
    have : 0 ≤ (C + C ^ 2) * H + D5 * (E * H) := by positivity
    nlinarith
  calc _ ≤ (K3 + D1 + D2 + D3 + D4) * ((C + C ^ 2 + E) * H)
        + 9 * ((1 + D5) * ((C + C ^ 2 + E) * H)) := by linarith
    _ = _ := by ring

/-- **The defect is bounded by the `H¹` norm of the test on the ball.** -/
theorem defect_bound (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {C H E t : ℝ} {u : Fin 3 → ℝ → E3 → ℝ}
    {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ} {φ : Fin 3 → E3 → ℝ}, FlowB u q C → TestB R φ H →
    t ∈ Ioo (0 : ℝ) 1 → 0 ≤ E → (∀ i l, eLpNorm (fun x => u i t x * u l t x - q i l t x) 2 volume
      ≤ ENNReal.ofReal E) → |RR R u t φ| ≤ K * ((C + C ^ 2 + E) * H) := by
  obtain ⟨K1, hK1, h1⟩ := cutR_bounds
  obtain ⟨K2, hK2, h2⟩ := avg_dt_bound hR
  obtain ⟨K3, hK3, h3⟩ := dual_bound hR
  obtain ⟨K4, hK4, h4⟩ := corr_bound hR
  obtain ⟨D5, hD50, h5⟩ := part_flux hR
  have hv0 := vB_nonneg
  have hN2 := cN2_nonneg
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have sc := smooth_cutR R
  set D1 := 9 * (2 * K2 * R * √(R ^ 3 * vB)) with hD1
  set D2 := 3 * ((K1 * R⁻¹ ^ 2 + 2 * (3 * (K1 * R⁻¹))) * √(cN2 * R)) with hD2
  set D3 := 9 * K4 with hD3
  set D4 := 9 * (K1 * R⁻¹ * (4 * R⁻¹ ^ 2) * √(R ^ 3 * vB)) with hD4
  refine ⟨K3 + D1 + D2 + D3 + D4 + 9 * (1 + D5), by positivity, ?_⟩
  intro C H E t u q φ b bφ ht hE he
  have hC := b.nonneg
  have hH := bφ.nonneg
  have ht0 : 0 < t := ht.1
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hφ := bφ.smooth
  have hφc : ∀ i, Continuous (φ i) := fun i => (hφ i).continuous
  set v : Fin 3 → E3 → ℝ := fun i => u i t with hv
  set w : Fin 3 → E3 → ℝ := fun i => dt (u i) t with hw
  set p : Fin 3 → Fin 3 → E3 → ℝ := fun i l => q i l t with hp
  have svs : ∀ i, ContDiff ℝ ∞ (v i) := fun i => (b.flow.smooth i).slice ht0
  have sws : ∀ i, ContDiff ℝ ∞ (w i) := fun i => b.flow.dt_smooth i ht0
  have sps : ∀ i l, ContDiff ℝ ∞ (p i l) := fun i l => (b.flow.qsmooth i l).slice ht0
  have hvs : ∀ i x, x ≠ 0 → |v i x| ≤ C * ‖x‖⁻¹ := fun i => b.size i t ht'
  have hps : ∀ i l x, x ≠ 0 → |p i l x| ≤ C * ‖x‖⁻¹ ^ 2 := fun i l => b.qsize i l t ht'
  have hwd : ∀ x, ∑ i, dd i (w i) x = 0 := b.flow.dt_div ht0
  have sV : ∀ i, Cc (Vs R v i) := cc_Vs hR svs
  have hVc : ∀ i, Continuous (Vs R v i) := fun i => (sV i).smooth.continuous
  -- the pieces
  set P1 := SI R w φ - Fn v p (Yc R φ) with hP1
  set P2 := ∑ i, ∑ j, ∫ x, thet R φ i j x * homs (avgs R w) i j x with hP2
  set P3 := ∑ i, ∫ x, (lap (cutR R) x * φ i x + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) * v i x
    with hP3
  set P4 := ∑ i, ∑ j, ∫ x, dd j (cutR R) x * pots R v i j x * lap (φ i) x with hP4
  set P5 := ∑ i, ∑ l, ∫ x, dd l (cutR R) x * p i l x * φ i x with hP5
  set P6 := ∑ i, ∑ l, ∫ x, (cutR R x * p i l x - Vs R v i x * Vs R v l x) * dd l (φ i) x with hP6
  have split : RR R u t φ = P1 - P2 + (P3 - P4) + (P5 + P6) := by
    have e1 : ∀ i, ∫ x, (dt (Vt R u i) t x - lap (Vt R u i t) x) * φ i x
        = (∫ x, Vs R w i x * φ i x) - ∫ x, lap (Vs R v i) x * φ i x := by
      intro i
      have i1 : Integrable fun x => Vs R w i x * φ i x := by
        simpa only [mul_comm] using integrable_mul_cc (hφc i) (cc_Vs hR sws i)
      have i2 : Integrable fun x => lap (Vs R v i) x * φ i x := by
        simpa only [mul_comm] using integrable_mul_cc (hφc i) (sV i).lap
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e2 : lap (Vt R u i t) x = lap (Vs R v i) x := rfl
      simp only [dt_Vt hR b.flow.smooth ht0, e2]; ring
    have e3 : ∀ i l, ∫ x, p i l x * dd l (Yc R φ i) x
        = (∫ x, dd l (cutR R) x * p i l x * φ i x) + ∫ x, cutR R x * p i l x * dd l (φ i) x := by
      intro i l
      have i1 : Integrable fun x => dd l (cutR R) x * p i l x * φ i x := by
        simpa only [mul_comm] using integrable_mul_cc (hφc i) (cc_ddcutmul hR (sps i l) l)
      have i2 : Integrable fun x => cutR R x * p i l x * dd l (φ i) x := by
        simpa only [mul_comm] using integrable_mul_cc (smooth_dd (hφ i) l).continuous
          (cc_cutmul hR (sps i l))
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e4 : dd l (Yc R φ i) x = dd l (cutR R) x * φ i x + cutR R x * dd l (φ i) x :=
        congrFun (dd_mul sc (hφ i) l) x
      simp only [e4]; ring
    have e5 : ∀ i l, ∫ x, (cutR R x * p i l x - Vs R v i x * Vs R v l x) * dd l (φ i) x
        = (∫ x, cutR R x * p i l x * dd l (φ i) x)
          - ∫ x, Vt R u i t x * Vt R u l t x * dd l (φ i) x := by
      intro i l
      have i2 : Integrable fun x => cutR R x * p i l x * dd l (φ i) x := by
        simpa only [mul_comm] using integrable_mul_cc (smooth_dd (hφ i) l).continuous
          (cc_cutmul hR (sps i l))
      have i3 : Integrable fun x => Vs R v i x * Vs R v l x * dd l (φ i) x := by
        simpa only [mul_comm] using integrable_mul_cc (smooth_dd (hφ i) l).continuous
          ((sV i).mul_right (sV l).smooth)
      have e6 : ∫ x, Vt R u i t x * Vt R u l t x * dd l (φ i) x
          = ∫ x, Vs R v i x * Vs R v l x * dd l (φ i) x := rfl
      rw [e6, ← integral_sub i2 i3]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e7 : P3 - P4 = (∑ i, ∫ x, v i x * lap (Yc R φ i) x) - ∑ i, ∫ x, lap (Vs R v i) x * φ i x := by
      rw [hP3, hP4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (part_lap hR svs hφ i).symm
    have e8 := part_dt hR sws hwd hφ
    rw [RR]
    simp only [e1, Finset.sum_sub_distrib, e8]
    rw [e7, hP1, hP5, hP6, Fn]
    simp only [e3, e5, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  -- the bounds
  have b1 : |P1| ≤ K3 * (C * H) := h3 b bφ ht'
  have vol0 : 0 ≤ √(R ^ 3 * vB) := Real.sqrt_nonneg _
  have b2 : |P2| ≤ D1 * (C * H) := by
    have t1 : ∀ i j, |∫ x, thet R φ i j x * homs (avgs R w) i j x|
        ≤ 2 * K2 * R * √(R ^ 3 * vB) * (C * H) := by
      intro i j
      have hhs : Continuous (homs (avgs R w) i j) :=
        ((js_hom isOpen_univ (js_space (smooth_avgs hR sws)) i j).slice (mem_univ 0)).continuous
      have n1 : eLpNorm (thet R φ i j) 2 volume ≤ ENNReal.ofReal (1 * H) :=
        eL_cut zero_le_one hH sc.continuous (smooth_dd (hφ i) j).continuous (cutR_off hR)
          (fun x => by rw [abs_of_nonneg (cutR_nonneg R x)]; exact cutR_le_one R x) (bφ.grad i j)
      have n2 : eLpNorm (homs (avgs R w) i j) 2 (volume.restrict (closedBall 0 R))
          ≤ ENNReal.ofReal (2 * (K2 * C) * R * √(R ^ 3 * vB)) := by
        refine eLpNorm_of_integral hhs.aestronglyMeasurable (by positivity)
          (intOn_ball (hhs.norm.pow 2)) ?_
        have h6 := ball_bound hR.le (f := fun x => ‖homs (avgs R w) i j x‖ ^ 2)
          (C := (2 * (K2 * C) * R) ^ 2) fun z hz => by
            rw [abs_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (norm_nonneg _) (homs_bound (by positivity)
              (fun i y _ => h2 b ht i y) i j (mem_closedBall_zero_iff.1 hz)) 2
        refine ((le_abs_self _).trans h6).trans (le_of_eq ?_)
        rw [mul_pow _ (√(R ^ 3 * vB)), Real.sq_sqrt (by positivity)]
      exact (pairB (cc_thet hφ hR i j).smooth.continuous hhs (thet_off hR i j) (by positivity)
        (by positivity) n1 n2).trans (le_of_eq (by ring))
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => t1 i j))).trans
      (le_of_eq ?_)
    simp [hD1]; ring
  have b3 : |P3| ≤ D2 * (C * H) := by
    have t1 : ∀ i, |∫ x, (lap (cutR R) x * φ i x + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) * v i x|
        ≤ (K1 * R⁻¹ ^ 2 + 2 * (3 * (K1 * R⁻¹))) * √(cN2 * R) * (C * H) := by
      intro i
      have hlc : Continuous (lap (cutR R)) := (smooth_lap sc).continuous
      have hdc : ∀ l, Continuous (dd l (cutR R)) := fun l => (smooth_dd sc l).continuous
      have hdφ : ∀ l, Continuous (dd l (φ i)) := fun l => (smooth_dd (hφ i) l).continuous
      have n1 : eLpNorm (fun x => lap (cutR R) x * φ i x) 2 volume
          ≤ ENNReal.ofReal (K1 * R⁻¹ ^ 2 * H) :=
        eL_cut (by positivity) hH hlc (hφc i) (lap_zero_off (cutR_off hR))
          (fun x => (h1 R hR x).2.2) (bφ.L2 i)
      have n2 : eLpNorm (fun x => ∑ l, dd l (cutR R) x * dd l (φ i) x) 2 volume
          ≤ ENNReal.ofReal (3 * (K1 * R⁻¹ * H)) := eL_sum fun l =>
        eL_cut (by positivity) hH (hdc l) (hdφ l) (dd_zero_off (cutR_off hR) l)
          (fun x => (h1 R hR x).1 l) (bφ.grad i l)
      have n3 : eLpNorm (fun x => 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) 2 volume
          ≤ ENNReal.ofReal (2 * (3 * (K1 * R⁻¹ * H))) :=
        eL_mul continuous_const zero_le_two (fun x => by norm_num) n2
      have n4 := eLpNorm_add_ofReal (by positivity) (by positivity) n1 n3
      have hG : Continuous fun x => lap (cutR R) x * φ i x
          + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x :=
        (hlc.mul (hφc i)).add (continuous_const.mul (continuous_finsetSum _ fun l _ =>
          (hdc l).mul (hdφ l)))
      have goff : ∀ x, R < ‖x‖ → lap (cutR R) x * φ i x
          + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x = 0 := fun x hx => by
        rw [lap_zero_off (cutR_off hR) x hx]
        simp [dd_zero_off (cutR_off hR) _ x hx]
      have e : ∀ x, (lap (cutR R) x * φ i x + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) * v i x
          = v i x * (lap (cutR R) x * φ i x + 2 * ∑ l, dd l (cutR R) x * dd l (φ i) x) :=
        fun x => mul_comm _ _
      simp only [e]
      exact (pair_field hR hC (by positivity) (svs i).continuous (hvs i) hG goff n4).trans
        (le_of_eq (by ring))
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => t1 i)).trans
      (le_of_eq ?_)
    simp [hD2]; ring
  have b4 : |P4| ≤ D3 * (C * H) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        h4 hC svs hvs bφ i j))).trans (le_of_eq ?_)
    simp [hD3]; ring
  have shell : ∀ {x : E3}, R / 2 ≤ ‖x‖ → x ≠ 0 ∧ ‖x‖⁻¹ ≤ 2 * R⁻¹ := fun {x} hx => by
    refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
    have := inv_anti₀ (by positivity) hx
    rwa [inv_div, div_eq_mul_inv] at this
  have b5 : |P5| ≤ D4 * (C * H) := by
    have t1 : ∀ i l, |∫ x, dd l (cutR R) x * p i l x * φ i x|
        ≤ K1 * R⁻¹ * (4 * R⁻¹ ^ 2) * √(R ^ 3 * vB) * (C * H) := by
      intro i l
      refine (pairB_sup (c := K1 * R⁻¹ * (4 * R⁻¹ ^ 2) * C) hR
        ((smooth_dd sc l).continuous.mul (sps i l).continuous) (hφc i) (fun x hx => by
          rw [Pi.mul_apply, dd_zero_off (cutR_off hR) l x hx, zero_mul]) (by positivity) hH
        (fun x hx => ?_)
        (bφ.L2 i)).trans (le_of_eq (by ring))
      rw [Pi.mul_apply, abs_mul]
      rcases lt_or_ge ‖x‖ (R / 2) with h6 | h6
      · rw [dd_zero_in (cutR_in hR) l x h6, abs_zero, zero_mul]; positivity
      · obtain ⟨hx0, hx1⟩ := shell h6
        calc |dd l (cutR R) x| * |p i l x| ≤ (K1 * R⁻¹) * (C * (2 * R⁻¹) ^ 2) := by
              refine mul_le_mul ((h1 R hR x).1 l) ((hps i l x hx0).trans ?_) (abs_nonneg _)
                (by positivity)
              gcongr
          _ = _ := by ring
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => t1 i l))).trans
      (le_of_eq ?_)
    simp [hD4]; ring
  have b6 : |P6| ≤ 9 * ((E + D5 * (C + C ^ 2)) * H) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
        h5 hC hE svs sps hvs hps bφ he i l))).trans (le_of_eq ?_)
    simp; ring
  have tri : |P1 - P2 + (P3 - P4) + (P5 + P6)| ≤ |P1| + |P2| + (|P3| + |P4|) + (|P5| + |P6|) :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _)
      (abs_sub _ _))) (abs_add_le _ _))
  rw [split]
  exact tri.trans (defect_arith hK3.le (by positivity) (by positivity) (by positivity)
    (by positivity) hD50.le hC hH hE (by linarith))

end NoFeller.Cut
