-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Dual

@[expose] public section

/-!
# The time derivative of the potential, tested: the estimate
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-! ### Norms of the localized tests -/

theorem test_norms {R : ℝ} (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {φ : Fin 3 → E3 → ℝ} {H : ℝ},
    TestB R φ H → (∀ i, eLpNorm (Yc R φ i) 2 volume ≤ ENNReal.ofReal (K * H)) ∧
      eLpNorm (hc R φ) 2 volume ≤ ENNReal.ofReal (K * H) ∧
      (∀ i j, eLpNorm (kc R φ i j) 2 volume ≤ ENNReal.ofReal (K * H)) ∧
      ∀ i j l, eLpNorm (dd l (kc R φ i j)) 2 volume ≤ ENNReal.ofReal (K * H) := by
  obtain ⟨K1, hK1, h1⟩ := cutR_bounds
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have sc := smooth_cutR R
  refine ⟨1 + 3 * (K1 * R⁻¹) + 2 * (K1 * R⁻¹ ^ 2 + K1 * R⁻¹), by positivity, ?_⟩
  intro φ H b
  have hH := b.nonneg
  have hc : ∀ i, Continuous (φ i) := fun i => (b.smooth i).continuous
  have a1 : ∀ i, eLpNorm (Yc R φ i) 2 volume ≤ ENNReal.ofReal (1 * H) := fun i =>
    eL_cut zero_le_one hH sc.continuous (hc i) (cutR_off hR) (fun x => by
      rw [abs_of_nonneg (cutR_nonneg R x)]; exact cutR_le_one R x) (b.L2 i)
  have a2 : ∀ i j, eLpNorm (fun x => dd j (cutR R) x * φ i x) 2 volume
      ≤ ENNReal.ofReal (K1 * R⁻¹ * H) := fun i j =>
    eL_cut (by positivity) hH (smooth_dd sc j).continuous (hc i) (dd_zero_off (cutR_off hR) j)
      (fun x => (h1 R hR x).1 j) (b.L2 i)
  have a3 : ∀ i j l, eLpNorm (fun x => dd l (dd j (cutR R)) x * φ i x) 2 volume
      ≤ ENNReal.ofReal (K1 * R⁻¹ ^ 2 * H) := fun i j l =>
    eL_cut (by positivity) hH (smooth_dd (smooth_dd sc j) l).continuous (hc i)
      (dd_zero_off (dd_zero_off (cutR_off hR) j) l) (fun x => (h1 R hR x).2.1 l j) (b.L2 i)
  have a4 : ∀ i j l, eLpNorm (fun x => dd j (cutR R) x * dd l (φ i) x) 2 volume
      ≤ ENNReal.ofReal (K1 * R⁻¹ * H) := fun i j l =>
    eL_cut (by positivity) hH (smooth_dd sc j).continuous (smooth_dd (b.smooth i) l).continuous
      (dd_zero_off (cutR_off hR) j) (fun x => (h1 R hR x).1 j) (b.grad i l)
  have p1 : 0 ≤ K1 * R⁻¹ * H := by positivity
  have p2 : 0 ≤ K1 * R⁻¹ ^ 2 * H := by positivity
  refine ⟨fun i => eL_le (a1 i) (by nlinarith), ?_, fun i j => ?_, fun i j l => ?_⟩
  · exact eL_le (eL_sum fun j => a2 j j) (by nlinarith)
  · exact eL_le (eLpNorm_sub_ofReal p1 p1 (a2 i j) (a2 j i)) (by nlinarith)
  · have a5 : ∀ i j l, eLpNorm (dd l fun x => dd j (cutR R) x * φ i x) 2 volume
        ≤ ENNReal.ofReal (K1 * R⁻¹ ^ 2 * H + K1 * R⁻¹ * H) := fun i j l => by
      rw [dd_mul (smooth_dd sc j) (b.smooth i)]
      exact eLpNorm_add_ofReal p2 p1 (a3 i j l) (a4 i j l)
    have e : dd l (kc R φ i j) = fun x => dd l (fun x => dd j (cutR R) x * φ i x) x
        - dd l (fun x => dd i (cutR R) x * φ j x) x :=
      dd_sub ((smooth_dd sc j).mul (b.smooth i)) ((smooth_dd sc i).mul (b.smooth j)) l
    rw [e]
    exact eL_le (eLpNorm_sub_ofReal (add_nonneg p2 p1) (add_nonneg p2 p1) (a5 i j l) (a5 j i l))
      (by nlinarith)

/-- A field of size `C/|x|` is square integrable on balls. -/
theorem sq_ball {v : E3 → ℝ} {C r : ℝ} (hr : 0 < r) (hv : Continuous v)
    (hs : ∀ x, x ≠ 0 → |v x| ≤ C * ‖x‖⁻¹) :
    ∫ x in closedBall 0 r, v x ^ 2 ≤ C ^ 2 * (cN2 * r) := by
  rw [← integral_inv_sq hr, ← integral_const_mul]
  refine integral_mono_ae (intOn_ball (hv.pow 2)) ((intOn_inv_sq r).const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with x hx
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hs x hx) 2

/-- Pairing of a field of size `C/|x|` with a square integrable function on a ball. -/
theorem pair_field {v G : E3 → ℝ} {C r N : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hv : Continuous v) (hs : ∀ x, x ≠ 0 → |v x| ≤ C * ‖x‖⁻¹) (hG : Continuous G)
    (hoff : ∀ x, r < ‖x‖ → G x = 0) (h : eLpNorm G 2 volume ≤ ENNReal.ofReal N) :
    |∫ x, v x * G x| ≤ √(cN2 * r) * (C * N) := by
  have h1 := cN2_nonneg
  have h2 := integral_sq_le hN h
  have h3 := integrable_sq_of (memLp_of_le h)
  simp only [Real.norm_eq_abs, sq_abs] at h2 h3
  have h4 := abs_integral_mul_le (R := r) (M := N) (N := C * √(cN2 * r)) hG hv hoff hN
    ((setIntegral_le_integral h3 (Eventually.of_forall fun x => sq_nonneg _)).trans h2)
    (by positivity) ((sq_ball hr hv hs).trans (le_of_eq (by
      rw [mul_pow, Real.sq_sqrt (by positivity)])))
  have e : ∫ x, v x * G x = ∫ x, G x * v x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e]
  exact h4.trans (le_of_eq (by ring))

theorem lap_eq_sum_comm {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    lap (dd i f) = dd i (lap f) := (dd_lap hf i).symm

/-- The part of the test that is not `χ φ`. -/
theorem rest_bound {R : ℝ} (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {C H t T : ℝ} {u : Fin 3 → ℝ → E3 → ℝ}
    {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ} {φ : Fin 3 → E3 → ℝ}, FlowB u q C → TestB R φ H →
    t ∈ Ioc (0 : ℝ) 1 → 0 < T → 1 ≤ R * T →
    |ST R T (fun i => dt (u i) t) φ - Fn (fun i => u i t) (fun i l => q i l t)
        (fun i => cvs R (fun z => cutR R z * Gk T z) (Yc R φ i))| ≤ K * (C * H) := by
  obtain ⟨K1, hK1, h1⟩ := test_norms hR
  obtain ⟨C2, h2⟩ := kap_bounds
  obtain ⟨K3, hK3, h3⟩ := cz_bound hR
  have hC2 := h2.1
  have hv0 := vB_nonneg
  have hN2 := cN2_nonneg
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  set A1 := 3 * ((2 * R) * (C2 * R⁻¹ ^ 5 * (K1 * √(R ^ 3 * vB))) * (cN2 * (2 * R)))
    + 9 * ((C2 * R⁻¹ ^ 4 * (K1 * √(R ^ 3 * vB))) * (cN2 * (2 * R))) with hA1
  set A2 := 9 * (K3 * K1) with hA2
  set A3 := 9 * (√(cN2 * (2 * R)) * ((1 + C2 * vB) * K1)) + 27 * (K3 * K1) with hA3
  refine ⟨A1 + A2 + A3 + 1, by positivity, ?_⟩
  intro C H t T u q φ b bφ ht hT hRT
  have hC := b.nonneg
  have hH := bφ.nonneg
  have ht0 : 0 < t := ht.1
  have hφ := bφ.smooth
  obtain ⟨nY, nh, nk', nk''⟩ := h1 bφ
  have hn := cc_nk hR T
  have hnoff := nk_off hR T
  have hKap := cc_kap hR T
  have hvs : ∀ i, ContDiff ℝ ∞ (u i t) := fun i => (b.flow.smooth i).slice ht0
  have hv : ∀ i, Continuous (u i t) := fun i => (hvs i).continuous
  have hp : ∀ i l, Continuous (q i l t) := fun i l => ((b.flow.qsmooth i l).slice ht0).continuous
  have hdiv := b.flow.div t ht0
  have cY := fun i => cc_Yc hφ hR (R := R) i
  have yoff := fun i => Yc_off (φ := φ) hR i
  have cE : Cc fun z => cutR R z * Gk T z := cc_cutmul hR (smooth_Gk T)
  have eoff : ∀ z, R < ‖z‖ → cutR R z * Gk T z = 0 := fun z hz => by
    rw [cutR_off hR z hz, zero_mul]
  have cEY : ∀ i, Cc (cvs R (fun z => cutR R z * Gk T z) (Yc R φ i)) := fun i =>
    cc_cvs cE (cY i).smooth (yoff i)
  have cKY : ∀ i, Cc (cvs R (kap R T) (Yc R φ i)) := fun i => cc_cvs hKap (cY i).smooth (yoff i)
  have ck := cc_kc hφ hR (R := R)
  have kioff := kc_off (φ := φ) hR
  have kiin := kc_in (φ := φ) hR
  have cm : Cc (cvs R (nk R T) (hc R φ)) := cc_conv hR T (cc_hc hφ hR) (hc_off hR)
  have cr : ∀ i j, Cc (cvs R (nk R T) (kc R φ i j)) := fun i j =>
    cc_conv hR T (ck i j) (kioff i j)
  -- the splitting
  have eST : ST R T (fun i => dt (u i) t) φ
      = Fn (fun i => u i t) (fun i l => q i l t) (Ph R T φ) := by
    rw [ST_eq hR T (fun i => b.flow.dt_smooth i ht0) hφ]
    exact b.flow.eq t ht0 (Ph R T φ) (cc_Ph hφ hR T) (div_Ph hφ hR T)
  have ePh : Ph R T φ = fun i x => (cvs R (fun z => cutR R z * Gk T z) (Yc R φ i) x
      + -cvs R (kap R T) (Yc R φ i) x) + (dd i (cvs R (nk R T) (hc R φ)) x
        + ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x) := by
    funext i x
    rw [Ph_eq hφ hR T bφ.div]
    congr 1
    have e1 : lap (nk R T) = fun z => kap R T z - cutR R z * Gk T z := funext (lap_nk R T)
    have e2 : cvs R (lap (nk R T)) (Yc R φ i) x = cvs R (kap R T) (Yc R φ i) x
        - cvs R (fun z => cutR R z * Gk T z) (Yc R φ i) x := by
      rw [e1]
      simp only [cvs]
      rw [← integral_sub (int_cvs (intOn_cc hKap) (cY i).smooth.continuous x)
        (int_cvs (intOn_cc cE) (cY i).smooth.continuous x)]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e2]; ring
  have cS : ∀ i, Cc fun x => ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x := fun i =>
    Cc.sum _ fun j => (cr i j).dd j
  have split : Fn (fun i => u i t) (fun i l => q i l t) (Ph R T φ)
      = (Fn (fun i => u i t) (fun i l => q i l t)
          (fun i => cvs R (fun z => cutR R z * Gk T z) (Yc R φ i))
        + -Fn (fun i => u i t) (fun i l => q i l t) (fun i => cvs R (kap R T) (Yc R φ i)))
        + (Fn (fun i => u i t) (fun i l => q i l t) (fun i => dd i (cvs R (nk R T) (hc R φ)))
          + Fn (fun i => u i t) (fun i l => q i l t)
            (fun i x => ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x)) := by
    rw [ePh, Fn_add hv hp (fun i => (cEY i).add (cKY i).neg) (fun i => (cm.dd i).add (cS i)),
      Fn_add hv hp cEY (fun i => (cKY i).neg), Fn_add hv hp (fun i => cm.dd i) cS, Fn_neg]
  -- the shell part
  have pv : ∀ i x, x ≠ 0 → ‖x‖ ≤ 2 * R → |u i t x| ≤ (2 * R * C) * ‖x‖⁻¹ ^ 2 := by
    intro i x hx hx2
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine (b.size i t ht x hx).trans ?_
    have h4 : 1 ≤ 2 * R * ‖x‖⁻¹ := by rw [← div_eq_mul_inv, one_le_div hx']; exact hx2
    calc C * ‖x‖⁻¹ = C * ‖x‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ C * ‖x‖⁻¹ * (2 * R * ‖x‖⁻¹) := by gcongr
      _ = _ := by ring
  have pq : ∀ i l x, x ≠ 0 → ‖x‖ ≤ 2 * R → |q i l t x| ≤ C * ‖x‖⁻¹ ^ 2 := fun i l x hx _ =>
    b.qsize i l t ht x hx
  have supc : ∀ {k : E3 → ℝ} {c : ℝ}, 0 ≤ c → Continuous k → (∀ z, |k z| ≤ c) → ∀ i x,
      |cvs R k (Yc R φ i) x| ≤ c * (K1 * √(R ^ 3 * vB)) * H := by
    intro k c hc0 hk hkb i x
    have i1 : IntegrableOn (fun z => |Yc R φ i (x - z)|) (closedBall 0 R) :=
      intOn_ball ((cY i).smooth.continuous.comp (by fun_prop)).abs
    have h4 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
      (f := fun z => k z * Yc R φ i (x - z)) (i1.const_mul c) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hkb z) (abs_nonneg _))
    rw [integral_const_mul] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_left (ball_L2 hR (cY i).smooth.continuous
      (by positivity) (nY i) x) hc0).trans (le_of_eq (by ring)))
  have b1 : |Fn (fun i => u i t) (fun i l => q i l t) (fun i => cvs R (kap R T) (Yc R φ i))|
      ≤ A1 * (C * H) := by
    have t1 : ∀ i, |∫ x, u i t x * lap (cvs R (kap R T) (Yc R φ i)) x|
        ≤ (2 * R) * (C2 * R⁻¹ ^ 5 * (K1 * √(R ^ 3 * vB))) * (cN2 * (2 * R)) * (C * H) := by
      intro i
      have e1 : lap (cvs R (kap R T) (Yc R φ i)) = cvs R (lap (kap R T)) (Yc R φ i) :=
        funext (lap_cvs hKap (kap_off hR T) (cY i).smooth)
      rw [e1, off_ball (cvs_off (yoff i))]
      refine (pair_sup (R := 2 * R) (P := 2 * R * C) (c := C2 * R⁻¹ ^ 5 * (K1 * √(R ^ 3 * vB)) * H)
        (by positivity) (by positivity) (pv i) (fun x _ => supc (by positivity)
          hKap.lap.smooth.continuous (fun z => (h2.2 R T hR hT hRT z).2.2) i x)).trans
        (le_of_eq (by ring))
    have t2 : ∀ i l, |∫ x, q i l t x * dd l (cvs R (kap R T) (Yc R φ i)) x|
        ≤ (C2 * R⁻¹ ^ 4 * (K1 * √(R ^ 3 * vB))) * (cN2 * (2 * R)) * (C * H) := by
      intro i l
      have e1 : dd l (cvs R (kap R T) (Yc R φ i)) = cvs R (dd l (kap R T)) (Yc R φ i) :=
        funext (dd_cvs_kernel hKap (kap_off hR T) (cY i).smooth l)
      rw [e1, off_ball (cvs_off (yoff i))]
      refine (pair_sup (R := 2 * R) (P := C) (c := C2 * R⁻¹ ^ 4 * (K1 * √(R ^ 3 * vB)) * H)
        (by positivity) hC (pq i l) (fun x _ => supc (by positivity)
          (hKap.dd l).smooth.continuous (fun z => (h2.2 R T hR hT hRT z).2.1 l) i x)).trans
        (le_of_eq (by ring))
    refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => t1 i)) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ => t2 i l)))).trans (le_of_eq ?_))
    simp [hA1]; ring
  -- the gradient part
  have cz : ∀ {h : E3 → ℝ}, Cc h → (∀ x, R < ‖x‖ → h x = 0) → (∀ x, ‖x‖ < R / 2 → h x = 0) →
      eLpNorm h 2 volume ≤ ENNReal.ofReal (K1 * H) → ∀ i a l k,
      |∫ x, q i a t x * dd l (dd k (cvs R (nk R T) h)) x| ≤ K3 * K1 * (C * H) :=
    fun hh ho hi hL i a l k => (h3 hT hRT hC (by positivity) (hp i a) (pq i a) hh ho hi hL l
      k).trans (le_of_eq (by ring))
  have b2 : |Fn (fun i => u i t) (fun i l => q i l t) (fun i => dd i (cvs R (nk R T) (hc R φ)))|
      ≤ A2 * (C * H) := by
    have z : ∑ i, ∫ x, u i t x * lap (dd i (cvs R (nk R T) (hc R φ))) x = 0 := by
      simp only [lap_eq_sum_comm cm.smooth]
      exact orth_grad hvs hdiv cm.lap
    rw [Fn, z, zero_add]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
        cz (cc_hc hφ hR) (hc_off hR) (hc_in hR) nh i l l i))).trans (le_of_eq ?_)
    simp [hA2]; ring
  -- the last part
  have b3 : |Fn (fun i => u i t) (fun i l => q i l t)
      (fun i x => ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x)| ≤ A3 * (C * H) := by
    have t1 : ∀ i j, |∫ x, u i t x * lap (dd j (cvs R (nk R T) (kc R φ i j))) x|
        ≤ √(cN2 * (2 * R)) * ((1 + C2 * vB) * K1) * (C * H) := by
      intro i j
      have e1 : lap (dd j (cvs R (nk R T) (kc R φ i j)))
          = cvs R (lap (nk R T)) (dd j (kc R φ i j)) := by
        have e2 : dd j (cvs R (nk R T) (kc R φ i j)) = cvs R (nk R T) (dd j (kc R φ i j)) :=
          funext (dd_cvs (intOn_cc hn) (ck i j).smooth j)
        rw [e2]; exact funext (lap_cvs hn hnoff ((ck i j).dd j).smooth)
      rw [e1]
      have hG := smooth_cvs (R := R) (intOn_cc hn.lap) ((ck i j).dd j).smooth
      refine (pair_field (r := 2 * R) (N := (1 + C2 * vB) * (K1 * H)) (by positivity) hC
        (by positivity) (hv i) (b.size i t ht) hG.continuous
        (cvs_off (dd_zero_off (kioff i j) j)) ?_).trans (le_of_eq (by ring))
      exact young hn.lap.smooth.continuous.measurable (intOn_cc hn.lap)
        ((ck i j).dd j).smooth.continuous (by positivity) (lap_nk_L1 h2 hR hT hRT) (nk'' i j j)
    have s1 : ∀ i, ∫ x, u i t x * lap (fun x => ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x) x
        = ∑ j, ∫ x, u i t x * lap (dd j (cvs R (nk R T) (kc R φ i j))) x := fun i => by
      rw [lap_sum _ fun j => ((cr i j).dd j).smooth]
      simp only [Finset.mul_sum]
      exact integral_finsetSum _ fun j _ => integrable_mul_cc (hv i) ((cr i j).dd j).lap
    have s2 : ∀ i l, ∫ x, q i l t x * dd l (fun x => ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x) x
        = ∑ j, ∫ x, q i l t x * dd l (dd j (cvs R (nk R T) (kc R φ i j))) x := fun i l => by
      rw [dd_sum _ fun j => ((cr i j).dd j).smooth]
      simp only [Finset.mul_sum]
      exact integral_finsetSum _ fun j _ => integrable_mul_cc (hp i l) (((cr i j).dd j).dd l)
    simp only [Fn, s1, s2]
    refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => t1 i j))) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => cz (ck i j) (kioff i j) (kiin i j) (nk' i j) i l l
            j))))).trans (le_of_eq ?_))
    simp [hA3]; ring
  rw [eST, split]
  set F1 := Fn (fun i => u i t) (fun i l => q i l t)
    (fun i => cvs R (fun z => cutR R z * Gk T z) (Yc R φ i))
  set F2 := Fn (fun i => u i t) (fun i l => q i l t) (fun i => cvs R (kap R T) (Yc R φ i))
  set F3 := Fn (fun i => u i t) (fun i l => q i l t) (fun i => dd i (cvs R (nk R T) (hc R φ)))
  set F4 := Fn (fun i => u i t) (fun i l => q i l t)
    (fun i x => ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x)
  have e : F1 + -F2 + (F3 + F4) - F1 = -F2 + F3 + F4 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_neg F2).le.trans b1) b2)) b3).trans ?_)
  have : 0 ≤ C * H := by positivity
  nlinarith

end NoFeller.Cut
