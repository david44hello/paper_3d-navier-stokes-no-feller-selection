-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.DualLimit

@[expose] public section

/-!
# The defect of the localized field
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-- The localized flow. -/
noncomputable def Vt (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  Vs R (fun i => u i t) i x

variable {R : ℝ} {u : Fin 3 → ℝ → E3 → ℝ}

theorem js_Vt (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) (i : Fin 3) : JS (Ioi 0) (Vt R u i) :=
  ((JS.of_space (smooth_cutR R)).mul (hu i)).add (JS.sum _ fun j =>
    (JS.of_space (smooth_dd (smooth_cutR R) j)).mul (js_pot isOpen_Ioi hR hu i j))

/-- The time derivative of the potential is the potential of the time derivative. -/
theorem dt_pot (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t) (i j : Fin 3)
    (x : E3) : dt (pot R u i j) t x = pots R (fun i => dt (u i) t) i j x := by
  have hI := isOpen_Ioi (a := (0 : ℝ))
  have ht' : t ∈ Ioi (0 : ℝ) := ht
  have ja := js_avg hI hR hu
  have h1 : HasDerivAt (fun r => pot R u i j r x) ((cvs R (dnk R i) (dt (u j) t) x
      - cvs R (dnk R j) (dt (u i) t) x) + dt (hom (avg R u) i j) t x) t := by
    have a1 : ∀ a b, HasDerivAt (fun r => cv R (dnk R a) (u b) r x)
        (cvs R (dnk R a) (dt (u b) t) x) t := fun a b => by
      have h2 := (js_cv hI (intOn_dnk hR a) (hu b)).hasDerivAt hI ht' x
      rwa [dt_cv hI (intOn_dnk hR a) (hu b) ht'] at h2
    exact ((a1 i j).sub (a1 j i)).add ((js_hom hI ja i j).hasDerivAt hI ht' x)
  have h3 : dt (hom (avg R u) i j) t x = homs (avgs R fun i => dt (u i) t) i j x := by
    have h4 : dt (hom (avg R u) i j) t x = ∫ s in Icc (0 : ℝ) 1,
        s * dt (fun t x => homI (avg R u) i j t x s) t x :=
      dt_integral hI isCompact_Icc intOn_id (smooth_homI ja i j) ht' x
    rw [h4]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have a2 : ∀ a, HasDerivAt (fun r => avg R u a r (s • x))
        (avgs R (fun i => dt (u i) t) a (s • x)) t := fun a => by
      have h2 := (ja a).hasDerivAt hI ht' (s • x)
      rwa [avg, dt_cv hI (intOn_kapI hR) (hu a) ht'] at h2
    have h5 : HasDerivAt (fun r => homI (avg R u) i j r x s)
        (avgs R (fun i => dt (u i) t) i (s • x) * x j
          - avgs R (fun i => dt (u i) t) j (s • x) * x i) t :=
      ((a2 i).mul_const (x j)).sub ((a2 j).mul_const (x i))
    simp only [dt]
    rw [h5.deriv]; rfl
  rw [dt, h1.deriv, h3]; rfl

theorem dt_Vt (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t) (i : Fin 3) (x : E3) :
    dt (Vt R u i) t x = Vs R (fun i => dt (u i) t) i x := by
  have hI := isOpen_Ioi (a := (0 : ℝ))
  have ht' : t ∈ Ioi (0 : ℝ) := ht
  have h1 : ∀ j, HasDerivAt (fun r => pot R u i j r x) (pots R (fun i => dt (u i) t) i j x) t :=
    fun j => by rw [← dt_pot hR hu ht]; exact (js_pot hI hR hu i j).hasDerivAt hI ht' x
  have h2 := (((hu i).hasDerivAt hI ht' x).const_mul (cutR R x)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).const_mul (dd j (cutR R) x))
  exact h2.deriv

/-! ### Pairings on the ball -/

theorem pairB {G ψ : E3 → ℝ} {N H : ℝ} (hG : Continuous G) (hψ : Continuous ψ)
    (hoff : ∀ x, R < ‖x‖ → G x = 0) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (h1 : eLpNorm G 2 volume ≤ ENNReal.ofReal N)
    (h2 : eLpNorm ψ 2 (volume.restrict (closedBall 0 R)) ≤ ENNReal.ofReal H) :
    |∫ x, G x * ψ x| ≤ N * H := by
  have a1 := integral_sq_le hN h1
  have a2 := integrable_sq_of (memLp_of_le h1)
  have a3 := integral_sq_le hH h2
  simp only [Real.norm_eq_abs, sq_abs] at a1 a2 a3
  exact abs_integral_mul_le hG hψ hoff hN
    ((setIntegral_le_integral a2 (Eventually.of_forall fun x => sq_nonneg _)).trans a1) hH a3

theorem pairB_sup {G ψ : E3 → ℝ} {c H : ℝ} (hR : 0 < R) (hG : Continuous G) (hψ : Continuous ψ)
    (hoff : ∀ x, R < ‖x‖ → G x = 0) (hc : 0 ≤ c) (hH : 0 ≤ H) (h1 : ∀ x, ‖x‖ ≤ R → |G x| ≤ c)
    (h2 : eLpNorm ψ 2 (volume.restrict (closedBall 0 R)) ≤ ENNReal.ofReal H) :
    |∫ x, G x * ψ x| ≤ c * √(R ^ 3 * vB) * H := by
  have hv := vB_nonneg
  exact pairB hG hψ hoff (by positivity) hH
    (eL_ball hG.aestronglyMeasurable hR.le hc h1 hoff) h2

/-! ### The correction against second derivatives of the test -/

theorem corr_bound (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {C H : ℝ} {v φ : Fin 3 → E3 → ℝ}, 0 ≤ C →
    (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i x, x ≠ 0 → |v i x| ≤ C * ‖x‖⁻¹) → TestB R φ H →
    ∀ i j, |∫ x, dd j (cutR R) x * pots R v i j x * lap (φ i) x| ≤ K * (C * H) := by
  obtain ⟨K1, hK1, h1⟩ := cutR_bounds
  obtain ⟨K3, hK3, h3⟩ := cz_bound hR
  obtain ⟨C1, hC1, h5⟩ := nk_bounds
  obtain ⟨K6, hK6, h6⟩ := pots_bound
  obtain ⟨K7, hK7, h7⟩ := avgs_bound
  have hv0 := vB_nonneg
  have hN2 := cN2_nonneg
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have sc := smooth_cutR R
  set A1 := 3 * (K3 * (2 * R) * (K1 * R⁻¹))
    + √(cN2 * (2 * R)) * (C1 * (cN2 * R) * (3 * (K1 * R⁻¹ ^ 2))) with hA1
  set A2 := 3 * ((K1 * R⁻¹ ^ 2 * (2 * K7) + K1 * R⁻¹ * (K6 * R⁻¹)) * √(R ^ 3 * vB)) with hA2
  refine ⟨A1 + A1 + A2 + 1, by positivity, ?_⟩
  intro C H v φ hC hvs hs b i j
  have hH := b.nonneg
  have hφ := b.smooth
  have hcj : ContDiff ℝ ∞ (dd j (cutR R)) := smooth_dd sc j
  -- the test function on the shell
  set f : E3 → ℝ := fun x => dd j (cutR R) x * lap (φ i) x with hf
  have cf : Cc f := cc_ddcutmul hR (smooth_lap (hφ i)) j
  have foff : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => by
    simp only [hf]; rw [dd_zero_off (cutR_off hR) j x hx, zero_mul]
  set m : Fin 3 → E3 → ℝ := fun l x => dd j (cutR R) x * dd l (φ i) x with hm
  have cm : ∀ l, Cc (m l) := fun l => cc_ddcutmul hR (smooth_dd (hφ i) l) j
  have moff : ∀ l x, R < ‖x‖ → m l x = 0 := fun l x hx => by
    simp only [hm]; rw [dd_zero_off (cutR_off hR) j x hx, zero_mul]
  have min : ∀ l x, ‖x‖ < R / 2 → m l x = 0 := fun l x hx => by
    simp only [hm]; rw [dd_zero_in (cutR_in hR) j x hx, zero_mul]
  have nm : ∀ l, eLpNorm (m l) 2 volume ≤ ENNReal.ofReal (K1 * R⁻¹ * H) := fun l =>
    eL_cut (by positivity) hH hcj.continuous (smooth_dd (hφ i) l).continuous
      (dd_zero_off (cutR_off hR) j) (fun x => (h1 R hR x).1 j) (b.grad i l)
  set r : E3 → ℝ := fun x => ∑ l, dd l (dd j (cutR R)) x * dd l (φ i) x with hr
  have cr0 : ∀ l, Cc fun x => dd l (dd j (cutR R)) x * dd l (φ i) x := fun l =>
    ⟨(smooth_dd hcj l).mul (smooth_dd (hφ i) l), compact_of_ball (R := R) fun x hx => by
      rw [dd_zero_off (dd_zero_off (cutR_off hR) j) l x hx, zero_mul]⟩
  have cr : Cc r := Cc.sum _ cr0
  have roff : ∀ x, R < ‖x‖ → r x = 0 := fun x hx => by
    simp only [hr]
    exact Finset.sum_eq_zero fun l _ => by
      rw [dd_zero_off (dd_zero_off (cutR_off hR) j) l x hx, zero_mul]
  have nr : eLpNorm r 2 volume ≤ ENNReal.ofReal (3 * (K1 * R⁻¹ ^ 2) * H) :=
    eL_le (eL_sum fun l => eL_cut (by positivity) hH (smooth_dd hcj l).continuous
      (smooth_dd (hφ i) l).continuous (dd_zero_off (dd_zero_off (cutR_off hR) j) l)
      (fun x => (h1 R hR x).2.1 l j) (b.grad i l)) (le_of_eq (by ring))
  have ef : f = fun x => (∑ l, dd l (m l) x) - r x := by
    funext x
    have e1 : ∀ l, dd l (m l) x = dd l (dd j (cutR R)) x * dd l (φ i) x
        + dd j (cutR R) x * dd l (dd l (φ i)) x := fun l =>
      congrFun (dd_mul hcj (smooth_dd (hφ i) l) l) x
    simp only [e1, Finset.sum_add_distrib, hr, hf, lap, Finset.mul_sum]; ring
  -- the Newton part
  have newton : ∀ a c, |∫ x, f x * cvs R (dnk R a) (v c) x| ≤ A1 * (C * H) := by
    intro a c
    refine le_of_tendsto (dn_pair hR cf.smooth.continuous foff (hvs c) a).abs ?_
    filter_upwards [eventually_ok hR] with T hT
    obtain ⟨hT0, hRT⟩ := hT
    have hn := cc_nk hR T
    have hk := intOn_cc (R := R) hn
    rw [cvs_dd_transpose hn (nk_off hR T) (nk_neg R T) cf (hvs c) a, abs_neg]
    have cS : Cc fun x => ∑ l, dd l (m l) x := Cc.sum _ fun l => (cm l).dd l
    have e2 : cvs R (nk R T) f = fun x => (∑ l, dd l (cvs R (nk R T) (m l)) x)
        - cvs R (nk R T) r x := by
      funext x
      rw [ef, cvs_sub hk cS.smooth.continuous cr.smooth.continuous,
        cvs_sum hk (fun l => ((cm l).dd l).smooth.continuous)]
      simp only [dd_cvs hk (cm _).smooth]
    have ccm : ∀ l, Cc (cvs R (nk R T) (m l)) := fun l => cc_conv hR T (cm l) (moff l)
    have ccr : Cc (cvs R (nk R T) r) := cc_conv hR T cr roff
    have e3 : ∀ y, dd a (cvs R (nk R T) f) y = (∑ l, dd a (dd l (cvs R (nk R T) (m l))) y)
        - cvs R (dd a (nk R T)) r y := by
      intro y
      rw [e2, dd_sub (ContDiff.sum fun l _ => ((ccm l).dd l).smooth) ccr.smooth,
        dd_sum _ fun l => ((ccm l).dd l).smooth]
      simp only [dd_cvs_kernel hn (nk_off hR T) cr.smooth]
    have hvc := (hvs c).continuous
    have crr := smooth_cvs (R := R) (intOn_cc (hn.dd a)) cr.smooth
    have ccr' : Cc (cvs R (dd a (nk R T)) r) := cc_cvs (hn.dd a) cr.smooth roff
    have e4 : ∫ y, v c y * dd a (cvs R (nk R T) f) y
        = (∑ l, ∫ y, v c y * dd a (dd l (cvs R (nk R T) (m l))) y)
          - ∫ y, v c y * cvs R (dd a (nk R T)) r y := by
      simp only [e3, mul_sub, Finset.mul_sum]
      rw [integral_sub (integrable_finsetSum _ fun l _ =>
        integrable_mul_cc hvc (((ccm l).dd l).dd a)) (integrable_mul_cc hvc ccr'),
        integral_finsetSum _ fun l _ => integrable_mul_cc hvc (((ccm l).dd l).dd a)]
    have pv : ∀ x, x ≠ 0 → ‖x‖ ≤ 2 * R → |v c x| ≤ (2 * R * C) * ‖x‖⁻¹ ^ 2 := by
      intro x hx hx2
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      refine (hs c x hx).trans ?_
      have h4 : 1 ≤ 2 * R * ‖x‖⁻¹ := by rw [← div_eq_mul_inv, one_le_div hx']; exact hx2
      calc C * ‖x‖⁻¹ = C * ‖x‖⁻¹ * 1 := (mul_one _).symm
        _ ≤ C * ‖x‖⁻¹ * (2 * R * ‖x‖⁻¹) := by gcongr
        _ = _ := by ring
    have b1 : ∀ l, |∫ y, v c y * dd a (dd l (cvs R (nk R T) (m l))) y|
        ≤ K3 * (2 * R) * (K1 * R⁻¹) * (C * H) := fun l =>
      (h3 hT0 hRT (by positivity) (by positivity) hvc pv (cm l) (moff l) (min l) (nm l) a l).trans
        (le_of_eq (by ring))
    have L1 : ∫ z in closedBall 0 R, |dd a (nk R T) z| ≤ C1 * (cN2 * R) := by
      rw [← integral_inv_sq hR, ← integral_const_mul]
      refine integral_mono_ae (intOn_ball (hn.dd a).smooth.continuous.abs)
        ((intOn_inv_sq R).const_mul C1) ?_
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with z hz
      refine ((h5 R T hR hT0 hRT z).2.1 a).trans ?_
      have := wt_le_inv (T := T) hz
      have := (wt_pos hT0 z).le
      gcongr
    have b2 : |∫ y, v c y * cvs R (dd a (nk R T)) r y|
        ≤ √(cN2 * (2 * R)) * (C1 * (cN2 * R) * (3 * (K1 * R⁻¹ ^ 2))) * (C * H) := by
      refine (pair_field (r := 2 * R) (N := C1 * (cN2 * R) * (3 * (K1 * R⁻¹ ^ 2) * H))
        (by positivity) hC (by positivity) hvc (hs c) crr.continuous (cvs_off roff) ?_).trans
        (le_of_eq (by ring))
      exact young (hn.dd a).smooth.continuous.measurable (intOn_cc (hn.dd a)) cr.smooth.continuous
        (by positivity) L1 nr
    rw [e4]
    refine (abs_sub _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ => b1 l)) b2).trans (le_of_eq ?_))
    simp [hA1]; ring
  -- the homotopy part
  have hg := fun i y hy => h7 hR hC hvs hs i y hy
  have hhs : ContDiff ℝ ∞ (homs (avgs R v) i j) :=
    (js_hom isOpen_univ (js_space (smooth_avgs hR hvs)) i j).slice (mem_univ 0)
  have homo : |∫ x, dd j (cutR R) x * homs (avgs R v) i j x * lap (φ i) x| ≤ A2 * (C * H) := by
    set F : E3 → ℝ := fun x => dd j (cutR R) x * homs (avgs R v) i j x with hF
    have cF : Cc F := cc_ddcutmul hR hhs j
    have Foff : ∀ x, R < ‖x‖ → F x = 0 := fun x hx => by
      simp only [hF]; rw [dd_zero_off (cutR_off hR) j x hx, zero_mul]
    have e1 : ∫ x, F x * lap (φ i) x = ∑ l, -∫ x, dd l F x * dd l (φ i) x := by
      have e2 : ∀ x, F x * lap (φ i) x = ∑ l, F x * dd l (dd l (φ i)) x := fun x => by
        rw [lap, Finset.mul_sum]
      simp only [e2]
      rw [integral_finsetSum _ fun l _ => by
        simpa only [mul_comm] using integrable_mul_cc
          (smooth_dd (smooth_dd (hφ i) l) l).continuous cF]
      exact Finset.sum_congr rfl fun l _ => ibp' cF (smooth_dd (hφ i) l) l
    have b1 : ∀ l, |∫ x, dd l F x * dd l (φ i) x| ≤ (K1 * R⁻¹ ^ 2 * (2 * K7)
        + K1 * R⁻¹ * (K6 * R⁻¹)) * √(R ^ 3 * vB) * (C * H) := by
      intro l
      refine (pairB_sup (c := (K1 * R⁻¹ ^ 2 * (2 * K7) + K1 * R⁻¹ * (K6 * R⁻¹)) * C) hR
        (cF.dd l).smooth.continuous (smooth_dd (hφ i) l).continuous (dd_zero_off Foff l)
        (by positivity) hH (fun x hx => ?_) (b.grad i l)).trans (le_of_eq (by ring))
      have e2 : dd l F x = dd l (dd j (cutR R)) x * homs (avgs R v) i j x
          + dd j (cutR R) x * dd l (homs (avgs R v) i j) x := congrFun (dd_mul hcj hhs l) x
      have c1 : |homs (avgs R v) i j x| ≤ 2 * K7 * C := by
        refine (homs_bound (G := K7 * C * R⁻¹) (by positivity) (fun i y hy => (hg i y hy).1) i j
          hx).trans (le_of_eq (by field_simp))
      have c2 := (h6 hR hC hvs hs i j x hx).2 l
      rw [e2]
      calc _ ≤ |dd l (dd j (cutR R)) x| * |homs (avgs R v) i j x|
            + |dd j (cutR R) x| * |dd l (homs (avgs R v) i j) x| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (K1 * R⁻¹ ^ 2) * (2 * K7 * C) + (K1 * R⁻¹) * (K6 * C * R⁻¹) :=
            add_le_add (mul_le_mul ((h1 R hR x).2.1 l j) c1 (abs_nonneg _) (by positivity))
              (mul_le_mul ((h1 R hR x).1 j) c2 (abs_nonneg _) (by positivity))
        _ = _ := by ring
    rw [e1]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
      ((abs_neg _).le.trans (b1 l)))).trans (le_of_eq ?_)
    simp [hA2]; ring
  -- the sum
  have cN : ∀ a c, Continuous (cvs R (dnk R a) (v c)) := fun a c =>
    (smooth_cvs (intOn_dnk hR a) (hvs c)).continuous
  have i1 : ∀ a c, Integrable fun x => f x * cvs R (dnk R a) (v c) x := fun a c => by
    simpa only [mul_comm] using integrable_mul_cc (cN a c) cf
  have i2 : Integrable fun x => dd j (cutR R) x * homs (avgs R v) i j x * lap (φ i) x := by
    simpa only [mul_comm] using integrable_mul_cc (smooth_lap (hφ i)).continuous
      (cc_ddcutmul hR hhs j)
  have e : ∫ x, dd j (cutR R) x * pots R v i j x * lap (φ i) x
      = ((∫ x, f x * cvs R (dnk R i) (v j) x) - ∫ x, f x * cvs R (dnk R j) (v i) x)
        + ∫ x, dd j (cutR R) x * homs (avgs R v) i j x * lap (φ i) x := by
    rw [← integral_sub (i1 i j) (i1 j i), ← integral_add (integrable_sub2 (i1 i j) (i1 j i)) i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pots_eq, hf]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (newton i j) (newton j i))) homo).trans ?_)
  have : 0 ≤ C * H := by positivity
  nlinarith

end NoFeller.Cut
