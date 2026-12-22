-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Bridge

@[expose] public section

/-!
# The equation at every time and the decay at infinity
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Integrals over space of a continuous function against a test depend continuously on the time. -/
theorem continuous_pairing {FF : ℝ × E3 → ℝ} (hF : Continuous FF) {phi : E3 → ℝ} (hp : Cc phi) :
    Continuous fun t => ∫ y, FF (t, y) * phi y := by
  have h1 := continuous_parametric_integral_of_continuous (μ := (volume : Measure E3))
    (f := fun (t : ℝ) (y : E3) => FF (t, y) * phi y) (s := tsupport phi)
    (by have := hp.smooth.continuous; fun_prop) hp.compact
  refine h1.congr fun t => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

section
variable {nu per MM : ℝ} {UU : Fin 3 → ℝ → E3 → ℝ}

/-- The equation at every time. -/
theorem SimWeak.at_time (h : SimWeak nu per MM UU) (hP : 0 < per)
    (hs : ∀ i, ContDiff ℝ ∞ (Function.uncurry (UU i))) {phi : Fin 3 → E3 → ℝ} (hp : ∀ i, Cc (phi i))
    (hd : ∀ x, ∑ i, fderiv ℝ (phi i) x (ue i) = 0) (tau : ℝ) :
    ∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (tau, y) * phi i y
      = ∫ y, ∑ j, ∑ k, UU j tau y * UU k tau y * fderiv ℝ (phi j) y (ue k) := by
  have cF := fun i => (hs i).continuous
  have cW := fun i => (contDiff_Fwd nu (hs i)).continuous
  have s1 : ∀ t, ∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (t, y) * phi i y
      = ∑ i, ∫ y, Fwd nu (Function.uncurry (UU i)) (t, y) * phi i y := fun t =>
    integral_finset_sum _ fun i _ => (((cW i).comp (by fun_prop)).mul
      (hp i).smooth.continuous).integrable_of_hasCompactSupport (hp i).compact.mul_left
  have s2 : ∀ t, ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * fderiv ℝ (phi j) y (ue k)
      = ∑ j, ∑ k, ∫ y, UU j t y * UU k t y * fderiv ℝ (phi j) y (ue k) := fun t => by
    have ii : ∀ j k, Integrable fun y => UU j t y * UU k t y * fderiv ℝ (phi j) y (ue k) := fun j k =>
      ((((cF j).comp (by fun_prop : Continuous fun y : E3 => (t, y))).mul ((cF k).comp
        (by fun_prop : Continuous fun y : E3 => (t, y)))).mul
        ((hp j).deriv (ue k)).smooth.continuous).integrable_of_hasCompactSupport ((hp j).deriv (ue k)).compact.mul_left
    rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => ii j k]
    exact Finset.sum_congr rfl fun j _ => integral_finset_sum _ fun k _ => ii j k
  set HH : ℝ → ℝ := fun t => (∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (t, y) * phi i y)
    - ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * fderiv ℝ (phi j) y (ue k) with hHH
  have cH : Continuous HH := by
    simp only [hHH, s1, s2]
    refine (continuous_finset_sum _ fun i _ => continuous_pairing (cW i) (hp i)).sub
      (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
        continuous_pairing (FF := fun p => Function.uncurry (UU j) p * Function.uncurry (UU k) p)
          ((cF j).mul (cF k)) ((hp j).deriv (ue k)))
  have z : HH tau = 0 := by
    refine zero_of_tests1 cH (fun g hg hc => ?_) tau
    -- tests that are products
    let et : Fin 3 → ℝ × E3 → ℝ := fun i p => g p.1 * phi i p.2
    have he : ∀ i, Cc (et i) := fun i => Cc.prod_time hg hc (hp i)
    have de : ∀ k i p, dX k (et i) p = g p.1 * fderiv ℝ (phi i) p.2 (ue k) := fun k i p =>
      dX_prod_time hg hc (hp i) k p
    have sol : ∀ p, ∑ i, dX i (et i) p = 0 := fun p => by
      simp only [de]; rw [← Finset.mul_sum, hd, mul_zero]
    have key := h.equation' hP he sol
    have i1 := fun i => cont_int (cF i) ((he i).lst nu)
    have i2 := fun i => cont_int (cW i) (he i)
    have i3 : ∀ j k, Integrable (fun p : ℝ × E3 => UU j p.1 p.2 * UU k p.1 p.2 * dX k (et j) p)
        ((volume : Measure ℝ).prod (volume : Measure E3)) := fun j k =>
      cont_int ((cF j).mul (cF k)) ((he j).dX k)
    have e1 := st_sum Finset.univ (ff := fun i p => Function.uncurry (UU i) p * Lst nu (et i) p) fun i _ => i1 i
    have e2 := st_sum Finset.univ (ff := fun i p => Fwd nu (Function.uncurry (UU i)) p * et i p) fun i _ => i2 i
    have e3 : ∫ t, ∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (t, y) * et i (t, y)
        = ∫ t, ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * dX k (et j) (t, y) := by
      rw [← key]
      refine e2.trans (Eq.trans ?_ e1.symm)
      exact Finset.sum_congr rfl fun i _ => (adjoint_Lst nu (hs i) (he i)).symm
    have f1 : ∀ t, ∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (t, y) * et i (t, y)
        = g t * ∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (t, y) * phi i y := fun t => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [et, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have f2 : ∀ t, ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * dX k (et j) (t, y)
        = g t * ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * fderiv ℝ (phi j) y (ue k) := fun t => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [de, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [f1, f2] at e3
    have j1 : Integrable fun t => g t * ∫ y, ∑ i, Fwd nu (Function.uncurry (UU i)) (t, y) * phi i y := by
      have := (integrable_finsetSum Finset.univ fun i _ => i2 i).integral_prod_left
      refine this.congr (Eventually.of_forall fun t => ?_)
      exact f1 t
    have j2 : Integrable fun t => g t * ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * fderiv ℝ (phi j) y (ue k) := by
      have := (integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun k _ =>
        i3 j k).integral_prod_left
      refine this.congr (Eventually.of_forall fun t => ?_)
      exact f2 t
    simp only [hHH, mul_sub]
    rw [integral_sub j1 j2, e3, sub_self]
  exact sub_eq_zero.1 z

end

/-- A function that is Lipschitz and lies in `L⁴` of time and space is small far away. -/
theorem small_far {ff : ℝ × E3 → E3} {a b LL : ℝ} (hL : 0 ≤ LL) (mf : Measurable ff)
    (lip : ∀ p q : ℝ × E3, p.1 ∈ Ioo a b → q.1 ∈ Ioo a b → ‖ff p - ff q‖ ≤ LL * ‖p - q‖)
    (h4 : ∫⁻ t in Ioo a b, ∫⁻ x, ‖ff (t, x)‖ₑ ^ (4 : ℝ) < ⊤) {a' b' : ℝ} (ha : a < a') (hb : b' < b)
    {ep : ℝ} (he : 0 < ep) : ∃ RR : ℝ, ∀ t ∈ Icc a' b', ∀ x : E3, RR ≤ ‖x‖ → ‖ff (t, x)‖ ≤ ep := by
  -- the size of a box
  set del := min (min (a' - a) (b - b')) (ep / (2 * (LL + 1)))
  have d0 : 0 < del := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have d1 : LL * del ≤ ep / 2 := by
    have : del ≤ ep / (2 * (LL + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  let mu : Measure (ℝ × E3) := ((volume.restrict (Ioo a b)).prod volume).withDensity fun p => ‖ff p‖ₑ ^ (4 : ℝ)
  have m4 : Measurable fun p => ‖ff p‖ₑ ^ (4 : ℝ) := mf.enorm.pow_const _
  have fin : mu univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ m4.aemeasurable]
    exact h4
  set c0 := ENNReal.ofReal (ep / 2) ^ (4 : ℝ) * (ENNReal.ofReal del * volume (Metric.ball (0 : E3) del))
  have c00 : 0 < c0 := by
    refine ENNReal.mul_pos ?_ ?_
    · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    · exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 d0).ne' (Metric.measure_ball_pos volume _ d0).ne').ne'
  -- the tails
  have tail : Tendsto (fun n : ℕ => mu {p | (n : ℝ) ≤ ‖p.2‖}) atTop (𝓝 0) := by
    have ms : ∀ n : ℕ, MeasurableSet {p : ℝ × E3 | (n : ℝ) ≤ ‖p.2‖} := fun n =>
      measurableSet_le measurable_const (by fun_prop)
    have anti : Antitone fun n : ℕ => {p : ℝ × E3 | (n : ℝ) ≤ ‖p.2‖} := fun n m hnm p hp =>
      (show (n : ℝ) ≤ m by exact_mod_cast hnm).trans hp
    have := tendsto_measure_iInter_atTop (μ := mu) (fun n => (ms n).nullMeasurableSet) anti
      ⟨0, ((measure_mono (subset_univ _)).trans_lt fin).ne⟩
    have e : ⋂ n : ℕ, {p : ℝ × E3 | (n : ℝ) ≤ ‖p.2‖} = ∅ := by
      ext p
      simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt _
    rwa [e, measure_empty] at this
  obtain ⟨N, hN⟩ := (tail.eventually (gt_mem_nhds c00)).exists
  refine ⟨N + del, fun t ht x hx => ?_⟩
  by_contra hc
  push Not at hc
  -- the box around the point
  set BB : Set (ℝ × E3) := Ioo (t - del / 2) (t + del / 2) ×ˢ Metric.ball x del
  have hBt : ∀ s ∈ Ioo (t - del / 2) (t + del / 2), s ∈ Ioo a b := fun s hs => by
    have q1 : del ≤ a' - a := (min_le_left _ _).trans (min_le_left _ _)
    have q2 : del ≤ b - b' := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have big : ∀ p ∈ BB, ep / 2 ≤ ‖ff p‖ := by
    intro p hp
    have h1 := lip (t, x) p (hBt t ⟨by linarith, by linarith⟩) (hBt _ hp.1)
    have h2 : ‖((t, x) : ℝ × E3) - p‖ ≤ del := by
      rw [Prod.norm_def, max_le_iff]
      constructor
      · simp only [Prod.fst_sub, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      · have := hp.2
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at this
        exact this.le
    have h3 := norm_sub_norm_le (ff (t, x)) (ff p)
    have h4 : LL * ‖((t, x) : ℝ × E3) - p‖ ≤ LL * del := mul_le_mul_of_nonneg_left h2 hL
    linarith
  have sub : BB ⊆ {p : ℝ × E3 | (N : ℝ) ≤ ‖p.2‖} := by
    intro p hp
    have := hp.2
    rw [Metric.mem_ball, dist_eq_norm] at this
    have h3 := norm_sub_norm_le x p.2
    rw [norm_sub_rev] at h3
    simp only [mem_setOf_eq]
    linarith
  have mB : MeasurableSet BB := measurableSet_Ioo.prod measurableSet_ball
  have low : c0 ≤ mu BB := by
    rw [withDensity_apply _ mB]
    calc c0 = ∫⁻ _p in BB, ENNReal.ofReal (ep / 2) ^ (4 : ℝ) ∂((volume.restrict (Ioo a b)).prod volume) := by
          rw [setLIntegral_const, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.2 fun s hs => hBt s hs, Real.volume_Ioo, Measure.addHaar_ball_center volume x,
            show t + del / 2 - (t - del / 2) = del by ring]
      _ ≤ _ := by
          refine setLIntegral_mono' mB fun p hp => ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (big p hp)
  exact absurd (low.trans (measure_mono sub)) (not_le.2 hN)

/-- A smooth function with a bounded derivative on a strip is Lipschitz there. -/
theorem lip_of_deriv {ff : ℝ × E3 → E3} {a b LL : ℝ} (hf : ContDiffOn ℝ 1 ff (Ioo a b ×ˢ univ))
    (hb : ∀ p ∈ Ioo a b ×ˢ (univ : Set E3), ‖iteratedFDeriv ℝ 1 ff p‖ ≤ LL) (p q : ℝ × E3)
    (hp : p.1 ∈ Ioo a b) (hq : q.1 ∈ Ioo a b) : ‖ff p - ff q‖ ≤ LL * ‖p - q‖ := by
  have oS : IsOpen (Ioo a b ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  refine (((convex_Ioo a b).prod convex_univ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ff)
    (C := LL) (fun r hr => ((hf.contDiffAt (oS.mem_nhds hr)).differentiableAt (by simp))) (fun r hr => ?_)
    ⟨hq, mem_univ _⟩ ⟨hp, mem_univ _⟩)
  have := hb r hr
  rwa [norm_iteratedFDeriv_one] at this

/-- The fourth power of a vector through its components. -/
theorem four_le_sum (vv : E3) : ‖vv‖ₑ ^ (4 : ℝ) ≤ 27 * ∑ i, ‖vv i‖ₑ ^ (4 : ℝ) := by
  have h1 : ‖vv‖ₑ ≤ ∑ i, ‖vv i‖ₑ := by
    have := norm_le_sum3 vv
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.norm_eq_abs, ofReal_norm]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 3)) (fun i => ‖vv i‖ₑ)
    (p := 4) (by norm_num)
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The mild representative lies in `L⁴` of time and space. -/
theorem four_of_ae {uu : Fin 3 → ℝ → E3 → ℝ} (hw : PhysWeak uu) {vv : ℝ → E3 → E3} {a : ℝ}
    (hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo a 1 →
      ∀ i, vv p.1 p.2 i = uu i p.1 p.2) :
    ∫⁻ t in Ioo a 1, ∫⁻ x, ‖vv t x‖ₑ ^ (4 : ℝ) < ⊤ := by
  have h1 : ∫⁻ t in Ioo a 1, ∫⁻ x, ‖vv t x‖ₑ ^ (4 : ℝ)
      ≤ ∫⁻ t, 27 * ∑ i, ∫⁻ x, ‖uu i t x‖ₑ ^ (4 : ℝ) := by
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioo a 1) _)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hae), ae_restrict_mem measurableSet_Ioo]
      with t ht hm
    have ms : ∀ i, Measurable fun x => ‖uu i t x‖ₑ ^ (4 : ℝ) := fun i =>
      ((hw.meas i).comp measurable_prodMk_left).enorm.pow_const _
    rw [← lintegral_finset_sum _ fun i _ => ms i, ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ?_
    filter_upwards [ht] with x hx
    refine (four_le_sum _).trans (le_of_eq ?_)
    simp only [hx hm]
  refine h1.trans_lt ?_
  have mt : ∀ i, Measurable fun t => ∫⁻ x, ‖uu i t x‖ₑ ^ (4 : ℝ) := fun i =>
    ((hw.meas i).enorm.pow_const _).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finset_sum _ fun i _ => mt i]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.sum_lt_top.2 fun i _ => hw.four i)

/-- The mild representative tends to zero at infinity, uniformly in time. -/
theorem vanish_of_mild {uu : Fin 3 → ℝ → E3 → ℝ} (hw : PhysWeak uu) {vv : ℝ → E3 → E3} {M1 : ℝ}
    (hM : 0 ≤ M1) (hv : Mild KO (Real.exp (-3)) 1 M1 vv)
    (hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo (Real.exp (-3)) 1 →
      ∀ i, vv p.1 p.2 i = uu i p.1 p.2) {ep : ℝ} (he : 0 < ep) :
    ∃ RR : ℝ, ∀ t ∈ Icc (Real.exp (-2)) (Real.exp (-1)), ∀ x, RR ≤ ‖x‖ → ‖vv t x‖ ≤ ep := by
  have t34 : Real.exp (-3) < Real.exp (-(5 / 2)) := Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨LL, hLL, hsm⟩ := exists_smooth 1 E3 (MM := M1) ker_KO hM t34
  obtain ⟨c1, b1⟩ := hsm 1 vv hv
  have hfin : LL * ENNReal.ofReal M1 ≠ ⊤ := ENNReal.mul_ne_top hLL ENNReal.ofReal_ne_top
  have bd : ∀ p ∈ Ioo (Real.exp (-(5 / 2))) 1 ×ˢ (univ : Set E3),
      ‖iteratedFDeriv ℝ 1 (Function.uncurry vv) p‖ ≤ (LL * ENNReal.ofReal M1).toReal := by
    intro p hp
    have h1 := b1 supN isNorm_sup (ENNReal.ofReal M1) ENNReal.ofReal_ne_top
      (fun t ht => sup_le_of_le (hv.le t ht)) 1 le_rfl p.1 hp.1
    have h2 := (le_iSup (fun x => ‖iteratedFDeriv ℝ 1 (Function.uncurry vv) (p.1, x)‖ₑ) p.2).trans h1
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  refine small_far (ff := Function.uncurry vv) (a := Real.exp (-(5 / 2))) (b := 1) ENNReal.toReal_nonneg
    hv.sm.measurable (fun p q hp hq => lip_of_deriv (by exact_mod_cast c1) bd p q hp hq) ?_
    (Real.exp_lt_exp.2 (by norm_num)) (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)) he
  refine (lintegral_mono_set (Ioo_subset_Ioo_left t34.le)).trans_lt (four_of_ae hw hae)

/-- The similarity field tends to zero at infinity, uniformly in time. -/
theorem vanish_sim {nu per : ℝ} (hn : 0 < nu) (hP : 0 < per) (hP1 : per ≤ 1) {Us vv : ℝ → E3 → E3}
    (hp : ∀ tau, Us (tau + per) = Us tau)
    (hv : ∀ ep > 0, ∃ RR : ℝ, ∀ t ∈ Icc (Real.exp (-2)) (Real.exp (-1)), ∀ x, RR ≤ ‖x‖ → ‖vv t x‖ ≤ ep)
    (hs : ∀ tau ∈ Ioo (-(5 / 2) : ℝ) 0, ∀ y, Us tau y = simOf nu vv (tau, y)) {ep : ℝ} (he : 0 < ep) :
    ∃ RR : ℝ, ∀ tau y, RR ≤ ‖y‖ → ‖Us tau y‖ ≤ ep := by
  have l0 := lam_pos hn 0
  have l2 := lam_pos hn (-2)
  obtain ⟨RR, hR⟩ := hv (ep / (nu * lam nu 0)) (by positivity)
  refine ⟨RR / lam nu (-2), fun tau y hy => ?_⟩
  -- shift the time into the window
  set r := toIcoMod hP (-1 - per) tau
  have hr := toIcoMod_mem_Ico hP (-1 - per) tau
  have er : Us tau = Us r := by
    have h1 : r = tau - toIcoDiv hP (-1 - per) tau * per := by
      simp only [r]; rw [← self_sub_toIcoDiv_zsmul hP (-1 - per) tau, zsmul_eq_mul]
    have h2 := Function.Periodic.int_mul (f := Us) (c := per) hp (toIcoDiv hP (-1 - per) tau) r
    rw [h1, sub_add_cancel] at h2
    rw [h1]; exact h2
  have r1 : -2 ≤ r := by linarith [hr.1]
  have r2 : r ≤ -1 := by linarith [hr.2]
  rw [er, hs r ⟨by linarith, by linarith⟩, simOf, norm_smul]
  have lr := lam_pos hn r
  have mono : ∀ {s t : ℝ}, s ≤ t → lam nu s ≤ lam nu t := fun h => by
    simp only [lam]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [Real.norm_of_nonneg (by positivity)]
  have h3 := hR (Real.exp r) ⟨Real.exp_le_exp.2 r1, Real.exp_le_exp.2 r2⟩ (lam nu r • y) (by
    rw [norm_smul, Real.norm_of_nonneg lr.le]
    rw [div_le_iff₀ l2] at hy
    calc RR ≤ ‖y‖ * lam nu (-2) := hy
      _ ≤ ‖y‖ * lam nu r := mul_le_mul_of_nonneg_left (mono r1) (norm_nonneg _)
      _ = _ := mul_comm _ _)
  calc nu * lam nu r * ‖Function.uncurry vv (Phi nu (r, y))‖
      ≤ nu * lam nu 0 * (ep / (nu * lam nu 0)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mono (by linarith)) hn.le) h3 (norm_nonneg _) (by positivity)
    _ = ep := by field_simp

end NoFeller.Ray
