-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.PotBound

@[expose] public section

/-!
# The localized field on space

`Vs R v` equals `v` for `|x| < R/2`, is zero for `|x| > R`, and is solenoidal if `v` is.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-! ### Tools -/

theorem eL_mul {m F : E3 → ℝ} (hm : Continuous m) {c N : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x, |m x| ≤ c) (h : eLpNorm F 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm (fun x => m x * F x) 2 volume ≤ ENNReal.ofReal (c * N) := by
  rw [ENNReal.ofReal_mul hc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.aestronglyMeasurable.mul
    (memLp_of_le h).aestronglyMeasurable) (Eventually.of_forall fun x => ?_) 2).trans
    (mul_le_mul_right h _)
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

theorem eL_ball {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (hf : AEStronglyMeasurable f volume) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hb : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ c) (hoff : ∀ x, R < ‖x‖ → f x = 0) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (c * √(R ^ 3 * vB)) := by
  have hv := vB_nonneg
  refine eLpNorm_of_lintegral hf (by positivity) ?_
  have h1 : ∀ x, ‖f x‖ₑ ^ 2 ≤ (closedBall (0 : E3) R).indicator (fun _ => ENNReal.ofReal (c ^ 2)) x := by
    intro x
    rcases le_or_gt ‖x‖ R with hx | hx
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx), ← ofReal_norm, ← ENNReal.ofReal_pow
        (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2)
    · rw [hoff x hx]; simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator isClosed_closedBall.measurableSet, lintegral_const,
    Measure.restrict_apply_univ, mul_pow, Real.sq_sqrt (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [show R ^ 3 * vB = (volume : Measure E3).real (closedBall 0 R) from
    (volume_closedBall R hR).symm, Measure.real, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem eL_sum {F : Fin 3 → E3 → ℝ} {N : ℝ}
    (h : ∀ j, eLpNorm (F j) 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm (fun x => ∑ j, F j x) 2 volume ≤ ENNReal.ofReal (3 * N) := by
  have e : (fun x => ∑ j, F j x) = ∑ j, F j := by funext x; simp
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by norm_num)]
  simp

theorem eL_le {F : Type*} [NormedAddCommGroup F] {f : E3 → F} {M N : ℝ}
    (h : eLpNorm f 2 volume ≤ ENNReal.ofReal M) (hMN : M ≤ N) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal N := h.trans (ENNReal.ofReal_le_ofReal hMN)

theorem sqrt_vol {R : ℝ} (hR : 0 < R) : √(R ^ 3 * vB) = R * √R * √vB := by
  rw [Real.sqrt_mul (by positivity), show R ^ 3 = R ^ 2 * R by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hR.le]

/-! ### The field -/

/-- The localized field. -/
noncomputable def Vs (R : ℝ) (v : Fin 3 → E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  cutR R x * v i x + ∑ j, dd j (cutR R) x * pots R v i j x

variable {R : ℝ} {v w : Fin 3 → E3 → ℝ}

theorem smooth_Vs (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (i : Fin 3) :
    ContDiff ℝ ∞ (Vs R v i) :=
  ((smooth_cutR R).mul (hv i)).add (ContDiff.sum fun j _ =>
    (smooth_dd (smooth_cutR R) j).mul (smooth_pots hR hv i j))

theorem Vs_off (hR : 0 < R) (v : Fin 3 → E3 → ℝ) (i : Fin 3) : ∀ x, R < ‖x‖ → Vs R v i x = 0 :=
  fun x hx => by
    rw [Vs, cutR_off hR x hx]
    simp [dd_zero_off (cutR_off hR) _ x hx]

theorem cc_Vs (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (i : Fin 3) : Cc (Vs R v i) :=
  ⟨smooth_Vs hR hv i, compact_of_ball (Vs_off hR v i)⟩

theorem Vs_core (hR : 0 < R) (v : Fin 3 → E3 → ℝ) (i : Fin 3) {x : E3} (hx : ‖x‖ < R / 2) :
    Vs R v i x = v i x := by
  rw [Vs, cutR_in hR x hx]
  simp [dd_zero_in (cutR_in hR) _ x hx]

theorem div_pots (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hd : ∀ x, ∑ i, dd i (v i) x = 0)
    (i : Fin 3) (x : E3) : ∑ j, dd j (pots R v i j) x = v i x :=
  div_pot isOpen_univ hR (js_space hv) (mem_univ 0) hd i x

/-- The field as a divergence of an antisymmetric tensor. -/
theorem Vs_eq (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hd : ∀ x, ∑ i, dd i (v i) x = 0)
    (i : Fin 3) (x : E3) : Vs R v i x = ∑ j, dd j (fun x => cutR R x * pots R v i j x) x := by
  have e : ∀ j, dd j (fun x => cutR R x * pots R v i j x) x
      = dd j (cutR R) x * pots R v i j x + cutR R x * dd j (pots R v i j) x := fun j =>
    congrFun (dd_mul (smooth_cutR R) (smooth_pots hR hv i j) j) x
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, div_pots hR hv hd]
  rw [Vs]; ring

theorem pots_anti (R : ℝ) (v : Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) :
    pots R v i j x = -pots R v j i x := pot_anti R _ i j 0 x

/-- The localized field is solenoidal. -/
theorem Vs_div (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hd : ∀ x, ∑ i, dd i (v i) x = 0)
    (x : E3) : ∑ i, dd i (Vs R v i) x = 0 := by
  have hs : ∀ i j, ContDiff ℝ ∞ fun x => cutR R x * pots R v i j x := fun i j =>
    (smooth_cutR R).mul (smooth_pots hR hv i j)
  have e : ∀ i, Vs R v i = fun x => ∑ j, dd j (fun x => cutR R x * pots R v i j x) x := fun i =>
    funext (Vs_eq hR hv hd i)
  have e2 : ∀ i, dd i (Vs R v i) x = ∑ j, dd i (dd j fun x => cutR R x * pots R v i j x) x :=
    fun i => by rw [e i]; exact congrFun (dd_sum _ (fun j => smooth_dd (hs i j) j) i) x
  simp only [e2]
  have e3 : ∀ i j, dd i (dd j fun x => cutR R x * pots R v i j x) x
      = -dd j (dd i fun x => cutR R x * pots R v j i x) x := by
    intro i j
    have h1 : (fun x => cutR R x * pots R v i j x) = fun x => -(cutR R x * pots R v j i x) := by
      funext x; rw [pots_anti]; ring
    rw [h1, dd_neg, dd_neg, dd_comm (hs j i)]
  have h2 : ∑ i, ∑ j, dd i (dd j fun x => cutR R x * pots R v i j x) x
      = -∑ i, ∑ j, dd i (dd j fun x => cutR R x * pots R v i j x) x := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => e3 i j
  linarith

/-! ### Linearity -/

theorem pots_lin (hR : 0 < R) (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i)) (c : ℝ)
    (i j : Fin 3) (x : E3) :
    pots R (fun i x => v i x + c * w i x) i j x = pots R v i j x + c * pots R w i j x := by
  have key : ∀ {k f g : E3 → ℝ}, IntegrableOn k (closedBall 0 R) → Continuous f → Continuous g →
      ∀ x, cvs R k (fun x => f x + c * g x) x = cvs R k f x + c * cvs R k g x := by
    intro k f g hk hf hg x
    simp only [cvs]
    rw [← integral_const_mul, ← integral_add (int_cvs hk hf x) ((int_cvs hk hg x).const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have h1 := fun i => intOn_dnk hR i
  have h2 := intOn_kapI hR
  have h3 : ∀ i y, avgs R (fun i x => v i x + c * w i x) i y = avgs R v i y + c * avgs R w i y :=
    fun i y => key h2 (hv i) (hw i) y
  have hc : ∀ {u : Fin 3 → E3 → ℝ}, (∀ i, Continuous (u i)) → ∀ i j,
      IntegrableOn (fun s : ℝ => s * (avgs R u i (s • x) * x j - avgs R u j (s • x) * x i))
        (Icc 0 1) := by
    intro u hu i j
    refine Continuous.integrableOn_Icc ?_
    have h4 : ∀ i, Continuous (avgs R u i) := fun i => by
      have h5 : Continuous fun y => ∫ z in closedBall (0 : E3) R, kapI R z * u i (y - z) := by
        obtain ⟨C, hC, hk⟩ := kapI_bound
        have h6 := continuous_iff_continuousAt.2 fun y₀ => by
          have hcpt := (isCompact_closedBall y₀ (1 + R)).exists_bound_of_continuousOn
            (hu i).continuousOn
          obtain ⟨M, hM⟩ := hcpt
          refine continuousAt_of_dominated (μ := volume.restrict (closedBall (0 : E3) R))
            (F := fun y z => kapI R z * u i (y - z)) (x₀ := y₀)
            (bound := fun _ => C * R⁻¹ ^ 3 * |M|)
            (Eventually.of_forall fun y => ((measurable_kapI R).mul
              ((hu i).measurable.comp (by fun_prop))).aestronglyMeasurable) ?_
            (integrableOn_const (isCompact_closedBall (0 : E3) R).measure_lt_top.ne)
            (Eventually.of_forall fun z => by
              exact (continuous_const.mul ((hu i).comp (by fun_prop))).continuousAt)
          filter_upwards [ball_mem_nhds y₀ one_pos] with y hy
          filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
          rw [norm_mul]
          refine mul_le_mul (hk R hR z) ((hM _ ?_).trans (le_abs_self M)) (norm_nonneg _)
            (by positivity)
          rw [mem_closedBall, dist_eq_norm]
          rw [mem_ball, dist_eq_norm] at hy
          rw [mem_closedBall_zero_iff] at hz
          have := norm_sub_le (y - y₀) z
          rw [show y - z - y₀ = y - y₀ - z by abel]; linarith
        exact h6
      exact h5
    have h7 := h4 i; have h8 := h4 j
    fun_prop
  have h4 : homs (avgs R fun i x => v i x + c * w i x) i j x
      = homs (avgs R v) i j x + c * homs (avgs R w) i j x := by
    simp only [homs, hom, homI, h3]
    rw [← integral_const_mul, ← integral_add (hc hv i j) ((hc hw i j).const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  rw [pots_eq, pots_eq, pots_eq, key (h1 i) (hv j) (hw j), key (h1 j) (hv i) (hw i), h4]
  ring

theorem Vs_lin (hR : 0 < R) (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i)) (c : ℝ)
    (i : Fin 3) (x : E3) :
    Vs R (fun i x => v i x + c * w i x) i x = Vs R v i x + c * Vs R w i x := by
  simp only [Vs, pots_lin hR hv hw]
  have h1 : ∀ j, dd j (cutR R) x * (pots R v i j x + c * pots R w i j x)
      = dd j (cutR R) x * pots R v i j x + c * (dd j (cutR R) x * pots R w i j x) := fun j => by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ### Bounds -/

/-- The localization is bounded in `L²`, uniformly in the radius. -/
theorem Vs_L2 : ∃ K, 0 < K ∧ ∀ {R N : ℝ} {v : Fin 3 → E3 → ℝ}, 0 < R → 0 ≤ N →
    (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i, eLpNorm (v i) 2 volume ≤ ENNReal.ofReal N) →
    ∀ i, eLpNorm (Vs R v i) 2 volume ≤ ENNReal.ofReal (K * N) := by
  obtain ⟨K1, hK1, h1⟩ := cutR_bounds
  obtain ⟨K2, hK2, h2⟩ := kernel_L1
  have hv := vB_nonneg
  refine ⟨1 + 3 * (K1 * K2 + K1 * K2 + 2 * K1 * K2 * vB), by positivity, ?_⟩
  intro R N v hR hN hvs hL i
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hvc : ∀ i, Continuous (v i) := fun i => (hvs i).continuous
  have hcd : ∀ j, Continuous (dd j (cutR R)) := fun j => (smooth_dd (smooth_cutR R) j).continuous
  have a1 : eLpNorm (fun x => cutR R x * v i x) 2 volume ≤ ENNReal.ofReal (1 * N) :=
    eL_mul (smooth_cutR R).continuous zero_le_one (fun x => by
      rw [abs_of_nonneg (cutR_nonneg R x)]; exact cutR_le_one R x) (hL i)
  have a2 : ∀ j k, eLpNorm (fun x => dd j (cutR R) x * cvs R (dnk R k) (v i) x) 2 volume
      ≤ ENNReal.ofReal (K1 * K2 * N) := fun j k =>
    eL_le (eL_mul (hcd j) (by positivity) (fun x => (h1 R hR x).1 j)
      (young (measurable_dnk R k) (intOn_dnk hR k) (hvc i) hN ((h2 R hR).1 k) (hL i)))
      (le_of_eq (by field_simp))
  have a2' : ∀ j k l, eLpNorm (fun x => dd j (cutR R) x * cvs R (dnk R k) (v l) x) 2 volume
      ≤ ENNReal.ofReal (K1 * K2 * N) := fun j k l =>
    eL_le (eL_mul (hcd j) (by positivity) (fun x => (h1 R hR x).1 j)
      (young (measurable_dnk R k) (intOn_dnk hR k) (hvc l) hN ((h2 R hR).1 k) (hL l)))
      (le_of_eq (by field_simp))
  have a3 : ∀ j, eLpNorm (fun x => dd j (cutR R) x * homs (avgs R v) i j x) 2 volume
      ≤ ENNReal.ofReal (2 * K1 * K2 * vB * N) := by
    intro j
    set G := K2 * R⁻¹ ^ 3 * (N * √(R ^ 3 * vB)) with hG
    have hG0 : 0 ≤ G := by positivity
    have hsm : ContDiff ℝ ∞ (homs (avgs R v) i j) :=
      (js_hom isOpen_univ (js_space (smooth_avgs hR hvs)) i j).slice (mem_univ 0)
    have b1 := eL_ball (R := R) (c := K1 * R⁻¹ * (2 * G * R))
      ((hcd j).mul hsm.continuous).aestronglyMeasurable hR.le (by positivity) (fun x hx => by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((h1 R hR x).1 j) (homs_bound hG0 (fun i y _ =>
          avg_sup_L2 hK2 hR (h2 R hR).2.2 (hvc i) hN (hL i) y) i j hx) (abs_nonneg _)
          (by positivity)) (fun x hx => by
        rw [Pi.mul_apply, dd_zero_off (cutR_off hR) j x hx, zero_mul])
    refine eL_le b1 (le_of_eq ?_)
    rw [hG]
    have e : √(R ^ 3 * vB) * √(R ^ 3 * vB) = R ^ 3 * vB := Real.mul_self_sqrt (by positivity)
    calc K1 * R⁻¹ * (2 * (K2 * R⁻¹ ^ 3 * (N * √(R ^ 3 * vB))) * R) * √(R ^ 3 * vB)
        = K1 * R⁻¹ * (2 * (K2 * R⁻¹ ^ 3 * N) * R) * (√(R ^ 3 * vB) * √(R ^ 3 * vB)) := by ring
      _ = 2 * K1 * K2 * vB * N := by rw [e]; field_simp
  have a4 : ∀ j, eLpNorm (fun x => dd j (cutR R) x * pots R v i j x) 2 volume
      ≤ ENNReal.ofReal ((K1 * K2 + K1 * K2 + 2 * K1 * K2 * vB) * N) := by
    intro j
    have p := eLpNorm_add_ofReal (μ := (volume : Measure E3)) (by positivity) (by positivity)
      (eLpNorm_sub_ofReal (by positivity) (by positivity) (a2' j i j) (a2' j j i)) (a3 j)
    refine le_trans (le_of_eq ?_) (eL_le p (le_of_eq (by ring)))
    congr 1; funext x; rw [pots_eq]; ring
  have a5 := eLpNorm_add_ofReal (μ := (volume : Measure E3)) (by positivity) (by positivity) a1
    (eL_sum a4)
  exact eL_le a5 (le_of_eq (by ring))

/-- The gradient of the localized field. -/
theorem Vs_grad : ∃ K, 0 < K ∧ ∀ {R N C : ℝ} {v : Fin 3 → E3 → ℝ}, 0 < R → 0 ≤ N → 0 ≤ C →
    (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i y, y ≠ 0 → |v i y| ≤ C * ‖y‖⁻¹) →
    (∀ i l, eLpNorm (dd l (v i)) 2 volume ≤ ENNReal.ofReal N) →
    ∀ i l, eLpNorm (dd l (Vs R v i)) 2 volume ≤ ENNReal.ofReal (K * (N + C * (√R)⁻¹)) := by
  obtain ⟨K1, hK1, h1⟩ := cutR_bounds
  obtain ⟨K2, hK2, h2⟩ := kernel_L1
  obtain ⟨K3, hK3, h3⟩ := pots_bound
  have hv := vB_nonneg
  refine ⟨1 + 2 * K1 * √vB + 3 * (K1 * K3 * √vB + 2 * K1 * K2 + K1 * K3 * √vB), by positivity, ?_⟩
  intro R N C v hR hN hC hvs hs hL i l
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  have hvc : ∀ i, Continuous (v i) := fun i => (hvs i).continuous
  have sc := smooth_cutR R
  have hcd : ∀ j, Continuous (dd j (cutR R)) := fun j => (smooth_dd sc j).continuous
  have vol : ∀ c : ℝ, c * R⁻¹ ^ 2 * √(R ^ 3 * vB) = c * √vB * (√R)⁻¹ := fun c => by
    rw [sqrt_vol hR]
    have : R = √R * √R := (Real.mul_self_sqrt hR.le).symm
    field_simp
    rw [Real.sq_sqrt hR.le]
  -- the five kinds of terms
  have a1 : eLpNorm (fun x => cutR R x * dd l (v i) x) 2 volume ≤ ENNReal.ofReal (1 * N) :=
    eL_mul sc.continuous zero_le_one (fun x => by
      rw [abs_of_nonneg (cutR_nonneg R x)]; exact cutR_le_one R x) (hL i l)
  have a2 : eLpNorm (fun x => dd l (cutR R) x * v i x) 2 volume
      ≤ ENNReal.ofReal (2 * K1 * √vB * (C * (√R)⁻¹)) := by
    have b1 := eL_ball (R := R) (c := (2 * K1 * C) * R⁻¹ ^ 2)
      ((hcd l).mul (hvc i)).aestronglyMeasurable hR.le (by positivity) (fun x hx => by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        rcases lt_or_ge ‖x‖ (R / 2) with hx2 | hx2
        · rw [dd_zero_in (cutR_in hR) l x hx2, abs_zero, zero_mul]; positivity
        · have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
          have h4 : ‖x‖⁻¹ ≤ 2 * R⁻¹ := by
            have := inv_anti₀ (by positivity) hx2
            rwa [inv_div, div_eq_mul_inv] at this
          calc |dd l (cutR R) x| * |v i x| ≤ (K1 * R⁻¹) * (C * (2 * R⁻¹)) := by
                refine mul_le_mul ((h1 R hR x).1 l) ((hs i x hx0).trans ?_) (abs_nonneg _)
                  (by positivity)
                gcongr
            _ = 2 * K1 * C * R⁻¹ ^ 2 := by ring) (fun x hx => by
        rw [Pi.mul_apply, dd_zero_off (cutR_off hR) l x hx, zero_mul])
    exact eL_le b1 (le_of_eq (by rw [vol]; ring))
  have a3 : ∀ j, eLpNorm (fun x => dd l (dd j (cutR R)) x * pots R v i j x) 2 volume
      ≤ ENNReal.ofReal (K1 * K3 * √vB * (C * (√R)⁻¹)) := by
    intro j
    have b1 := eL_ball (R := R) (c := (K1 * K3 * C) * R⁻¹ ^ 2)
      ((smooth_dd (smooth_dd sc j) l).continuous.mul
        (smooth_pots hR hvs i j).continuous).aestronglyMeasurable hR.le (by positivity)
      (fun x hx => by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        rcases lt_or_ge ‖x‖ (R / 2) with hx2 | hx2
        · rw [dd_zero_in (dd_zero_in (cutR_in hR) j) l x hx2, abs_zero, zero_mul]; positivity
        · calc |dd l (dd j (cutR R)) x| * |pots R v i j x| ≤ (K1 * R⁻¹ ^ 2) * (K3 * C) :=
                mul_le_mul ((h1 R hR x).2.1 l j) ((h3 hR hC hvs hs i j x hx).1 hx2) (abs_nonneg _)
                  (by positivity)
            _ = K1 * K3 * C * R⁻¹ ^ 2 := by ring) (fun x hx => by
        rw [Pi.mul_apply, dd_zero_off (dd_zero_off (cutR_off hR) j) l x hx, zero_mul])
    exact eL_le b1 (le_of_eq (by rw [vol]; ring))
  have a4 : ∀ j k m, eLpNorm (fun x => dd j (cutR R) x * dd l (cvs R (dnk R k) (v m)) x) 2 volume
      ≤ ENNReal.ofReal (K1 * K2 * N) := by
    intro j k m
    have e : dd l (cvs R (dnk R k) (v m)) = cvs R (dnk R k) (dd l (v m)) :=
      funext (dd_cvs (intOn_dnk hR k) (hvs m) l)
    rw [e]
    exact eL_le (eL_mul (hcd j) (by positivity) (fun x => (h1 R hR x).1 j)
      (young (measurable_dnk R k) (intOn_dnk hR k) (smooth_dd (hvs m) l).continuous hN
        ((h2 R hR).1 k) (hL m l))) (le_of_eq (by field_simp))
  have hsm : ∀ j, ContDiff ℝ ∞ (homs (avgs R v) i j) := fun j =>
    (js_hom isOpen_univ (js_space (smooth_avgs hR hvs)) i j).slice (mem_univ 0)
  have a5 : ∀ j, eLpNorm (fun x => dd j (cutR R) x * dd l (homs (avgs R v) i j) x) 2 volume
      ≤ ENNReal.ofReal (K1 * K3 * √vB * (C * (√R)⁻¹)) := by
    intro j
    have b1 := eL_ball (R := R) (c := (K1 * K3 * C) * R⁻¹ ^ 2)
      ((hcd j).mul (smooth_dd (hsm j) l).continuous).aestronglyMeasurable hR.le (by positivity)
      (fun x hx => by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        calc |dd j (cutR R) x| * |dd l (homs (avgs R v) i j) x|
            ≤ (K1 * R⁻¹) * (K3 * C * R⁻¹) :=
              mul_le_mul ((h1 R hR x).1 j) ((h3 hR hC hvs hs i j x hx).2 l) (abs_nonneg _)
                (by positivity)
          _ = K1 * K3 * C * R⁻¹ ^ 2 := by ring) (fun x hx => by
        rw [Pi.mul_apply, dd_zero_off (cutR_off hR) j x hx, zero_mul])
    exact eL_le b1 (le_of_eq (by rw [vol]; ring))
  -- the sum
  have hcv : ∀ k m, ContDiff ℝ ∞ (cvs R (dnk R k) (v m)) := fun k m =>
    smooth_cvs (intOn_dnk hR k) (hvs m)
  have e1 : ∀ j x, dd l (pots R v i j) x = dd l (cvs R (dnk R i) (v j)) x
      - dd l (cvs R (dnk R j) (v i)) x + dd l (homs (avgs R v) i j) x := by
    intro j x
    have h4 : pots R v i j = fun x => (cvs R (dnk R i) (v j) x - cvs R (dnk R j) (v i) x)
      + homs (avgs R v) i j x := rfl
    rw [h4, dd_add ((hcv i j).sub (hcv j i)) (hsm j), dd_sub (hcv i j) (hcv j i)]
  have e2 : dd l (Vs R v i) = fun x => (cutR R x * dd l (v i) x + dd l (cutR R) x * v i x)
      + ∑ j, ((dd l (dd j (cutR R)) x * pots R v i j x
        + (dd j (cutR R) x * dd l (cvs R (dnk R i) (v j)) x
          - dd j (cutR R) x * dd l (cvs R (dnk R j) (v i)) x))
        + dd j (cutR R) x * dd l (homs (avgs R v) i j) x) := by
    funext x
    have h4 : Vs R v i = fun x => cutR R x * v i x + ∑ j, dd j (cutR R) x * pots R v i j x := rfl
    have s1 : ∀ j, ContDiff ℝ ∞ fun x => dd j (cutR R) x * pots R v i j x := fun j =>
      (smooth_dd sc j).mul (smooth_pots hR hvs i j)
    rw [h4, dd_add (sc.mul (hvs i)) (ContDiff.sum fun j _ => s1 j), dd_mul sc (hvs i),
      dd_sum _ s1]
    simp only [dd_mul (smooth_dd sc _) (smooth_pots hR hvs i _), e1]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2]
  have p0 : 0 ≤ C * (√R)⁻¹ := by positivity
  have t1 := eLpNorm_add_ofReal (μ := (volume : Measure E3)) (by positivity) (by positivity) a1 a2
  have t2 := fun j => eLpNorm_add_ofReal (μ := (volume : Measure E3)) (by positivity)
    (by positivity) (eLpNorm_add_ofReal (by positivity) (by positivity) (a3 j)
      (eLpNorm_sub_ofReal (by positivity) (by positivity) (a4 j i j) (a4 j j i))) (a5 j)
  have t3 := eLpNorm_add_ofReal (μ := (volume : Measure E3)) (by positivity) (by positivity) t1
    (eL_sum t2)
  refine eL_le t3 ?_
  have q1 : 0 ≤ (2 * K1 * √vB + 3 * (K1 * K3 * √vB + K1 * K3 * √vB)) * N := by positivity
  have q2 : 0 ≤ (1 + 3 * (2 * K1 * K2)) * (C * (√R)⁻¹) := by positivity
  nlinarith

/-- The size of the localized field. -/
theorem Vs_size : ∃ K, 0 < K ∧ ∀ {R C : ℝ} {v : Fin 3 → E3 → ℝ}, 0 < R → 0 ≤ C →
    (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i y, y ≠ 0 → |v i y| ≤ C * ‖y‖⁻¹) → ∀ i x,
    |Vs R v i x| ≤ |v i x| + K * C * R⁻¹ ∧ (x ≠ 0 → |Vs R v i x| ≤ K * C * ‖x‖⁻¹) := by
  obtain ⟨K1, hK1, h1⟩ := cutR_bounds
  obtain ⟨K3, hK3, h3⟩ := pots_bound
  refine ⟨1 + 3 * (K1 * K3), by positivity, ?_⟩
  intro R C v hR hC hvs hs i x
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  rcases lt_or_ge R ‖x‖ with hx | hx
  · rw [Vs_off hR v i x hx, abs_zero]
    exact ⟨by positivity, fun _ => by positivity⟩
  have key : ∀ j, |dd j (cutR R) x * pots R v i j x| ≤ K1 * K3 * (C * R⁻¹) := by
    intro j
    rw [abs_mul]
    rcases lt_or_ge ‖x‖ (R / 2) with hx2 | hx2
    · rw [dd_zero_in (cutR_in hR) j x hx2, abs_zero, zero_mul]; positivity
    · calc |dd j (cutR R) x| * |pots R v i j x| ≤ (K1 * R⁻¹) * (K3 * C) :=
            mul_le_mul ((h1 R hR x).1 j) ((h3 hR hC hvs hs i j x hx).1 hx2) (abs_nonneg _)
              (by positivity)
        _ = K1 * K3 * (C * R⁻¹) := by ring
  have sum1 : |∑ j, dd j (cutR R) x * pots R v i j x| ≤ 3 * (K1 * K3) * (C * R⁻¹) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => key j).trans
      (le_of_eq ?_))
    simp; ring
  have c1 : |cutR R x * v i x| ≤ |v i x| := by
    rw [abs_mul, abs_of_nonneg (cutR_nonneg R x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cutR_le_one R x)
  have p : 0 ≤ C * R⁻¹ := by positivity
  have t : |Vs R v i x| ≤ |v i x| + 3 * (K1 * K3) * (C * R⁻¹) :=
    (abs_add_le _ _).trans (add_le_add c1 sum1)
  refine ⟨t.trans (by nlinarith), fun hx0 => t.trans ?_⟩
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h4 : R⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hx' hx
  have h5 := hs i x hx0
  have h6 : 3 * (K1 * K3) * (C * R⁻¹) ≤ 3 * (K1 * K3) * (C * ‖x‖⁻¹) := by gcongr
  calc |v i x| + 3 * (K1 * K3) * (C * R⁻¹) ≤ C * ‖x‖⁻¹ + 3 * (K1 * K3) * (C * ‖x‖⁻¹) :=
        add_le_add h5 h6
    _ = (1 + 3 * (K1 * K3)) * C * ‖x‖⁻¹ := by ring

end NoFeller.Cut
