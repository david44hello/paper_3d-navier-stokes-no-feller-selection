-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Young
public import NoFeller.Cut.Heat

@[expose] public section

/-!
# Bounds for the potential, uniform in the radius
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-! ### The cutoff -/

/-- The bounds for the cutoff with radius `R`. -/
theorem cutR_bounds : ∃ K, 0 < K ∧ ∀ R, 0 < R → ∀ x, (∀ i, |dd i (cutR R) x| ≤ K * R⁻¹) ∧
    (∀ i j, |dd i (dd j (cutR R)) x| ≤ K * R⁻¹ ^ 2) ∧ |lap (cutR R) x| ≤ K * R⁻¹ ^ 2 := by
  have h1 : ∀ i, ∃ C, ∀ x, ‖dd i bump x‖ ≤ C := fun i =>
    (cc_bump.dd i).compact.exists_bound_of_continuous (cc_bump.dd i).smooth.continuous
  have h2 : ∀ i j, ∃ C, ∀ x, ‖dd i (dd j bump) x‖ ≤ C := fun i j =>
    ((cc_bump.dd j).dd i).compact.exists_bound_of_continuous ((cc_bump.dd j).dd i).smooth.continuous
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  set K := 1 + ∑ i, |C1 i| + ∑ i, ∑ j, |C2 i j| with hK
  have s1 : 0 ≤ ∑ i, |C1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have s2 : 0 ≤ ∑ i, ∑ j, |C2 i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have b1 : ∀ i, |C1 i| ≤ K := fun i => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C1 i))
      (Finset.mem_univ i)
    linarith
  have b2 : ∀ i j, |C2 i j| ≤ K := fun i j => by
    have h1 := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C2 i j))
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (C2 i j)) (Finset.mem_univ i)
    linarith
  have hK0 : 0 < K := by positivity
  refine ⟨3 * K, by positivity, fun R hR x => ?_⟩
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have e1 : ∀ i, dd i (cutR R) = fun x => R⁻¹ * dd i bump (R⁻¹ • x) := fun i =>
    funext (dd_smul (f := bump) R⁻¹ i)
  have e2 : ∀ i j, dd i (dd j (cutR R)) x = R⁻¹ ^ 2 * dd i (dd j bump) (R⁻¹ • x) := fun i j => by
    have h3 : ContDiff ℝ ∞ fun x : E3 => dd j bump (R⁻¹ • x) :=
      (cc_bump.dd j).smooth.comp (contDiff_const_smul _)
    rw [e1, dd_const_mul h3]
    simp only [dd_smul]; ring
  have p2 : ∀ i j, |dd i (dd j (cutR R)) x| ≤ K * R⁻¹ ^ 2 := fun i j => by
    rw [e2, abs_mul, abs_of_pos (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC2 i j _).trans ((le_abs_self _).trans (b2 i j)))
      (by positivity)
  refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
  · rw [e1, abs_mul, abs_of_pos hRi, mul_comm]
    refine mul_le_mul_of_nonneg_right ((hC1 i _).trans ((le_abs_self _).trans ((b1 i).trans ?_)))
      hRi.le
    linarith
  · refine (p2 i j).trans ?_
    have : 0 ≤ K * R⁻¹ ^ 2 := by positivity
    linarith
  · calc |lap (cutR R) x| ≤ ∑ i, |dd i (dd i (cutR R)) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, K * R⁻¹ ^ 2 := Finset.sum_le_sum fun i _ => p2 i i
      _ = 3 * K * R⁻¹ ^ 2 := by simp; ring

/-! ### The operators on functions of space -/

/-- The average of a field on space. -/
noncomputable def avgs (R : ℝ) (v : Fin 3 → E3 → ℝ) (i : Fin 3) : E3 → ℝ := cvs R (kapI R) (v i)

/-- The potential of a field on space. -/
noncomputable def pots (R : ℝ) (v : Fin 3 → E3 → ℝ) (i j : Fin 3) : E3 → ℝ :=
  pot R (fun i _ => v i) i j 0

theorem pot_eq (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) :
    pot R u i j t = pots R (fun i => u i t) i j := rfl

theorem avg_eq (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i : Fin 3) (t : ℝ) :
    avg R u i t = avgs R (fun i => u i t) i := rfl

/-- The homotopy part. -/
noncomputable def homs (g : Fin 3 → E3 → ℝ) (i j : Fin 3) : E3 → ℝ := hom (fun i _ => g i) i j 0

theorem pots_eq (R : ℝ) (v : Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) :
    pots R v i j x = cvs R (dnk R i) (v j) x - cvs R (dnk R j) (v i) x
      + homs (avgs R v) i j x := rfl

variable {R : ℝ} {v : Fin 3 → E3 → ℝ}

theorem js_space (hv : ∀ i, ContDiff ℝ ∞ (v i)) : ∀ i, JS univ ((fun i _ => v i : Fin 3 → ℝ → E3 → ℝ) i) :=
  fun i => JS.of_space (hv i)

theorem smooth_pots (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (i j : Fin 3) :
    ContDiff ℝ ∞ (pots R v i j) := (js_pot isOpen_univ hR (js_space hv) i j).slice (mem_univ 0)

theorem smooth_avgs (hR : 0 < R) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (i : Fin 3) :
    ContDiff ℝ ∞ (avgs R v i) := (js_avg isOpen_univ hR (js_space hv) i).slice (mem_univ 0)

theorem smooth_cvs {k f : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cvs R k f) := (js_cv isOpen_univ hk (JS.of_space hf)).slice (mem_univ 0)

theorem dd_cvs {k f : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (x : E3) : dd i (cvs R k f) x = cvs R k (dd i f) x :=
  dd_cv isOpen_univ hk (JS.of_space hf) (mem_univ 0) i x

/-- The homotopy is bounded by the supremum on the ball. -/
theorem homs_bound {g : Fin 3 → E3 → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ i, ∀ y, ‖y‖ ≤ R → |g i y| ≤ G) (i j : Fin 3) {x : E3} (hx : ‖x‖ ≤ R) :
    |homs g i j x| ≤ 2 * G * R := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖s * homI (fun i _ => g i) i j 0 x s‖ ≤ 2 * G * R := by
    intro s hs
    have hsx : ‖s • x‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg x, hs.2]
    have hR : 0 ≤ R := (norm_nonneg x).trans hx
    have h2 : ∀ i j, |g i (s • x) * x j| ≤ G * R := fun i j => by
      rw [abs_mul]
      exact mul_le_mul (hg i _ hsx) ((abs_coord_le x j).trans hx) (abs_nonneg _) hG
    have h3 : |homI (fun i _ => g i) i j 0 x s| ≤ 2 * G * R := by
      refine (abs_sub _ _).trans ((add_le_add (h2 i j) (h2 j i)).trans (le_of_eq (by ring)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    calc s * |homI (fun i _ => g i) i j 0 x s| ≤ 1 * (2 * G * R) :=
          mul_le_mul hs.2 h3 (abs_nonneg _) zero_le_one
      _ = 2 * G * R := one_mul _
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp) h1
  simpa [homs, hom] using h4

/-- The gradient of the homotopy. -/
theorem dd_homs_bound {g : Fin 3 → E3 → ℝ} {G G' : ℝ} (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hg : ∀ i, ∀ y, ‖y‖ ≤ R → |g i y| ≤ G)
    (hg' : ∀ i l, ∀ y, ‖y‖ ≤ R → |dd l (g i) y| ≤ G') (i j l : Fin 3) {x : E3} (hx : ‖x‖ ≤ R) :
    |dd l (homs g i j) x| ≤ 2 * (G' * R + G) := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  rw [homs, dd_hom isOpen_univ (js_space hs) (mem_univ 0)]
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖s * dd l (fun x => homI (fun i _ => g i) i j 0 x s) x‖
      ≤ 2 * (G' * R + G) := by
    intro s hs1
    have hsx : ‖s • x‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg hs1.1]
      nlinarith [norm_nonneg x, hs1.2]
    rw [dd_homI (js_space hs) (mem_univ 0)]
    have h2 : ∀ i j, |s * dd l (g i) (s • x) * x j + g i (s • x) * (if l = j then 1 else 0)|
        ≤ G' * R + G := fun i j => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hs1.1]
        have h3 := hg' i l _ hsx
        have h4 := (abs_coord_le x j).trans hx
        calc s * |dd l (g i) (s • x)| * |x j| ≤ 1 * G' * R := by
              gcongr
              exact hs1.2
          _ = G' * R := by ring
      · rw [abs_mul]
        have h3 := hg i _ hsx
        split_ifs <;> simp [h3, hG]
    have h3 := (abs_sub _ _).trans (add_le_add (h2 i j) (h2 j i))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs1.1]
    calc s * _ ≤ 1 * (G' * R + G + (G' * R + G)) := mul_le_mul hs1.2 h3 (abs_nonneg _) zero_le_one
      _ = 2 * (G' * R + G) := by ring
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp) h1
  simpa using h4

/-! ### Fields of size `1/|x|` -/

theorem ball_inv {x : E3} (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    IntegrableOn (fun z => ‖x - z‖⁻¹) (closedBall 0 R) ∧
      ∫ z in closedBall (0 : E3) R, ‖x - z‖⁻¹ ≤ 4 * cN * R ^ 2 := by
  have i1 : Integrable ((closedBall (0 : E3) (2 * R)).indicator fun z => ‖z‖⁻¹) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (intOn_inv_norm (2 * R))
  have i2 := i1.comp_sub_left x
  have e : ∀ z ∈ closedBall (0 : E3) R,
      (closedBall (0 : E3) (2 * R)).indicator (fun z => ‖z‖⁻¹) (x - z) = ‖x - z‖⁻¹ := by
    intro z hz
    refine indicator_of_mem ?_ _
    rw [mem_closedBall_zero_iff] at hz ⊢
    linarith [norm_sub_le x z]
  refine ⟨i2.integrableOn.congr_fun e isClosed_closedBall.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun isClosed_closedBall.measurableSet e]
  refine (setIntegral_le_integral i2 (Eventually.of_forall fun z =>
    indicator_nonneg (fun y _ => by positivity) _)).trans (le_of_eq ?_)
  rw [integral_sub_left_eq_self
    (fun z => (closedBall (0 : E3) (2 * R)).indicator (fun z => ‖z‖⁻¹) z) volume x,
    integral_indicator isClosed_closedBall.measurableSet, integral_inv_norm (by positivity)]
  ring

/-- Convolution of a bounded kernel with a field of size `C/|x|`. -/
theorem cvs_inv {k f : E3 → ℝ} {N C : ℝ} (hR : 0 < R) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hk : ∀ z, |k z| ≤ N) (hf : ∀ y, y ≠ 0 → |f y| ≤ C * ‖y‖⁻¹) {x : E3} (hx : ‖x‖ ≤ R) :
    |∫ z in closedBall 0 R, k z * f (x - z)| ≤ N * C * (4 * cN * R ^ 2) := by
  obtain ⟨i1, h1⟩ := ball_inv hR hx
  have h2 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
    (f := fun z => k z * f (x - z)) (i1.const_mul (N * C)) (by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with z hz
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (hk z) (hf _ (sub_ne_zero.2 hz.symm)) (abs_nonneg _) hN)
  rw [integral_const_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- The average of a field of size `C/|x|` and its gradient. -/
theorem avgs_bound : ∃ K, 0 < K ∧ ∀ {R C : ℝ} {v : Fin 3 → E3 → ℝ}, 0 < R → 0 ≤ C →
    (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i y, y ≠ 0 → |v i y| ≤ C * ‖y‖⁻¹) → ∀ i, ∀ x, ‖x‖ ≤ R →
    |avgs R v i x| ≤ K * C * R⁻¹ ∧ ∀ l, |dd l (avgs R v i) x| ≤ K * C * R⁻¹ ^ 2 := by
  obtain ⟨C2, hC2, h2⟩ := kap_bounds
  obtain ⟨K1, hK1, h1⟩ := kernel_L1
  have hN := cN_nonneg
  refine ⟨(C2 + K1) * (4 * cN) + 1, by positivity, ?_⟩
  intro R C v hR hC hv hs i x hx
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  constructor
  · have h3 := cvs_inv hR (by positivity : 0 ≤ K1 * R⁻¹ ^ 3) hC (h1 R hR).2.2 (hs i) hx
    refine h3.trans ?_
    have e : K1 * R⁻¹ ^ 3 * C * (4 * cN * R ^ 2) = K1 * (4 * cN) * (C * R⁻¹) := by field_simp
    rw [e]
    have p : 0 ≤ C * R⁻¹ := by positivity
    have : 0 ≤ (C2 * (4 * cN) + 1) * (C * R⁻¹) := by positivity
    linarith
  · intro l
    have hk := intOn_kapI hR
    have e0 : dd l (avgs R v i) x = ∫ z in closedBall 0 R, kapI R z * dd l (v i) (x - z) :=
      dd_cvs hk (hv i) l x
    have hF : ContDiff ℝ ∞ fun z => v i (x - z) := (hv i).comp (contDiff_const.sub contDiff_id)
    have step : ∀ T, 0 < T → 1 ≤ R * T →
        |∫ z in closedBall 0 R, kap R T z * dd l (v i) (x - z)|
          ≤ C2 * R⁻¹ ^ 4 * C * (4 * cN * R ^ 2) := by
      intro T hT hRT
      have e1 : ∫ z in closedBall 0 R, kap R T z * dd l (v i) (x - z)
          = ∫ z in closedBall 0 R, dd l (kap R T) z * v i (x - z) := by
        have off : ∀ {k G : E3 → ℝ}, (∀ z, R < ‖z‖ → k z = 0) →
            ∫ z in closedBall 0 R, k z * G z = ∫ z, k z * G z := fun h =>
          setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
            rw [h z (by simpa using hz), zero_mul]
        rw [off (kap_off hR T), off (dd_zero_off (kap_off hR T) l)]
        have h4 := ibp' (cc_kap hR T) hF l
        simp only [dd_sub_left (hv i), mul_neg, integral_neg] at h4
        linarith
      rw [e1]
      exact cvs_inv hR (by positivity) hC (fun z => (h2 R T hR hT hRT z).2.1 l) (hs i) hx
    have lim : Tendsto (fun T => ∫ z in closedBall 0 R, kap R T z * dd l (v i) (x - z)) atTop
        (𝓝 (dd l (avgs R v i) x)) := by
      rw [e0]
      have hc : Continuous fun z => dd l (v i) (x - z) :=
        (smooth_dd (hv i) l).continuous.comp (by fun_prop)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
        hc.continuousOn
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ => C2 * R⁻¹ ^ 3 * |M|) ?_ ?_
        (integrableOn_const (isCompact_closedBall (0 : E3) R).measure_lt_top.ne) ?_
      · exact Eventually.of_forall fun T =>
          ((smooth_kap R T).continuous.mul hc).aestronglyMeasurable
      · filter_upwards [eventually_ok hR] with T hT
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hzK
        rw [norm_mul]
        exact mul_le_mul (h2 R T hR hT.1 hT.2 z).1 ((hM z hzK).trans (le_abs_self M))
          (norm_nonneg _) (by positivity)
      · exact Eventually.of_forall fun z => (tendsto_kap hR z).mul_const _
    refine (le_of_tendsto lim.abs (by
      filter_upwards [eventually_ok hR] with T hT using step T hT.1 hT.2)).trans ?_
    have e : C2 * R⁻¹ ^ 4 * C * (4 * cN * R ^ 2) = C2 * (4 * cN) * (C * R⁻¹ ^ 2) := by field_simp
    rw [e]
    have p : 0 ≤ C * R⁻¹ ^ 2 := by positivity
    have : 0 ≤ (K1 * (4 * cN) + 1) * (C * R⁻¹ ^ 2) := by positivity
    linarith

/-- The potential of a field of size `C/|x|` is bounded in the shell. -/
theorem pots_bound : ∃ K, 0 < K ∧ ∀ {R C : ℝ} {v : Fin 3 → E3 → ℝ}, 0 < R → 0 ≤ C →
    (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i y, y ≠ 0 → |v i y| ≤ C * ‖y‖⁻¹) → ∀ i j, ∀ x, ‖x‖ ≤ R →
    (R / 2 ≤ ‖x‖ → |pots R v i j x| ≤ K * C) ∧
      ∀ l, |dd l (homs (avgs R v) i j) x| ≤ K * C * R⁻¹ := by
  obtain ⟨K1, hK1, h1⟩ := avgs_bound
  obtain ⟨C1, hC1, h2⟩ := dnk_bound
  have hN := cN_nonneg
  have hN2 := cN2_nonneg
  refine ⟨2 * (C1 * (4 * cN2 + 64 * cN)) + 4 * K1, by positivity, ?_⟩
  intro R C v hR hC hv hs i j x hx
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have ha := fun i y hy => h1 hR hC hv hs i y hy
  constructor
  · intro hx2
    have hG : |homs (avgs R v) i j x| ≤ 2 * (K1 * C * R⁻¹) * R :=
      homs_bound (by positivity) (fun i y hy => (ha i y hy).1) i j hx
    have hG' : 2 * (K1 * C * R⁻¹) * R = 2 * K1 * C := by field_simp
    have key : ∀ i j, |cvs R (dnk R i) (v j) x| ≤ C1 * (4 * cN2 + 64 * cN) * C := by
      intro i j
      obtain ⟨i1, b1⟩ := ball_inv hR hx
      have i2 := intOn_inv_sq (r := R)
      have b2 := integral_inv_sq hR
      have h3 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
        (f := fun z => dnk R i z * v j (x - z))
        (((i2.const_mul (4 * R⁻¹)).add (i1.const_mul (16 * R⁻¹ ^ 2))).const_mul (C1 * C)) (by
          filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x),
            ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with z hz hz0
          have h4 := hs j _ (sub_ne_zero.2 hz.symm)
          have h5 := h2 R hR i z
          have p1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
          have p2 : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.symm)
          rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
          have h6 : ‖z‖⁻¹ ^ 2 * ‖x - z‖⁻¹ ≤ 4 * R⁻¹ * ‖z‖⁻¹ ^ 2 + 16 * R⁻¹ ^ 2 * ‖x - z‖⁻¹ := by
            rcases le_total ‖z‖ (R / 4) with h | h
            · have h7 : R / 4 ≤ ‖x - z‖ := by
                have := norm_sub_norm_le x z; linarith
              have h8 : ‖x - z‖⁻¹ ≤ 4 * R⁻¹ := by
                have := inv_anti₀ (by positivity) h7
                rwa [inv_div, div_eq_mul_inv] at this
              have h9 : 0 ≤ 16 * R⁻¹ ^ 2 * ‖x - z‖⁻¹ := by positivity
              calc ‖z‖⁻¹ ^ 2 * ‖x - z‖⁻¹ ≤ ‖z‖⁻¹ ^ 2 * (4 * R⁻¹) := by gcongr
                _ ≤ _ := by linarith
            · have h8 : ‖z‖⁻¹ ≤ 4 * R⁻¹ := by
                have := inv_anti₀ (by positivity) h
                rwa [inv_div, div_eq_mul_inv] at this
              have h9 : 0 ≤ 4 * R⁻¹ * ‖z‖⁻¹ ^ 2 := by positivity
              calc ‖z‖⁻¹ ^ 2 * ‖x - z‖⁻¹ ≤ (4 * R⁻¹) ^ 2 * ‖x - z‖⁻¹ := by gcongr
                _ = 16 * R⁻¹ ^ 2 * ‖x - z‖⁻¹ := by ring
                _ ≤ _ := by linarith
          calc |dnk R i z| * |v j (x - z)| ≤ (C1 * ‖z‖⁻¹ ^ 2) * (C * ‖x - z‖⁻¹) :=
                mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
            _ = C1 * C * (‖z‖⁻¹ ^ 2 * ‖x - z‖⁻¹) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity))
      rw [integral_const_mul] at h3
      simp only [Pi.add_apply] at h3
      rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
        b2] at h3
      refine h3.trans ?_
      calc C1 * C * (4 * R⁻¹ * (cN2 * R) + 16 * R⁻¹ ^ 2 * ∫ z in closedBall 0 R, ‖x - z‖⁻¹)
          ≤ C1 * C * (4 * R⁻¹ * (cN2 * R) + 16 * R⁻¹ ^ 2 * (4 * cN * R ^ 2)) := by gcongr
        _ = C1 * (4 * cN2 + 64 * cN) * C := by field_simp; ring
    rw [pots_eq]
    calc |cvs R (dnk R i) (v j) x - cvs R (dnk R j) (v i) x + homs (avgs R v) i j x|
        ≤ |cvs R (dnk R i) (v j) x| + |cvs R (dnk R j) (v i) x| + |homs (avgs R v) i j x| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ C1 * (4 * cN2 + 64 * cN) * C + C1 * (4 * cN2 + 64 * cN) * C + 2 * K1 * C := by
          rw [← hG']; exact add_le_add (add_le_add (key i j) (key j i)) hG
      _ ≤ _ := by
          have : 0 ≤ K1 * C := by positivity
          linarith
  · intro l
    have h3 := dd_homs_bound (R := R) (g := avgs R v) (G := K1 * C * R⁻¹) (G' := K1 * C * R⁻¹ ^ 2)
      (by positivity) (by positivity) (smooth_avgs hR hv) (fun i y hy => (ha i y hy).1)
      (fun i l y hy => (ha i y hy).2 l) i j l hx
    refine h3.trans ?_
    have e : 2 * (K1 * C * R⁻¹ ^ 2 * R + K1 * C * R⁻¹) = 4 * K1 * (C * R⁻¹) := by field_simp; ring
    rw [e]
    have : 0 ≤ 2 * (C1 * (4 * cN2 + 64 * cN)) * (C * R⁻¹) := by positivity
    linarith

end NoFeller.Cut
