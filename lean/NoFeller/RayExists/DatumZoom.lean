-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Profile
public import NoFeller.RayExists.DatumLimit
public import NoFeller.RayExists.LiftPair
public import NoFeller.RayExists.DatumSmooth

@[expose] public section

/-!
# The datum in physical variables, its scaling, and the rate of convergence

`dtm e b0` is the field with chart components `b0`, frozen in the age. It is discretely homogeneous, and the lift of
a velocity `b` with `RateC b b0` differs from it by at most `C |y|⁻³`.
-/

namespace NoFeller.Ray.Dat

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A chart pair without age. -/
def NoAge (b0 : Fin 2 → Pt → ℝ) : Prop := ∀ i (x : Pt) (s : ℝ), b0 i (x.1, x.2.1, s) = b0 i x

/-- The field at time zero with the chart components `b0`. -/
noncomputable def dtm (e : ℝ) (b0 : Fin 2 → Pt → ℝ) (x : E3) : E3 := WithLp.toLp 2 fun i => lcp e b0 i (0, x)

variable {e : ℝ} {bb b0 : Fin 2 → Pt → ℝ}

/-- One formula for the three components of a lifted pair. -/
theorem lcp_form (e : ℝ) (i : Fin 3) (p : ℝ × E3) : ∃ (j : Fin 2) (th : ℝ), |th| ≤ 1 ∧
    ∀ bb : Fin 2 → Pt → ℝ, lcp e bb i p = th * (√(chU e p).2.2 * bb j (chU e p)) := by
  rcases fin3_cases i with ⟨k, rfl⟩ | rfl
  · exact ⟨0, er (hz k) p, abs_er_le k p, fun bb => by rw [lcp_hz]; rfl⟩
  · exact ⟨1, 1, by simp, fun bb => by rw [lcp_ax, one_mul]; rfl⟩

theorem cylRad_smul {c : ℝ} (hc : 0 ≤ c) (y : E3) : cylRad (c • y) = c * cylRad y := by
  have : cylRad (c • y) = √(c ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) := by
    simp only [cylRad, PiLp.smul_apply, smul_eq_mul]; congr 1; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]; rfl

/-- The chart point of a dilated point. -/
theorem chU_zoom (he : 0 < e) {tau : ℝ} {y : E3} (hy : cylRad y ≠ 0) : chU e (0, Real.exp (tau / 2) • y)
      = ((chU e (tau, y)).1, (chU e (tau, y)).2.1, Real.exp (-tau) * (chU e (tau, y)).2.2) := by
  have h0 : 0 < cylRad y := cylRad_pos hy
  have hE := Real.exp_pos (tau / 2)
  simp only [chU, cylRad_smul hE.le, PiLp.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    rw [show e * (Real.exp (tau / 2) * cylRad y) = Real.exp (tau / 2) * (e * cylRad y) by ring,
      Real.log_mul hE.ne' (by positivity), Real.log_exp]
    field_simp
    ring
  · simp only; field_simp
  · simp only
    have : Real.exp (-tau) = (Real.exp (tau / 2) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [this, ← mul_inv]; congr 1; ring

theorem lcp_axis (e : ℝ) (bb : Fin 2 → Pt → ℝ) (i : Fin 3) {p : ℝ × E3} (hp : cylRad p.2 = 0) : lcp e bb i p = 0 := by
  obtain ⟨j, th, -, h⟩ := lcp_form e i p
  rw [h bb]; simp [chU, hp]

/-- The zoom of the datum has the same chart components. -/
theorem zoom_dtm (he : 0 < e) (h0 : NoAge b0) (tau : ℝ) (y : E3) (i : Fin 3) :
    zoom (dtm e b0) tau y i = lcp e b0 i (tau, y) := by
  have hE := Real.exp_pos (tau / 2)
  have e0 : zoom (dtm e b0) tau y i = Real.exp (tau / 2) * lcp e b0 i (0, Real.exp (tau / 2) • y) := by
    simp [zoom, dtm]
  rw [e0]
  by_cases hy : cylRad y = 0
  · rw [lcp_axis e b0 i (p := (tau, y)) hy, lcp_axis e b0 i (p := (0, Real.exp (tau / 2) • y)) (by
      change cylRad (Real.exp (tau / 2) • y) = 0
      rw [cylRad_smul hE.le, hy, mul_zero]), mul_zero]
  · have h1 : 0 < cylRad y := cylRad_pos hy
    have hs : √(chU e (0, Real.exp (tau / 2) • y)).2.2 = (Real.exp (tau / 2))⁻¹ * √(chU e (tau, y)).2.2 := by
      rw [chU_zoom he hy, Real.sqrt_mul (Real.exp_pos _).le]
      congr 1
      rw [show Real.exp (-tau) = (Real.exp (tau / 2))⁻¹ ^ 2 by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring, Real.sqrt_sq (by positivity)]
    have hb : ∀ j, b0 j (chU e (0, Real.exp (tau / 2) • y)) = b0 j (chU e (tau, y)) := fun j => by
      rw [chU_zoom he hy]; exact h0 j (chU e (tau, y)) _
    have her : ∀ k : Fin 2, er (hz k) ((0, Real.exp (tau / 2) • y) : ℝ × E3) = er (hz k) ((tau, y) : ℝ × E3) := fun k => by
      simp only [er, cylRad_smul hE.le, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rcases fin3_cases i with ⟨k, rfl⟩ | rfl
    · simp only [lcp_hz, pul, rt, hs, hb, her]
      field_simp
    · simp only [lcp_ax, pul, rt, hs, hb]
      field_simp

/-- Discrete homogeneity of the datum. -/
theorem dtm_homogeneous {nu : ℝ} (he : 0 < e) (h0 : NoAge b0) (hp : ∀ i, ∀ x : Pt, b0 i (x.1 + cell nu, x.2) = b0 i x) (x : E3) :
    dtm e b0 (Real.exp (e * cell nu) • x) = Real.exp (-(e * cell nu)) • dtm e b0 x := by
  ext i
  have h1 := zoom_dtm he h0 (2 * (e * cell nu)) x i
  have e1 : 2 * (e * cell nu) / 2 = e * cell nu := by ring
  have h2 : lcp e b0 i (2 * (e * cell nu), x) = lcp e b0 i (0, x) := by
    have h3 : chU e (2 * (e * cell nu), x) = ((chU e (0, x)).1 + cell nu, (chU e (0, x)).2) := by
      refine Prod.ext ?_ rfl
      simp only [chU]; field_simp; ring
    rcases fin3_cases i with ⟨k, rfl⟩ | rfl
    · simp only [lcp_hz, pul, rt, h3, hp, er]
    · simp only [lcp_ax, pul, rt, h3, hp]
  rw [h2] at h1
  simp only [zoom, e1, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
  rw [Real.exp_neg, show dtm e b0 x i = lcp e b0 i (0, x) from rfl, ← h1]
  have := Real.exp_pos (e * cell nu)
  field_simp

/-- **The rate**, off the axis. -/
theorem lcp_rate (he : 0 < e) (he1 : e ≤ 1) (h : ∀ j, RateC (bb j) (b0 j)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ OffAx, ∀ i,
    ‖p.2‖ ^ 3 * |lcp e bb i p - lcp e b0 i p| ≤ C := by
  choose C c0 hC using h
  refine ⟨4 * (C 0 + C 1) * e⁻¹ ^ 3, by have := c0 0; have := c0 1; positivity, fun p hp i => ?_⟩
  obtain ⟨j, th, h1, h2⟩ := lcp_form e i p
  have hr := cylRad_pos hp
  have hx := chU_age he hp
  have h3 := hC j _ hx
  have h4 : C j ≤ C 0 + C 1 := by
    have := c0 0; have := c0 1
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have h5 : ‖p.2‖ ≤ cylRad p.2 * (1 + |(chU e p).2.1|) := by
    refine (norm_le_cyl p.2).trans ?_
    rw [third_coord he hp]
    have := abs_nonneg (chU e p).2.1
    nlinarith [mul_nonneg (mul_nonneg hr.le this) (sub_nonneg.2 he1)]
  set u := |(chU e p).2.1|
  have u0 : 0 ≤ u := abs_nonneg _
  have h6 : (1 + u) ^ 3 ≤ 4 * (1 + u ^ 3) := by nlinarith [mul_nonneg u0 (sq_nonneg (u - 1)), sq_nonneg (u - 1)]
  rw [h2 bb, h2 b0, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  set dd := |bb j (chU e p) - b0 j (chU e p)|
  have d0 : 0 ≤ dd := abs_nonneg _
  have hsq := sqrt_chU he hp
  have h7 : (chU e p).2.2 = (e * cylRad p.2)⁻¹ ^ 2 := by rw [inv_pow]; rfl
  have hCC : 0 ≤ C 0 + C 1 := add_nonneg (c0 0) (c0 1)
  rw [h7] at h3
  rw [hsq]
  have q0 : 0 < (e * cylRad p.2)⁻¹ := by positivity
  calc _ ≤ (cylRad p.2 * (1 + u)) ^ 3 * (1 * ((e * cylRad p.2)⁻¹ * dd)) := by gcongr
    _ = cylRad p.2 ^ 3 * (e * cylRad p.2)⁻¹ * ((1 + u) ^ 3 * dd) := by ring
    _ ≤ cylRad p.2 ^ 3 * (e * cylRad p.2)⁻¹ * (4 * (1 + u ^ 3) * dd) := by gcongr
    _ = 4 * (cylRad p.2 ^ 3 * (e * cylRad p.2)⁻¹) * ((1 + u ^ 3) * dd) := by ring
    _ ≤ 4 * (cylRad p.2 ^ 3 * (e * cylRad p.2)⁻¹) * ((C 0 + C 1) * (e * cylRad p.2)⁻¹ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by field_simp

/-! ### Smoothness of the datum -/

/-- The components of the datum are in the homogeneous class. -/
theorem lcp_class (he : 0 < e) (h : ∀ j, Dk (b0 j)) (i : Fin 3) : HC e 0 (lcp e b0 i) := by
  have hs : ∀ p : ℝ × E3, √(chU e p).2.2 = e⁻¹ * (cylRad p.2)⁻¹ := fun p => by
    change √((e * cylRad p.2) ^ 2)⁻¹ = _
    rw [Real.sqrt_inv, Real.sqrt_sq (mul_nonneg he.le (cylRad_nonneg3 _)), mul_inv]
  have key : ∀ j, HC e 0 (pul e (rt (b0 j))) := fun j =>
    (HC.base 0 _ ((h j).cmul e⁻¹)).of_eq fun p => by
      simp only [pul, rt, hs]; ring
  rcases fin3_cases i with ⟨k, rfl⟩ | rfl
  · rw [lcp_hz]; exact HC.rad 0 k _ (key 0)
  · rw [lcp_ax]; exact key 1

/-- **The datum of a rapidly decaying chart pair is smooth away from zero.** -/
theorem dtm_smooth (he : 0 < e) (h : ∀ j, Dk (b0 j)) : ContDiffOn ℝ ∞ (dtm e b0) {0}ᶜ := by
  rw [contDiffOn_euclidean]
  exact fun i => contDiffOn_infty.2 fun n => (lcp_class he h i).contDiffOn he n

/-- **The homogeneous bounds of its derivatives.** -/
theorem dtm_bound (he : 0 < e) (h : ∀ j, Dk (b0 j)) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : E3, x ≠ 0 → ‖iteratedFDeriv ℝ n (dtm e b0) x‖ ≤ C * ‖x‖⁻¹ ^ (1 + n) := by
  choose C c0 hC using fun i => (lcp_class he h i).iter_bound he n
  refine ⟨∑ i, ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ue i)‖ * C i,
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (c0 k), fun x hx => ?_⟩
  have ho : {(0 : E3)}ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  have e1 : dtm e b0 = ∑ i, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ue i)) ∘ fun x : E3 => lcp e b0 i (0, x) := by
    funext y
    rw [Finset.sum_apply, vec_sum (dtm e b0 y)]
    exact Finset.sum_congr rfl fun k _ => by simp [dtm]
  have sm : ∀ k, ContDiffAt ℝ n (fun x : E3 => lcp e b0 k (0, x)) x := fun k => ((lcp_class he h k).contDiffOn he n).contDiffAt ho
  rw [e1, iteratedFDeriv_sum_apply fun k _ => (ContinuousLinearMap.contDiff _).contDiffAt.comp x (sm k), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (sm k) le_rfl).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (hC k x hx).trans (le_of_eq ?_)
  rw [zero_add]

/-! ### From similarity variables to time zero -/

/-- From the rate in similarity variables to the convergence at time zero, at one point. -/
theorem phys_of_rate {VV : ℝ → E3 → E3} {A : E3 → E3} {C t : ℝ} {x : E3} (ht : 0 < t)
    (h : ‖VV (Real.log t) ((√t)⁻¹ • x) - zoom A (Real.log t) ((√t)⁻¹ • x)‖ ≤ C * ‖(√t)⁻¹ • x‖ ^ (-3 : ℝ)) :
    ‖(√t)⁻¹ • VV (Real.log t) ((√t)⁻¹ • x) - A x‖ ≤ C * t * ‖x‖ ^ (-3 : ℝ) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h1 : Real.exp (Real.log t / 2) = √t := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]; congr 1; ring
  have h2 : zoom A (Real.log t) ((√t)⁻¹ • x) = √t • A x := by
    rw [zoom, h1, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [h2] at h
  have h3 : (√t)⁻¹ • VV (Real.log t) ((√t)⁻¹ • x) - A x = (√t)⁻¹ • (VV (Real.log t) ((√t)⁻¹ • x) - √t • A x) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [h3, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.2 hs).le).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le, Real.mul_rpow (inv_pos.2 hs).le (norm_nonneg _)]
  have h4 : (√t)⁻¹ ^ (-3 : ℝ) = √t ^ 3 := by
    rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv]; norm_cast
  rw [h4]
  have h5 : √t ^ 2 = t := Real.sq_sqrt ht.le
  calc _ = C * ((√t)⁻¹ * √t) * √t ^ 2 * ‖x‖ ^ (-3 : ℝ) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs.ne', h5, mul_one]

theorem rpow_neg_three (x : E3) : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
  rw [Real.rpow_neg (norm_nonneg _)]; norm_cast

/-- **Uniform convergence at time zero** outside every ball. -/
theorem uniform_of_rate {VV : ℝ → E3 → E3} {A : E3 → E3} {C : ℝ}
    (h : ∀ tau y, y ≠ 0 → ‖VV tau y - zoom A tau y‖ ≤ C * ‖y‖ ^ (-3 : ℝ)) {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn (fun (t : ℝ) x => (√t)⁻¹ • VV (Real.log t) ((√t)⁻¹ • x)) A (𝓝[>] 0) {x | r ≤ ‖x‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro dl hd
  have h1 : Tendsto (fun t : ℝ => |C| * t * (r ^ 3)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => |C| * t * (r ^ 3)⁻¹) (𝓝 0) (𝓝 (|C| * 0 * (r ^ 3)⁻¹)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
    rw [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_lt_const hd, self_mem_nhdsWithin] with t ht ht0 x hx
  have t0 : (0 : ℝ) < t := ht0
  have hx' : r ≤ ‖x‖ := hx
  have nx : x ≠ 0 := norm_pos_iff.1 (hr.trans_le hx')
  have ny : (√t)⁻¹ • x ≠ 0 := smul_ne_zero (inv_pos.2 (Real.sqrt_pos.2 t0)).ne' nx
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((phys_of_rate t0 (h _ _ ny)).trans ?_) ht
  rw [rpow_neg_three]
  gcongr
  exact le_abs_self C

/-- The norm by the components. -/
theorem norm_le_three (v : E3) : ‖v‖ ≤ ∑ i, |v i| := by
  conv_lhs => rw [vec_sum v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  simp [ue]

/-- A bound off the axis extends to the axis by continuity. -/
theorem rate_closure {FF : E3 → E3} (hF : ContinuousOn FF {0}ᶜ) {C : ℝ}
    (h : ∀ y, cylRad y ≠ 0 → ‖FF y‖ ≤ C * ‖y‖ ^ (-3 : ℝ)) : ∀ y, y ≠ 0 → ‖FF y‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
  intro y hy
  by_cases h0 : cylRad y = 0
  · obtain ⟨z0, z1⟩ := zero_on_axis h0
    have hl : Tendsto (fun t : ℝ => y + t • ue 0) (𝓝[>] 0) (𝓝 y) := by
      have : Tendsto (fun t : ℝ => y + t • ue 0) (𝓝 0) (𝓝 (y + (0 : ℝ) • ue 0)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have c1 : ContinuousAt FF y := hF.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    have c2 : ContinuousAt (fun y : E3 => C * ‖y‖ ^ (-3 : ℝ)) y :=
      continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hy)))
    refine le_of_tendsto_of_tendsto (c1.norm.tendsto.comp hl) (c2.tendsto.comp hl) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine h _ fun h1 => ?_
    have h2 := (zero_on_axis h1).1
    have ht0 : (0 : ℝ) < t := ht
    simp [ue, z0] at h2
    exact ht0.ne' h2
  · exact h y h0

end NoFeller.Ray.Dat
