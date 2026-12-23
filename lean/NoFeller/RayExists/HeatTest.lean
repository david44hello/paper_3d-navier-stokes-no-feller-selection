-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.KernelTest

@[expose] public section

/-!
# The heat flow of a test function in space and time

`∫_0^{S-r} e^{aΔ} ((∂_t + Δ) θ)(r + a) da = -θ(r)` for a test `θ` that vanishes at the time `S`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The derivative in time of a function of time and space. -/
noncomputable def dT (th : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ := fderiv ℝ th pp (1, 0)
/-- The derivatives in space. -/
noncomputable def dX (k : Fin 3) (th : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ := fderiv ℝ th pp (0, ue k)
/-- The backward heat operator `∂_t + Δ`. -/
noncomputable def adjH (th : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ := dT th pp + ∑ k, dX k (dX k th) pp

theorem Cc.dT {th : ℝ × E3 → ℝ} (h : Cc th) : Cc (dT th) := h.deriv _
theorem Cc.dX {th : ℝ × E3 → ℝ} (h : Cc th) (k : Fin 3) : Cc (dX k th) := h.deriv _

theorem Cc.add {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {p1 p2 : EE → ℝ}
    (h1 : Cc p1) (h2 : Cc p2) : Cc fun x => p1 x + p2 x :=
  ⟨h1.smooth.add h2.smooth, h1.compact.add h2.compact⟩

theorem Cc.sum {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {p1 : Fin 3 → EE → ℝ}
    (h : ∀ i, Cc (p1 i)) : Cc fun x => ∑ i, p1 i x := by
  simp only [Fin.sum_univ_three]; exact ((h 0).add (h 1)).add (h 2)

theorem Cc.adjH {th : ℝ × E3 → ℝ} (h : Cc th) : Cc (adjH th) :=
  h.dT.add (Cc.sum fun k => (h.dX k).dX k)

theorem Cc.slice {th : ℝ × E3 → ℝ} (h : Cc th) (tt : ℝ) : Cc fun x => th (tt, x) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine HasCompactSupport.intro (h.compact.isCompact.image continuous_snd) fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport fun h' => hy ⟨(tt, y), h', rfl⟩

theorem fderiv_slice {th : ℝ × E3 → ℝ} (h : Cc th) (tt : ℝ) (x : E3) (k : Fin 3) :
    fderiv ℝ (fun x => th (tt, x)) x (ue k) = dX k th (tt, x) := by
  have h1 := (h.smooth.differentiable (by simp) (tt, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) tt x)
  have e : fderiv ℝ (fun x => th (tt, x)) x = _ := h1.fderiv
  rw [e]; rfl

/-- The derivative in a general direction. -/
theorem fderiv_pair (th : ℝ × E3 → ℝ) (pp : ℝ × E3) (ss : ℝ) (ww : E3) :
    fderiv ℝ th pp (ss, ww) = ss * dT th pp + ∑ k, ww k * dX k th pp := by
  have e : ((ss, ww) : ℝ × E3) = ss • ((1, 0) : ℝ × E3) + ∑ k : Fin 3, ww k • ((0, ue k) : ℝ × E3) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    have : ww = ∑ i : Fin 3, ww i • ue i := by
      ext l; fin_cases l <;> simp [Fin.sum_univ_three]
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
    exact this
  rw [e, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem ht_real (aa : ℝ) (ff : E3 → ℝ) (y : E3) : ht aa ff y = ∫ z, gs z * ff (y - √aa • z) := rfl

/-- Continuity of the heat flow of a continuous bounded family. -/
theorem continuous_ht_param {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] {XX : Type}
    [TopologicalSpace XX] [FirstCountableTopology XX] {FF : XX → E3 → VV}
    (hF : Continuous (Function.uncurry FF)) {CC : ℝ} (hC : ∀ p x, ‖FF p x‖ ≤ CC) {al : XX → ℝ}
    (ha : Continuous al) {yy : XX → E3} (hy : Continuous yy) :
    Continuous fun p => ht (al p) (FF p) (yy p) := by
  refine continuous_of_dominated (bound := fun z => gs z * CC) (fun p => ?_) (fun p => ?_)
    (integrable_gs.mul_const CC) (Eventually.of_forall fun z => ?_)
  · exact (continuous_gs.smul (hF.comp (by fun_prop : Continuous fun z : E3 =>
      (p, yy p - √(al p) • z)))).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_of_nonneg (gs_pos z).le]
    exact mul_le_mul_of_nonneg_left (hC _ _) (gs_pos z).le
  · exact continuous_const.smul (hF.comp (by fun_prop : Continuous fun p =>
      (p, yy p - √(al p) • z)))

/-- The derivative of the heat flow of a moving test. -/
theorem hasDerivAt_ht_test {th : ℝ × E3 → ℝ} (h : Cc th) (rr : ℝ) (y : E3) {a0 : ℝ} (ha : 0 < a0) :
    HasDerivAt (fun aa => ht aa (fun x => th (rr + aa, x)) y)
      (ht a0 (fun x => adjH th (rr + a0, x)) y) a0 := by
  obtain ⟨C1, hC1, b1⟩ := h.dT.bounded
  choose C2 hC2 b2 using fun k => (h.dX k).bounded
  let F' : ℝ → E3 → ℝ := fun aa z => gs z * fderiv ℝ th (rr + aa, y - √aa • z) (1, -(1 / (2 * √aa)) • z)
  have hF' : ∀ aa z, F' aa z = gs z * dT th (rr + aa, y - √aa • z)
      + ∑ k, (√aa)⁻¹ * (ga k z * dX k th (rr + aa, y - √aa • z)) := by
    intro aa z
    simp only [F']
    rw [fderiv_pair, one_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, ga, pa]
    ring
  have cth := h.smooth.continuous
  have dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E3))
    (F := fun aa z => gs z * th (rr + aa, y - √aa • z)) (F' := F') (x₀ := a0)
    (s := Ioo (a0 / 4) (2 * a0)) (bound := fun z => gs z * C1 + ∑ k, 2 * (√a0)⁻¹ * (|ga k z| * C2 k))
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun aa => ?_) ?_ ?_ ?_ ?_ ?_
  · refine dom.2.congr_deriv ?_
    rw [ht_real]
    simp only [hF', adjH, mul_add]
    have i1 : Integrable fun z => gs z * dT th (rr + a0, y - √a0 • z) := by
      have := ((h.dT.slice (rr + a0)).affine y (al := -√a0)
        (neg_ne_zero.2 (Real.sqrt_pos.2 ha).ne')).integrable_mul continuous_gs
      simpa only [neg_smul, ← sub_eq_add_neg] using this
    have i2 : ∀ k, Integrable fun z => (√a0)⁻¹ * (ga k z * dX k th (rr + a0, y - √a0 • z)) := fun k => by
      have := (((h.dX k).slice (rr + a0)).affine y (al := -√a0)
        (neg_ne_zero.2 (Real.sqrt_pos.2 ha).ne')).integrable_mul (contDiff_ga k).continuous
      simp only [neg_smul, ← sub_eq_add_neg] at this
      exact this.const_mul _
    have i3 : ∀ k, Integrable fun z => gs z * dX k (dX k th) (rr + a0, y - √a0 • z) := fun k => by
      have := ((((h.dX k).dX k).slice (rr + a0)).affine y (al := -√a0)
        (neg_ne_zero.2 (Real.sqrt_pos.2 ha).ne')).integrable_mul continuous_gs
      simpa only [neg_smul, ← sub_eq_add_neg] using this
    rw [integral_add i1 (integrable_finsetSum _ fun k _ => i2 k)]
    simp only [Finset.mul_sum]
    rw [integral_add i1 (integrable_finsetSum _ fun k _ => i3 k),
      integral_finset_sum _ fun k _ => i2 k, integral_finset_sum _ fun k _ => i3 k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have key := ibp contDiff_gs ((h.dX k).slice (rr + a0)) 1 (al := -√a0)
      (neg_ne_zero.2 (Real.sqrt_pos.2 ha).ne') y k
    simp only [one_smul, one_mul, fderiv_gs_ue, neg_smul, ← sub_eq_add_neg, fderiv_slice (h.dX k)] at key
    rw [integral_const_mul, key]
    have := (Real.sqrt_pos.2 ha).ne'
    field_simp
  · exact (continuous_gs.mul (cth.comp (by fun_prop))).aestronglyMeasurable
  · have := ((h.slice (rr + a0)).affine y (al := -√a0)
      (neg_ne_zero.2 (Real.sqrt_pos.2 ha).ne')).integrable_mul continuous_gs
    simpa only [neg_smul, ← sub_eq_add_neg] using this
  · refine Continuous.aestronglyMeasurable (continuous_gs.mul ?_)
    exact ((h.smooth.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply (by fun_prop)
  · refine Eventually.of_forall fun z aa haa => ?_
    rw [hF']
    have s1 : √a0 / 2 ≤ √aa := by
      rw [show √a0 / 2 = √(a0 / 4) by
        rw [Real.sqrt_div ha.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt haa.1.le
    have s0 := Real.sqrt_pos.2 ha
    have s2 : (√aa)⁻¹ ≤ 2 * (√a0)⁻¹ := by
      rw [show 2 * (√a0)⁻¹ = (√a0 / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) s1
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => ?_)))
    · rw [norm_mul, Real.norm_of_nonneg (gs_pos z).le]
      exact mul_le_mul_of_nonneg_left (b1 _) (gs_pos z).le
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (√aa)⁻¹), Real.norm_eq_abs]
      have := b2 k (rr + aa, y - √aa • z)
      rw [← Real.norm_eq_abs (dX k th _)] at this
      gcongr
  · exact (integrable_gs.mul_const C1).add (integrable_finsetSum _ fun k _ =>
      ((ga_facts k).2.abs.mul_const (C2 k)).const_mul _)
  · refine Eventually.of_forall fun z aa haa => ?_
    have aa0 : 0 < aa := by linarith [haa.1]
    have d1 : HasDerivAt (fun aa : ℝ => ((rr + aa, y - √aa • z) : ℝ × E3))
        (1, -(1 / (2 * √aa)) • z) aa := by
      refine ((hasDerivAt_id aa).const_add rr).prodMk ?_
      have := ((Real.hasDerivAt_sqrt aa0.ne').smul_const z).const_sub y
      simpa only [neg_smul] using this
    exact ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt aa d1).const_mul (gs z)

/-- The backward heat equation with a test on the right-hand side. -/
theorem heat_test {th : ℝ × E3 → ℝ} (h : Cc th) {rr SS : ℝ} (hr : rr ≤ SS) (h0 : ∀ x, th (SS, x) = 0)
    (y : E3) : ∫ aa in (0 : ℝ)..(SS - rr), ht aa (fun x => adjH th (rr + aa, x)) y = -th (rr, y) := by
  obtain ⟨C1, _, b1⟩ := h.bounded
  obtain ⟨C2, _, b2⟩ := h.adjH.bounded
  have c1 : Continuous fun aa => ht aa (fun x => th (rr + aa, x)) y :=
    continuous_ht_param (FF := fun aa x => th (rr + aa, x))
      (h.smooth.continuous.comp (by fun_prop)) (fun p x => b1 _) continuous_id continuous_const
  have c2 : Continuous fun aa => ht aa (fun x => adjH th (rr + aa, x)) y :=
    continuous_ht_param (FF := fun aa x => adjH th (rr + aa, x))
      (h.adjH.smooth.continuous.comp (by fun_prop)) (fun p x => b2 _) continuous_id continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) c1.continuousOn
    (fun a ha => hasDerivAt_ht_test h rr y ha.1) (c2.intervalIntegrable _ _)]
  have e1 : ht (SS - rr) (fun x => th (rr + (SS - rr), x)) y = 0 := by
    rw [ht_real]; simp [h0]
  have e2 : ht 0 (fun x => th (rr + 0, x)) y = th (rr, y) := by
    rw [ht_real]; simp only [Real.sqrt_zero, zero_smul, sub_zero, add_zero]
    rw [integral_mul_const, integral_gs, one_mul]
  rw [e1, e2, zero_sub]

end NoFeller.Ray
