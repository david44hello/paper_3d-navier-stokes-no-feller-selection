-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.LiftWeak

@[expose] public section

/-!
# The lifts of `√s Q_ε b` and `√s ∂_η b` are weak derivatives of the lift of `b`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The product of an `L^p` function with a bounded function of bounded support. -/
theorem int_lp {per : ℝ} {WW HH : ℝ × E3 → ℝ} (hW : MemLp WW pX (perMeas per))
    (mH : AEStronglyMeasurable HH (perMeas per)) {C r : ℝ} (hC : ∀ q, |HH q| ≤ C) (hr : ∀ q, HH q ≠ 0 → ‖q.2‖ ≤ r) :
    Integrable (fun q => WW q * HH q) (perMeas per) := by
  set S : Set (ℝ × E3) := univ ×ˢ Metric.closedBall (0 : E3) r
  have mS : MeasurableSet S := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have fin : IsFiniteMeasure ((perMeas per).restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, perMeas, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top
  have h1 : IntegrableOn WW S (perMeas per) :=
    memLp_one_iff_integrable.1 ((hW.restrict S).mono_exponent Fact.out)
  have h2 : IntegrableOn (fun q => WW q * HH q) S (perMeas per) :=
    Integrable.mul_bdd (c := C) h1 mH.restrict (Eventually.of_forall fun q => hC q)
  refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1 h2
  have := hr q (right_ne_zero_of_mul hq)
  exact ⟨mem_univ _, by simpa using this⟩

section
variable {nu ep : ℝ}

theorem memLp_lift (hn : 0 < nu) (he : 0 < ep) (bb : Src nu) :
    MemLp (Function.uncurry (lift nu ep bb)) pX (perMeas (period nu ep)) := by
  have mb : Measurable bb := (Lp.stronglyMeasurable bb).measurable
  change eLpNorm _ _ _ < ⊤
  rw [eLpNorm_lift hn he mb]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp bb).eLpNorm_lt_top

theorem memLp_comp {per : ℝ} {WW : ℝ × E3 → E3} (h : MemLp WW pX (perMeas per)) (j : Fin 3) :
    MemLp (fun q => WW q j) pX (perMeas per) := by
  refine h.mono ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun q => PiLp.norm_apply_le _ _)

theorem abs_er_le (i : Fin 2) (p : ℝ × E3) : |er (hz i) p| ≤ 1 := by
  rw [er, abs_div, abs_of_nonneg (show 0 ≤ cylRad p.2 from Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  rw [cylRad]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  fin_cases i
  · change p.2 0 ^ 2 ≤ _
    nlinarith [sq_nonneg (p.2 1)]
  · change p.2 1 ^ 2 ≤ _
    nlinarith [sq_nonneg (p.2 0)]

theorem measurable_er (i : Fin 3) : Measurable (er i) := by
  unfold er
  exact (by fun_prop : Measurable fun p : ℝ × E3 => p.2 i).div (measurable_cylRad.comp measurable_snd)

theorem PT.measurable {per : ℝ} {th : ℝ × E3 → ℝ} (h : PT per th) : Measurable th := h.smooth.continuous.measurable

/-- The pairing identity on the chart gives the pairing identity in `(τ, y)`. -/
theorem pair_transfer (hn : 0 < nu) (he : 0 < ep) {b bD : Src nu} {th H1 : ℝ × E3 → ℝ} (h : PTo (period nu ep) th)
    (m1 : Measurable H1) (p1 : ∀ t y, H1 (t + period nu ep, y) = H1 (t, y)) {C r : ℝ} (hC : ∀ q, |H1 q| ≤ C)
    (hr : ∀ q, H1 q ≠ 0 → ‖q.2‖ ≤ r) {E1 : ℝ → Pt → ℝ}
    (hE : ∀ aa, ∀ x ∈ ages, E1 aa x = ep * (wPsi ep x * √x.2.2 * H1 (Psi ep aa x)))
    (key : ∀ aa i, ∫ x in chartDomain nu, b x i * E1 aa x = -∫ x in chartDomain nu, bD x i / √x.2.2 * cht ep aa th x)
    (j : Fin 3) :
    ∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep b t y j * H1 (t, y)
      = -∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep bD t y j * th (t, y) := by
  have hP := period_pos hn he
  obtain ⟨C2, _, h2⟩ := h.toPT.bounded hP
  obtain ⟨r2, h3⟩ := h.support
  have i1 : Integrable (fun q : ℝ × E3 => lift nu ep b q.1 q.2 j * H1 q) (perMeas (period nu ep)) :=
    int_lp (memLp_comp (memLp_lift hn he b) j) m1.aestronglyMeasurable hC hr
  have i2 : Integrable (fun q : ℝ × E3 => lift nu ep bD q.1 q.2 j * th q) (perMeas (period nu ep)) :=
    int_lp (memLp_comp (memLp_lift hn he bD) j) h.toPT.measurable.aestronglyMeasurable h2 h3
  have e1 := integral_Psi hn he (GG := fun q : ℝ × E3 => lift nu ep b q.1 q.2 j * H1 q)
    (fun t y => by simp only [lift_period hn he, p1]) i1
  have e2 := integral_Psi hn he (GG := fun q : ℝ × E3 => lift nu ep bD q.1 q.2 j * th q)
    (fun t y => by simp only [lift_period hn he]; rw [h.periodic (t, y)]) i2
  rw [e1, e2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun aa => ?_)
  beta_reduce
  have q1 : ∫ x in chartDomain nu, wPsi ep x * (lift nu ep b (Psi ep aa x).1 (Psi ep aa x).2 j * H1 (Psi ep aa x))
      = tf aa j * ep⁻¹ * ∫ x in chartDomain nu, b x (ci j) * E1 aa x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_chartDomain nu) fun x hx => ?_
    beta_reduce
    rw [lift_Psi hn he b hx, hE aa x hx.2]
    field_simp
  have q2 : ∫ x in chartDomain nu, wPsi ep x * (lift nu ep bD (Psi ep aa x).1 (Psi ep aa x).2 j * th (Psi ep aa x))
      = tf aa j * ep⁻¹ * ∫ x in chartDomain nu, bD x (ci j) / √x.2.2 * cht ep aa th x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_chartDomain nu) fun x hx => ?_
    beta_reduce
    have := val_cht (th := th) he aa (show x ∈ ages from hx.2)
    rw [lift_Psi hn he bD hx, div_eq_mul_inv, mul_assoc (bD x (ci j)), this]
    field_simp
  rw [q1, q2, key]
  ring

/-- The lift of `√s ∂_η b` is the weak derivative of the lift of `b` along the axis. -/
theorem ax_pair (hn : 0 < nu) (he : 0 < ep) {b bS bR bA : Src nu} (hG : IsGraph nu ep b bS bR bA) {th : ℝ × E3 → ℝ}
    (h : PTo (period nu ep) th) (j : Fin 3) :
    ∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep b t y j * dX 2 th (t, y)
      = -∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep bA t y j * th (t, y) := by
  have hd := h.toPT.dX 2
  obtain ⟨C, _, hC⟩ := hd.bounded (period_pos hn he)
  obtain ⟨r, hr⟩ := hd.support
  exact pair_transfer hn he h hd.measurable (fun t y => hd.periodic (t, y)) hC hr
    (E1 := fun aa => pd 1 (cht ep aa th)) (fun aa x hx => ax_cht he h.smooth aa hx)
    (fun aa i => hG.ax _ (cht_test hn he h aa) i) j

/-- The adjoint of the radial derivative on a test. -/
noncomputable def adR (th : ℝ × E3 → ℝ) (p : ℝ × E3) : ℝ := dRo th p + th p / cylRad p.2

theorem adR_bound {per : ℝ} (hP : 0 < per) {th : ℝ × E3 → ℝ} (h : PTo per th) : ∃ C, ∀ q, |adR th q| ≤ C := by
  obtain ⟨C0, p0, h0⟩ := (h.toPT.dX 0).bounded hP
  obtain ⟨C1, p1, h1⟩ := (h.toPT.dX 1).bounded hP
  obtain ⟨C2, p2, h2⟩ := h.toPT.bounded hP
  obtain ⟨d, hd, ho⟩ := h.off
  refine ⟨C0 + C1 + C2 / d, fun q => ?_⟩
  have e0 := abs_er_le 0 q
  have e1 := abs_er_le 1 q
  have a1 : |er 0 q * dX 0 th q| ≤ C0 := by
    rw [abs_mul]
    calc |er 0 q| * |dX 0 th q| ≤ 1 * C0 := mul_le_mul e0 (h0 q) (abs_nonneg _) zero_le_one
      _ = C0 := one_mul _
  have a2 : |er 1 q * dX 1 th q| ≤ C1 := by
    rw [abs_mul]
    calc |er 1 q| * |dX 1 th q| ≤ 1 * C1 := mul_le_mul e1 (h1 q) (abs_nonneg _) zero_le_one
      _ = C1 := one_mul _
  have a3 : |th q / cylRad q.2| ≤ C2 / d := by
    by_cases hq : th q = 0
    · rw [hq, zero_div, abs_zero]; positivity
    · rw [abs_div, abs_of_nonneg (show 0 ≤ cylRad q.2 from Real.sqrt_nonneg _)]
      exact div_le_div₀ p2 (h2 q) hd (ho q hq)
  calc |adR th q| ≤ |er 0 q * dX 0 th q| + |er 1 q * dX 1 th q| + |th q / cylRad q.2| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

theorem adR_measurable {per : ℝ} {th : ℝ × E3 → ℝ} (h : PT per th) : Measurable (adR th) :=
  (((measurable_er 0).mul (h.dX 0).measurable).add ((measurable_er 1).mul (h.dX 1).measurable)).add
    (h.measurable.div (measurable_cylRad.comp measurable_snd))

theorem adR_support {per : ℝ} {th : ℝ × E3 → ℝ} (h : PT per th) : ∃ r, ∀ q, adR th q ≠ 0 → ‖q.2‖ ≤ r := by
  obtain ⟨r0, h0⟩ := (h.dX 0).support
  obtain ⟨r1, h1⟩ := (h.dX 1).support
  obtain ⟨r2, h2⟩ := h.support
  refine ⟨max r0 (max r1 r2), fun q hq => ?_⟩
  by_contra hc
  push Not at hc
  simp only [max_lt_iff] at hc
  refine hq ?_
  have a0 : dX 0 th q = 0 := by by_contra h3; exact absurd (h0 q h3) (not_le.2 hc.1)
  have a1 : dX 1 th q = 0 := by by_contra h3; exact absurd (h1 q h3) (not_le.2 hc.2.1)
  have a2 : th q = 0 := by by_contra h3; exact absurd (h2 q h3) (not_le.2 hc.2.2)
  simp [adR, dRo, a0, a1, a2]

/-- The lift of `√s Q_ε b` is the weak radial derivative of the lift of `b`. -/
theorem rad_pair (hn : 0 < nu) (he : 0 < ep) {b bS bR bA : Src nu} (hG : IsGraph nu ep b bS bR bA) {th : ℝ × E3 → ℝ}
    (h : PTo (period nu ep) th) (j : Fin 3) :
    ∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep b t y j * adR th (t, y)
      = -∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep bR t y j * th (t, y) := by
  obtain ⟨C, hC⟩ := adR_bound (period_pos hn he) h
  obtain ⟨r, hr⟩ := adR_support h.toPT
  refine pair_transfer hn he h (adR_measurable h.toPT) (fun t y => ?_) hC hr
    (E1 := fun aa x => pd 0 (cht ep aa th) x - ep * (2 * pd 2 (fun y => y.2.2 * cht ep aa th y) x
        + pd 1 (fun y => y.2.1 * cht ep aa th y) x - cht ep aa th x)) (fun aa x hx => rad_cht he h.smooth aa hx)
    (fun aa i => hG.rad _ (cht_test hn he h aa) i) j
  have a0 := (h.toPT.dX 0).periodic (t, y)
  have a1 := (h.toPT.dX 1).periodic (t, y)
  have a2 := h.periodic (t, y)
  simp only at a0 a1 a2
  simp only [adR, dRo, a0, a1, a2, er]

end

end NoFeller.Ray
