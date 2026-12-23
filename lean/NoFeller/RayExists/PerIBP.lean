-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhysGrad

@[expose] public section

/-!
# Integration by parts over one period
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {per : ℝ}

/-- A bounded function with bounded support in `y` is integrable over a period. -/
theorem int_bdd {HH : ℝ × E3 → ℝ} (mH : AEStronglyMeasurable HH (perMeas per)) {C r : ℝ} (hC : ∀ q, |HH q| ≤ C)
    (hr : ∀ q, HH q ≠ 0 → ‖q.2‖ ≤ r) : Integrable HH (perMeas per) := by
  set S : Set (ℝ × E3) := univ ×ˢ Metric.closedBall (0 : E3) r
  have fin : IsFiniteMeasure ((perMeas per).restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, perMeas, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top
  have h2 : IntegrableOn HH S (perMeas per) :=
    Integrable.of_bound mH.restrict C (Eventually.of_forall fun q => hC q)
  refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1 h2
  exact ⟨mem_univ _, by simpa using hr q hq⟩

theorem PT.integrable (hP : 0 < per) {th : ℝ × E3 → ℝ} (h : PT per th) : Integrable th (perMeas per) := by
  obtain ⟨C, _, hC⟩ := h.bounded hP
  obtain ⟨r, hr⟩ := h.support
  exact int_bdd h.measurable.aestronglyMeasurable hC hr

theorem PT.dT {th : ℝ × E3 → ℝ} (h : PT per th) : PT per (dT th) := by
  refine ⟨contDiff_dT h.smooth, fun p => ?_, ?_⟩
  · have e : (fun q : ℝ × E3 => th (q + (per, 0))) = th := funext fun q => by
      have := h.periodic q
      have e2 : q + (per, 0) = (q.1 + per, q.2) := by ext <;> simp
      rw [e2, this]
    have h1 : fderiv ℝ th (p + (per, 0)) = fderiv ℝ th p := by
      rw [← fderiv_comp_add_right (f := th) (x := p) (per, 0), e]
    have e2 : ((p.1 + per, p.2) : ℝ × E3) = p + (per, 0) := by ext <;> simp
    simp only [Ray.dT]
    rw [e2, h1]
  · obtain ⟨r, hr⟩ := h.support
    refine ⟨r, fun p hp => ?_⟩
    by_contra hc
    push Not at hc
    refine hp ?_
    have : th =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hc] with q hq
      by_contra h2
      exact absurd (hr q h2) (not_le.2 hq)
    simp only [Ray.dT, this.fderiv_eq]
    simp

/-- A smooth periodic function. -/
structure SP1 (per : ℝ) (FF : ℝ × E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ FF
  periodic : ∀ p : ℝ × E3, FF (p.1 + per, p.2) = FF p

theorem PT.sp {th : ℝ × E3 → ℝ} (h : PT per th) : SP1 per th := ⟨h.smooth, h.periodic⟩

theorem SP1.dX {FF : ℝ × E3 → ℝ} (h : SP1 per FF) (k : Fin 3) : SP1 per (dX k FF) := by
  refine ⟨contDiff_dX h.smooth k, fun p => ?_⟩
  have e : (fun q : ℝ × E3 => FF (q + (per, 0))) = FF := funext fun q => by
    have := h.periodic q
    have e2 : q + (per, 0) = (q.1 + per, q.2) := by ext <;> simp
    rw [e2, this]
  have h1 : fderiv ℝ FF (p + (per, 0)) = fderiv ℝ FF p := by
    rw [← fderiv_comp_add_right (f := FF) (x := p) (per, 0), e]
  have e2 : ((p.1 + per, p.2) : ℝ × E3) = p + (per, 0) := by ext <;> simp
  simp only [Ray.dX]
  rw [e2, h1]

theorem PT.smul_sp {FF th : ℝ × E3 → ℝ} (h : PT per th) (hF : SP1 per FF) : PT per fun q => FF q * th q := by
  refine ⟨hF.smooth.mul h.smooth, fun q => by rw [hF.periodic q, h.periodic q], ?_⟩
  obtain ⟨r, hr⟩ := h.support
  exact ⟨r, fun q hq => hr q (right_ne_zero_of_mul hq)⟩

theorem PT.coord_mul {th : ℝ × E3 → ℝ} (h : PT per th) (k : Fin 3) : PT per fun q => q.2 k * th q :=
  h.smul_sp (FF := fun q => q.2 k) ⟨(contDiff_coord3 k).comp contDiff_snd, fun _ => rfl⟩

theorem PT.cmul {th : ℝ × E3 → ℝ} (h : PT per th) (c : ℝ) : PT per fun q => c * th q :=
  h.smul_sp (FF := fun _ => c) ⟨contDiff_const, fun _ => rfl⟩

theorem PT.add {t1 t2 : ℝ × E3 → ℝ} (h1 : PT per t1) (h2 : PT per t2) : PT per fun q => t1 q + t2 q := by
  refine ⟨h1.smooth.add h2.smooth, fun q => by rw [h1.periodic q, h2.periodic q], ?_⟩
  obtain ⟨r1, hr1⟩ := h1.support
  obtain ⟨r2, hr2⟩ := h2.support
  refine ⟨max r1 r2, fun q hq => ?_⟩
  by_cases h : t1 q = 0
  · rw [h, zero_add] at hq; exact (hr2 q hq).trans (le_max_right _ _)
  · exact (hr1 q h).trans (le_max_left _ _)

theorem PT.sum3 {t1 : Fin 3 → ℝ × E3 → ℝ} (h1 : ∀ i, PT per (t1 i)) : PT per fun q => ∑ i, t1 i q := by
  simp only [Fin.sum_univ_three]; exact ((h1 0).add (h1 1)).add (h1 2)

theorem PT.slice {th : ℝ × E3 → ℝ} (h : PT per th) (t : ℝ) : Cc fun y => th (t, y) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  obtain ⟨r, hr⟩ := h.support
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun y hy => ?_
  by_contra hc
  exact hy (by simpa using hr (t, y) hc)

/-- The integral of a space derivative vanishes. -/
theorem iint_dX {th : ℝ × E3 → ℝ} (h : PT per th) (k : Fin 3) :
    ∫ t in Ioc 0 per, ∫ y, dX k th (t, y) = 0 := by
  have : ∀ t, ∫ y, dX k th (t, y) = 0 := by
    intro t
    have hs := h.slice t
    have e : ∀ y, dX k th (t, y) = fderiv ℝ (fun y => th (t, y)) y (ue k) := by
      intro y
      have h1 := (h.smooth.differentiable (by simp) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
      have e : fderiv ℝ (fun x => th (t, x)) y = _ := h1.fderiv
      rw [e]; rfl
    simp only [e]
    have i1 : Integrable fun y => th (t, y) := hs.smooth.continuous.integrable_of_hasCompactSupport hs.compact
    have i2 : Integrable fun y => fderiv ℝ (fun y => th (t, y)) y (ue k) :=
      (hs.deriv (ue k)).smooth.continuous.integrable_of_hasCompactSupport (hs.deriv (ue k)).compact
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3)) (v := ue k)
      (f := fun _ : E3 => (1 : ℝ)) (g := fun y => th (t, y)) (by simp) (by simpa using i2) (by simpa using i1)
      (fun _ _ => differentiableAt_const _) (fun _ _ => hs.smooth.differentiable (by simp) _)
    simpa using this
  simp [this]

/-- The integral of a time derivative over a period vanishes. -/
theorem iint_dT (hP : 0 < per) {th : ℝ × E3 → ℝ} (h : PT per th) :
    ∫ t in Ioc 0 per, ∫ y, dT th (t, y) = 0 := by
  have hi := h.dT.integrable hP
  rw [integral_integral_swap (f := fun t y => dT th (t, y)) hi]
  have : ∀ y, ∫ t in Ioc 0 per, dT th (t, y) = 0 := by
    intro y
    rw [← intervalIntegral.integral_of_le hP.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun t => th (t, y)) (dT th (t, y)) t := fun t => by
      have h1 := (h.smooth.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact h1
    have hc : Continuous fun t : ℝ => dT th (t, y) :=
      (contDiff_dT h.smooth).continuous.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    have := h.periodic (0, y)
    simp only [zero_add] at this
    rw [this, sub_self]
  simp [this]

theorem dX_mulS {FF GG : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ FF) (hG : ContDiff ℝ ∞ GG) (k : Fin 3) (p : ℝ × E3) :
    dX k (fun q => FF q * GG q) p = dX k FF p * GG p + FF p * dX k GG p :=
  dX_mulA hF.contDiffAt hG.contDiffAt k

theorem dT_mulS {FF GG : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ FF) (hG : ContDiff ℝ ∞ GG) (p : ℝ × E3) :
    dT (fun q => FF q * GG q) p = dT FF p * GG p + FF p * dT GG p :=
  dT_mulA hF.contDiffAt hG.contDiffAt

theorem dX_coord (k : Fin 3) (p : ℝ × E3) : dX k (fun q : ℝ × E3 => q.2 k) p = 1 := by
  have h : HasFDerivAt (fun q : ℝ × E3 => q.2 k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℝ E3)) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℝ E3)).hasFDerivAt
  rw [dX, h.fderiv]
  simp [ue]

/-- The integral over a period is zero. -/
def ZI (per : ℝ) (f1 : ℝ × E3 → ℝ) : Prop := ∫ t in Ioc 0 per, ∫ y, f1 (t, y) = 0

theorem ZI.cmul {f1 : ℝ × E3 → ℝ} (h : ZI per f1) (c : ℝ) : ZI per fun q => c * f1 q := by
  unfold ZI at h ⊢
  simp only [integral_const_mul, h, mul_zero]

theorem ZI.add {f1 f2 : ℝ × E3 → ℝ} (h1 : ZI per f1) (h2 : ZI per f2) (i1 : Integrable f1 (perMeas per))
    (i2 : Integrable f2 (perMeas per)) : ZI per fun q => f1 q + f2 q := by
  unfold ZI at h1 h2 ⊢
  rw [iint_add i1 i2, h1, h2, add_zero]

/-- **The adjoint identity over a period.** -/
theorem per_adjoint (hP : 0 < per) (nu : ℝ) {FF th : ℝ × E3 → ℝ} (hF : SP1 per FF) (h : PT per th) :
    ∫ t in Ioc 0 per, ∫ y, FF (t, y) * Lst nu th (t, y) = ∫ t in Ioc 0 per, ∫ y, Fwd nu FF (t, y) * th (t, y) := by
  -- the difference is a divergence
  have h0 := h.smul_sp hF
  have h1 : ∀ k, PT per fun q => q.2 k * (FF q * th q) := fun k => h0.coord_mul k
  have h2 : ∀ k, PT per fun q => FF q * dX k th q := fun k => (h.dX k).smul_sp hF
  have h3 : ∀ k, PT per fun q => dX k FF q * th q := fun k => h.smul_sp (hF.dX k)
  have cL : PT per (Lst nu th) := by
    have := (((h.dT.cmul (-1)).add ((PT.sum3 fun k => (h.dX k).coord_mul k).cmul (1 / 2))).add h).add
      ((PT.sum3 fun k => (h.dX k).dX k).cmul (-nu))
    refine cast (congrArg (PT per) (funext fun p => ?_)) this
    simp only [Lst]; ring
  have iL := (cL.smul_sp hF).integrable hP
  have hD : PT per fun q => (-1) * dT (fun q => FF q * th q) q + ((1 / 2) * ∑ k, dX k (fun q => q.2 k * (FF q * th q)) q
      + (-nu) * ∑ k, (dX k (fun q => FF q * dX k th q) q + (-1) * dX k (fun q => dX k FF q * th q) q)) :=
    (h0.dT.cmul _).add (((PT.sum3 fun k => (h1 k).dX k).cmul _).add
      ((PT.sum3 fun k => ((h2 k).dX k).add (((h3 k).dX k).cmul _)).cmul _))
  have key : ∀ q, FF q * Lst nu th q = Fwd nu FF q * th q + ((-1) * dT (fun q => FF q * th q) q
      + ((1 / 2) * ∑ k, dX k (fun q => q.2 k * (FF q * th q)) q
      + (-nu) * ∑ k, (dX k (fun q => FF q * dX k th q) q + (-1) * dX k (fun q => dX k FF q * th q) q))) := by
    intro q
    have e1 : ∀ k, dX k (fun q => q.2 k * (FF q * th q)) q = FF q * th q
        + q.2 k * (dX k FF q * th q + FF q * dX k th q) := fun k => by
      have c1 : ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 k := (contDiff_coord3 k).comp contDiff_snd
      have := dX_mulS c1 (hF.smooth.mul h.smooth) k q
      rw [this, dX_coord, one_mul, dX_mulS hF.smooth h.smooth]
    simp only [e1, dT_mulS hF.smooth h.smooth, dX_mulS hF.smooth (h.dX _).smooth, dX_mulS (hF.dX _).smooth h.smooth, Lst, Fwd,
      Fin.sum_univ_three]
    ring
  have iF : Integrable (fun q => Fwd nu FF q * th q) (perMeas per) := by
    have := iL.sub (hD.integrable hP)
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply, key q]; ring
  simp only [key]
  rw [iint_add iF (hD.integrable hP)]
  have z : ∫ t in Ioc 0 per, ∫ y, ((-1) * dT (fun q => FF q * th q) (t, y)
      + ((1 / 2) * ∑ k, dX k (fun q => q.2 k * (FF q * th q)) (t, y)
      + (-nu) * ∑ k, (dX k (fun q => FF q * dX k th q) (t, y) + (-1) * dX k (fun q => dX k FF q * th q) (t, y)))) = 0 := by
    simp only [Fin.sum_univ_three]
    have b1 : ∀ k, PT per (dX k fun q => q.2 k * (FF q * th q)) := fun k => (h1 k).dX k
    have b2 : ∀ k, PT per fun q => dX k (fun q => FF q * dX k th q) q + (-1) * dX k (fun q => dX k FF q * th q) q :=
      fun k => ((h2 k).dX k).add (((h3 k).dX k).cmul _)
    have z1 : ∀ k, ZI per (dX k fun q => q.2 k * (FF q * th q)) := fun k => iint_dX (h1 k) k
    have z2 : ∀ k, ZI per fun q => dX k (fun q => FF q * dX k th q) q + (-1) * dX k (fun q => dX k FF q * th q) q :=
      fun k => ZI.add (iint_dX (h2 k) k) (ZI.cmul (iint_dX (h3 k) k) (-1)) (((h2 k).dX k).integrable hP)
        ((((h3 k).dX k).cmul (-1)).integrable hP)
    have az : ∀ {f1 f2 : ℝ × E3 → ℝ}, PT per f1 → PT per f2 → ZI per f1 → ZI per f2 → ZI per fun q => f1 q + f2 q :=
      fun p1 p2 h1 h2 => h1.add h2 (p1.integrable hP) (p2.integrable hP)
    have w1 := az ((b1 0).add (b1 1)) (b1 2) (az (b1 0) (b1 1) (z1 0) (z1 1)) (z1 2)
    have w2 := az ((b2 0).add (b2 1)) (b2 2) (az (b2 0) (b2 1) (z2 0) (z2 1)) (z2 2)
    have p1 := (((b1 0).add (b1 1)).add (b1 2)).cmul (1 / 2)
    have p2 := (((b2 0).add (b2 1)).add (b2 2)).cmul (-nu)
    have w3 := az p1 p2 (w1.cmul (1 / 2)) (w2.cmul (-nu))
    exact az (h0.dT.cmul (-1)) (p1.add p2) (ZI.cmul (iint_dT hP h0) (-1)) w3
  rw [z, add_zero]

end

end NoFeller.Ray
