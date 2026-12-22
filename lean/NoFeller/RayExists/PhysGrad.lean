-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.LiftPair

@[expose] public section

/-!
# The weak gradient of a lifted response in `ℝ³`

The free equation gives weak derivatives in all of `ℝ³`. They agree with the lifts of
`√s Q_ε b` and `√s ∂_η b`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- `gg` is the weak derivative of the scalar function `ff` in direction `k`. -/
def WD (per : ℝ) (k : Fin 3) (ff gg : ℝ × E3 → ℝ) : Prop :=
  ∀ th, PT per th → ∫ t in Ioc 0 per, ∫ y, gg (t, y) * th (t, y) = -∫ t in Ioc 0 per, ∫ y, ff (t, y) * dX k th (t, y)

/-- Double integrals add. -/
theorem iint_add {per : ℝ} {f1 f2 : ℝ × E3 → ℝ} (h1 : Integrable f1 (perMeas per)) (h2 : Integrable f2 (perMeas per)) :
    ∫ t in Ioc 0 per, ∫ y, (f1 (t, y) + f2 (t, y))
      = (∫ t in Ioc 0 per, ∫ y, f1 (t, y)) + ∫ t in Ioc 0 per, ∫ y, f2 (t, y) := by
  rw [← integral_prod f1 h1, ← integral_prod f2 h2, ← integral_add h1 h2]
  exact (integral_prod _ (h1.add h2)).symm

/-- The axis is a null set. -/
theorem ae_off_axis : ∀ᵐ y : E3, cylRad y ≠ 0 := by
  have mS : MeasurableSet {y : E3 | cylRad y = 0} := measurable_cylRad (measurableSet_singleton 0)
  have h : volume {y : E3 | cylRad y = 0} = 0 := by
    rw [← lintegral_indicator_one mS, lintegral_cyl (measurable_one.indicator mS)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun a => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h1 : cyl r a z ∉ {y : E3 | cylRad y = 0} := by
      simp only [mem_setOf_eq, cylRad_cyl (le_of_lt hr)]
      exact ne_of_gt hr
    simp [indicator_of_notMem h1]
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- Double integrals of functions that agree off the axis. -/
theorem iint_congr {per : ℝ} {f1 f2 : ℝ × E3 → ℝ} (h : ∀ q ∈ OffAx, f1 q = f2 q) :
    ∫ t in Ioc 0 per, ∫ y, f1 (t, y) = ∫ t in Ioc 0 per, ∫ y, f2 (t, y) := by
  refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae ?_)
  filter_upwards [ae_off_axis] with y hy using h (t, y) hy

theorem ae_offAx (per : ℝ) : ∀ᵐ q ∂perMeas per, q ∈ OffAx := by
  have h : ∀ᵐ q ∂(volume.restrict (Ioc 0 per)).prod (volume : Measure E3), cylRad q.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae ae_off_axis
  exact h

/-- A scalar test times a constant vector. -/
theorem PT.vec {per : ℝ} {th : ℝ × E3 → ℝ} (h : PT per th) (j : Fin 3) :
    IsPhysTest per fun t y => th (t, y) • (ue j : E3) := by
  refine ⟨h.smooth.smul contDiff_const, fun t => funext fun y => ?_, ?_⟩
  · have := h.periodic (t, y)
    simp only at this ⊢
    rw [this]
  · obtain ⟨r, hr⟩ := h.support
    exact ⟨r, fun t y hy => hr (t, y) fun h0 => hy (by rw [h0, zero_smul])⟩

theorem inner_ue (v : E3) (c : ℝ) (j : Fin 3) : inner ℝ v (c • (ue j : E3)) = v j * c := by
  rw [inner_smul_right]
  simp [ue, EuclideanSpace.inner_single_right, mul_comm]

theorem fderiv_vec {th : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ th) (t : ℝ) (y : E3) (j k : Fin 3) :
    fderiv ℝ (fun y => th (t, y) • (ue j : E3)) y (EuclideanSpace.single k 1) = dX k th (t, y) • (ue j : E3) := by
  have h1 := (h.differentiable (by simp) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
  have h2 := h1.smul_const (ue j : E3)
  have e : fderiv ℝ (fun y => th (t, y) • (ue j : E3)) y = _ := h2.fderiv
  rw [e]; rfl

/-- The weak derivatives of a vector field, by components. -/
theorem wd_of_phys {per : ℝ} {k : Fin 3} {ww gg : ℝ → E3 → E3} (h : IsPhysDeriv per k ww gg) (j : Fin 3) :
    WD per k (fun q => ww q.1 q.2 j) (fun q => gg q.1 q.2 j) := by
  intro th hth
  have := h _ (hth.vec j)
  simp only [inner_ue, fderiv_vec hth.smooth] at this
  exact this

section
variable {nu ep : ℝ}

/-- A smooth function times a test that vanishes near the axis. -/
theorem PTo.mul_er {per : ℝ} {th : ℝ × E3 → ℝ} (h : PTo per th) (i : Fin 3) : PT per fun q => er i q * th q := by
  obtain ⟨d, hd, ho⟩ := h.off
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, fun q => ?_, ?_⟩
  · by_cases hq : q ∈ OffAx
    · exact (contDiffAt_er i hq).mul h.smooth.contDiffAt
    · have h0 : cylRad q.2 < d := by
        have : cylRad q.2 = 0 := not_not.1 hq
        rw [this]; exact hd
      have e : (fun q => er i q * th q) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt (continuous_cylRad.comp continuous_snd) continuous_const).mem_nhds h0] with z hz
        have : th z = 0 := by by_contra hc; exact absurd (ho z hc) (not_le.2 hz)
        rw [this, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq e
  · rw [h.periodic q]; rfl
  · obtain ⟨r, hr⟩ := h.support
    exact ⟨r, fun q hq => hr q (right_ne_zero_of_mul hq)⟩

theorem sum_dX_er {per : ℝ} {th : ℝ × E3 → ℝ} (h : PTo per th) {q : ℝ × E3} (hq : q ∈ OffAx) :
    dX 0 (fun q => er 0 q * th q) q + dX 1 (fun q => er 1 q * th q) q = adR th q := by
  have h0 := cylRad_pos hq
  have e0 := dX_er hq 0 0
  have e1 := dX_er hq 1 1
  simp only [if_true] at e0 e1
  have h3 := sum_er_sq hq
  rw [dX_mulA (contDiffAt_er 0 hq) h.smooth.contDiffAt, dX_mulA (contDiffAt_er 1 hq) h.smooth.contDiffAt]
  have e0' : dX 0 (er 0) q = (1 - er 0 q * er 0 q) / cylRad q.2 := e0
  have e1' : dX 1 (er 1) q = (1 - er 1 q * er 1 q) / cylRad q.2 := e1
  have h3' : er 0 q ^ 2 + er 1 q ^ 2 = 1 := h3
  rw [e0', e1', adR, dRo]
  field_simp
  linear_combination (-(th q)) * h3'

/-- A compactly supported test in the open set of one period off the axis. -/
theorem pz_off {per : ℝ} (hP : 0 < per) {th : ℝ × E3 → ℝ} (h : Cc th)
    (hs : tsupport th ⊆ Ioo 0 per ×ˢ {y | cylRad y ≠ 0}) :
    PTo per (pz per th) ∧ ∀ q : ℝ × E3, q.1 ∈ Ioc 0 per → pz per th q = th q := by
  constructor
  · refine ⟨pz_pt hP h, ?_⟩
    have hK : IsCompact (tsupport th) := h.compact
    rcases (tsupport th).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun p hp => absurd ?_ hp⟩
      have : ∀ q, th q = 0 := fun q => image_eq_zero_of_notMem_tsupport (by rw [h0]; exact notMem_empty _)
      simp [pz, this]
    · obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn h0 (continuous_cylRad.comp continuous_snd).continuousOn
      refine ⟨cylRad z.2, cylRad_pos (hs hz).2, fun p hp => ?_⟩
      obtain ⟨n, hn⟩ : ∃ n : ℤ, th (p.1 + n * per, p.2) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hp (by simp [pz, hc])
      have h2 : ((p.1 + n * per, p.2) : ℝ × E3) ∈ tsupport th := subset_tsupport th hn
      have h3 := isMinOn_iff.1 hm (p.1 + n * per, p.2) h2
      exact h3
  · intro q hq
    rw [pz]
    refine (finsum_eq_single _ (0 : ℤ) fun n hn => ?_).trans (by simp)
    by_contra hc
    have h1 := (hs (subset_tsupport th (show ((q.1 + n * per, q.2) : ℝ × E3) ∈ Function.support th from hc))).1
    simp only [mem_Ioo] at h1
    rcases lt_or_gt_of_ne hn with h2 | h2
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h2
      nlinarith [hq.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h2
      nlinarith [hq.1]

/-- Two `L^p` functions with the same integrals against tests off the axis agree. -/
theorem ae_eq_of_off {per : ℝ} (hP : 0 < per) {f1 f2 : ℝ × E3 → ℝ} (m1 : MemLp f1 pX (perMeas per))
    (m2 : MemLp f2 pX (perMeas per)) (key : ∀ th, PTo per th →
      ∫ t in Ioc 0 per, ∫ y, f1 (t, y) * th (t, y) = ∫ t in Ioc 0 per, ∫ y, f2 (t, y) * th (t, y)) :
    f1 =ᵐ[perMeas per] f2 := by
  set UU : Set (ℝ × E3) := Ioo 0 per ×ˢ {y | cylRad y ≠ 0}
  have hU : IsOpen UU := isOpen_Ioo.prod (isOpen_ne_fun continuous_cylRad continuous_const)
  have m3 : MemLp (fun q => f1 q - f2 q) pX (perMeas per) := m1.sub m2
  have hl : LocallyIntegrableOn (fun q => f1 q - f2 q) UU (perMeas per) :=
    (m3.locallyIntegrable Fact.out).locallyIntegrableOn _
  have key2 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun g hg hc hs => by
    obtain ⟨p1, p2⟩ := pz_off hP ⟨hg, hc⟩ hs
    obtain ⟨C, _, hC⟩ := p1.toPT.bounded hP
    obtain ⟨r, hr⟩ := p1.support
    have i1 := int_lp m1 p1.toPT.measurable.aestronglyMeasurable hC hr
    have i2 := int_lp m2 p1.toPT.measurable.aestronglyMeasurable hC hr
    have k := key _ p1
    rw [← integral_prod (fun q => f1 q * pz per g q) i1, ← integral_prod (fun q => f2 q * pz per g q) i2] at k
    have e : ∫ q, g q • (f1 q - f2 q) ∂perMeas per = ∫ q, (f1 q * pz per g q - f2 q * pz per g q) ∂perMeas per := by
      refine integral_congr_ae ?_
      have ht : ∀ᵐ q ∂perMeas per, q.1 ∈ Ioc 0 per :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [ht] with q hq
      rw [p2 q hq, smul_eq_mul]; ring
    rw [e, integral_sub i1 i2, k, sub_self]
  have h1 : ∀ᵐ q ∂perMeas per, q.1 ∈ Ioo 0 per := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume per)] with t ht h2
    exact ⟨ht.1, lt_of_le_of_ne ht.2 h2⟩
  filter_upwards [key2, h1, ae_offAx per] with q hq h2 h3
  exact sub_eq_zero.1 (hq ⟨h2, h3⟩)

/-- The weak gradient in `ℝ³` of a component of the lifted response is given by the lifts of the
chart derivatives. -/
theorem grad_ae (hn : 0 < nu) (he : 0 < ep) {b bS bR bA : Src nu} (hG : IsGraph nu ep b bS bR bA) (j : Fin 3)
    {gg : Fin 3 → ℝ × E3 → ℝ} (mg : ∀ k, MemLp (gg k) pX (perMeas (period nu ep)))
    (hg : ∀ k, WD (period nu ep) k (fun q => lift nu ep b q.1 q.2 j) (gg k)) :
    (∀ᵐ q ∂perMeas (period nu ep), er 0 q * gg 0 q + er 1 q * gg 1 q = lift nu ep bR q.1 q.2 j) ∧
    ∀ᵐ q ∂perMeas (period nu ep), gg 2 q = lift nu ep bA q.1 q.2 j := by
  have hP := period_pos hn he
  have m0 : ∀ i : Fin 2, MemLp (fun q => er (hz i) q * gg (hz i) q) pX (perMeas (period nu ep)) := fun i =>
    (mg (hz i)).of_le ((measurable_er _).aestronglyMeasurable.mul (mg (hz i)).aestronglyMeasurable)
      (Eventually.of_forall fun q => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_er_le i q))
  constructor
  · refine ae_eq_of_off hP ((m0 0).add (m0 1)) (memLp_comp (memLp_lift hn he bR) j) fun th h => ?_
    have r1 := rad_pair hn he hG h j
    have w0 := hg 0 _ (h.mul_er 0)
    have w1 := hg 1 _ (h.mul_er 1)
    -- integrability of all terms
    have iG : ∀ i : Fin 2, Integrable (fun q => gg (hz i) q * (er (hz i) q * th q)) (perMeas (period nu ep)) := fun i => by
      obtain ⟨C, _, hC⟩ := (h.mul_er (hz i)).bounded hP
      obtain ⟨r, hr⟩ := (h.mul_er (hz i)).support
      exact int_lp (mg _) (h.mul_er _).measurable.aestronglyMeasurable hC hr
    have iW : ∀ i : Fin 2, Integrable (fun q : ℝ × E3 => lift nu ep b q.1 q.2 j * dX (hz i) (fun q => er (hz i) q * th q) q)
        (perMeas (period nu ep)) := fun i => by
      have hd := (h.mul_er (hz i)).dX (hz i)
      obtain ⟨C, _, hC⟩ := hd.bounded hP
      obtain ⟨r, hr⟩ := hd.support
      exact int_lp (memLp_comp (memLp_lift hn he b) j) hd.measurable.aestronglyMeasurable hC hr
    have e1 : ∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep b t y j * adR th (t, y)
        = (∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep b t y j * dX 0 (fun q => er 0 q * th q) (t, y))
          + ∫ t in Ioc 0 (period nu ep), ∫ y, lift nu ep b t y j * dX 1 (fun q => er 1 q * th q) (t, y) := by
      refine Eq.trans ?_ (iint_add (iW 0) (iW 1))
      refine iint_congr (f1 := fun q => lift nu ep b q.1 q.2 j * adR th q) (f2 := fun q => lift nu ep b q.1 q.2 j
        * dX (hz 0) (fun q => er (hz 0) q * th q) q + lift nu ep b q.1 q.2 j * dX (hz 1) (fun q => er (hz 1) q * th q) q)
        fun q hq => ?_
      beta_reduce
      rw [← sum_dX_er h hq, mul_add]; rfl
    have e2 : ∫ t in Ioc 0 (period nu ep), ∫ y, (er 0 (t, y) * gg 0 (t, y) + er 1 (t, y) * gg 1 (t, y)) * th (t, y)
        = (∫ t in Ioc 0 (period nu ep), ∫ y, gg 0 (t, y) * (er 0 (t, y) * th (t, y)))
          + ∫ t in Ioc 0 (period nu ep), ∫ y, gg 1 (t, y) * (er 1 (t, y) * th (t, y)) := by
      refine Eq.trans ?_ (iint_add (iG 0) (iG 1))
      refine iint_congr (f1 := fun q => (er 0 q * gg 0 q + er 1 q * gg 1 q) * th q) (f2 := fun q => gg (hz 0) q
        * (er (hz 0) q * th q) + gg (hz 1) q * (er (hz 1) q * th q)) fun q hq => ?_
      change (er 0 q * gg 0 q + er 1 q * gg 1 q) * th q = gg 0 q * (er 0 q * th q) + gg 1 q * (er 1 q * th q)
      ring
    change ∫ t in Ioc 0 (period nu ep), ∫ y, (er 0 (t, y) * gg 0 (t, y) + er 1 (t, y) * gg 1 (t, y)) * th (t, y) = _
    rw [e2, w0, w1]
    linarith
  · refine ae_eq_of_off hP (mg 2) (memLp_comp (memLp_lift hn he bA) j) fun th h => ?_
    rw [hg 2 th h.toPT, ax_pair hn he hG h j, neg_neg]

end

end NoFeller.Ray
