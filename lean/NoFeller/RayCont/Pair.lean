-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.LiftWeak

@[expose] public section

/-!
# Pairings of a lift with a test, as integrals over the chart, second part
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε P : ℝ} {Φ : ℝ → E3 → E3}

theorem pair_int {A : ℝ × E3 → E3} (hA : LocallyIntegrable A (phase P)) (hP : 0 < P) (h : Nice P Φ) :
    Integrable (fun z => inner ℝ (A z) (Φ z.1 z.2)) (phase P) := by
  obtain ⟨R, hR⟩ := h.support
  obtain ⟨C, hC, hb⟩ := h.bounded hP
  have hK : IsCompact (Icc 0 P ×ˢ Metric.closedBall (0 : E3) R) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have h1 := hA.integrableOn_isCompact hK
  have m : AEStronglyMeasurable (fun z => inner ℝ (A z) (Φ z.1 z.2)) (phase P) :=
    hA.aestronglyMeasurable.inner h.cont.aestronglyMeasurable
  have h2 : IntegrableOn (fun z => inner ℝ (A z) (Φ z.1 z.2)) (Icc 0 P ×ˢ Metric.closedBall (0 : E3) R) (phase P) := by
    refine (h1.norm.mul_const C).mono' m.restrict (Eventually.of_forall fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hb _ _)
  refine h2.integrable_of_ae_notMem_eq_zero ?_
  have h3 : ∀ᵐ z ∂phase P, z.1 ∈ Ioc 0 P :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h3] with z hz hn
  have : Φ z.1 z.2 = 0 := by
    by_contra h0
    exact hn ⟨Ioc_subset_Icc_self hz, by simpa using hR _ _ h0⟩
  rw [this, inner_zero_right]

theorem pair_iter {A : ℝ → E3 → E3} (hA : LocallyIntegrable (Function.uncurry A) (phase P)) (hP : 0 < P)
    (h : Nice P Φ) : ∫ τ in Ioc 0 P, ∫ y, inner ℝ (A τ y) (Φ τ y)
      = ∫ z, inner ℝ (A z.1 z.2) (Φ z.1 z.2) ∂phase P :=
  (integral_prod _ (pair_int hA hP h)).symm

theorem locInt_smul {A : ℝ × E3 → E3} (hA : LocallyIntegrable A (phase P)) {f : ℝ × E3 → ℝ} (hf : Continuous f) :
    LocallyIntegrable (fun z => f z • A z) (phase P) :=
  locallyIntegrable_iff.2 fun _K hK => (hA.integrableOn_isCompact hK).continuousOn_smul hf.continuousOn hK

theorem lift_locInt (hν : 0 < ν) (hε : 0 < ε) (F : Src ν) :
    LocallyIntegrable (Function.uncurry (lift ν ε F)) (phase (period ν ε)) := locInt (memLp_lift hν hε F)

/-! ### The pairing in the chart -/

/-- The pairing of a lift with a field, at an angle and a chart point. -/
noncomputable def pr (ε : ℝ) (A : Pt → V2) (Φ : ℝ → E3 → E3) (w : ℝ × Pt) : ℝ :=
  √w.2.2.2 * ∑ i, A w.2 i * cmp w.1 i (Φ (pnt ε w.1 w.2).1 (pnt ε w.1 w.2).2)

theorem measurable_cmp_pnt (h : Nice P Φ) (i : Fin 2) :
    Measurable fun w : ℝ × Pt => cmp w.1 i (Φ (pnt ε w.1 w.2).1 (pnt ε w.1 w.2).2) := by
  have mΦ : Measurable fun w : ℝ × Pt => Φ (pnt ε w.1 w.2).1 (pnt ε w.1 w.2).2 :=
    h.cont.measurable.comp (measurable_pnt ε)
  exact measurable_cmp measurable_fst mΦ i

theorem measurable_cmp_pnt' (h : Nice P Φ) (ϕ : ℝ) (i : Fin 2) :
    Measurable fun x : Pt => cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2) := by
  have m0 : Measurable fun x : Pt => pnt ε ϕ x := (measurable_pnt ε).comp (measurable_const.prodMk measurable_id)
  have mΦ : Measurable fun x : Pt => Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2 := h.cont.measurable.comp m0
  exact measurable_cmp measurable_const mΦ i

theorem weight_le {s r : ℝ} (hr : 0 < r) (hs : r⁻¹ ≤ s) : (√s)⁻¹ ^ 4 ≤ r ^ 2 := by
  have h0 : 0 < s := (inv_pos.2 hr).trans_le hs
  have : (√s)⁻¹ ^ 4 = s⁻¹ ^ 2 := by
    rw [← Real.sqrt_inv, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (inv_pos.2 h0).le]
  rw [this]
  have := (inv_le_comm₀ hr h0).1 hs
  gcongr

theorem measurable_pr {A : Pt → V2} (mA : Measurable A) (h : Nice P Φ) : Measurable (pr ε A Φ) := by
  have mAi : ∀ i, Measurable fun w : ℝ × Pt => A w.2 i := fun i =>
    (by fun_prop : Measurable fun v : V2 => v i).comp (mA.comp measurable_snd)
  have m1 : Measurable fun w : ℝ × Pt => √w.2.2.2 := by fun_prop
  have m2 : Measurable fun w : ℝ × Pt => ∑ i, A w.2 i * cmp w.1 i (Φ (pnt ε w.1 w.2).1 (pnt ε w.1 w.2).2) :=
    Finset.measurable_sum _ fun i _ => (mAi i).mul (measurable_cmp_pnt h i)
  exact m1.mul m2

theorem pr_cyl (hν : 0 < ν) (hε : 0 < ε) (A : Pt → V2) (h : Nice (period ν ε) Φ) :
    (fun z => inner ℝ (lift ν ε A z.1 z.2) (Φ z.1 z.2)) =ᵐ[phase (period ν ε)] fun z => pr ε A Φ (cyl ν ε z) := by
  filter_upwards [ae_axis (period ν ε)] with z hz
  obtain ⟨n, hn⟩ := pnt_cyl hν hε z.1 hz
  rw [lift_eq hε A z.1 hz, real_inner_smul_left, inner_fr, pr]
  rw [show (cyl ν ε z) = cyl ν ε (z.1, z.2) from rfl, hn]
  simp only [h.int n]

theorem pr_int (hν : 0 < ν) (hε : 0 < ε) (A : Src ν) (h : Nice (period ν ε) Φ) :
    Integrable (pr ε A Φ) (cylMeasure ν ε) := by
  have mG := measurable_pr (ε := ε) (Lp.stronglyMeasurable A).measurable h
  rw [← (measurePreserving_cyl hν hε).integrable_comp mG.aestronglyMeasurable]
  exact (pair_int (lift_locInt hν hε A) (period_pos hν hε) h).congr (pr_cyl hν hε A h)

theorem weight_int (hν : 0 < ν) (hε : 0 < ε) (A : Src ν) (h : Nice (period ν ε) Φ) (ϕ : ℝ) (i : Fin 2) :
    Integrable (fun x => A x i * (ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2)))
      (volume.restrict (chartDomain ν)) := by
  obtain ⟨r, hr, hbox⟩ := h.box hε
  obtain ⟨C, hC, hb⟩ := h.bounded (period_pos hν hε)
  have m1 : Measurable fun x : Pt => ε⁻¹ * (√x.2.2)⁻¹ ^ 4 := by fun_prop
  have m2 := measurable_cmp_pnt' (ε := ε) h ϕ i
  refine chart_int hν A i (m1.mul m2) (C := ε⁻¹ * r ^ 2 * C) hr (fun x => ?_) fun x hx => ?_
  · by_cases h0 : Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2 = 0
    · simp only [h0, map_zero, mul_zero, abs_zero]; positivity
    · obtain ⟨_, a2, _⟩ := hbox ϕ x h0
      have a3 := weight_le hr a2
      have a4 : |cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2)| ≤ C := (cmp_le _ _ _).trans (hb _ _)
      have a5 : (0 : ℝ) ≤ ε⁻¹ * (√x.2.2)⁻¹ ^ 4 := by positivity
      rw [abs_mul, abs_of_nonneg a5]
      exact mul_le_mul (mul_le_mul_of_nonneg_left a3 (inv_pos.2 hε).le) a4 (abs_nonneg _) (by positivity)
  · refine hbox ϕ x fun h0 => hx ?_
    simp only [h0, map_zero, mul_zero]

theorem pr_angle (hν : 0 < ν) (hε : 0 < ε) (A : Src ν) (h : Nice (period ν ε) Φ) (ϕ : ℝ) :
    ∫ x, pr ε A Φ (ϕ, x) ∂(volume.restrict (chartDomain ν)).withDensity (dens ε)
      = ∑ i, ∫ x in chartDomain ν, A x i * (ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2)) := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_dens ε)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top), ← integral_finset_sum _ fun i _ => weight_int hν hε A h ϕ i]
  refine integral_congr_ae ?_
  filter_upwards [ae_age ν] with x hs
  have hu : 0 < √x.2.2 := Real.sqrt_pos.2 hs
  have e5 : x.2.2 ^ (-(5 / 2) : ℝ) = (√x.2.2)⁻¹ ^ 5 := by
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hs).le,
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    norm_num
  rw [dens, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, e5, pr, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2) = cc
  simp only
  field_simp

theorem pair_cyl (hν : 0 < ν) (hε : 0 < ε) (A : Src ν) (h : Nice (period ν ε) Φ) :
    ∫ z, inner ℝ (lift ν ε A z.1 z.2) (Φ z.1 z.2) ∂phase (period ν ε)
      = ∫ ϕ in Ioo (-π) π, ∑ i, ∫ x in chartDomain ν,
        A x i * (ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2)) := by
  have hmp := measurePreserving_cyl hν hε
  have mG := measurable_pr (ε := ε) (Lp.stronglyMeasurable A).measurable h
  have iG := pr_int hν hε A h
  rw [integral_congr_ae (pr_cyl hν hε A h),
    ← integral_map hmp.aemeasurable (f := pr ε A Φ) mG.aestronglyMeasurable, hmp.map_eq]
  rw [cylMeasure] at iG ⊢
  rw [integral_prod _ iG]
  exact integral_congr_ae (Eventually.of_forall fun ϕ => pr_angle hν hε A h ϕ)

/-! ### Chart tests from physical tests -/

/-- The component `i` of a physical test on the half plane at the angle `ϕ`, with the weight that the chart
needs. -/
noncomputable def tst (ε : ℝ) (m : ℕ) (ϕ : ℝ) (Φ : ℝ → E3 → E3) (i : Fin 2) (x : Pt) : ℝ :=
  ε⁻¹ * (ε * √x.2.2)⁻¹ ^ m * (√x.2.2)⁻¹ ^ 3 * cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2)

theorem contDiffAt_pnt (hε : 0 < ε) (ϕ : ℝ) {x : Pt} (hs : 0 < x.2.2) : ContDiffAt ℝ ∞ (pnt ε ϕ) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : Pt => √x.2.2) x := (by fun_prop : ContDiffAt ℝ ∞ (fun x : Pt => x.2.2) x).sqrt hs.ne'
  have hu : √x.2.2 ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h2 : ContDiffAt ℝ ∞ (fun x : Pt => (√x.2.2)⁻¹) x := h1.inv hu
  have h3 : ContDiffAt ℝ ∞ (fun x : Pt => (ε * √x.2.2)⁻¹) x := (contDiffAt_const.mul h1).inv (mul_ne_zero hε.ne' hu)
  have h4 : ContDiffAt ℝ ∞ (fun x : Pt => Real.log x.2.2) x :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun x : Pt => x.2.2) x).log hs.ne'
  refine ContDiffAt.prodMk ((by fun_prop : ContDiffAt ℝ ∞ (fun x : Pt => 2 * ε * x.1) x).add h4) ?_
  refine PiLp.contDiff_toLp.contDiffAt.comp x (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  · exact h3.mul contDiffAt_const
  · exact h3.mul contDiffAt_const
  · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : Pt => x.2.1) x).mul h2

theorem isTest_tst (hν : 0 < ν) (hε : 0 < ε) (hΦ : OffAxis (period ν ε) Φ) (m : ℕ) (ϕ : ℝ) (i : Fin 2) :
    IsTest ν (tst ε m ϕ Φ i) := by
  obtain ⟨r, hr, hbox⟩ := hΦ.nice.box hε
  have hz : ∀ x, tst ε m ϕ Φ i x ≠ 0 → |x.2.1| ≤ r ∧ r⁻¹ ≤ x.2.2 ∧ x.2.2 ≤ r := fun x hx =>
    hbox ϕ x fun h0 => hx (by simp only [tst, h0, map_zero, mul_zero])
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, r, hr, hz⟩
  · by_cases hs : 0 < x.2.2
    · have h1 : ContDiffAt ℝ ∞ (fun x : Pt => √x.2.2) x :=
        (by fun_prop : ContDiffAt ℝ ∞ (fun x : Pt => x.2.2) x).sqrt hs.ne'
      have hu : √x.2.2 ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      have h2 : ContDiffAt ℝ ∞ (fun x : Pt => (√x.2.2)⁻¹) x := h1.inv hu
      have h3 : ContDiffAt ℝ ∞ (fun x : Pt => (ε * √x.2.2)⁻¹) x := (contDiffAt_const.mul h1).inv (mul_ne_zero hε.ne' hu)
      have h4 : ContDiffAt ℝ ∞ (fun x : Pt => cmp ϕ i (Function.uncurry Φ (pnt ε ϕ x))) x :=
        (cmp ϕ i).contDiff.contDiffAt.comp x (hΦ.test.smooth.contDiffAt.comp x (contDiffAt_pnt hε ϕ hs))
      exact ((contDiffAt_const.mul (h3.pow m)).mul (h2.pow 3)).mul h4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ y : Pt in 𝓝 x, y.2.2 < r⁻¹ :=
        (by fun_prop : Continuous fun y : Pt => y.2.2).continuousAt.eventually_lt continuousAt_const
          (lt_of_le_of_lt (not_lt.1 hs) (inv_pos.2 hr))
      filter_upwards [this] with y hy
      by_contra h0
      exact absurd (hz y h0).2.1 (not_le.2 hy)
  · have e : pnt ε ϕ (x.1 + cell ν, x.2) = ((pnt ε ϕ x).1 + period ν ε, (pnt ε ϕ x).2) :=
      Prod.ext (by simp only [pnt, period]; ring) rfl
    simp only [tst, e, hΦ.test.periodic]

/-- An identity for all chart tests becomes an identity for physical tests. -/
theorem transfer (hν : 0 < ν) (hε : 0 < ε) {a b : Src ν} (m : ℕ) (Q : (Pt → ℝ) → Pt → ℝ)
    (hQ : ∀ ψ, IsTest ν ψ → ∀ i, ∫ x in chartDomain ν, b x i * Q ψ x
      = -∫ x in chartDomain ν, a x i / √x.2.2 * ψ x)
    (hΦ : OffAxis (period ν ε) Φ) {Φ' : ℝ → E3 → E3} (hΦ' : Nice (period ν ε) Φ')
    (hL : ∀ ϕ x, 0 < x.2.2 → ∀ i, Q (tst ε m ϕ Φ i) x
      = ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (Φ' (pnt ε ϕ x).1 (pnt ε ϕ x).2)) :
    ∫ z, inner ℝ (lift ν ε a z.1 z.2) (cylRad z.2 ^ m • Φ z.1 z.2) ∂phase (period ν ε)
      = -∫ z, inner ℝ (lift ν ε b z.1 z.2) (Φ' z.1 z.2) ∂phase (period ν ε) := by
  rw [pair_cyl hν hε a (hΦ.nice.radial m), pair_cyl hν hε b hΦ', ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ϕ => ?_)
  simp only
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hQ _ (isTest_tst hν hε hΦ m ϕ i) i
  have h2 : ∫ x in chartDomain ν, b x i * Q (tst ε m ϕ Φ i) x = ∫ x in chartDomain ν,
      b x i * (ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (Φ' (pnt ε ϕ x).1 (pnt ε ϕ x).2)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_age ν] with x hs
    rw [hL ϕ x hs i]
  rw [← h2, h1, neg_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_age ν] with x hs
  rw [cylRad_pnt hε, map_smul, smul_eq_mul, tst]
  field_simp

end NoFeller.RayC
