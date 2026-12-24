-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.WeakMild

@[expose] public section

/-!
# The mild formula for weak solutions of the forced heat equation
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
open NavierStokesPrevalence (Space3 IsSmoothCompactScalar IsSmoothCompactSolenoidal gradScalar divVec
  basis3 EnergySpace SatisfiesForcedHeatEq tensorNormSq gradNormSq partialDerivScalar)

theorem pot_single_int {gg : ℝ → E3 → ℝ} {AA : ℝ} (hg : L2F gg AA) {psi : E3 → ℝ} (h : Cc psi)
    (tau tt : ℝ) : IntegrableOn (fun c => ∫ y, gg (tt - c) y * ht c psi y) (Ioo (0 : ℝ) tau) := by
  obtain ⟨rho, MM, r0, hz⟩ := h.tb
  have mh : Continuous fun pp : ℝ × E3 => ht pp.1 psi pp.2 := by
    obtain ⟨C0, hC0, hb⟩ := h.bounded
    exact continuous_ht (ff := psi) ⟨h.smooth.continuous, hb⟩
  have fin : ENNReal.ofReal AA * twoN (fun x => ‖psi x‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.two_lt.ne
  refine Integrable.mono' (g := fun _ => (ENNReal.ofReal AA * twoN (fun x => ‖psi x‖ₑ)).toReal)
    (integrableOn_const (by simp)) ?_ (Eventually.of_forall fun c => ?_)
  · refine (StronglyMeasurable.integral_prod_right (f := fun c y => gg (tt - c) y * ht c psi y)
      ?_).aestronglyMeasurable
    exact ((hg.sm.comp (by fun_prop : Measurable fun pp : ℝ × E3 => (tt - pp.1, pp.2))).mul
      mh.measurable).stronglyMeasurable
  · have h1 : ‖∫ y, gg (tt - c) y * ht c psi y‖ₑ ≤ ENNReal.ofReal AA * twoN (fun x => ‖psi x‖ₑ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simp only [enorm_mul]
      exact (holder_two (hg.slice _) (mh.comp (Continuous.prodMk_right c)).measurable).trans
        (mul_le_mul' (hg.twoN_le _) (isNorm_two.ht_le h.smooth.continuous c))
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal fin).1 h1

/-- The hypotheses on a weak solution, in components. -/
structure WeakSol3 (aa bb : ℝ) (zz : Fin 3 → ℝ → E3 → ℝ) (GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ)
    (C0 AA : ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (zz i))
  growth : ∀ i, ∀ t ∈ Icc aa bb, GR (zz i t) C0
  div_free : ∀ t ∈ Icc aa bb, ∀ phi, Cc phi → ∫ x, ∑ i, zz i t x * fderiv ℝ phi x (ue i) = 0
  pair_cont : ∀ ze : Fin 3 → E3 → ℝ, (∀ i, Cc (ze i)) → (∀ x, ∑ i, fderiv ℝ (ze i) x (ue i) = 0) →
    ContinuousOn (fun t => ∫ x, ∑ i, zz i t x * ze i x) (Icc aa bb)
  tensor : ∀ j k, L2F (fun r x => GG r x j k) AA
  equation : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, Cc (et i)) →
    (∀ i, tsupport (et i) ⊆ Ioo aa bb ×ˢ univ) → (∀ p, ∑ i, dX i (et i) p = 0) →
    ∫ t in Ioo aa bb, ∫ x, ∑ i, zz i t x * adjH (et i) (t, x)
      = -∫ t in Ioo aa bb, ∫ x, ∑ j, ∑ k, GG t x j k * dX k (et j) (t, x)

theorem ptn_zero (GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (tt : ℝ) (x : E3) :
    ptn GG i 0 tt x = 0 := by
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  simp [pot]

theorem ht_zero (ff : E3 → ℝ) (x : E3) : ht 0 ff x = ff x := by
  rw [ht_real]; simp only [Real.sqrt_zero, zero_smul, sub_zero]
  rw [integral_mul_const, integral_gs, one_mul]

section
variable {aa bb C0 AA : ℝ} {zz : Fin 3 → ℝ → E3 → ℝ} {GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ}

/-- The difference of the solution and the mild formula. -/
noncomputable def ddf (aa : ℝ) (zz : Fin 3 → ℝ → E3 → ℝ) (GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ)
    (i : Fin 3) (tt : ℝ) (xx : E3) : ℝ :=
  zz i tt xx + (-ht (tt - aa) (zz i aa) xx + ptn GG i (tt - aa) tt xx)

/-- All facts on the three parts of the difference at one time. -/
theorem parts (hab : aa < bb) (hC : 0 ≤ C0) (hA : 0 ≤ AA) (h : WeakSol3 aa bb zz GG C0 AA) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ (∀ i, ∀ t ∈ Icc aa bb, GR (ht (t - aa) (zz i aa)) C1) ∧
      ∀ i, ∀ t ∈ Icc aa bb, GR (ptn GG i (t - aa) t) C1 := by
  have ha : aa ∈ Icc aa bb := ⟨le_rfl, hab.le⟩
  have fin : kmass * (ENNReal.ofReal (2 * √(bb - aa)) * ENNReal.ofReal AA) ≠ ⊤ :=
    ENNReal.mul_ne_top kmass_lt.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  set P1 := (kmass * (ENNReal.ofReal (2 * √(bb - aa)) * ENNReal.ofReal AA)).toReal
  have hP : 0 ≤ P1 := ENNReal.toReal_nonneg
  refine ⟨4 * (1 + √(bb - aa)) ^ 2 * momThree.toReal * C0 + P1 ^ 2, by positivity, fun i t ht' => ?_,
    fun i t ht' => ?_⟩
  · have st : √(t - aa) ≤ √(bb - aa) := Real.sqrt_le_sqrt (by linarith [ht'.2])
    exact ((h.growth i aa ha).heat hC ((h.meas i).comp measurable_prodMk_left) st).mono
      (by linarith [sq_nonneg P1])
  · refine (gr_of_two (CC := P1 ^ 2) (by positivity) ?_).mono (by
      have : 0 ≤ 4 * (1 + √(bb - aa)) ^ 2 * momThree.toReal * C0 := by positivity
      linarith)
    have h1 := ptn_two_le h.tensor i (tau := t - aa) (by linarith [ht'.1]) t
    have h2 : twoN (fun x => ‖ptn GG i (t - aa) t x‖ₑ) ≤ ENNReal.ofReal P1 := by
      rw [ENNReal.ofReal_toReal fin]
      refine h1.trans (mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _)
      have := Real.sqrt_le_sqrt (show t - aa ≤ bb - aa by linarith [ht'.2])
      linarith
    refine ((lpN_le_iff (by norm_num)).1 h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hP (by norm_num)]
    norm_num

/-- The mild formula. -/
theorem WeakSol3.mild (ha : 0 ≤ aa) (hab : aa < bb) (hC : 0 ≤ C0) (hA : 0 ≤ AA)
    (h : WeakSol3 aa bb zz GG C0 AA) : ∀ t ∈ Icc aa bb, ∀ i, ∀ᵐ x, zz i t x
      = ht (t - aa) (zz i aa) x - ptn GG i (t - aa) t x := by
  obtain ⟨C1, hC1, g1, g2⟩ := parts hab hC hA h
  have haI : aa ∈ Icc aa bb := ⟨le_rfl, hab.le⟩
  have m0 : ∀ i t, Measurable (zz i t) := fun i t => (h.meas i).comp measurable_prodMk_left
  have m1 : ∀ i t, Measurable (ht (t - aa) (zz i aa)) := fun i t => measurable_ht (m0 i aa) _
  have m2 : ∀ i t, Measurable (ptn GG i (t - aa) t) := fun i t => measurable_ptn h.tensor i _ _
  have mD : ∀ i t, Measurable (ddf aa zz GG i t) := fun i t => (m0 i t).add ((m1 i t).neg.add (m2 i t))
  -- polynomial growth of the three parts
  have l0 : ∀ i, ∀ t ∈ Icc aa bb, LG (zz i t) _ := fun i t ht' => (h.growth i t ht').lg hC (m0 i t)
  have l1 : ∀ i, ∀ t ∈ Icc aa bb, LG (ht (t - aa) (zz i aa)) _ := fun i t ht' =>
    (g1 i t ht').lg hC1 (m1 i t)
  have l2 : ∀ i, ∀ t ∈ Icc aa bb, LG (ptn GG i (t - aa) t) _ := fun i t ht' =>
    (g2 i t ht').lg hC1 (m2 i t)
  have int0 : ∀ {ff psi : E3 → ℝ} {C2 : ℝ}, LG ff C2 → Cc psi → Integrable fun x => ff x * psi x := by
    intro ff psi C2 hf hp
    obtain ⟨rho, MM, r0, hz⟩ := hp.tb
    simpa using hf.integrable_mul r0 hz 0
  -- the pairing splits
  have split : ∀ t ∈ Icc aa bb, ∀ ze : Fin 3 → E3 → ℝ, (∀ i, Cc (ze i)) →
      ∫ x, ∑ i, ddf aa zz GG i t x * ze i x = (∫ x, ∑ i, zz i t x * ze i x)
        - (∫ x, ∑ i, ht (t - aa) (zz i aa) x * ze i x) + ∫ x, ∑ i, ptn GG i (t - aa) t x * ze i x := by
    intro t ht' ze hz
    have i0 : Integrable fun x => ∑ i, zz i t x * ze i x :=
      integrable_finsetSum _ fun i _ => int0 (l0 i t ht') (hz i)
    have i1 : Integrable fun x => ∑ i, ht (t - aa) (zz i aa) x * ze i x :=
      integrable_finsetSum _ fun i _ => int0 (l1 i t ht') (hz i)
    have i2 : Integrable fun x => ∑ i, ptn GG i (t - aa) t x * ze i x :=
      integrable_finsetSum _ fun i _ => int0 (l2 i t ht') (hz i)
    have q := integral_add (i0.sub i1) i2
    simp only [Pi.sub_apply] at q
    rw [← integral_sub i0 i1, ← q]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ddf]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the heat part against a test
  have heatp : ∀ t, ∀ ze : Fin 3 → E3 → ℝ, (∀ i, Cc (ze i)) →
      ∫ x, ∑ i, ht (t - aa) (zz i aa) x * ze i x = ∑ i, ∫ y, zz i aa y * ht (t - aa) (ze i) y := by
    intro t ze hz
    have : ∀ i, Integrable fun x => ht (t - aa) (zz i aa) x * ze i x := fun i => by
      obtain ⟨rho, MM, r0, hz'⟩ := (hz i).tb
      have := ((l0 i aa haI).integrable_shift r0 hz' (t - aa)).integral_prod_left
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [ht_real]; rw [← integral_mul_const]; simp only [mul_assoc]
    rw [integral_finset_sum _ fun i _ => this i]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨rho, MM, r0, hz'⟩ := (hz i).tb
    exact (l0 i aa haI).symm r0 hz' _
  -- divergence
  have hdiv : ∀ t ∈ Icc aa bb, ∀ phi, Cc phi →
      ∫ x, ∑ i, ddf aa zz GG i t x * fderiv ℝ phi x (ue i) = 0 := by
    intro t ht' phi hp
    rw [split t ht' _ fun i => hp.deriv (ue i), h.div_free t ht' phi hp,
      ptn_pair_grad h.tensor hp (by linarith [ht'.1]) t, heatp t _ fun i => hp.deriv (ue i)]
    have e : ∀ i, ∫ y, zz i aa y * ht (t - aa) (fun x => fderiv ℝ phi x (ue i)) y
        = ∫ z, gs z * qq (zz i aa) (fun x => fderiv ℝ phi x (ue i)) (√(t - aa) • z) := fun i => by
      obtain ⟨rho, MM, r0, hz'⟩ := (hp.deriv (ue i)).tb
      exact (l0 i aa haI).pair_eq r0 hz' _
    have z0 : ∀ cc, ∑ i, qq (zz i aa) (fun x => fderiv ℝ phi x (ue i)) cc = 0 := fun cc => by
      have := h.div_free aa haI (fun x => phi (cc + (1 : ℝ) • x)) (hp.affine cc one_ne_zero)
      simp only [qq]
      rw [← integral_finset_sum]
      · rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        refine Finset.sum_congr rfl fun i _ => ?_
        have e2 : fderiv ℝ (fun x => phi (cc + (1 : ℝ) • x)) x = fderiv ℝ phi (x + cc) := by
          simp only [one_smul]
          rw [fderiv_comp_add_left, add_comm]
        rw [e2]
      · intro i _
        obtain ⟨rho, MM, r0, hz'⟩ := (hp.deriv (ue i)).tb
        exact (l0 i aa haI).integrable_mul r0 hz' cc
    simp only [e]
    rw [← integral_finset_sum]
    · simp only [← Finset.mul_sum, z0, mul_zero, integral_zero, sub_zero, add_zero]
    · intro i _
      obtain ⟨rho, MM, r0, hz'⟩ := (hp.deriv (ue i)).tb
      refine ((l0 i aa haI).integrable_slide r0 hz' (t - aa)).integral_prod_right.congr
        (Eventually.of_forall fun z => ?_)
      simp only; rw [integral_const_mul]; rfl
  -- continuity of the pairings
  have hcont : ∀ ze : Fin 3 → E3 → ℝ, (∀ i, Cc (ze i)) → (∀ x, ∑ i, fderiv ℝ (ze i) x (ue i) = 0) →
      ContinuousOn (fun t => ∫ x, ∑ i, ddf aa zz GG i t x * ze i x) (Icc aa bb) := by
    intro ze hz hs
    have c1 : ContinuousOn (fun t => ∑ i, ∫ y, zz i aa y * ht (t - aa) (ze i) y) (Icc aa bb) := by
      refine continuousOn_finset_sum _ fun i _ => ?_
      obtain ⟨rho, MM, r0, hz'⟩ := (hz i).tb
      exact (((l0 i aa haI).continuous_pair r0 hz').comp (continuous_id.sub continuous_const)).continuousOn
    have c2 : ContinuousOn (fun t => ∑ j, ∑ k, ∫ c in Ioo (0 : ℝ) (t - aa),
        ∫ y, GG (t - c) y j k * ht c (fun x => fderiv ℝ (ze j) x (ue k)) y) (Icc aa bb) :=
      continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun k _ =>
        pot_single_cont (h.tensor j k) hA hab ((hz j).deriv (ue k))
    refine (((h.pair_cont ze hz hs).sub c1).sub c2).congr fun t ht' => ?_
    rw [split t ht' ze hz, heatp t ze hz, ptn_pair_sol h.tensor hz hs (by linarith [ht'.1]) t,
      integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ =>
        pot_single_int (h.tensor j k) ((hz j).deriv (ue k)) _ _]
    simp only [integral_finset_sum _ fun k _ => pot_single_int (h.tensor _ k) ((hz _).deriv (ue k)) _ _]
    simp only [Pi.sub_apply]
    ring
  -- the weak equation
  have hweak : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, Cc (et i)) → (∀ i, tsupport (et i) ⊆ Ioo aa bb ×ˢ univ) →
      (∀ p, ∑ i, dX i (et i) p = 0) →
      ∫ t in Ioo aa bb, ∫ x, ∑ i, ddf aa zz GG i t x * adjH (et i) (t, x) = 0 := by
    intro et he hs hd
    have hz : ∀ t i, Cc fun x => adjH (et i) (t, x) := fun t i => (he i).adjH.slice t
    have ends : ∀ i x, et i (aa, x) = 0 ∧ et i (bb, x) = 0 := fun i x =>
      ⟨image_eq_zero_of_notMem_tsupport fun h' => lt_irrefl _ (hs i h').1.1,
        image_eq_zero_of_notMem_tsupport fun h' => lt_irrefl _ (hs i h').1.2⟩
    have sol : ∀ t x, ∑ i, fderiv ℝ (fun x => adjH (et i) (t, x)) x (ue i) = 0 := fun t x =>
      adjH_sol he hd t x
    -- the potential part as an integral over earlier times
    have pp : ∀ t ∈ Ioo aa bb, ∫ x, ∑ i, ptn GG i (t - aa) t x * adjH (et i) (t, x)
        = -∫ r in Ioo aa t, ∑ j, ∑ k, ∫ y, GG r y j k * ht (t - r) (fun x => adjH (dX k (et j)) (t, x)) y := by
      intro t ht'
      rw [ptn_pair_sol h.tensor (hz t) (sol t) (by linarith [ht'.1]) t]
      congr 1
      have e : ∀ j k, (fun x => fderiv ℝ (fun x => adjH (et j) (t, x)) x (ue k))
          = fun x => adjH (dX k (et j)) (t, x) := fun j k => funext fun x => by
        rw [fderiv_slice (he j).adjH, dX_adjH (he j)]
      simp only [e]
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [ht'.1]), ← intervalIntegral.integral_of_le ht'.1.le]
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t - aa) (fun r =>
        ∑ j, ∑ k, ∫ y, GG r y j k * ht (t - r) (fun x => adjH (dX k (et j)) (t, x)) y) t
      simp only [sub_sub_cancel, sub_zero] at this
      exact this
    have sng := fun j k => pot_single (h.tensor j k) hA hab ((he j).dX k) fun x => by
      have : (bb, x) ∉ tsupport (dX k (et j)) := fun h' =>
        lt_irrefl _ (hs j (tsupport_fderiv_apply_subset ℝ _ h')).1.2
      exact image_eq_zero_of_notMem_tsupport this
    have pint : ∀ᵐ t ∂(volume.restrict (Ioo aa bb)),
        ∫ x, ∑ i, ptn GG i (t - aa) t x * adjH (et i) (t, x) = -∑ j, ∑ k, ∫ r in Ioo aa t,
          ∫ y, GG r y j k * ht (t - r) (fun x => adjH (dX k (et j)) (t, x)) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_all_iff.2 fun j => ae_all_iff.2 fun k => (sng j k).2.1] with t ht' hi
      rw [pp t ht', integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
      simp only [integral_finset_sum _ fun k _ => hi _ k]
    have ip : IntegrableOn (fun t => ∫ x, ∑ i, ptn GG i (t - aa) t x * adjH (et i) (t, x)) (Ioo aa bb) := by
      have isum : IntegrableOn (fun t => -∑ j, ∑ k, ∫ r in Ioo aa t,
          ∫ y, GG r y j k * ht (t - r) (fun x => adjH (dX k (et j)) (t, x)) y) (Ioo aa bb) :=
        (integrable_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ => (sng j k).1).neg
      exact isum.congr (pint.mono fun t ht' => ht'.symm)
    have vp : ∫ t in Ioo aa bb, ∫ x, ∑ i, ptn GG i (t - aa) t x * adjH (et i) (t, x)
        = ∑ j, ∑ k, ∫ r in Ioo aa bb, ∫ y, GG r y j k * dX k (et j) (r, y) := by
      rw [integral_congr_ae pint, integral_neg, integral_finset_sum _ fun j _ =>
        integrable_finsetSum _ fun k _ => (sng j k).1]
      simp only [integral_finset_sum _ fun k _ => (sng _ k).1, fun j k => (sng j k).2.2]
      simp
    -- the heat part
    have hp0 : ∀ i, ∫ t in Ioo aa bb, ∫ x, ht (t - aa) (zz i aa) x * adjH (et i) (t, x) = 0 := fun i =>
      heat_part_weak hab (l0 i aa haI) (he i) (fun x => (ends i x).1) fun x => (ends i x).2
    -- bounded functions of time are integrable
    have bint : ∀ (FF : Fin 3 → ℝ → E3 → ℝ) (C2 : ℝ), (∀ i, Measurable (Function.uncurry (FF i))) →
        (∀ i, ∀ t ∈ Icc aa bb, LG (FF i t) C2) → ∀ i,
        IntegrableOn (fun t => ∫ x, FF i t x * adjH (et i) (t, x)) (Ioo aa bb) := by
      intro FF C2 mF hF i
      obtain ⟨rho, MM, r0, hb⟩ := (he i).adjH.tb_slices
      refine Integrable.mono' (g := fun _ => MM * (max C2 0 * (1 + (rho + ‖(0 : E3)‖)) ^ 3))
        (integrableOn_const (by simp)) ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun t ht' => ?_)
      · refine (StronglyMeasurable.integral_prod_right (f := fun t x => FF i t x * adjH (et i) (t, x))
          ?_).aestronglyMeasurable
        exact ((mF i).mul (he i).adjH.smooth.continuous.measurable).stronglyMeasurable
      · have := (hF i t (Ioo_subset_Icc_self ht')).abs_qq_le r0 (hb t) 0
        simpa [qq] using this
    have mhp : ∀ i, Measurable (Function.uncurry fun t => ht (t - aa) (zz i aa)) := fun i => by
      have cg := continuous_gs.measurable
      have mz := m0 i aa
      refine (StronglyMeasurable.integral_prod_right (f := fun (pp : ℝ × E3) (z : E3) =>
        gs z • zz i aa (pp.2 - √(pp.1 - aa) • z)) ?_).measurable
      exact (by fun_prop : Measurable fun qq : (ℝ × E3) × E3 =>
        gs qq.2 • zz i aa (qq.1.2 - √(qq.1.1 - aa) • qq.2)).stronglyMeasurable
    have iz := bint zz _ h.meas l0
    have ih := bint (fun i t => ht (t - aa) (zz i aa)) _ mhp l1
    have sz : ∀ t ∈ Ioo aa bb, ∫ x, ∑ i, zz i t x * adjH (et i) (t, x)
        = ∑ i, ∫ x, zz i t x * adjH (et i) (t, x) := fun t ht' =>
      integral_finset_sum _ fun i _ => int0 (l0 i t (Ioo_subset_Icc_self ht')) (hz t i)
    have sh : ∀ t ∈ Ioo aa bb, ∫ x, ∑ i, ht (t - aa) (zz i aa) x * adjH (et i) (t, x)
        = ∑ i, ∫ x, ht (t - aa) (zz i aa) x * adjH (et i) (t, x) := fun t ht' =>
      integral_finset_sum _ fun i _ => int0 (l1 i t (Ioo_subset_Icc_self ht')) (hz t i)
    have Iz : IntegrableOn (fun t => ∫ x, ∑ i, zz i t x * adjH (et i) (t, x)) (Ioo aa bb) :=
      IntegrableOn.congr_fun (integrable_finsetSum _ fun i _ => iz i) (fun t ht' => (sz t ht').symm)
        measurableSet_Ioo
    have Ih : IntegrableOn (fun t => ∫ x, ∑ i, ht (t - aa) (zz i aa) x * adjH (et i) (t, x)) (Ioo aa bb) :=
      IntegrableOn.congr_fun (integrable_finsetSum _ fun i _ => ih i) (fun t ht' => (sh t ht').symm)
        measurableSet_Ioo
    have vh : ∫ t in Ioo aa bb, ∫ x, ∑ i, ht (t - aa) (zz i aa) x * adjH (et i) (t, x) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioo sh, integral_finset_sum _ fun i _ => ih i]
      exact Finset.sum_eq_zero fun i _ => hp0 i
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht' => split t (Ioo_subset_Icc_self ht') _ (hz t)]
    have q := integral_add (Iz.sub Ih) ip
    simp only [Pi.sub_apply] at q
    rw [q, integral_sub Iz Ih, vh, h.equation et he hs hd, vp]
    -- the tensor terms
    have tj : ∀ j k, IntegrableOn (fun t => ∫ x, GG t x j k * dX k (et j) (t, x)) (Ioo aa bb) ∧
        ∀ t, Integrable fun x => GG t x j k * dX k (et j) (t, x) := by
      intro j k
      obtain ⟨rho, MM, r0, hb⟩ := ((he j).dX k).tb_slices
      have hLG : ∀ r, LG (fun x => GG r x j k) _ := fun r =>
        lg_of_two hA ((h.tensor j k).slice r) ((h.tensor j k).bd r)
      refine ⟨Integrable.mono' (g := fun _ => MM * (max (AA * (volume (Metric.ball (0 : E3) 1)).toReal
        ^ (1 / 2 : ℝ)) 0 * (1 + (rho + ‖(0 : E3)‖)) ^ 3)) (integrableOn_const (by simp)) ?_
        (Eventually.of_forall fun t => ?_), fun t => by simpa using (hLG t).integrable_mul r0 (hb t) 0⟩
      · refine (StronglyMeasurable.integral_prod_right (f := fun t x => GG t x j k * dX k (et j) (t, x))
          ?_).aestronglyMeasurable
        exact ((h.tensor j k).sm.mul ((he j).dX k).smooth.continuous.measurable).stronglyMeasurable
      · have := (hLG t).abs_qq_le r0 (hb t) 0
        simpa [qq] using this
    have e3 : ∀ t, ∫ x, ∑ j, ∑ k, GG t x j k * dX k (et j) (t, x)
        = ∑ j, ∑ k, ∫ x, GG t x j k * dX k (et j) (t, x) := fun t => by
      rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => (tj j k).2 t]
      exact Finset.sum_congr rfl fun j _ => integral_finset_sum _ fun k _ => (tj j k).2 t
    simp only [e3]
    rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => (tj j k).1]
    simp only [integral_finset_sum _ fun k _ => (tj _ k).1]
    ring
  -- growth
  have gD : ∀ i, ∀ t ∈ Icc aa bb, GR (ddf aa zz GG i t) (2 * C0 + 2 * (2 * C1 + 2 * C1)) := fun i t ht' =>
    (h.growth i t ht').add ((g1 i t ht').neg.add (g2 i t ht') hC1 hC1 (m1 i t).neg) hC (by positivity)
      (m0 i t)
  set C2 := 2 * C0 + 2 * (2 * C1 + 2 * C1) with hC2
  have C20 : 0 ≤ C2 := by positivity
  let dd : ℝ → E3 → E3 := fun t x => WithLp.toLp 2 fun i => ddf aa zz GG i t x
  have inn : ∀ t x (ww : E3), inner ℝ (dd t x) ww = ∑ i, ddf aa zz GG i t x * ww i := fun t x ww => by
    simp [dd, PiLp.inner_apply, mul_comm]
  have sqi : ∀ i, ∀ t ∈ Icc aa bb, ∀ R, 0 < R →
      IntegrableOn (fun x => ddf aa zz GG i t x ^ 2) (Metric.ball (0 : E3) R) ∧
      ∫ x in Metric.ball (0 : E3) R, ddf aa zz GG i t x ^ 2 ≤ C2 * (1 + R ^ (3 / 4 : ℝ)) ^ 2 := by
    intro i t ht' R hR
    have h1 := gD i t ht' R hR
    have e : ∀ x, ENNReal.ofReal (ddf aa zz GG i t x ^ 2) = ‖ddf aa zz GG i t x‖ₑ ^ (2 : ℝ) := fun x => by
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
      norm_num
    have ms : AEStronglyMeasurable (fun x => ddf aa zz GG i t x ^ 2)
        (volume.restrict (Metric.ball (0 : E3) R)) := ((mD i t).pow_const 2).aestronglyMeasurable
    refine ⟨⟨ms, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
      simp only [e]
      exact h1.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) ms]
      simp only [e]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have nsq : ∀ t x, ‖dd t x‖ ^ 2 = ∑ i, ddf aa zz GG i t x ^ 2 := fun t x => by
    rw [EuclideanSpace.norm_sq_eq]; simp [dd]
  have mdd : ∀ t, Measurable (dd t) := fun t =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.2 fun i => mD i t)
  have hz : SatisfiesForcedHeatEq aa bb (fun _ _ _ _ => 0) dd := by
    refine .ofWeakJoint (fun s hs R hR => ?_) (fun s hs phi hphi => ?_) (fun et het hc hsub hd => ?_)
    · rw [memLp_two_iff_integrable_sq_norm (mdd s).aestronglyMeasurable]
      simp only [nsq]
      exact integrable_finsetSum _ fun i _ => (sqi i s hs R hR).1
    · simp only [inn]
      exact hdiv s hs phi ⟨hphi.1, hphi.2⟩
    · have he : ∀ i, Cc fun p => et p i := fun i =>
        ⟨(EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp het,
          hc.comp_left (g := fun v : E3 => v i) rfl⟩
      have hj : ∀ s y, NavierStokesPrevalence.Recovery.heatIntegrand (fun _ _ _ _ => 0) dd et (s, y)
          = -∑ i, ddf aa zz GG i s y * adjH (fun p => et p i) (s, y) := by
        intro s y
        simp only [NavierStokesPrevalence.Recovery.heatIntegrand, zero_mul, Finset.sum_const_zero, sub_zero]
        rw [inn]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [NavierStokesPrevalence.Recovery.heatAdj_apply het]
        congr 1
        rw [adjH]
        congr 1
        have hh := ((het.differentiable (by simp) (s, y)).hasFDerivAt)
        have h2 := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp (s, y) hh
        have h3 : fderiv ℝ (fun p => et p i) (s, y) = _ := h2.fderiv
        rw [dT, h3]; rfl
      simp only [hj, integral_neg]
      rw [hweak _ he (fun i => ?_) (fun p => ?_), neg_zero]
      · exact (NavierStokesPrevalence.Recovery.tsupport_comp_apply_subset et i).trans hsub
      · have := hd p.1 p.2
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => (fderiv_slice (he i) p.1 p.2 i).symm
  have main := NavierStokesPrevalence.Recovery.forced_heat_recovery (z_init := 0) (d := 3 / 4)
    (C_poly := √(3 * C2)) ha hab (by norm_num) (by norm_num) (Real.sqrt_nonneg _) (fun i k => ?_) hz
    (fun s hs R hR => ?_) (fun et het => ⟨?_, ?_⟩)
  · obtain ⟨zH, gradZ, _, _, hae, _, _, hen⟩ := main
    intro t ht' i
    have h1 := hen t ht'
    have h2 : 0 ≤ ∫ r in Ioo aa t, ∫ y : Space3, gradNormSq gradZ r y :=
      integral_nonneg fun r => integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : ‖zH t‖ ^ 2 ≤ 0 := by
      have z2 : ∫ r in Ioo aa t, ∫ y : Space3, tensorNormSq ((fun _ _ _ _ => (0 : ℝ) :
          ℝ → Space3 → Fin 3 → Fin 3 → ℝ) r y) = 0 := by simp [tensorNormSq]
      rw [z2, norm_zero] at h1
      linarith
    have h4 : zH t = 0 := by
      have : ‖zH t‖ = 0 := by nlinarith [norm_nonneg (zH t)]
      exact norm_eq_zero.1 this
    have h5 := hae t ht'
    rw [h4] at h5
    have h6 : ((0 : EnergySpace).1 : Space3 → Space3) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
    filter_upwards [h5, h6] with x q1 q2
    rw [q2] at q1
    have q3 : ddf aa zz GG i t x = 0 := by
      have := congrArg (fun v : E3 => v i) q1
      simpa [dd] using this.symm
    rw [ddf] at q3
    linarith
  · exact MemLp.zero'
  · simp only [nsq]
    rw [integral_finset_sum _ fun i _ => (sqi i s hs R hR).1, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i, ∫ x in Metric.ball (0 : E3) R, ddf aa zz GG i s x ^ 2
        ≤ ∑ _i : Fin 3, C2 * (1 + R ^ (3 / 4 : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ => (sqi i s hs R hR).2
      _ = _ := by simp; ring
  · simp only [inn]
    exact hcont (fun i x => et x i) (fun i => ⟨(EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp het.1.1,
      het.1.2.comp_left (g := fun v : E3 => v i) rfl⟩) het.2
  · have z1 : ∀ x, dd aa x = 0 := fun x => by
      ext i
      change ddf aa zz GG i aa x = 0
      rw [ddf, sub_self, ht_zero, ptn_zero]; ring
    have h6 : ((0 : EnergySpace).1 : Space3 → Space3) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
    simp only [z1, inner_zero_left, integral_zero]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [h6] with x hx
    rw [hx]; simp

end

end NoFeller.Ray
