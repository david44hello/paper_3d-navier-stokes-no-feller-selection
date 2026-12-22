-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Oseen

@[expose] public section

/-!
# The mild representative of a bounded weak solution
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A function that is continuous on a strip and zero outside is measurable. -/
theorem sm_strip {FF : Type} [NormedAddCommGroup FF] [NormedSpace ℝ FF] [FiniteDimensional ℝ FF]
    {ff : ℝ × E3 → FF} {aa bb : ℝ} (hf : ContinuousOn ff (Ioo aa bb ×ˢ univ)) :
    StronglyMeasurable fun p : ℝ × E3 => (Ioo aa bb).indicator (fun t => ff (t, p.2)) p.1 := by
  have : ProperSpace FF := FiniteDimensional.proper ℝ _
  have : SecondCountableTopology FF := secondCountable_of_proper
  borelize FF
  have hS : MeasurableSet (Ioo aa bb ×ˢ (univ : Set E3)) := measurableSet_Ioo.prod MeasurableSet.univ
  have e : (fun p : ℝ × E3 => (Ioo aa bb).indicator (fun t => ff (t, p.2)) p.1)
      = (Ioo aa bb ×ˢ (univ : Set E3)).piecewise ff fun _ => 0 := by
    classical
    funext pp
    by_cases h : pp ∈ Ioo aa bb ×ˢ (univ : Set E3)
    · rw [piecewise_eq_of_mem _ _ _ h, indicator_of_mem h.1]
    · rw [piecewise_eq_of_notMem _ _ _ h, indicator_of_notMem fun q => h ⟨q, mem_univ _⟩]
  rw [e]
  exact (ContinuousOn.measurable_piecewise hf continuousOn_const hS).stronglyMeasurable

/-- The right-hand side of the mild formula with a fixed initial time is continuous. -/
theorem continuousOn_mildR {ff : E3 → ℝ} {GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ} (mf : Measurable ff)
    (mG : ∀ j k, Measurable (Function.uncurry fun r x => GG r x j k)) {CC s1 : ℝ} (hC : 0 ≤ CC)
    (hf : ∀ x, |ff x| ≤ CC) (hG : ∀ j k, ∀ r ∈ Ioo s1 1, ∀ x, |GG r x j k| ≤ CC) (h1 : 0 ≤ s1) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × E3 => ht (p.1 - s1) ff p.2 - ptn GG i (p.1 - s1) p.1 p.2)
      (Ioo s1 1 ×ˢ univ) := by
  refine ContinuousOn.sub ?_ ?_
  · exact (continuousOn_ht mf hf).comp (f := fun p : ℝ × E3 => (p.1 - s1, p.2)) (by fun_prop)
      fun p hp => ⟨sub_pos.2 hp.1.1, mem_univ _⟩
  · exact continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun k _ =>
      continuousOn_pot (integrable_kker i j k) (sm_kker i j k).measurable (mG j k) hC (hG j k) h1

/-- The potential is continuous in its initial time. -/
theorem tendsto_pot_start {ka : E3 → ℝ} (hk : Integrable ka) (mk : Measurable ka) {gg : ℝ → E3 → ℝ}
    (mg : Measurable (Function.uncurry gg)) {a0 s t CC : ℝ} (hC : 0 ≤ CC)
    (hg : ∀ r ∈ Ioo a0 1, ∀ x, |gg r x| ≤ CC) (hs : a0 < s) (hst : s < t) (ht1 : t < 1) (x : E3)
    {sn : ℕ → ℝ} (hn : ∀ n, s < sn n) (hl : Tendsto sn atTop (𝓝 s)) :
    Tendsto (fun n => pot (fun z r x => ka z * gg r x) (t - sn n) t x) atTop
      (𝓝 (pot (fun z r x => ka z * gg r x) (t - s) t x)) := by
  have mS : ∀ tau : ℝ, MeasurableSet (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) := fun tau =>
    measurableSet_Ioo.prod MeasurableSet.univ
  let FF : ℝ × E3 → ℝ := fun pp => (√pp.1)⁻¹ • (ka pp.2 * gg (t - pp.1) (x - √pp.1 • pp.2))
  have mF : Measurable FF := (by fun_prop : Measurable fun pp : ℝ × E3 => (√pp.1)⁻¹).smul
    ((mk.comp measurable_snd).mul (mg.comp (by fun_prop : Measurable fun pp : ℝ × E3 =>
      (t - pp.1, x - √pp.1 • pp.2))))
  have e : ∀ tau, tau ≤ t - s → pot (fun z r x => ka z * gg r x) tau t x
      = ∫ pp in Ioo (0 : ℝ) (t - s) ×ˢ (univ : Set E3), (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)).indicator FF pp := by
    intro tau htau
    rw [setIntegral_indicator (mS tau)]
    have : Ioo (0 : ℝ) (t - s) ×ˢ (univ : Set E3) ∩ Ioo (0 : ℝ) tau ×ˢ univ = Ioo (0 : ℝ) tau ×ˢ univ :=
      inter_eq_right.2 (prod_mono (Ioo_subset_Ioo_right htau) subset_rfl)
    rw [this]; rfl
  rw [e (t - s) le_rfl]
  simp only [fun n => e (t - sn n) (by linarith [hn n])]
  refine tendsto_integral_of_dominated_convergence (fun pp => (√pp.1)⁻¹ * (|ka pp.2| * CC))
    (fun n => (mF.indicator (mS _)).aestronglyMeasurable)
    (integrableOn_weight (by linarith) (hk.abs.mul_const _)) (fun n => ?_) ?_
  · refine (ae_restrict_mem (mS _)).mono fun pp hp => ?_
    have b1 : ‖FF pp‖ ≤ (√pp.1)⁻¹ * (|ka pp.2| * CC) := by
      simp only [FF]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
      exact hg _ ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ _
    by_cases h : pp ∈ Ioo (0 : ℝ) (t - sn n) ×ˢ (univ : Set E3)
    · rw [indicator_of_mem h]; exact b1
    · rw [indicator_of_notMem h, norm_zero]; positivity
  · refine (ae_restrict_mem (mS _)).mono fun pp hp => ?_
    rw [indicator_of_mem hp]
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ n in atTop, sn n < t - pp.1 := hl.eventually (gt_mem_nhds (by linarith [hp.1.2]))
    filter_upwards [this] with n h
    rw [indicator_of_mem (show pp ∈ Ioo (0 : ℝ) (t - sn n) ×ˢ (univ : Set E3) from
      ⟨⟨hp.1.1, by linarith⟩, mem_univ _⟩)]

/-- A bounded weak solution has a representative that is a mild solution, from times close to the
beginning of the interval on which it is bounded. -/
theorem PhysWeak.exists_rep {uu : Fin 3 → ℝ → E3 → ℝ} (h : PhysWeak uu) {s0 MM del : ℝ} (hs0 : 0 ≤ s0)
    (hs01 : s0 < 1) (hM : 0 ≤ MM) (hb : ∀ i, ∀ t ∈ Ioo s0 1, ∀ x, |uu i t x| ≤ MM) (hdel : 0 < del) :
    ∃ s1, s0 < s1 ∧ s1 < s0 + del ∧ s1 < 1 ∧ ∃ vv : ℝ → E3 → E3, Mild KO s1 1 (3 * MM) vv ∧
      ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo s1 1 →
        ∀ i, vv p.1 p.2 i = uu i p.1 p.2 := by
  have H := h.ae_mild hs0 hM hb
  have hbp : ∀ j k, ∀ t ∈ Ioo s0 1, ∀ x, |prd uu j k t x| ≤ MM * MM := fun j k t ht x => by
    rw [prd, abs_mul]; exact mul_le_mul (hb j t ht x) (hb k t ht x) (abs_nonneg _) hM
  -- a good initial time in any interval
  have pick : ∀ {pp : ℝ → Prop}, (∀ᵐ s ∂(volume.restrict (Ioo s0 1)), pp s) → ∀ a b, s0 ≤ a → a < b → b ≤ 1 →
      ∃ s ∈ Ioo a b, pp s := by
    intro pp hp a b ha hab hb1
    have h1 : ∀ᵐ s ∂(volume.restrict (Ioo a b)), pp s :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb1) hp
    have h2 : (volume.restrict (Ioo a b)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp [hab]
    have : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.2 h2
    obtain ⟨s, q1, q2⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨s, q2, q1⟩
  obtain ⟨s1, hs1, good1⟩ := pick H s0 (min 1 (s0 + del)) le_rfl (lt_min hs01 (by linarith)) (min_le_left _ _)
  have s1lt : s1 < 1 := hs1.2.trans_le (min_le_left _ _)
  have s1p : 0 ≤ s1 := hs0.trans hs1.1.le
  have sub1 : ∀ {r}, r ∈ Ioo s1 1 → r ∈ Ioo s0 1 := fun hr => ⟨hs1.1.trans hr.1, hr.2⟩
  refine ⟨s1, hs1.1, hs1.2.trans_le (min_le_right _ _), s1lt, ?_⟩
  set CB0 := max MM (MM * MM)
  have CB00 : 0 ≤ CB0 := hM.trans (le_max_left _ _)
  let cc : Fin 3 → ℝ × E3 → ℝ := fun i p => ht (p.1 - s1) (uu i s1) p.2
    - ptn (fun r x j k => prd uu j k r x) i (p.1 - s1) p.1 p.2
  have c0 : ∀ i, ContinuousOn (cc i) (Ioo s1 1 ×ˢ univ) := fun i =>
    continuousOn_mildR ((h.meas i).comp measurable_prodMk_left) (fun j k => h.prd_meas j k) CB00
      (fun x => (hb i s1 ⟨hs1.1, s1lt⟩ x).trans (le_max_left _ _))
      (fun j k r hr x => (hbp j k r (sub1 hr) x).trans (le_max_right _ _)) s1p i
  let ff : ℝ × E3 → E3 := fun p => WithLp.toLp 2 fun i => cc i p
  have cf : ContinuousOn ff (Ioo s1 1 ×ˢ univ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn (continuousOn_pi.2 c0)
  let vv : ℝ → E3 → E3 := fun t x => (Ioo s1 1).indicator (fun t => ff (t, x)) t
  have sv : StronglyMeasurable (Function.uncurry vv) := sm_strip cf
  have vm : ∀ {t}, t ∈ Ioo s1 1 → ∀ x, vv t x = ff (t, x) := fun ht x => indicator_of_mem ht _
  have oS : IsOpen (Ioo s1 1 ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  have cv : ContinuousOn (Function.uncurry vv) (Ioo s1 1 ×ˢ univ) := cf.congr fun p hp => vm hp.1 p.2
  -- the representative agrees with the solution almost everywhere
  have ae1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo s1 1 →
      ∀ i, vv p.1 p.2 i = uu i p.1 p.2 := by
    have ms : MeasurableSet {p : ℝ × E3 | p.1 ∈ Ioo s1 1 → ∀ i, vv p.1 p.2 i = uu i p.1 p.2} := by
      have m1 : MeasurableSet {p : ℝ × E3 | ∀ i, vv p.1 p.2 i = uu i p.1 p.2} := by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_coord3 sv.measurable i) (h.meas i)
      have m2 : MeasurableSet {p : ℝ × E3 | p.1 ∈ Ioo s1 1} := measurable_fst measurableSet_Ioo
      have : {p : ℝ × E3 | p.1 ∈ Ioo s1 1 → ∀ i, vv p.1 p.2 i = uu i p.1 p.2}
          = {p : ℝ × E3 | p.1 ∈ Ioo s1 1}ᶜ ∪ {p : ℝ × E3 | ∀ i, vv p.1 p.2 i = uu i p.1 p.2} := by
        ext p; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
      rw [this]; exact m2.compl.union m1
    refine (Measure.ae_prod_mem_iff_ae_ae_mem ms).2 ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 good1] with t ht
    by_cases h1 : t ∈ Ioo s1 1
    · filter_upwards [ae_all_iff.2 (ht h1)] with x hx _ i
      change vv t x i = uu i t x
      rw [vm h1, hx i]
    · exact Eventually.of_forall fun x h' => absurd h' h1
  -- the bound
  have bc : ∀ i, ∀ p ∈ Ioo s1 1 ×ˢ (univ : Set E3), |cc i p| ≤ MM := by
    intro i
    have oO : IsOpen ((Ioo s1 1 ×ˢ (univ : Set E3)) ∩ (fun p => |cc i p|) ⁻¹' Ioi MM) :=
      (c0 i).abs.isOpen_inter_preimage oS isOpen_Ioi
    have nO : ((volume : Measure ℝ).prod (volume : Measure E3))
        ((Ioo s1 1 ×ˢ (univ : Set E3)) ∩ (fun p => |cc i p|) ⁻¹' Ioi MM) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae1] with p hp hq
      have h1 := hp hq.1.1 i
      rw [vm hq.1.1] at h1
      have h2 := hb i p.1 (sub1 hq.1.1) p.2
      rw [← h1] at h2
      exact absurd h2 (not_le.2 hq.2)
    have := (oO.measure_eq_zero_iff _).1 nO
    intro p hp
    by_contra hc
    have : p ∈ (∅ : Set (ℝ × E3)) := by rw [← this]; exact ⟨hp, not_le.1 hc⟩
    exact this
  have bv : ∀ t ∈ Ioo s1 1, ∀ x, ‖vv t x‖ ≤ 3 * MM := fun t ht x => by
    rw [vm ht]
    refine (norm_le_sum3 _).trans ?_
    calc ∑ i, |(ff (t, x)) i| ≤ ∑ _i : Fin 3, MM := Finset.sum_le_sum fun i _ => bc i (t, x) ⟨ht, mem_univ _⟩
      _ = 3 * MM := by simp
  have bci : ∀ t ∈ Ioo s1 1, ∀ x i, |vv t x i| ≤ MM := fun t ht x i => by
    rw [vm ht]; exact bc i (t, x) ⟨ht, mem_univ _⟩
  have bt : ∀ j k, ∀ r ∈ Ioo s1 1, ∀ x, |tns vv r x j k| ≤ MM * MM := fun j k r hr x => by
    rw [tns, abs_mul]; exact mul_le_mul (bci r hr x j) (bci r hr x k) (abs_nonneg _) hM
  have mt : ∀ j k, Measurable (Function.uncurry fun r x => tns vv r x j k) := fun j k =>
    (measurable_coord3 sv.measurable j).mul (measurable_coord3 sv.measurable k)
  have slc : ∀ {s}, s ∈ Ioo s1 1 → Continuous (vv s) := fun hs => slice_cont cv hs
  -- the formula for good initial times
  have aet : ∀ j k, ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo s1 1 →
      prd uu j k p.1 p.2 = tns vv p.1 p.2 j k := fun j k => by
    filter_upwards [ae1] with p hp h1
    rw [prd, tns, hp h1 j, hp h1 k]
  have good : ∀ᵐ s ∂(volume.restrict (Ioo s0 1)), s ∈ Ioo s1 1 → ∀ i, ∀ t ∈ Ioo s 1, ∀ x,
      vv t x i = ht (t - s) (fun y => vv s y i) x - ptn (tns vv) i (t - s) t x := by
    have ae2 := ae_restrict_of_ae (s := Ioo s0 1) (Measure.ae_ae_of_ae_prod ae1)
    filter_upwards [H, ae2] with s hs hs2 hsm i
    have hsp : 0 ≤ s := s1p.trans hsm.1.le
    have oU : IsOpen (Ioo s 1 ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
    have subU : Ioo s 1 ×ˢ (univ : Set E3) ⊆ Ioo s1 1 ×ˢ univ :=
      prod_mono (Ioo_subset_Ioo_left hsm.1.le) subset_rfl
    have cR : ContinuousOn (fun p : ℝ × E3 => ht (p.1 - s) (fun y => vv s y i) p.2
        - ptn (tns vv) i (p.1 - s) p.1 p.2) (Ioo s 1 ×ˢ univ) :=
      continuousOn_mildR (measurable_coord3 (slc hsm).measurable i) mt CB00
        (fun x => (bci s hsm x i).trans (le_max_left _ _))
        (fun j k r hr x => (bt j k r ⟨hsm.1.trans hr.1, hr.2⟩ x).trans (le_max_right _ _)) hsp i
    have cL : ContinuousOn (fun p : ℝ × E3 => vv p.1 p.2 i) (Ioo s 1 ×ˢ univ) :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn (cv.mono subU)
    have mR : Measurable fun p : ℝ × E3 => (Ioo s 1).indicator (fun t => ht (t - s) (fun y => vv s y i) p.2
        - ptn (tns vv) i (t - s) t p.2) p.1 := (sm_strip cR).measurable
    -- equality almost everywhere
    have ae3 : ∀ᵐ t : ℝ, t ∈ Ioo s 1 → ∀ᵐ x, vv t x i = ht (t - s) (fun y => vv s y i) x
        - ptn (tns vv) i (t - s) t x := by
      have ae4 := Measure.ae_ae_of_ae_prod ae1
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hs, ae4] with t h1 h2 htm
      have htm1 : t ∈ Ioo s1 1 := ⟨hsm.1.trans htm.1, htm.2⟩
      filter_upwards [h1 htm i, h2] with x h3 h4
      rw [h4 htm1 i, h3]
      congr 1
      · rw [ht_real, ht_real]
        refine integral_congr_ae ?_
        filter_upwards [ae_affine hs2 x (Real.sqrt_pos.2 (sub_pos.2 htm.1)).ne'] with z hz
        rw [hz hsm i]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        refine integral_congr_ae ?_
        filter_upwards [ae_parabolic (aet j k) t x (t - s),
          ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq hq2
        rw [hq ⟨by linarith [hq2.1.2, hsm.1], by linarith [hq2.1.1, htm.2]⟩]
    have ae5 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo s 1 →
        vv p.1 p.2 i = (Ioo s 1).indicator (fun t => ht (t - s) (fun y => vv s y i) p.2
          - ptn (tns vv) i (t - s) t p.2) p.1 := by
      have ms : MeasurableSet {p : ℝ × E3 | p.1 ∈ Ioo s 1 →
          vv p.1 p.2 i = (Ioo s 1).indicator (fun t => ht (t - s) (fun y => vv s y i) p.2
            - ptn (tns vv) i (t - s) t p.2) p.1} := by
        have m1 := measurableSet_eq_fun (measurable_coord3 sv.measurable i) mR
        have m2 : MeasurableSet {p : ℝ × E3 | p.1 ∈ Ioo s 1} := measurable_fst measurableSet_Ioo
        refine (m2.compl.union m1).congr ?_
        ext p; simp only [mem_setOf_eq, mem_union, mem_compl_iff, Function.uncurry]; tauto
      refine (Measure.ae_prod_mem_iff_ae_ae_mem ms).2 ?_
      filter_upwards [ae3] with t ht1
      by_cases h1 : t ∈ Ioo s 1
      · filter_upwards [ht1 h1] with x hx _
        rw [indicator_of_mem h1]; exact hx
      · exact Eventually.of_forall fun x h' => absurd h' h1
    have eqon := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ).prod (volume : Measure E3))
      (U := Ioo s 1 ×ˢ (univ : Set E3)) (f := fun p => vv p.1 p.2 i)
      (g := fun p => ht (p.1 - s) (fun y => vv s y i) p.2 - ptn (tns vv) i (p.1 - s) p.1 p.2)
      ((ae_restrict_iff' oU.measurableSet).2 (ae5.mono fun p hp hq => by
        beta_reduce
        rw [hp hq.1, indicator_of_mem hq.1])) oU cL cR
    intro t ht1 x
    exact eqon (show (t, x) ∈ Ioo s 1 ×ˢ (univ : Set E3) from ⟨ht1, mem_univ _⟩)
  refine ⟨vv, ⟨sv, cv, bv, fun s t hs hst ht1 x => ?_⟩, ae1⟩
  -- every initial time by approximation
  have hsm : s ∈ Ioo s1 1 := ⟨hs, hst.trans ht1⟩
  have seq : ∀ n : ℕ, ∃ s' ∈ Ioo s (min t (s + ((n : ℝ) + 1)⁻¹)), s' ∈ Ioo s1 1 → ∀ i, ∀ t ∈ Ioo s' 1, ∀ x,
      vv t x i = ht (t - s') (fun y => vv s' y i) x - ptn (tns vv) i (t - s') t x := fun n =>
    pick good s _ (hs1.1.le.trans hs.le) (lt_min hst (by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith)) ((min_le_left _ _).trans ht1.le)
  choose sn hsn hgn using seq
  have sl : Tendsto sn atTop (𝓝 s) := by
    have t0 : Tendsto (fun n : ℕ => s + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (s + 0)) :=
      tendsto_const_nhds.add tendsto_inv_nat'
    rw [add_zero] at t0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun n => (hsn n).1.le)
      fun n => ((hsn n).2.trans_le (min_le_right _ _)).le
  have snm : ∀ n, sn n ∈ Ioo s1 1 := fun n => ⟨hs.trans (hsn n).1, ((hsn n).2.trans_le (min_le_left _ _)).trans ht1⟩
  have snt : ∀ n, sn n < t := fun n => (hsn n).2.trans_le (min_le_left _ _)
  ext i
  have fml : ∀ n, vv t x i = ht (t - sn n) (fun y => vv (sn n) y i) x - ptn (tns vv) i (t - sn n) t x :=
    fun n => hgn n (snm n) i t ⟨snt n, ht1⟩ x
  have l1 : Tendsto (fun n => ht (t - sn n) (fun y => vv (sn n) y i) x) atTop
      (𝓝 (ht (t - s) (fun y => vv s y i) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => gs z * MM) (fun n => ?_)
      (integrable_gs.mul_const MM) (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · have := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp (slc (snm n))
      exact (continuous_gs.smul (this.comp (by fun_prop : Continuous fun z : E3 =>
        x - √(t - sn n) • z))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (gs_pos z).le]
      exact mul_le_mul_of_nonneg_left (bci _ (snm n) _ i) (gs_pos z).le
    · refine tendsto_const_nhds.smul ?_
      have c1 : ContinuousAt (Function.uncurry vv) (s, x - √(t - s) • z) :=
        cv.continuousAt (oS.mem_nhds ⟨hsm, mem_univ _⟩)
      have c2 : Tendsto (fun n => ((sn n, x - √(t - sn n) • z) : ℝ × E3)) atTop (𝓝 (s, x - √(t - s) • z)) :=
        sl.prodMk_nhds (tendsto_const_nhds.sub (((Real.continuous_sqrt.tendsto _).comp
          (tendsto_const_nhds.sub sl)).smul_const z))
      exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.tendsto _).comp (c1.tendsto.comp c2)
  have l2 : Tendsto (fun n => ptn (tns vv) i (t - sn n) t x) atTop (𝓝 (ptn (tns vv) i (t - s) t x)) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      tendsto_pot_start (integrable_kker i j k) (sm_kker i j k).measurable (mt j k) (mul_nonneg hM hM)
        (bt j k) hs hst ht1 x (fun n => (hsn n).1) sl
  have key := tendsto_nhds_unique (tendsto_const_nhds (x := vv t x i) |>.congr fml) (l1.sub l2)
  rw [key, PiLp.add_apply, ht_coord ⟨slc hsm, bv s hsm⟩,
    pot_KO sv (by positivity) bv (by linarith) (by linarith) ht1.le x i, sub_eq_add_neg]

end NoFeller.Ray
