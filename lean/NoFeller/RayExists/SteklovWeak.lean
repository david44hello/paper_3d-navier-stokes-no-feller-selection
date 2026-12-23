-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Steklov

@[expose] public section

/-!
# Averages in time of a space-time weak solution
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A weak solution of the Navier--Stokes equations with viscosity one on `(0, 1) × ℝ³`, in `L⁴` of
space and time, given by its components and set to zero at other times. -/
structure PhysWeak (uu : Fin 3 → ℝ → E3 → ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (uu i))
  zero : ∀ i t, t ∉ Ioo (0 : ℝ) 1 → ∀ x, uu i t x = 0
  four : ∀ i, ∫⁻ t, ∫⁻ x, ‖uu i t x‖ₑ ^ (4 : ℝ) < ⊤
  div_free : ∀ phi, Cc phi → ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    ∫ t in Ioo a b, ∫ x, ∑ i, uu i t x * fderiv ℝ phi x (ue i) = 0
  equation : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, Cc (et i)) →
    (∀ i, tsupport (et i) ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) → (∀ p, ∑ i, dX i (et i) p = 0) →
    ∫ t, ∫ x, ∑ i, uu i t x * adjH (et i) (t, x)
      = -∫ t, ∫ x, ∑ j, ∑ k, uu j t x * uu k t x * dX k (et j) (t, x)

/-! ### Translation of tests in time -/

theorem shift_eq (aa : ℝ) (pp : ℝ × E3) : ((pp.1 - aa, pp.2) : ℝ × E3) = pp + (-aa, 0) := by
  ext <;> simp [sub_eq_add_neg]

/-- The test moved to later times. -/
def tsh (aa : ℝ) (th : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ := th (pp.1 - aa, pp.2)

theorem tsh_eq (aa : ℝ) (th : ℝ × E3 → ℝ) : tsh aa th = fun p => th (p + (-aa, 0)) :=
  funext fun p => by rw [tsh, shift_eq]

theorem Cc.tsh {th : ℝ × E3 → ℝ} (h : Cc th) (aa : ℝ) : Cc (tsh aa th) := by
  rw [tsh_eq]
  exact ⟨h.smooth.comp (contDiff_id.add contDiff_const),
    h.compact.comp_homeomorph (Homeomorph.addRight ((-aa, 0) : ℝ × E3))⟩

theorem fderiv_tsh (aa : ℝ) (th : ℝ × E3 → ℝ) (pp vv : ℝ × E3) :
    fderiv ℝ (tsh aa th) pp vv = fderiv ℝ th (pp.1 - aa, pp.2) vv := by
  rw [tsh_eq, fderiv_comp_add_right, shift_eq]

theorem dX_tsh (aa : ℝ) (th : ℝ × E3 → ℝ) (k : Fin 3) : dX k (tsh aa th) = tsh aa (dX k th) :=
  funext fun pp => fderiv_tsh aa th pp _

theorem dT_tsh (aa : ℝ) (th : ℝ × E3 → ℝ) : dT (tsh aa th) = tsh aa (dT th) :=
  funext fun pp => fderiv_tsh aa th pp _

theorem adjH_tsh (aa : ℝ) (th : ℝ × E3 → ℝ) : adjH (tsh aa th) = tsh aa (adjH th) := by
  funext pp
  simp only [adjH, dT_tsh, dX_tsh]; rfl

theorem tsupport_tsh {th : ℝ × E3 → ℝ} {aa ss bb : ℝ} (h : tsupport th ⊆ Ioo ss bb ×ˢ univ) :
    tsupport (tsh aa th) ⊆ Ioo (ss + aa) (bb + aa) ×ˢ univ := by
  rw [tsh_eq]
  intro p hp
  have : p + (-aa, 0) ∈ tsupport th :=
    tsupport_comp_subset_preimage th (by fun_prop : Continuous fun p : ℝ × E3 => p + (-aa, 0)) hp
  have h1 := (h this).1
  simp only [Prod.fst_add] at h1
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, mem_univ _⟩

/-- Bounds of a space-time test. -/
theorem Cc.bounds {th : ℝ × E3 → ℝ} (h : Cc th) : ∃ rho MM : ℝ, 0 < rho ∧ (∀ p, |th p| ≤ MM) ∧
    ∀ t x, rho ≤ ‖x‖ → th (t, x) = 0 := by
  obtain ⟨rho, MM, r0, hb⟩ := h.tb_slices
  exact ⟨rho, MM, r0, fun p => (hb p.1).bd p.2, fun t x hx => (hb t).supp x hx⟩

theorem dX_zero {th : ℝ × E3 → ℝ} {pp : ℝ × E3} (h : pp ∉ tsupport th) (k : Fin 3) : dX k th pp = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_apply_subset ℝ _ h')

theorem adjH_zero {th : ℝ × E3 → ℝ} {pp : ℝ × E3} (h : pp ∉ tsupport th) : adjH th pp = 0 := by
  have h1 : dT th pp = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_apply_subset ℝ _ h')
  have h2 : ∀ k, dX k (dX k th) pp = 0 := fun k =>
    dX_zero (fun h' => h (tsupport_fderiv_apply_subset ℝ _ h')) k
  rw [adjH, h1, Finset.sum_eq_zero fun k _ => h2 k, add_zero]

/-- Finite sums and space-time integrals. -/
theorem st_sum {II : Type} (SS : Finset II) {ff : II → ℝ × E3 → ℝ}
    (h : ∀ i ∈ SS, Integrable (ff i) (volume.prod volume)) :
    ∫ t, ∫ x, ∑ i ∈ SS, ff i (t, x) = ∑ i ∈ SS, ∫ t, ∫ x, ff i (t, x) := by
  rw [← integral_prod (f := fun p => ∑ i ∈ SS, ff i p) (integrable_finsetSum _ h),
    integral_finset_sum _ h]
  exact Finset.sum_congr rfl fun i hi => integral_prod _ (h i hi)

section
variable {uu : Fin 3 → ℝ → E3 → ℝ}

/-- The product of two components. -/
def prd (uu : Fin 3 → ℝ → E3 → ℝ) (j k : Fin 3) (t : ℝ) (x : E3) : ℝ := uu j t x * uu k t x

theorem PhysWeak.stl (h : PhysWeak uu) (i : Fin 3) : STL (uu i) := by
  refine ⟨h.meas i, fun R hR => ?_⟩
  have h2 := strip_two_of_four (h.meas i) (h.zero i) hR
  -- Hölder once more
  let mu : Measure (ℝ × E3) := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : E3) R))
  have := strip_holder (gg := fun t x => (Metric.ball (0 : E3) R).indicator (fun x => ‖uu i t x‖ₑ) x)
    ((h.meas i).enorm.indicator (measurable_snd measurableSet_ball)) (fun t ht x => by
      by_cases hx : x ∈ Metric.ball (0 : E3) R
      · rw [indicator_of_mem hx, h.zero i t ht x, enorm_zero]
      · rw [indicator_of_notMem hx]) hR
  have e1 : ∀ t, ∫⁻ x in Metric.ball (0 : E3) R, (Metric.ball (0 : E3) R).indicator (fun x => ‖uu i t x‖ₑ) x
      = ∫⁻ x in Metric.ball (0 : E3) R, ‖uu i t x‖ₑ := fun t =>
    setLIntegral_congr_fun measurableSet_ball fun x hx => indicator_of_mem hx _
  have e2 : ∀ t, ∫⁻ x, (Metric.ball (0 : E3) R).indicator (fun x => ‖uu i t x‖ₑ) x ^ (2 : ℝ)
      = ∫⁻ x in Metric.ball (0 : E3) R, ‖uu i t x‖ₑ ^ (2 : ℝ) := fun t => by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : E3) R
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num)]
  simp only [e1, e2] at this
  refine this.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (h2.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h.four i).ne)
      ENNReal.ofReal_lt_top)).ne) ENNReal.ofReal_lt_top)

theorem PhysWeak.prd_meas (h : PhysWeak uu) (j k : Fin 3) : Measurable (Function.uncurry (prd uu j k)) :=
  (h.meas j).mul (h.meas k)

theorem PhysWeak.prd_two (h : PhysWeak uu) (j k : Fin 3) :
    ∫⁻ t, ∫⁻ x, ‖prd uu j k t x‖ₑ ^ (2 : ℝ) < ⊤ := by
  have pt : ∀ t x, ‖prd uu j k t x‖ₑ ^ (2 : ℝ) ≤ ‖uu j t x‖ₑ ^ (4 : ℝ) + ‖uu k t x‖ₑ ^ (4 : ℝ) := by
    intro t x
    rw [prd, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have e : ∀ a : ℝ≥0∞, a ^ (4 : ℝ) = a ^ (2 : ℝ) * a ^ (2 : ℝ) := fun a => by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    rw [e, e]
    rcases le_total (‖uu j t x‖ₑ ^ (2 : ℝ)) (‖uu k t x‖ₑ ^ (2 : ℝ)) with h1 | h1
    · exact (mul_le_mul_left h1 _).trans le_add_self
    · exact (mul_le_mul_right h1 _).trans le_self_add
  refine (lintegral_mono fun t => lintegral_mono (pt t)).trans_lt ?_
  have m4 : ∀ i, Measurable fun pp : ℝ × E3 => ‖uu i pp.1 pp.2‖ₑ ^ (4 : ℝ) := fun i =>
    (h.meas i).enorm.pow_const _
  have : ∀ t, ∫⁻ x, (‖uu j t x‖ₑ ^ (4 : ℝ) + ‖uu k t x‖ₑ ^ (4 : ℝ))
      = (∫⁻ x, ‖uu j t x‖ₑ ^ (4 : ℝ)) + ∫⁻ x, ‖uu k t x‖ₑ ^ (4 : ℝ) := fun t =>
    lintegral_add_left ((m4 j).comp measurable_prodMk_left) _
  simp only [this]
  rw [lintegral_add_left (m4 j).lintegral_prod_right']
  exact ENNReal.add_lt_top.2 ⟨h.four j, h.four k⟩

theorem PhysWeak.prd_stl (h : PhysWeak uu) (j k : Fin 3) : STL (prd uu j k) :=
  STL.of_two (h.prd_meas j k) (fun t ht x => by rw [prd, h.zero j t ht x, zero_mul]) (h.prd_two j k)

/-- The averages of a weak solution. -/
theorem PhysWeak.steklov (h : PhysWeak uu) {ss hh : ℝ} (hs : 0 ≤ ss) (h0 : 0 < hh) (h1 : ss + hh < 1) :
    ∃ C0 AA : ℝ, 0 ≤ C0 ∧ 0 ≤ AA ∧ WeakSol3 ss (1 - hh) (fun i => stk hh (uu i))
      (fun t x j k => stk hh (prd uu j k) t x) C0 AA := by
  have hV : 0 ≤ vb := ENNReal.toReal_nonneg
  set I4 : Fin 3 → ℝ := fun i => ((∫⁻ t, ∫⁻ x, ‖uu i t x‖ₑ ^ (4 : ℝ)) ^ (1 / 2 : ℝ)).toReal
  have I4f : ∀ i, (∫⁻ t, ∫⁻ x, ‖uu i t x‖ₑ ^ (4 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (I4 i) := fun i =>
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (h.four i).ne)).symm
  have I40 : ∀ i, 0 ≤ I4 i := fun i => ENNReal.toReal_nonneg
  set J2 : Fin 3 → Fin 3 → ℝ := fun j k => (∫⁻ t, ∫⁻ x, ‖prd uu j k t x‖ₑ ^ (2 : ℝ)).toReal
  have J2f : ∀ j k, ∫⁻ t, ∫⁻ x, ‖prd uu j k t x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (J2 j k) := fun j k =>
    (ENNReal.ofReal_toReal (h.prd_two j k).ne).symm
  have J20 : ∀ j k, 0 ≤ J2 j k := fun j k => ENNReal.toReal_nonneg
  have sI : ∀ i, I4 i ≤ ∑ i, I4 i := fun i => Finset.single_le_sum (fun i _ => I40 i) (Finset.mem_univ i)
  have sJ : ∀ j k, J2 j k ≤ ∑ j, ∑ k, J2 j k := fun j k =>
    (Finset.single_le_sum (fun k _ => J20 j k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, J2 j k) (fun j _ => Finset.sum_nonneg fun k _ => J20 j k)
        (Finset.mem_univ j))
  have SI : 0 ≤ ∑ i, I4 i := Finset.sum_nonneg fun i _ => I40 i
  have SJ : 0 ≤ ∑ j, ∑ k, J2 j k := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => J20 j k
  refine ⟨hh⁻¹ * ((∑ i, I4 i) * vb ^ (1 / 2 : ℝ)), √(hh⁻¹ * ∑ j, ∑ k, J2 j k), by positivity,
    Real.sqrt_nonneg _, ⟨fun i => (h.stl i).stk_meas, fun i t _ R hR => ?_, fun t ht phi hp => ?_,
    fun ze hz _ => ?_, fun j k => ⟨(h.prd_stl j k).stk_meas, fun r => ?_⟩, fun et he hsu hd => ?_⟩⟩
  · -- growth
    refine (stk_sq_le (h.meas i) h0 t _).trans ?_
    refine (mul_le_mul_right (strip_two_of_four (h.meas i) (h.zero i) hR) _).trans ?_
    rw [I4f, ← ENNReal.ofReal_mul (I40 i), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q : R ^ (3 / 2 : ℝ) ≤ (1 + R ^ (3 / 4 : ℝ)) ^ 2 := by
      have e : R ^ (3 / 2 : ℝ) = (R ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
      rw [e]
      have : 0 ≤ R ^ (3 / 4 : ℝ) := by positivity
      nlinarith
    calc hh⁻¹ * (I4 i * (R ^ (3 / 2 : ℝ) * vb ^ (1 / 2 : ℝ)))
        ≤ hh⁻¹ * ((∑ i, I4 i) * ((1 + R ^ (3 / 4 : ℝ)) ^ 2 * vb ^ (1 / 2 : ℝ))) := by
          gcongr; exact sI i
      _ = _ := by ring
  · -- divergence
    have hh1 := fun i => hp.deriv (ue i)
    choose rho MM r0 hb using fun i => (hh1 i).tb
    have pr := fun i => (h.stl i).stk_pair (hh := hh) (r0 i) (hb i) t
    have lg : ∀ i, LG (stk hh (uu i) t) _ := fun i => GR.lg (CC := hh⁻¹ * (I4 i * vb ^ (1 / 2 : ℝ)))
      (by have := I40 i; positivity) ((h.stl i).stk_meas.comp measurable_prodMk_left) fun R hR => by
        refine (stk_sq_le (h.meas i) h0 t _).trans ?_
        refine (mul_le_mul_right (strip_two_of_four (h.meas i) (h.zero i) hR) _).trans ?_
        rw [I4f, ← ENNReal.ofReal_mul (I40 i), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have q : R ^ (3 / 2 : ℝ) ≤ (1 + R ^ (3 / 4 : ℝ)) ^ 2 := by
          have e : R ^ (3 / 2 : ℝ) = (R ^ (3 / 4 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
          rw [e]
          have : 0 ≤ R ^ (3 / 4 : ℝ) := by positivity
          nlinarith
        have := I40 i
        calc hh⁻¹ * (I4 i * (R ^ (3 / 2 : ℝ) * vb ^ (1 / 2 : ℝ)))
            ≤ hh⁻¹ * (I4 i * ((1 + R ^ (3 / 4 : ℝ)) ^ 2 * vb ^ (1 / 2 : ℝ))) := by gcongr
          _ = _ := by ring
    rw [integral_finset_sum _ fun i _ => by simpa using (lg i).integrable_mul (r0 i) (hb i) 0]
    simp only [(pr _).2]
    rw [← Finset.mul_sum]
    have ia : ∀ i, IntegrableOn (fun a => ∫ x, uu i (t + a) x * fderiv ℝ phi x (ue i)) (Ioo (0 : ℝ) hh) :=
      fun i => ((pr i).1.comp_add_left t).integrableOn
    rw [← integral_finset_sum _ fun i _ => ia i]
    have ae1 : ∀ᵐ r : ℝ, ∑ i, ∫ x, uu i r x * fderiv ℝ phi x (ue i)
        = ∫ x, ∑ i, uu i r x * fderiv ℝ phi x (ue i) := by
      have := ae_all_iff.2 fun i => ((h.stl i).integrable_mul (ZZ := fun p => fderiv ℝ phi p.2 (ue i))
        ((hb i).cont.measurable.comp measurable_snd) (r0 i) (fun p => (hb i).bd _)
        (fun t x hx => (hb i).supp x hx)).prod_right_ae
      filter_upwards [this] with r hr
      exact (integral_finset_sum _ fun i _ => hr i).symm
    have sub : ∫ a in Ioo (0 : ℝ) hh, ∑ i, ∫ x, uu i (t + a) x * fderiv ℝ phi x (ue i)
        = ∫ r in Ioo t (t + hh), ∑ i, ∫ x, uu i r x * fderiv ℝ phi x (ue i) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h0.le, ← intervalIntegral.integral_of_le (by linarith)]
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := hh)
        (fun r => ∑ i, ∫ x, uu i r x * fderiv ℝ phi x (ue i)) t
      rwa [add_zero] at this
    rw [sub, integral_congr_ae (ae_restrict_of_ae ae1), h.div_free phi hp t (t + hh)
      (hs.trans ht.1) (by linarith) (by linarith [ht.2]), mul_zero]
  · -- continuity of the pairings
    choose rho MM r0 hb using fun i => (hz i).tb
    have pr := fun i t => (h.stl i).stk_pair (hh := hh) (r0 i) (hb i) t
    have lg : ∀ i t, Integrable fun x => stk hh (uu i) t x * ze i x := fun i t => by
      have := ((h.stl i).stk_time (hh := hh) (ZZ := fun p => ze i p.2) ((hb i).cont.measurable.comp measurable_snd)
        (r0 i) (fun p => (hb i).bd _) (fun t x hx => (hb i).supp x hx)).1
      have lgi : LG (stk hh (uu i) t) _ := GR.lg (CC := hh⁻¹ * (I4 i * vb ^ (1 / 2 : ℝ)))
        (by have := I40 i; positivity) ((h.stl i).stk_meas.comp measurable_prodMk_left) fun R hR => by
          refine (stk_sq_le (h.meas i) h0 t _).trans ?_
          refine (mul_le_mul_right (strip_two_of_four (h.meas i) (h.zero i) hR) _).trans ?_
          rw [I4f, ← ENNReal.ofReal_mul (I40 i), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have q : R ^ (3 / 2 : ℝ) ≤ (1 + R ^ (3 / 4 : ℝ)) ^ 2 := by
            have e : R ^ (3 / 2 : ℝ) = (R ^ (3 / 4 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
            rw [e]
            have : 0 ≤ R ^ (3 / 4 : ℝ) := by positivity
            nlinarith
          have := I40 i
          calc hh⁻¹ * (I4 i * (R ^ (3 / 2 : ℝ) * vb ^ (1 / 2 : ℝ)))
              ≤ hh⁻¹ * (I4 i * ((1 + R ^ (3 / 4 : ℝ)) ^ 2 * vb ^ (1 / 2 : ℝ))) := by gcongr
            _ = _ := by ring
      simpa using lgi.integrable_mul (r0 i) (hb i) 0
    refine Continuous.continuousOn ?_
    have e : ∀ t, ∫ x, ∑ i, stk hh (uu i) t x * ze i x
        = ∑ i, hh⁻¹ * ((∫ r in (0 : ℝ)..(t + hh), ∫ x, uu i r x * ze i x)
          - ∫ r in (0 : ℝ)..t, ∫ x, uu i r x * ze i x) := fun t => by
      rw [integral_finset_sum _ fun i _ => lg i t]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(pr i t).2, intervalIntegral.integral_interval_sub_left
        ((pr i t).1.intervalIntegrable) ((pr i t).1.intervalIntegrable),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0.le]
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := hh)
        (fun r => ∫ x, uu i r x * ze i x) t
      rw [add_zero] at this
      rw [this]
    simp only [e]
    refine continuous_finset_sum _ fun i _ => continuous_const.mul ?_
    have cp := intervalIntegral.continuous_primitive (μ := volume)
      (f := fun r => ∫ x, uu i r x * ze i x) (fun a b => (pr i 0).1.intervalIntegrable) 0
    exact (cp.comp (continuous_add_const hh)).sub cp
  · -- the tensor
    have q := stk_sq_le (h.prd_meas j k) h0 r univ
    simp only [Measure.restrict_univ] at q
    refine q.trans ?_
    rw [J2f, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _)
      (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : √(hh⁻¹ * ∑ j, ∑ k, J2 j k) ^ (2 : ℝ) = hh⁻¹ * ∑ j, ∑ k, J2 j k := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
    rw [this]
    gcongr; exact sJ j k
  · -- the equation
    have hz : ∀ i, Cc (adjH (et i)) := fun i => (he i).adjH
    have hw : ∀ j k, Cc (dX k (et j)) := fun j k => (he j).dX k
    choose r1 M1 r10 b1 s1 using fun i => (hz i).bounds
    choose r2 M2 r20 b2 s2 using fun j k => (hw j k).bounds
    have T1 := fun i => (h.stl i).stk_time (hh := hh) (hz i).smooth.continuous.measurable (r10 i) (b1 i) (s1 i)
    have T2 := fun j k => (h.prd_stl j k).stk_time (hh := hh) (hw j k).smooth.continuous.measurable
      (r20 j k) (b2 j k) (s2 j k)
    have out : ∀ i t, t ∉ Ioo ss (1 - hh) → ∀ x, (t, x) ∉ tsupport (et i) := fun i t ht x h' =>
      ht (hsu i h').1
    have L1 : ∫ t in Ioo ss (1 - hh), ∫ x, ∑ i, stk hh (uu i) t x * adjH (et i) (t, x)
        = ∫ t, ∫ x, ∑ i, stk hh (uu i) t x * adjH (et i) (t, x) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero E3 ℝ)
      exact Finset.sum_eq_zero fun i _ => by rw [adjH_zero (out i t ht x), mul_zero]
    have L2 : ∫ t in Ioo ss (1 - hh), ∫ x, ∑ j, ∑ k, stk hh (prd uu j k) t x * dX k (et j) (t, x)
        = ∫ t, ∫ x, ∑ j, ∑ k, stk hh (prd uu j k) t x * dX k (et j) (t, x) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero E3 ℝ)
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
        rw [dX_zero (out j t ht x) k, mul_zero]
    rw [L1, L2, st_sum Finset.univ (ff := fun i p => stk hh (uu i) p.1 p.2 * adjH (et i) p)
      fun i _ => (T1 i).1]
    simp only [fun i => (T1 i).2.2]
    have R1 : ∫ t, ∫ x, ∑ j, ∑ k, stk hh (prd uu j k) t x * dX k (et j) (t, x)
        = ∑ j, ∑ k, hh⁻¹ * ∫ a in Ioo (0 : ℝ) hh, ∫ r, ∫ x, prd uu j k r x * dX k (et j) (r - a, x) := by
      rw [st_sum Finset.univ (ff := fun j p => ∑ k, stk hh (prd uu j k) p.1 p.2 * dX k (et j) p)
        fun j _ => integrable_finsetSum _ fun k _ => (T2 j k).1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [st_sum Finset.univ (ff := fun k p => stk hh (prd uu j k) p.1 p.2 * dX k (et j) p)
        fun k _ => (T2 j k).1]
      exact Finset.sum_congr rfl fun k _ => (T2 j k).2.2
    rw [R1]
    simp only [← Finset.mul_sum]
    rw [← mul_neg]
    congr 1
    have S2 : ∑ j, ∑ k, ∫ a in Ioo (0 : ℝ) hh, ∫ r, ∫ x, prd uu j k r x * dX k (et j) (r - a, x)
        = ∫ a in Ioo (0 : ℝ) hh, ∑ j, ∑ k, ∫ r, ∫ x, prd uu j k r x * dX k (et j) (r - a, x) := by
      rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => (T2 j k).2.1]
      exact Finset.sum_congr rfl fun j _ => (integral_finset_sum _ fun k _ => (T2 j k).2.1).symm
    rw [← integral_finset_sum _ fun i _ => (T1 i).2.1, S2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
    -- the weak equation with the translated test
    have key := h.equation (fun i => tsh a (et i)) (fun i => (he i).tsh a) (fun i =>
      (tsupport_tsh (hsu i)).trans (prod_mono (Ioo_subset_Ioo (by linarith [ha.1])
        (by linarith [ha.2])) subset_rfl)) (fun p => by
          simp only [dX_tsh]; exact hd (p.1 - a, p.2))
    simp only [adjH_tsh, dX_tsh] at key
    have i1 : ∀ i, Integrable (fun p : ℝ × E3 => uu i p.1 p.2 * tsh a (adjH (et i)) p) (volume.prod volume) :=
      fun i => (h.stl i).integrable_mul ((hz i).tsh a).smooth.continuous.measurable (r10 i)
        (fun p => b1 i _) (fun t x hx => s1 i _ x hx)
    have i2 : ∀ j k, Integrable (fun p : ℝ × E3 => prd uu j k p.1 p.2 * tsh a (dX k (et j)) p)
        (volume.prod volume) :=
      fun j k => (h.prd_stl j k).integrable_mul ((hw j k).tsh a).smooth.continuous.measurable (r20 j k)
        (fun p => b2 j k _) (fun t x hx => s2 j k _ x hx)
    have e1 := st_sum Finset.univ (ff := fun i p => uu i p.1 p.2 * tsh a (adjH (et i)) p) fun i _ => i1 i
    have e2 := st_sum Finset.univ (ff := fun j p => ∑ k, prd uu j k p.1 p.2 * tsh a (dX k (et j)) p)
      fun j _ => integrable_finsetSum _ fun k _ => i2 j k
    have e3 := fun j => st_sum Finset.univ (ff := fun k p => prd uu j k p.1 p.2 * tsh a (dX k (et j)) p)
      fun k _ => i2 j k
    simp only at e1 e2 e3
    simp only [e3] at e2
    exact (e1.symm.trans key).trans (congrArg Neg.neg e2)

end

end NoFeller.Ray
