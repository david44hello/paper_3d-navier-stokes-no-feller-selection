-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Steps

@[expose] public section

/-!
# One derivative in time for mild solutions
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-! ### Second differences from two derivatives -/

/-- The fundamental theorem as a bound. -/
theorem enorm_sub_le_lintegral [CompleteSpace VV] {gg gd : ℝ → VV} (h : ∀ t, HasDerivAt gg (gd t) t)
    (hc : Continuous gd) : ‖gg 1 - gg 0‖ₑ ≤ ∫⁻ th in Icc (0 : ℝ) 1, ‖gd th‖ₑ := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h t)
    (hc.intervalIntegrable 0 1)
  rw [← e, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact enorm_integral_le_lintegral_enorm _

theorem second_diff_le [CompleteSpace VV] {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {ff : E3 → VV}
    {F1 : E3 → E3 →L[ℝ] VV} {GG : E3 → E3 →L[ℝ] E3 →L[ℝ] VV} (h1 : ∀ x, HasFDerivAt ff (F1 x) x)
    (h2 : ∀ x, HasFDerivAt F1 (GG x) x) (hG : ∀ y z, Continuous fun x => GG x z y) {gg : E3 → ℝ≥0∞}
    (mg : Measurable gg) (hg : ∀ x y z, ‖GG x z y‖ₑ ≤ ENNReal.ofReal (‖y‖ * ‖z‖) * gg x) (yy zz : E3) :
    NN (fun x => ‖ff (x + yy + zz) - ff (x + yy) - ff (x + zz) + ff x‖ₑ)
      ≤ NN gg * ENNReal.ofReal (‖yy‖ * ‖zz‖) := by
  have c1 : Continuous F1 := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  -- the first integration
  have p1 : ∀ x, ‖ff (x + yy + zz) - ff (x + yy) - ff (x + zz) + ff x‖ₑ
      ≤ ∫⁻ th in Icc (0 : ℝ) 1, ‖F1 (x + th • yy + zz) yy - F1 (x + th • yy) yy‖ₑ := by
    intro x
    have := enorm_sub_le_lintegral (gg := fun th : ℝ => ff (x + th • yy + zz) - ff (x + th • yy))
      (gd := fun th => F1 (x + th • yy + zz) yy - F1 (x + th • yy) yy) (fun th => ?_) (by fun_prop)
    · refine (le_of_eq ?_).trans this
      simp only [one_smul, zero_smul, add_zero]; congr 1; abel
    · have l1 : HasDerivAt (fun th : ℝ => x + th • yy + zz) yy th := by
        simpa using (((hasDerivAt_id th).smul_const yy).const_add x).add_const zz
      have l2 : HasDerivAt (fun th : ℝ => x + th • yy) yy th := by
        simpa using ((hasDerivAt_id th).smul_const yy).const_add x
      exact ((h1 _).comp_hasDerivAt th l1).sub ((h1 _).comp_hasDerivAt th l2)
  have p2 : ∀ x, ‖F1 (x + zz) yy - F1 x yy‖ₑ ≤ ∫⁻ ph in Icc (0 : ℝ) 1, ‖GG (x + ph • zz) zz yy‖ₑ := by
    intro x
    have := enorm_sub_le_lintegral (gg := fun ph : ℝ => F1 (x + ph • zz) yy)
      (gd := fun ph => GG (x + ph • zz) zz yy) (fun ph => ?_) ((hG yy zz).comp (by fun_prop))
    · simpa using this
    · have l2 : HasDerivAt (fun th : ℝ => x + th • zz) zz ph := by
        simpa using ((hasDerivAt_id ph).smul_const zz).const_add x
      exact ((ContinuousLinearMap.apply ℝ VV yy).hasFDerivAt.comp_hasDerivAt ph
        ((h2 _).comp_hasDerivAt ph l2))
  let mu : Measure (ℝ × ℝ) := (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))
  have mF : Measurable (Function.uncurry fun (pp : ℝ × ℝ) (x : E3) =>
      ENNReal.ofReal (‖yy‖ * ‖zz‖) * gg (x + pp.1 • yy + pp.2 • zz)) :=
    (mg.comp (by fun_prop : Measurable fun qq : (ℝ × ℝ) × E3 =>
      qq.2 + qq.1.1 • yy + qq.1.2 • zz)).const_mul _
  have p3 : ∀ x, ‖ff (x + yy + zz) - ff (x + yy) - ff (x + zz) + ff x‖ₑ
      ≤ ∫⁻ pp, ENNReal.ofReal (‖yy‖ * ‖zz‖) * gg (x + pp.1 • yy + pp.2 • zz) ∂mu := by
    intro x
    have mx : Measurable fun pp : ℝ × ℝ =>
        ENNReal.ofReal (‖yy‖ * ‖zz‖) * gg (x + pp.1 • yy + pp.2 • zz) :=
      (mg.comp (by fun_prop)).const_mul _
    rw [lintegral_prod (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := volume.restrict (Icc (0 : ℝ) 1)) _
      mx.aemeasurable]
    refine (p1 x).trans (lintegral_mono fun th => (p2 _).trans (lintegral_mono fun ph => ?_))
    exact hg _ _ _
  refine (hN.mono p3).trans ((hN.mink mu _ (fun _ => ENNReal.ofReal (‖yy‖ * ‖zz‖) * NN gg) mF
    measurable_const fun pp => ?_).trans ?_)
  · have mm : Measurable fun x => gg (x + pp.1 • yy + pp.2 • zz) := mg.comp (by fun_prop)
    rw [hN.smul _ mm]
    refine mul_le_mul_right (le_of_eq ?_) _
    have := hN.shift_add gg (pp.1 • yy + pp.2 • zz)
    simpa only [add_assoc] using this
  · rw [lintegral_const]
    simp only [mu]
    rw [← Measure.restrict_univ (μ := (volume.restrict (Icc (0 : ℝ) 1)).prod _), Measure.restrict_univ,
      Measure.prod_apply MeasurableSet.univ]
    simp [mul_comm]

/-! ### The step in time -/

variable {KK : E3 → Bil VV} {kk : E3 → ℝ} {aa bb MM : ℝ} {vv : ℝ → E3 → VV}

/-- The derivative in time, as a linear map on `ℝ`. -/
noncomputable def dti (vv : ℝ → E3 → VV) (tt : ℝ) (xx : E3) : ℝ →L[ℝ] VV :=
  fderiv ℝ (fun r => vv r xx) tt

/-- The second spatial differences of the first differences in time, after the time `a` for a function
that is under control after the time `a₀`. -/
def MixedLe (C3 : ℝ≥0∞) (a0 aa bb : ℝ) (vv : ℝ → E3 → VV) : Prop :=
  ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ → (∀ t ∈ Ioo a0 bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) →
    ∀ hh, 0 < hh → ∀ t ∈ Ioo aa bb, t + hh < bb → ∀ yy zz,
      NN (fun x => ‖(vv (t + hh) (x + yy + zz) - vv t (x + yy + zz))
        - (vv (t + hh) (x + yy) - vv t (x + yy)) - (vv (t + hh) (x + zz) - vv t (x + zz))
        + (vv (t + hh) x - vv t x)‖ₑ) ≤ C3 * BB * ENNReal.ofReal hh * ENNReal.ofReal (‖yy‖ * ‖zz‖)

theorem enorm_real_clm_le (TT : ℝ →L[ℝ] VV) : ‖TT‖ₑ ≤ ‖TT 1‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r => ?_)
  have : TT r = r • TT 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [this, norm_smul, mul_comm]

/-- One derivative in time. -/
theorem exists_time_step [FiniteDimensional ℝ VV] (hK : Ker KK kk) (hM : 0 ≤ MM) {a0 aa aa' : ℝ}
    (ha0 : a0 ≤ aa) (ha : aa < aa') {C3 : ℝ≥0∞} (hC3 : C3 ≠ ⊤) :
    ∃ (M' : ℝ) (LL : ℝ≥0∞), 0 ≤ M' ∧ LL ≠ ⊤ ∧
      ∀ bb vv, Mild KK a0 bb MM vv → MixedLe C3 a0 aa bb vv →
      Mild (fun z => extK ℝ (KK z)) aa' bb M' (extF aa' bb vv (dti vv)) ∧
      (∀ t ∈ Ioo aa' bb, ∀ x, HasFDerivAt (fun r => vv r x) (dti vv t x) t) ∧
      ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ → (∀ t ∈ Ioo a0 bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) →
        ∀ t ∈ Ioo aa' bb, NN (fun x => ‖extF aa' bb vv (dti vv) t x‖ₑ) ≤ LL * BB := by
  have : CompleteSpace VV := FiniteDimensional.complete ℝ VV
  obtain ⟨L1, hL1, hlip⟩ := exists_time_lip hK hM ha
  obtain ⟨Ls, hLs, hsup⟩ := exists_time_lip_sup hK hM ha
  obtain ⟨L2, hL2, hsec⟩ := exists_time_second hK hM ha hC3
  have hfin : L2 * ENNReal.ofReal MM ≠ ⊤ := ENNReal.mul_ne_top hL2 ENNReal.ofReal_ne_top
  set C2 : ℝ := (L2 * ENNReal.ofReal MM).toReal with hC2
  have hC20 : 0 ≤ C2 := ENNReal.toReal_nonneg
  refine ⟨MM + Ls, 1 + L1, by positivity, ENNReal.add_ne_top.2 ⟨by norm_num, hL1⟩,
    fun bb vv h00 h3 => ?_⟩
  have h := h00.mono ha0 le_rfl
  have hsub : ∀ {r}, r ∈ Ioo aa' bb → r ∈ Ioo aa bb := fun hr => ⟨ha.trans hr.1, hr.2⟩
  have c0 := h.cont.mono (prod_mono (fun r hr => hsub hr) (subset_rfl : (univ : Set E3) ⊆ univ))
  have sec : ∀ x, ∀ t ∈ Ioo aa' bb, ∀ hh k, 0 < hh → 0 < k → t + hh + k < bb →
      ‖vv (t + hh + k) x - vv (t + hh) x - vv (t + k) x + vv t x‖ ≤ C2 * hh * k := by
    intro x t ht hh k h0 k0 hb
    have h1 := hsec bb vv h supN isNorm_sup (ENNReal.ofReal MM) ENNReal.ofReal_ne_top
      (fun t ht => sup_le_of_le (h.le t ht)) (h3 supN isNorm_sup (ENNReal.ofReal MM)
      ENNReal.ofReal_ne_top (fun t ht => sup_le_of_le (h00.le t ht))) hh k h0 k0 t ht hb
    have h2 := (le_iSup (fun x => ‖vv (t + k + hh) x - vv (t + k) x - (vv (t + hh) x - vv t x)‖ₑ) x).trans h1
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    calc ‖vv (t + hh + k) x - vv (t + hh) x - vv (t + k) x + vv t x‖
        = ‖vv (t + k + hh) x - vv (t + k) x - (vv (t + hh) x - vv t x)‖ := by
          rw [show t + hh + k = t + k + hh by ring]; congr 1; abel
      _ ≤ C2 * (hh * k) := h4
      _ = _ := by ring
  have cl : ∀ x, ContinuousOn (fun r => vv r x) (Ioo aa' bb) := fun x =>
    c0.comp (f := fun r : ℝ => (r, x)) (by fun_prop) fun r hr => ⟨hr, mem_univ _⟩
  have hd : ∀ t ∈ Ioo aa' bb, ∀ x, HasFDerivAt (fun r => vv r x) (dti vv t x) t ∧
      ∀ hh, 0 < hh → t + hh < bb → ‖hh⁻¹ • (vv (t + hh) x - vv t x) - dti vv t x 1‖ ≤ C2 * hh := by
    intro t ht x
    obtain ⟨LL, h1, h2⟩ := hasDerivAt_of_second_diff (cl x) (sec x) hC20 ht
    have h1' := h1.hasFDerivAt
    have e : dti vv t x = _ := h1'.fderiv
    refine ⟨by rw [e]; exact h1', fun hh h0 hb => ?_⟩
    have := h2 hh h0 hb
    rw [e]; simpa [dq] using this
  have small : ∀ t ∈ Ioo aa' bb, ∀ᶠ et : ℝ in 𝓝[>] 0, 0 < et ∧ t + et < bb := by
    intro t ht
    refine (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds ?_)
    have : Tendsto (fun et : ℝ => t + et) (𝓝 0) (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds ht.2)
  have z0 : Tendsto (fun et : ℝ => C2 * et) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun et : ℝ => C2 * et) (𝓝 0) (𝓝 (C2 * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim : ∀ t ∈ Ioo aa' bb, ∀ x, Tendsto (fun et : ℝ => et⁻¹ • (vv (t + et) x - vv t x))
      (𝓝[>] 0) (𝓝 (dti vv t x 1)) := by
    intro t ht x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z0
    filter_upwards [small t ht] with et het using (hd t ht x).2 et het.1 het.2
  have cA : ContinuousOn (Function.uncurry (dti vv)) (Ioo aa' bb ×ˢ univ) := by
    rw [continuousOn_clm_apply]
    intro e
    suffices H : ContinuousOn (fun pp : ℝ × E3 => dti vv pp.1 pp.2 1) (Ioo aa' bb ×ˢ univ) by
      refine (H.const_smul e).congr fun pp _ => ?_
      change dti vv pp.1 pp.2 e = e • dti vv pp.1 pp.2 1
      rw [← map_smul, smul_eq_mul, mul_one]
    -- locally uniform limits
    have loc : ∀ b1 < bb, ContinuousOn (fun pp : ℝ × E3 => dti vv pp.1 pp.2 1)
        (Ioo aa' b1 ×ˢ univ) := by
      intro b1 hb1
      have tu : TendstoUniformlyOn (fun (nn : ℕ) (pp : ℝ × E3) => ((nn : ℝ) + 1) •
          (vv (pp.1 + ((nn : ℝ) + 1)⁻¹) pp.2 - vv pp.1 pp.2))
          (fun pp => dti vv pp.1 pp.2 1) atTop (Ioo aa' b1 ×ˢ univ) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro rr hr
        have t0 := (tendsto_inv_nat.mono_right nhdsWithin_le_nhds)
        have t1 := t0.const_mul C2
        rw [mul_zero] at t1
        filter_upwards [t1.eventually (gt_mem_nhds hr), t0.eventually (gt_mem_nhds (sub_pos.2 hb1))]
          with nn hn hn2 pp hp
        rw [dist_comm, dist_eq_norm]
        have := (hd pp.1 ⟨hp.1.1, hp.1.2.trans hb1⟩ pp.2).2 ((nn : ℝ) + 1)⁻¹ (by positivity)
          (by linarith [hp.1.2])
        rw [inv_inv] at this
        exact this.trans_lt hn
      refine tu.continuousOn (Eventually.frequently ?_)
      have t0 := (tendsto_inv_nat.mono_right nhdsWithin_le_nhds)
      filter_upwards [t0.eventually (gt_mem_nhds (sub_pos.2 hb1))] with nn hn2
      refine (ContinuousOn.sub ?_ (c0.mono (prod_mono (Ioo_subset_Ioo_right hb1.le) subset_rfl))).const_smul _
      refine c0.comp (f := fun pp : ℝ × E3 => (pp.1 + ((nn : ℝ) + 1)⁻¹, pp.2)) (by fun_prop)
        fun pp hp => ⟨⟨?_, by linarith [hp.1.2]⟩, mem_univ _⟩
      have : (0 : ℝ) < ((nn : ℝ) + 1)⁻¹ := by positivity
      linarith [hp.1.1]
    intro pp hp
    obtain ⟨b1, h1, h2⟩ := exists_between hp.1.2
    have o1 : Ioo aa' b1 ×ˢ (univ : Set E3) ∈ 𝓝 pp :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp.1.1, h1⟩, mem_univ _⟩
    exact ((loc b1 h2).continuousAt o1).continuousWithinAt
  have bA1 : ∀ t ∈ Ioo aa' bb, ∀ x, ‖dti vv t x 1‖ ≤ Ls := by
    intro t ht x
    refine le_of_tendsto (lim t ht x).norm ?_
    filter_upwards [small t ht] with et het
    rw [norm_smul, norm_inv, Real.norm_of_nonneg het.1.le, inv_mul_le_iff₀ het.1, mul_comm]
    exact hsup bb vv h et het.1 t ht het.2 x
  have scale : ∀ t x (e : ℝ), dti vv t x e = e • dti vv t x 1 := fun t x e => by
    rw [← map_smul, smul_eq_mul, mul_one]
  have bA : ∀ t ∈ Ioo aa' bb, ∀ x, ‖dti vv t x‖ ≤ Ls := fun t ht x =>
    ContinuousLinearMap.opNorm_le_bound _ hLs fun e => by
      rw [scale, norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (bA1 t ht x) (norm_nonneg _)
  refine ⟨h.extend hK hM ha.le hLs cA bA ?_, fun t ht x => (hd t ht x).1, ?_⟩
  · intro s t hs hst htb x e
    have key := h.deriv_eq hK hM (h0 := 1) zero_le_one (y0 := 0) (Ad := fun r x => dti vv r x 1)
      (LL := Ls) ha.le hLs (fun r hr et h0 hb y => by
        rw [mul_one] at hb ⊢
        rw [smul_zero, add_zero]
        exact hsup bb vv h et h0 r hr hb y) (fun r hr y => by simpa using lim r hr y) s t hs hst htb x
    rw [scale, key, smul_add]
    congr 1
    · rw [ht, ht, ← integral_smul]
      congr 1; funext z
      rw [scale _ _ e, smul_comm]
    · rw [pot, pot, ← integral_smul]
      congr 1; funext pp
      rw [scale _ _ e, map_smul, map_smul, smul_apply, ← smul_add, smul_comm]
  · intro NN hN BB hB hb0 t ht
    have hb : ∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB := fun t ht =>
      hb0 t ⟨ha0.trans_lt ht.1, ht.2⟩
    have m1 := (h.slice (hsub ht)).cont
    have m2 : Continuous fun x => dti vv t x 1 := (slice_cont cA ht).clm_apply continuous_const
    have del : 0 < (bb - t) / 2 := by linarith [ht.2]
    have part : NN (fun x => ‖dti vv t x 1‖ₑ) ≤ L1 * BB := by
      have sq : Tendsto (fun nn : ℕ => (bb - t) / 2 * ((nn : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun nn => by simp only [mem_Ioi]; positivity⟩
        have := (tendsto_inv_nat.mono_right nhdsWithin_le_nhds).const_mul ((bb - t) / 2)
        rwa [mul_zero] at this
      refine hN.lim_le (FF := fun (nn : ℕ) x => ((bb - t) / 2 * ((nn : ℝ) + 1)⁻¹)⁻¹ •
        (vv (t + (bb - t) / 2 * ((nn : ℝ) + 1)⁻¹) x - vv t x)) (fun nn => ?_) (fun nn => ?_)
        fun x => (lim t ht x).comp sq
      all_goals
        have p0 : 0 < (bb - t) / 2 * ((nn : ℝ) + 1)⁻¹ := by positivity
        have p1 : ((nn : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) nn])
        have p2 : (bb - t) / 2 * ((nn : ℝ) + 1)⁻¹ ≤ (bb - t) / 2 := mul_le_of_le_one_right del.le p1
        have p3 : t + (bb - t) / 2 * ((nn : ℝ) + 1)⁻¹ ∈ Ioo aa bb :=
          ⟨by linarith [(hsub ht).1], by linarith⟩
        have cc : Continuous fun x => vv (t + (bb - t) / 2 * ((nn : ℝ) + 1)⁻¹) x - vv t x :=
          (h.slice p3).cont.sub m1
      · exact cc.const_smul _
      · simp only [enorm_smul]
        rw [hN.smul _ cc.enorm.measurable]
        refine (mul_le_mul_right (hlip bb vv h NN hN BB hB hb _ p0 t ht p3.2) _).trans (le_of_eq ?_)
        rw [Real.enorm_of_nonneg (by positivity), mul_comm, mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ p0.ne', ENNReal.ofReal_one, mul_one]
    have pt : ∀ x, ‖extF aa' bb vv (dti vv) t x‖ₑ ≤ ‖vv t x‖ₑ + ‖dti vv t x 1‖ₑ := fun x => by
      rw [extF_of_mem ht]
      have q1 : ‖(vv t x, dti vv t x)‖ₑ ≤ ‖vv t x‖ₑ + ‖dti vv t x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
          (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Prod.norm_def, max_le_iff]
        exact ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
      exact q1.trans (add_le_add_right (enorm_real_clm_le _) _)
    refine (hN.mono pt).trans ((hN.add m1.enorm.measurable m2.enorm.measurable).trans
      ((add_le_add (hb t (hsub ht)) part).trans (le_of_eq (by ring))))

/-- Mild solutions satisfy the mixed difference bound after a positive time. -/
theorem exists_mixed [FiniteDimensional ℝ VV] (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ}
    (ha : aa < aa') : ∃ C3 : ℝ≥0∞, C3 ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv → MixedLe C3 aa aa' bb vv := by
  have : CompleteSpace VV := FiniteDimensional.complete ℝ VV
  have h01 : aa < aa + (aa' - aa) / 3 := by linarith
  have h12 : aa + (aa' - aa) / 3 < aa + 2 * (aa' - aa) / 3 := by linarith
  have h23 : aa + 2 * (aa' - aa) / 3 < aa' := by linarith
  set a1 := aa + (aa' - aa) / 3
  set a2 := aa + 2 * (aa' - aa) / 3
  obtain ⟨M1, L1, hM1, hL1, S1⟩ := exists_space_step hK hM h01
  obtain ⟨M2, L2, hM2, hL2, S2⟩ := exists_space_step (hK.ext (PP := E3)) hM1 h12
  obtain ⟨L3, hL3, S3⟩ := exists_time_lip ((hK.ext (PP := E3)).ext (PP := E3)) hM2 h23
  refine ⟨L3 * (L2 * L1), ENNReal.mul_ne_top hL3 (ENNReal.mul_ne_top hL2 hL1),
    fun bb vv h => ?_⟩
  obtain ⟨m1, d1, n1⟩ := S1 bb vv h
  obtain ⟨m2, d2, n2⟩ := S2 bb _ m1
  intro NN hN BB hB hb hh h0 t ht hth yy zz
  set v1 := extF a1 bb vv (dsp vv) with hv1
  set v2 := extF a2 bb v1 (dsp v1) with hv2
  have e1 : ∀ {r}, r ∈ Ioo aa' bb → r ∈ Ioo a1 bb := fun hr => ⟨by linarith [hr.1], hr.2⟩
  have e2 : ∀ {r}, r ∈ Ioo aa' bb → r ∈ Ioo a2 bb := fun hr => ⟨by linarith [hr.1], hr.2⟩
  have ht' : t + hh ∈ Ioo aa' bb := ⟨by linarith [ht.1], hth⟩
  have nb := S3 bb v2 m2 NN hN (L2 * (L1 * BB)) (ENNReal.mul_ne_top hL2 (ENNReal.mul_ne_top hL1 hB))
    (n2 NN hN (L1 * BB) (ENNReal.mul_ne_top hL1 hB) (n1 NN hN BB hB hb)) hh h0 t ht hth
  -- the second derivative
  have D2 : ∀ r ∈ Ioo aa' bb, ∀ x, HasFDerivAt (dsp vv r)
      ((ContinuousLinearMap.snd ℝ VV (E3 →L[ℝ] VV)).comp (dsp v1 r x)) x := by
    intro r hr x
    have h1 := (ContinuousLinearMap.snd ℝ VV (E3 →L[ℝ] VV)).hasFDerivAt.comp x (d2 r (e2 hr) x)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Function.comp, hv1]
    rw [extF_of_mem (e1 hr)]; rfl
  have cs : ∀ r ∈ Ioo aa' bb, Continuous (v2 r) := fun r hr => (m2.slice (e2 hr)).cont
  have cd : ∀ r ∈ Ioo aa' bb, Continuous (dsp v1 r) := fun r hr => by
    have : dsp v1 r = fun x => (v2 r x).2 := by
      funext x; rw [hv2, extF_of_mem (e2 hr)]
    rw [this]; exact continuous_snd.comp (cs r hr)
  have key := second_diff_le hN (ff := fun x => vv (t + hh) x - vv t x)
    (F1 := fun x => dsp vv (t + hh) x - dsp vv t x)
    (GG := fun x => (ContinuousLinearMap.snd ℝ VV (E3 →L[ℝ] VV)).comp (dsp v1 (t + hh) x)
      - (ContinuousLinearMap.snd ℝ VV (E3 →L[ℝ] VV)).comp (dsp v1 t x))
    (fun x => (d1 _ (e1 ht') x).sub (d1 t (e1 ht) x)) (fun x => (D2 _ ht' x).sub (D2 t ht x))
    (fun y z => ?_) (gg := fun x => ‖v2 (t + hh) x - v2 t x‖ₑ)
    (((cs _ ht').sub (cs t ht)).enorm.measurable) (fun x y z => ?_) yy zz
  · refine key.trans ((mul_le_mul_left nb _).trans (le_of_eq (by ring)))
  · have q1 := (cd _ ht').clm_apply (continuous_const (y := z))
    have q2 := (cd t ht).clm_apply (continuous_const (y := z))
    exact ((continuous_snd.comp q1).clm_apply continuous_const).sub
      ((continuous_snd.comp q2).clm_apply continuous_const)
  · have q0 : ‖v2 (t + hh) x - v2 t x‖ = ‖(v1 (t + hh) x - v1 t x, dsp v1 (t + hh) x - dsp v1 t x)‖ := by
      rw [hv2, extF_of_mem (e2 ht'), extF_of_mem (e2 ht)]; rfl
    have q1 : ‖dsp v1 (t + hh) x - dsp v1 t x‖ ≤ ‖v2 (t + hh) x - v2 t x‖ := by
      rw [q0]
      exact norm_snd_le (v1 (t + hh) x - v1 t x, dsp v1 (t + hh) x - dsp v1 t x)
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q2 : ‖(dsp v1 (t + hh) x - dsp v1 t x) z‖ ≤ ‖v2 (t + hh) x - v2 t x‖ * ‖z‖ :=
      ((dsp v1 (t + hh) x - dsp v1 t x).le_opNorm z).trans (by gcongr)
    have q3 : ‖((dsp v1 (t + hh) x - dsp v1 t x) z).2 y‖ ≤ ‖(dsp v1 (t + hh) x - dsp v1 t x) z‖ * ‖y‖ :=
      (((dsp v1 (t + hh) x - dsp v1 t x) z).2.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _))
    calc _ = ‖((dsp v1 (t + hh) x - dsp v1 t x) z).2 y‖ := rfl
      _ ≤ ‖v2 (t + hh) x - v2 t x‖ * ‖z‖ * ‖y‖ := q3.trans (by gcongr)
      _ = _ := by ring

end NoFeller.Ray
