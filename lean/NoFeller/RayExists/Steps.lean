-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.DerivMild

@[expose] public section

/-!
# One derivative in space and one derivative in time for mild solutions
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]
variable {KK : E3 → Bil VV} {kk : E3 → ℝ} {aa bb MM : ℝ} {vv : ℝ → E3 → VV}

section Ext
variable {PP : Type} [NormedAddCommGroup PP] [NormedSpace ℝ PP]

/-- The pair of a function and a derivative, set to zero outside of the time interval. -/
noncomputable def extF (aa bb : ℝ) (vv : ℝ → E3 → VV) (Ad : ℝ → E3 → PP →L[ℝ] VV) (tt : ℝ) (xx : E3) :
    VV × (PP →L[ℝ] VV) := (Ioo aa bb).indicator (fun t => (vv t xx, Ad t xx)) tt

theorem extF_of_mem {vv : ℝ → E3 → VV} {Ad : ℝ → E3 → PP →L[ℝ] VV} {tt : ℝ} (h : tt ∈ Ioo aa bb) :
    extF aa bb vv Ad tt = fun x => (vv tt x, Ad tt x) := by
  funext x; rw [extF, indicator_of_mem h]

theorem sm_extF [FiniteDimensional ℝ VV] [FiniteDimensional ℝ PP] {vv : ℝ → E3 → VV}
    {Ad : ℝ → E3 → PP →L[ℝ] VV} (hv : ContinuousOn (Function.uncurry vv) (Ioo aa bb ×ˢ univ))
    (hA : ContinuousOn (Function.uncurry Ad) (Ioo aa bb ×ˢ univ)) :
    StronglyMeasurable (Function.uncurry (extF aa bb vv Ad)) := by
  have : ProperSpace (VV × (PP →L[ℝ] VV)) := FiniteDimensional.proper ℝ _
  have : SecondCountableTopology (VV × (PP →L[ℝ] VV)) := secondCountable_of_proper
  borelize (VV × (PP →L[ℝ] VV))
  have hS : MeasurableSet (Ioo aa bb ×ˢ (univ : Set E3)) := measurableSet_Ioo.prod MeasurableSet.univ
  have e : Function.uncurry (extF aa bb vv Ad) = (Ioo aa bb ×ˢ (univ : Set E3)).piecewise
      (fun pp => (Function.uncurry vv pp, Function.uncurry Ad pp)) fun _ => 0 := by
    classical
    funext pp
    by_cases h : pp ∈ Ioo aa bb ×ˢ (univ : Set E3)
    · rw [piecewise_eq_of_mem _ _ _ h]
      simp only [Function.uncurry, extF, indicator_of_mem h.1]
    · rw [piecewise_eq_of_notMem _ _ _ h]
      have h' : pp.1 ∉ Ioo aa bb := fun q => h ⟨q, mem_univ _⟩
      simp only [Function.uncurry, extF, indicator_of_notMem h']
  rw [e]
  exact (ContinuousOn.measurable_piecewise (hv.prodMk hA) continuousOn_const hS).stronglyMeasurable

/-- The pair `(v, Dv)` is a mild solution of the extended system. -/
theorem Mild.extend [FiniteDimensional ℝ VV] [FiniteDimensional ℝ PP] (hK : Ker KK kk)
    (hM : 0 ≤ MM) (h : Mild KK aa bb MM vv) {aa' M1 : ℝ} (haa : aa ≤ aa') (hM1 : 0 ≤ M1)
    {Ad : ℝ → E3 → PP →L[ℝ] VV} (cA : ContinuousOn (Function.uncurry Ad) (Ioo aa' bb ×ˢ univ))
    (bA : ∀ t ∈ Ioo aa' bb, ∀ x, ‖Ad t x‖ ≤ M1)
    (eq : ∀ s t, aa' < s → s < t → t < bb → ∀ x e, Ad t x e = ht (t - s) (fun x => Ad s x e) x
      + pot (fun z r x => KK z (Ad r x e) (vv r x) + KK z (vv r x) (Ad r x e)) (t - s) t x) :
    Mild (fun z => extK PP (KK z)) aa' bb (MM + M1) (extF aa' bb vv Ad) := by
  have hsub : Ioo aa' bb ⊆ Ioo aa bb := Ioo_subset_Ioo_left haa
  have cv := h.cont.mono (prod_mono hsub (subset_rfl : (univ : Set E3) ⊆ univ))
  have sm := sm_extF cv cA
  have hle : ∀ t ∈ Ioo aa' bb, ∀ x, ‖extF aa' bb vv Ad t x‖ ≤ MM + M1 := fun t ht x => by
    rw [extF_of_mem ht, Prod.norm_def, max_le_iff]
    exact ⟨(h.le t (hsub ht) x).trans (by linarith), (bA t ht x).trans (by linarith)⟩
  have hct : ContinuousOn (Function.uncurry (extF aa' bb vv Ad)) (Ioo aa' bb ×ˢ univ) := by
    refine (cv.prodMk cA).congr fun pp hp => ?_
    simp only [Function.uncurry]
    rw [extF_of_mem hp.1]
  refine ⟨sm, hct, hle, fun s t hs hst htb x => ?_⟩
  have hsm : s ∈ Ioo aa' bb := ⟨hs, hst.trans htb⟩
  have htm : t ∈ Ioo aa' bb := ⟨hs.trans hst, htb⟩
  have cbs : CB (extF aa' bb vv Ad s) (MM + M1) := ⟨slice_cont hct hsm, hle s hsm⟩
  have i1 := cbs.integrable (√(t - s)) x integrable_gs
  have i2 := (dom1_bil (hK.ext (PP := PP)) sm sm (add_nonneg hM hM1) hle hle).integrableOn
    (tau := t - s) (tt := t) (by linarith) (by linarith) htb.le x
  have mS : MeasurableSet (Ioo (0 : ℝ) (t - s) ×ˢ (univ : Set E3)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hin : ∀ {pp : ℝ × E3}, pp ∈ Ioo (0 : ℝ) (t - s) ×ˢ (univ : Set E3) → t - pp.1 ∈ Ioo aa' bb :=
    fun hp => ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
  rw [extF_of_mem htm]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun e => ?_)
  · change vv t x = _
    rw [Prod.fst_add, ht, fst_integral i1, pot, fst_integral i2, h.eq s t (haa.trans_lt hs) hst htb x]
    congr 1
    · rw [ht]; congr 1; funext z; rw [extF_of_mem hsm]; rfl
    · rw [pot]
      refine setIntegral_congr_fun mS fun pp hp => ?_
      simp only [Prod.smul_fst, extK_fst]
      rw [extF_of_mem (hin hp)]
  · rw [Prod.snd_add, add_apply, ht, snd_integral i1, pot, snd_integral i2,
      ContinuousLinearMap.integral_apply i1.snd, ContinuousLinearMap.integral_apply i2.snd]
    refine (eq s t hs hst htb x e).trans ?_
    congr 1
    · rw [ht]; congr 1; funext z; rw [extF_of_mem hsm]; rfl
    · rw [pot]
      refine setIntegral_congr_fun mS fun pp hp => ?_
      simp only [Prod.smul_snd, smul_apply, extK_snd]
      rw [extF_of_mem (hin hp)]

end Ext

/-! ### Real bounds -/

theorem exists_space_second_sup (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') :
    ∃ LL : ℝ, 0 ≤ LL ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ t ∈ Ioo aa' bb, ∀ x yy zz,
      ‖vv t (x + zz + yy) - vv t (x + zz) - (vv t (x + yy) - vv t x)‖ ≤ LL * (‖yy‖ * ‖zz‖) := by
  obtain ⟨LL, hL, h⟩ := exists_space_second hK hM ha
  have hfin : LL * ENNReal.ofReal MM ≠ ⊤ := ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top
  refine ⟨(LL * ENNReal.ofReal MM).toReal, ENNReal.toReal_nonneg, fun bb vv hv t ht x yy zz => ?_⟩
  have h1 := h bb vv hv supN isNorm_sup (ENNReal.ofReal MM) ENNReal.ofReal_ne_top
    (fun t ht => sup_le_of_le (hv.le t ht)) t ht yy zz
  have h2 := (le_iSup (fun x => ‖vv t (x + zz + yy) - vv t (x + zz) - (vv t (x + yy) - vv t x)‖ₑ) x).trans h1
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- A pointwise limit of continuous functions has at most their common norm. -/
theorem IsNorm.lim_le {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {FF : ℕ → E3 → VV} {DD : E3 → VV}
    {BB : ℝ≥0∞} (hc : ∀ nn, Continuous (FF nn)) (hb : ∀ nn, NN (fun x => ‖FF nn x‖ₑ) ≤ BB)
    (hl : ∀ x, Tendsto (fun nn => FF nn x) atTop (𝓝 (DD x))) : NN (fun x => ‖DD x‖ₑ) ≤ BB :=
  hN.fatou (fun nn x => ‖FF nn x‖ₑ) _ BB (fun nn => (hc nn).enorm.measurable) hb
    fun x => (continuous_enorm.tendsto _).comp (hl x)

/-- The steps `1/(n+1)`. -/
theorem tendsto_inv_nat : Tendsto (fun nn : ℕ => ((nn : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun nn => by simp only [mem_Ioi]; positivity⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem enorm_clm_le (TT : E3 →L[ℝ] VV) :
    ‖TT‖ₑ ≤ ∑ i : Fin 3, ‖TT (EuclideanSpace.single i 1)‖ₑ := by
  have h : ‖TT‖ ≤ ∑ i : Fin 3, ‖TT (EuclideanSpace.single i 1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun y => ?_
    have e : y = ∑ i : Fin 3, y i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [e, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp only [ofReal_norm]

/-! ### The step in space -/

/-- The derivative in space. -/
noncomputable def dsp (vv : ℝ → E3 → VV) (tt : ℝ) (xx : E3) : E3 →L[ℝ] VV := fderiv ℝ (vv tt) xx

/-- One derivative in space: `(v, D_x v)` is a mild solution of the extended system. The bounds depend
on the kernel, the bound `M` and the two initial times only. -/
theorem exists_space_step [FiniteDimensional ℝ VV] (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ}
    (ha : aa < aa') : ∃ (M' : ℝ) (LL : ℝ≥0∞), 0 ≤ M' ∧ LL ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv →
      Mild (fun z => extK E3 (KK z)) aa' bb M' (extF aa' bb vv (dsp vv)) ∧
      (∀ t ∈ Ioo aa' bb, ∀ x, HasFDerivAt (vv t) (dsp vv t x) x) ∧
      ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ → (∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) →
        ∀ t ∈ Ioo aa' bb, NN (fun x => ‖extF aa' bb vv (dsp vv) t x‖ₑ) ≤ LL * BB := by
  have : CompleteSpace VV := FiniteDimensional.complete ℝ VV
  obtain ⟨L1, hL1, hlip⟩ := exists_space_lip hK hM ha
  obtain ⟨Ls, hLs, hsup⟩ := exists_space_lip_sup hK hM ha
  obtain ⟨C2, hC2, hsec⟩ := exists_space_second_sup hK hM ha
  refine ⟨MM + Ls, 1 + 3 * L1, by positivity, ENNReal.add_ne_top.2 ⟨by norm_num,
    ENNReal.mul_ne_top (by norm_num) hL1⟩, fun bb vv h => ?_⟩
  have hsub : ∀ {r}, r ∈ Ioo aa' bb → r ∈ Ioo aa bb := fun hr => ⟨ha.trans hr.1, hr.2⟩
  have hd : ∀ t ∈ Ioo aa' bb, ∀ x, HasFDerivAt (vv t) (dsp vv t x) x ∧
      (∀ y, ‖dsp vv t x y‖ ≤ Ls * ‖y‖) ∧
      ∀ y, ‖vv t (x + y) - vv t x - dsp vv t x y‖ ≤ C2 * ‖y‖ ^ 2 := by
    intro t ht x
    obtain ⟨DD, h1, h2, h3⟩ := hasFDerivAt_of_second_diff hC2 (h.slice (hsub ht)).cont
      (fun x y => hsup bb vv h t ht y x) (fun x y z => hsec bb vv h t ht x y z) x
    have e : dsp vv t x = DD := h1.fderiv
    rw [e]; exact ⟨h1, h2, h3⟩
  -- difference quotients converge, uniformly
  have rate : ∀ t ∈ Ioo aa' bb, ∀ x e, ∀ et : ℝ, 0 < et →
      ‖et⁻¹ • (vv t (x + et • e) - vv t x) - dsp vv t x e‖ ≤ C2 * ‖e‖ ^ 2 * et := by
    intro t ht x e et h0
    have h3 := (hd t ht x).2.2 (et • e)
    have q : et⁻¹ • (vv t (x + et • e) - vv t x) - dsp vv t x e
        = et⁻¹ • (vv t (x + et • e) - vv t x - dsp vv t x (et • e)) := by
      rw [map_smul, smul_sub _ _ (et • _), inv_smul_smul₀ h0.ne']
    rw [q, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
    refine h3.trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg h0.le]; ring
  have lim : ∀ t ∈ Ioo aa' bb, ∀ x e, Tendsto (fun et : ℝ => et⁻¹ • (vv t (x + et • e) - vv t x))
      (𝓝[>] 0) (𝓝 (dsp vv t x e)) := by
    intro t ht x e
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z0 : Tendsto (fun et : ℝ => C2 * ‖e‖ ^ 2 * et) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun et : ℝ => C2 * ‖e‖ ^ 2 * et) (𝓝 0) (𝓝 (C2 * ‖e‖ ^ 2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z0
    filter_upwards [self_mem_nhdsWithin] with et het using rate t ht x e et het
  have cA : ContinuousOn (Function.uncurry (dsp vv)) (Ioo aa' bb ×ˢ univ) := by
    rw [continuousOn_clm_apply]
    intro e
    have tu : TendstoUniformlyOn (fun (nn : ℕ) (pp : ℝ × E3) => ((nn : ℝ) + 1) •
        (vv pp.1 (pp.2 + ((nn : ℝ) + 1)⁻¹ • e) - vv pp.1 pp.2))
        (fun pp => Function.uncurry (dsp vv) pp e) atTop (Ioo aa' bb ×ˢ univ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro rr hr
      have t0 := (tendsto_inv_nat.mono_right nhdsWithin_le_nhds).const_mul (C2 * ‖e‖ ^ 2)
      rw [mul_zero] at t0
      filter_upwards [t0.eventually (gt_mem_nhds hr)] with nn hn pp hp
      rw [dist_comm, dist_eq_norm]
      have := rate pp.1 hp.1 pp.2 e ((nn : ℝ) + 1)⁻¹ (by positivity)
      rw [inv_inv] at this
      exact this.trans_lt hn
    refine tu.continuousOn (Eventually.of_forall fun nn => ?_).frequently
    have c0 := h.cont.mono (prod_mono (fun r hr => hsub hr) (subset_rfl : (univ : Set E3) ⊆ univ))
    refine (ContinuousOn.sub ?_ c0).const_smul _
    exact c0.comp (f := fun pp : ℝ × E3 => (pp.1, pp.2 + ((nn : ℝ) + 1)⁻¹ • e)) (by fun_prop)
      fun pp hp => ⟨hp.1, mem_univ _⟩
  have bA : ∀ t ∈ Ioo aa' bb, ∀ x, ‖dsp vv t x‖ ≤ Ls := fun t ht x =>
    ContinuousLinearMap.opNorm_le_bound _ hLs (hd t ht x).2.1
  refine ⟨h.extend hK hM ha.le hLs cA bA ?_, fun t ht x => (hd t ht x).1, ?_⟩
  · intro s t hs hst htb x e
    refine h.deriv_eq hK hM (h0 := 0) le_rfl (y0 := e) (Ad := fun r x => dsp vv r x e) (LL := Ls * ‖e‖)
      ha.le (by positivity) ?_ ?_ s t hs hst htb x
    · intro r hr et h0 _ y
      rw [mul_zero, add_zero]
      refine (hsup bb vv h r hr (et • e) y).trans (le_of_eq ?_)
      rw [norm_smul, Real.norm_of_nonneg h0.le]; ring
    · intro r hr y
      simpa using lim r hr y e
  · intro NN hN BB hB hb t ht
    have m1 := (h.slice (hsub ht)).cont
    have m2 : ∀ e, Continuous fun x => dsp vv t x e := fun e =>
      (slice_cont cA ht).clm_apply continuous_const
    have part : ∀ i : Fin 3, NN (fun x => ‖dsp vv t x (EuclideanSpace.single i 1)‖ₑ) ≤ L1 * BB := by
      intro i
      set e : E3 := EuclideanSpace.single i 1
      have ne : ‖e‖ = 1 := by simp [e]
      refine hN.lim_le (FF := fun (nn : ℕ) x => ((nn : ℝ) + 1) •
        (vv t (x + ((nn : ℝ) + 1)⁻¹ • e) - vv t x)) (fun nn => ?_) (fun nn => ?_) fun x => ?_
      · exact ((m1.comp (by fun_prop)).sub m1).const_smul _
      · have p0 : (0 : ℝ) < (nn : ℝ) + 1 := by positivity
        have mD : Measurable fun x => ‖vv t (x + ((nn : ℝ) + 1)⁻¹ • e) - vv t x‖ₑ :=
          ((m1.comp (by fun_prop : Continuous fun x : E3 => x + ((nn : ℝ) + 1)⁻¹ • e)).sub
            m1).enorm.measurable
        simp only [enorm_smul]
        rw [hN.smul _ mD]
        refine (mul_le_mul_right (hlip bb vv h NN hN BB hB hb t ht (((nn : ℝ) + 1)⁻¹ • e)) _).trans
          (le_of_eq ?_)
        rw [norm_smul, ne, mul_one, norm_inv, Real.enorm_of_nonneg p0.le,
          Real.norm_of_nonneg p0.le, mul_comm, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ p0.ne', ENNReal.ofReal_one, mul_one]
      · have := (lim t ht x e).comp tendsto_inv_nat
        simpa [Function.comp_def] using this
    have pt : ∀ x, ‖extF aa' bb vv (dsp vv) t x‖ₑ ≤ ‖vv t x‖ₑ
        + (‖dsp vv t x (EuclideanSpace.single 0 1)‖ₑ + (‖dsp vv t x (EuclideanSpace.single 1 1)‖ₑ
          + ‖dsp vv t x (EuclideanSpace.single 2 1)‖ₑ)) := fun x => by
      rw [extF_of_mem ht]
      have q1 : ‖(vv t x, dsp vv t x)‖ₑ ≤ ‖vv t x‖ₑ + ‖dsp vv t x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
          (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Prod.norm_def, max_le_iff]
        exact ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
      refine q1.trans (add_le_add_right ((enorm_clm_le _).trans (le_of_eq ?_)) _)
      rw [Fin.sum_univ_three]; ring
    have w := fun i : Fin 3 => (m2 (EuclideanSpace.single i 1)).enorm.measurable
    refine (hN.mono pt).trans ((hN.add m1.enorm.measurable ((w 0).add ((w 1).add (w 2)))).trans
      ((add_le_add (hb t (hsub ht)) ((hN.add (w 0) ((w 1).add (w 2))).trans (add_le_add (part 0)
        ((hN.add (w 1) (w 2)).trans (add_le_add (part 1) (part 2)))))).trans (le_of_eq ?_)))
    ring

end NoFeller.Ray
