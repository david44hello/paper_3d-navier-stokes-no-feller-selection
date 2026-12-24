-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Rep

@[expose] public section

/-!
# Differences in space and time of functions that are given by a heat potential
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-- `w(t) = e^{(t-s)Δ} w(s) + ∫_s^t (t-r)^{-1/2} ∫ H_z(r, x - √(t-r) z) dz dr` for all
`a < s < t < b`. -/
structure Rep (aa bb : ℝ) (ww : ℝ → E3 → VV) (HH : E3 → ℝ → E3 → VV) : Prop where
  cont : ContinuousOn (Function.uncurry ww) (Ioo aa bb ×ˢ univ)
  bdd : ∃ BB, ∀ t ∈ Ioo aa bb, ∀ x, ‖ww t x‖ ≤ BB
  dom : ∃ kk, Dom1 aa bb HH kk
  eq : ∀ s t, aa < s → s < t → t < bb → ∀ x, ww t x = ht (t - s) (ww s) x + pot HH (t - s) t x

variable {aa bb : ℝ} {ww ww' : ℝ → E3 → VV} {HH HH' : E3 → ℝ → E3 → VV}

theorem slice_cont (h : ContinuousOn (Function.uncurry ww) (Ioo aa bb ×ˢ univ)) {tt : ℝ}
    (ht : tt ∈ Ioo aa bb) : Continuous (ww tt) := by
  have h1 : ContinuousOn (fun x : E3 => Function.uncurry ww (tt, x)) univ :=
    h.comp (by fun_prop) fun x _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.1 h1

theorem Rep.cb (h : Rep aa bb ww HH) : ∃ BB, ∀ t ∈ Ioo aa bb, CB (ww t) BB := by
  obtain ⟨BB, hB⟩ := h.bdd
  exact ⟨BB, fun t ht => ⟨slice_cont h.cont ht, hB t ht⟩⟩

theorem Dom1.sub {kk kk' : E3 → ℝ} (h : Dom1 aa bb HH kk) (h' : Dom1 aa bb HH' kk') :
    Dom1 aa bb (fun z r x => HH z r x - HH' z r x) fun z => kk z + kk' z :=
  ⟨h.sm.sub h'.sm, h.int.add h'.int, h.meas.add h'.meas, fun z r hr x =>
    (norm_sub_le _ _).trans (add_le_add (h.le z r hr x) (h'.le z r hr x))⟩

theorem Dom1.mono {aa' bb' : ℝ} {kk : E3 → ℝ} (h : Dom1 aa bb HH kk) (ha : aa ≤ aa')
    (hb : bb' ≤ bb) : Dom1 aa' bb' HH kk :=
  ⟨h.sm, h.int, h.meas, fun z r hr x => h.le z r ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩ x⟩

theorem Rep.mono {aa' bb' : ℝ} (h : Rep aa bb ww HH) (ha : aa ≤ aa') (hb : bb' ≤ bb) :
    Rep aa' bb' ww HH := by
  obtain ⟨BB, hB⟩ := h.bdd
  obtain ⟨kk, hk⟩ := h.dom
  have hsub : Ioo aa' bb' ⊆ Ioo aa bb := Ioo_subset_Ioo ha hb
  exact ⟨h.cont.mono (prod_mono hsub subset_rfl), ⟨BB, fun t ht => hB t (hsub ht)⟩,
    ⟨kk, hk.mono ha hb⟩, fun s t h1 h2 h3 => h.eq s t (ha.trans_lt h1) h2 (h3.trans_le hb)⟩

theorem pot_sub {kk kk' : E3 → ℝ} (h : Dom1 aa bb HH kk) (h' : Dom1 aa bb HH' kk') {tau tt : ℝ}
    (h0 : 0 ≤ tau) (h1 : aa ≤ tt - tau) (h2 : tt ≤ bb) (xx : E3) :
    pot (fun z r x => HH z r x - HH' z r x) tau tt xx = pot HH tau tt xx - pot HH' tau tt xx := by
  simp only [pot, smul_sub]
  exact integral_sub (h.integrableOn h0 h1 h2 xx) (h'.integrableOn h0 h1 h2 xx)

theorem Rep.sub (h : Rep aa bb ww HH) (h' : Rep aa bb ww' HH') :
    Rep aa bb (fun t x => ww t x - ww' t x) fun z r x => HH z r x - HH' z r x := by
  obtain ⟨BB, hB⟩ := h.cb
  obtain ⟨BB', hB'⟩ := h'.cb
  obtain ⟨kk, hk⟩ := h.dom
  obtain ⟨kk', hk'⟩ := h'.dom
  refine ⟨h.cont.sub h'.cont, ⟨BB + BB', fun t ht x => ((hB t ht).sub (hB' t ht)).le x⟩,
    ⟨_, hk.sub hk'⟩, fun s t h1 h2 h3 x => ?_⟩
  have hs : s ∈ Ioo aa bb := ⟨h1, h2.trans h3⟩
  rw [h.eq s t h1 h2 h3, h'.eq s t h1 h2 h3, ht_sub (hB s hs) (hB' s hs),
    pot_sub hk hk' (by linarith) (by linarith) h3.le]
  abel

theorem Rep.shift_space (h : Rep aa bb ww HH) (yy : E3) :
    Rep aa bb (fun t x => ww t (x + yy)) fun z r x => HH z r (x + yy) := by
  obtain ⟨BB, hB⟩ := h.bdd
  obtain ⟨kk, hk⟩ := h.dom
  refine ⟨h.cont.comp (f := fun pp : ℝ × E3 => (pp.1, pp.2 + yy)) (by fun_prop)
    fun pp hp => ⟨hp.1, mem_univ _⟩, ⟨BB, fun t ht x => hB t ht _⟩,
    ⟨kk, ⟨hk.sm.comp_measurable (g := fun qq : E3 × ℝ × E3 => (qq.1, qq.2.1, qq.2.2 + yy))
      (by fun_prop), hk.int, hk.meas, fun z r hr x => hk.le z r hr _⟩⟩, fun s t h1 h2 h3 x => ?_⟩
  rw [h.eq s t h1 h2 h3, ht_comp_add]
  congr 1
  simp only [pot]; congr 1; funext pp; congr 2; abel

theorem Rep.shift_time (h : Rep aa bb ww HH) {hh : ℝ} (h0 : 0 ≤ hh) :
    Rep aa (bb - hh) (fun t x => ww (t + hh) x) fun z r x => HH z (r + hh) x := by
  obtain ⟨BB, hB⟩ := h.bdd
  obtain ⟨kk, hk⟩ := h.dom
  have hm : ∀ t ∈ Ioo aa (bb - hh), t + hh ∈ Ioo aa bb := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨h.cont.comp (f := fun pp : ℝ × E3 => (pp.1 + hh, pp.2)) (by fun_prop)
    fun pp hp => ⟨hm _ hp.1, mem_univ _⟩, ⟨BB, fun t ht x => hB _ (hm t ht) _⟩,
    ⟨kk, ⟨hk.sm.comp_measurable (g := fun qq : E3 × ℝ × E3 => (qq.1, qq.2.1 + hh, qq.2.2))
      (by fun_prop), hk.int, hk.meas, fun z r hr x => hk.le z _ (hm r hr) _⟩⟩,
    fun s t h1 h2 h3 x => ?_⟩
  rw [h.eq (s + hh) (t + hh) (by linarith) (by linarith) (by linarith),
    show t + hh - (s + hh) = t - s by ring]
  congr 1
  simp only [pot]; congr 1; funext pp; congr 2; ring

section Norm
variable {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} {kk : E3 → ℝ≥0∞} {beta : ℝ → ℝ≥0∞}

/-- A spatial difference of a potential solution. -/
theorem Rep.space_le (hN : IsNorm NN) (h : Rep aa bb ww HH) (hk : Measurable kk)
    (hb : Measurable beta) (yy : E3) {ss tt : ℝ} (hs : aa < ss) (hst : ss < tt) (ht0 : tt < bb)
    (hH : ∀ z, ∀ r ∈ Ioo ss bb,
      NN (fun x => ‖HH z r (x + yy) - HH z r x‖ₑ) ≤ kk z * beta r) :
    NN (fun x => ‖ww tt (x + yy) - ww tt x‖ₑ)
      ≤ ENNReal.ofReal (‖yy‖ / √(tt - ss)) * cg * NN (fun x => ‖ww ss x‖ₑ)
        + (∫⁻ z, kk z) * ∫⁻ c in Ioo (0 : ℝ) (tt - ss), ENNReal.ofReal (√c)⁻¹ * beta (tt - c) := by
  obtain ⟨BB, hB⟩ := h.cb
  obtain ⟨k0, hk0⟩ := h.dom
  obtain ⟨k1, hk1⟩ := (h.shift_space yy).dom
  have hs' : ss ∈ Ioo aa bb := ⟨hs, hst.trans ht0⟩
  have hd := hk1.sub hk0
  have e : ∀ x, ww tt (x + yy) - ww tt x = (ht (tt - ss) (ww ss) (x + yy) - ht (tt - ss) (ww ss) x)
      + pot (fun z r x => HH z r (x + yy) - HH z r x) (tt - ss) tt x := fun x => by
    rw [pot_sub hk1 hk0 (by linarith) (by linarith) ht0.le, h.eq ss tt hs hst ht0 x,
      (h.shift_space yy).eq ss tt hs hst ht0 x, ht_comp_add]
    abel
  have m1 : Measurable fun x => ‖ht (tt - ss) (ww ss) (x + yy) - ht (tt - ss) (ww ss) x‖ₑ := by
    have c := (continuous_ht (hB ss hs')).comp (Continuous.prodMk_right (tt - ss))
    exact ((c.comp (by fun_prop : Continuous fun x : E3 => x + yy)).sub c).enorm.measurable
  have m2 : Measurable fun x => ‖pot (fun z r x => HH z r (x + yy) - HH z r x) (tt - ss) tt x‖ₑ := by
    have c := (continuous_ht (hB ss hs')).comp (Continuous.prodMk_right (tt - ss))
    have hw := slice_cont h.cont (tt := tt) ⟨hs.trans hst, ht0⟩
    have : (fun x => pot (fun z r x => HH z r (x + yy) - HH z r x) (tt - ss) tt x)
        = fun x => (ww tt (x + yy) - ww tt x)
          - (ht (tt - ss) (ww ss) (x + yy) - ht (tt - ss) (ww ss) x) := by
      funext x; rw [e x]; abel
    have c2 : Continuous fun x => pot (fun z r x => HH z r (x + yy) - HH z r x) (tt - ss) tt x := by
      rw [this]
      exact ((hw.comp (by fun_prop : Continuous fun x : E3 => x + yy)).sub hw).sub ((c.comp (by fun_prop : Continuous fun x : E3 => x + yy)).sub c)
    exact c2.enorm.measurable
  refine (hN.mono fun x => (by rw [e x]; exact enorm_add_le _ _)).trans ((hN.add m1 m2).trans ?_)
  refine add_le_add (hN.ht_shift_le (hB ss hs') (by linarith) yy) ?_
  exact hN.pot_le (HH := fun z r x => HH z r (x + yy) - HH z r x) (tt := tt)
    (AA := Ioo (0 : ℝ) (tt - ss)) hd.sm measurableSet_Ioo hk hb fun z c hc => hH z _ ⟨by linarith [hc.2], by linarith [hc.1]⟩

/-- A difference in time of a potential solution. -/
theorem Rep.time_le (hN : IsNorm NN) (h : Rep aa bb ww HH) (hk : Measurable kk)
    (hb : Measurable beta) {hh : ℝ} (h0 : 0 < hh) {ss tt : ℝ} (hs : aa < ss) (hst : ss < tt)
    (ht0 : tt + hh < bb) {CC b1 : ℝ≥0∞}
    (h2 : ∀ yy zz : E3, NN (fun x => ‖ww ss (x + yy + zz) - ww ss (x + yy) - ww ss (x + zz)
      + ww ss x‖ₑ) ≤ CC * ENNReal.ofReal (‖yy‖ * ‖zz‖))
    (h1 : ∀ z, ∀ r ∈ Ioo ss bb, NN (fun x => ‖HH z r x‖ₑ) ≤ kk z * b1)
    (hH : ∀ z, ∀ r ∈ Ioo ss (bb - hh),
      NN (fun x => ‖HH z (r + hh) x - HH z r x‖ₑ) ≤ kk z * beta r) :
    NN (fun x => ‖ww (tt + hh) x - ww tt x‖ₑ)
      ≤ CC * ENNReal.ofReal hh * momTwo
        + (∫⁻ z, kk z) * (b1 * ENNReal.ofReal (hh * (√(tt - ss))⁻¹))
        + (∫⁻ z, kk z) * ∫⁻ c in Ioo (0 : ℝ) (tt - ss), ENNReal.ofReal (√c)⁻¹ * beta (tt - c) := by
  obtain ⟨BB, hB⟩ := h.cb
  obtain ⟨k0, hk0⟩ := h.dom
  have hsh := h.shift_time h0.le
  obtain ⟨k1, hk1⟩ := hsh.dom
  have hs' : ss ∈ Ioo aa bb := ⟨hs, by linarith⟩
  have hk0' := hk0.mono le_rfl (by linarith : bb - hh ≤ bb)
  have hd := hk1.sub hk0'
  let PP : E3 → VV := fun x => ∫ pp in Ico (tt - ss) (tt - ss + hh) ×ˢ (univ : Set E3),
    (√pp.1)⁻¹ • HH pp.2 (tt + hh - pp.1) (x - √pp.1 • pp.2)
  have split : ∀ x, pot HH (tt - ss + hh) (tt + hh) x
      = pot (fun z r x => HH z (r + hh) x) (tt - ss) tt x + PP x := fun x => by
    have hu : Ioo (0 : ℝ) (tt - ss + hh) ×ˢ (univ : Set E3)
        = Ioo (0 : ℝ) (tt - ss) ×ˢ univ ∪ Ico (tt - ss) (tt - ss + hh) ×ˢ univ := by
      rw [← union_prod, Ioo_union_Ico_eq_Ioo (by linarith) (by linarith)]
    have hi := hk0.integrableOn (tau := tt - ss + hh) (tt := tt + hh) (by linarith) (by linarith)
      ht0.le x
    rw [hu] at hi
    rw [pot, hu, setIntegral_union ?_ (measurableSet_Ico.prod MeasurableSet.univ)
      (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)]
    · congr 1
      simp only [pot]; congr 1; funext pp; congr 2; ring
    · rw [Set.disjoint_left]
      rintro pp ⟨hp, -⟩ ⟨hp', -⟩
      exact absurd hp.2 (not_lt.2 hp'.1)
  have e : ∀ x, ww (tt + hh) x - ww tt x
      = (ht (tt - ss + hh) (ww ss) x - ht (tt - ss) (ww ss) x) + PP x
      + pot (fun z r x => HH z (r + hh) x - HH z r x) (tt - ss) tt x := fun x => by
    rw [pot_sub hk1 hk0' (by linarith) (by linarith) (by linarith), h.eq ss tt hs hst (by linarith) x,
      h.eq ss (tt + hh) hs (by linarith) ht0 x, show tt + hh - ss = tt - ss + hh by ring, split]
    abel
  have c1 : ∀ t, Continuous (ht t (ww ss)) := fun t =>
    (continuous_ht (hB ss hs')).comp (Continuous.prodMk_right t)
  have mP : ∀ {GG : E3 → ℝ → E3 → VV} (_ : StronglyMeasurable fun qq : E3 × ℝ × E3 =>
      GG qq.1 qq.2.1 qq.2.2) (AA : Set ℝ) (t : ℝ), Measurable fun x =>
        ‖∫ pp in AA ×ˢ (univ : Set E3), (√pp.1)⁻¹ • GG pp.2 (t - pp.1) (x - √pp.1 • pp.2)‖ₑ := by
    intro GG hG AA t
    refine StronglyMeasurable.enorm (StronglyMeasurable.integral_prod_right
      (f := fun (x : E3) (pp : ℝ × E3) => (√pp.1)⁻¹ • GG pp.2 (t - pp.1) (x - √pp.1 • pp.2)) ?_)
    refine (by fun_prop : Measurable fun qq : E3 × ℝ × E3 => (√qq.2.1)⁻¹).stronglyMeasurable.smul ?_
    exact hG.comp_measurable (g := fun qq : E3 × ℝ × E3 =>
      (qq.2.2, t - qq.2.1, qq.1 - √qq.2.1 • qq.2.2)) (by fun_prop)
  have m1 : Measurable fun x => ‖ht (tt - ss + hh) (ww ss) x - ht (tt - ss) (ww ss) x‖ₑ :=
    ((c1 _).sub (c1 _)).enorm.measurable
  have m2 : Measurable fun x => ‖PP x‖ₑ := mP (GG := HH) hk0.sm _ _
  have m3 := mP (GG := fun z r x => HH z (r + hh) x - HH z r x) hd.sm (Ioo 0 (tt - ss)) tt
  refine (hN.mono fun x => (by
    rw [e x]; exact (enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _) :
      _ ≤ ‖ht (tt - ss + hh) (ww ss) x - ht (tt - ss) (ww ss) x‖ₑ + ‖PP x‖ₑ + _)).trans
    ((hN.add (m1.add m2) m3).trans (add_le_add ((hN.add m1 m2).trans (add_le_add ?_ ?_)) ?_))
  · exact hN.ht_time_le (hB ss hs') h2 (by linarith) h0.le
  · refine (hN.pot_le (HH := HH) (tt := tt + hh)
      (AA := Ico (tt - ss) (tt - ss + hh)) (beta := fun _ => b1) hk0.sm measurableSet_Ico hk measurable_const
      fun z c hc => h1 z (tt + hh - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩).trans ?_
    gcongr
    calc ∫⁻ c in Ico (tt - ss) (tt - ss + hh), ENNReal.ofReal (√c)⁻¹ * b1
        ≤ ∫⁻ _c in Ico (tt - ss) (tt - ss + hh), ENNReal.ofReal (√(tt - ss))⁻¹ * b1 := by
          refine setLIntegral_mono measurable_const fun c hc => ?_
          have h3 : 0 < √(tt - ss) := Real.sqrt_pos.2 (by linarith)
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (inv_anti₀ h3 (Real.sqrt_le_sqrt hc.1))) _
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_mul h0.le]
          ring
  · exact hN.pot_le (HH := fun z r x => HH z (r + hh) x - HH z r x) (tt := tt)
      (AA := Ioo (0 : ℝ) (tt - ss)) hd.sm measurableSet_Ioo hk hb fun z c hc => hH z _ ⟨by linarith [hc.2], by linarith [hc.1]⟩

end Norm

end NoFeller.Ray
