-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Mild

@[expose] public section

/-!
# Second differences in space, first and second differences in time
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]
variable {KK : E3 → Bil VV} {kk : E3 → ℝ} {aa bb MM : ℝ} {vv : ℝ → E3 → VV}

theorem sup_le_of_le {ff : E3 → VV} {MM : ℝ} (h : ∀ x, ‖ff x‖ ≤ MM) :
    supN (fun x => ‖ff x‖ₑ) ≤ ENNReal.ofReal MM :=
  iSup_le fun x => by
    beta_reduce
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h x)

/-- The Lipschitz bound in the supremum norm as a bound for real numbers. -/
theorem exists_space_lip_sup (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') :
    ∃ LL : ℝ, 0 ≤ LL ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ t ∈ Ioo aa' bb, ∀ yy x,
      ‖vv t (x + yy) - vv t x‖ ≤ LL * ‖yy‖ := by
  obtain ⟨LL, hL, h⟩ := exists_space_lip hK hM ha
  have hfin : LL * ENNReal.ofReal MM ≠ ⊤ := ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top
  refine ⟨(LL * ENNReal.ofReal MM).toReal, ENNReal.toReal_nonneg, fun bb vv hv t ht yy x => ?_⟩
  have h1 := h bb vv hv supN isNorm_sup (ENNReal.ofReal MM) ENNReal.ofReal_ne_top
    (fun t ht => sup_le_of_le (hv.le t ht))
    t ht yy
  have h2 := (le_iSup (fun x => ‖vv t (x + yy) - vv t x‖ₑ) x).trans h1
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

theorem lintegral_inv_sqrt_const {tau : ℝ} (h : 0 ≤ tau) (cc : ℝ≥0∞) (hc : cc ≠ ⊤) :
    ∫⁻ c in Ioo (0 : ℝ) tau, ENNReal.ofReal (√c)⁻¹ * cc = ENNReal.ofReal (2 * √tau) * cc := by
  rw [lintegral_mul_const' _ _ hc, lintegral_inv_sqrt h]

/-- A constant source inside the singular integral is paid by the weight. -/
theorem const_source_le {tau T0 : ℝ} (h : 0 < tau) (hT : tau ≤ T0) (cc : ℝ≥0∞) :
    ENNReal.ofReal (2 * √tau) * cc ≤ ENNReal.ofReal (2 * T0) * cc * ENNReal.ofReal (√tau)⁻¹ := by
  have hs : 0 < √tau := Real.sqrt_pos.2 h
  calc ENNReal.ofReal (2 * √tau) * cc = ENNReal.ofReal (2 * tau) * cc * ENNReal.ofReal (√tau)⁻¹ := by
        have : 2 * √tau = 2 * tau * (√tau)⁻¹ := by
          have q := Real.sq_sqrt h.le
          field_simp; nlinarith
        rw [this, ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ _ := by gcongr

/-- Second differences in space. -/
theorem exists_space_second (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') :
    ∃ LL : ℝ≥0∞, LL ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ →
      (∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) → ∀ t ∈ Ioo aa' bb, ∀ yy zz,
        NN (fun x => ‖vv t (x + zz + yy) - vv t (x + zz) - (vv t (x + yy) - vv t x)‖ₑ)
          ≤ LL * BB * ENNReal.ofReal (‖yy‖ * ‖zz‖) := by
  set am := (aa + aa') / 2 with ham
  have ha1 : aa < am := by linarith
  have ha2 : am < aa' := by linarith
  obtain ⟨L1, hL1, hlip⟩ := exists_space_lip hK hM ha1
  obtain ⟨Ls, hLs, hsup⟩ := exists_space_lip_sup hK hM ha1
  have hc : mass kk * ENNReal.ofReal (2 * MM) < ⊤ := ENNReal.mul_lt_top hK.mass_lt ENNReal.ofReal_lt_top
  obtain ⟨T0, hT, hTd, hT6⟩ := exists_step hc (sub_pos.2 ha2)
  set C1 : ℝ≥0∞ := cg * L1 + mass kk * (ENNReal.ofReal (2 * T0) * (ENNReal.ofReal Ls * (2 * L1)))
    with hC1
  have hC1' : C1 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top cg_lt.ne hL1, ENNReal.mul_ne_top hK.mass_lt.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) hL1)))⟩
  refine ⟨2 * C1 * ENNReal.ofReal (√(T0 / 2))⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    hC1') ENNReal.ofReal_ne_top, fun bb vv h NN hN BB hB hb t ht yy zz => ?_⟩
  set ss := t - T0 / 2 with hss
  have hs1 : am < ss := by linarith [ht.1]
  have hs2 : ss < t := by linarith
  set b' := min bb (ss + T0) with hb'
  have htb : t ∈ Ioo ss b' := ⟨hs2, lt_min ht.2 (by linarith)⟩
  have hrep := h.rep hK hM
  let D1 : ℝ → E3 → VV := fun t x => vv t (x + yy) - vv t x
  have r1 : Rep am b' D1 fun z r x => KK z (vv r (x + yy)) (vv r (x + yy)) - KK z (vv r x) (vv r x) :=
    ((hrep.shift_space yy).sub hrep).mono ha1.le (min_le_left _ _)
  have hin : ∀ r ∈ Ioo ss b', r ∈ Ioo am bb := fun r hr =>
    ⟨hs1.trans hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hin' : ∀ r ∈ Ioo am bb, r ∈ Ioo aa bb := fun r hr => ⟨ha1.trans hr.1, hr.2⟩
  have cD : ∀ r ∈ Ioo am bb, Continuous (D1 r) := fun r hr => by
    have m1 := (h.slice (hin' r hr)).cont
    exact (m1.comp (by fun_prop : Continuous fun x : E3 => x + yy)).sub m1
  have nD : ∀ r ∈ Ioo am bb, NN (fun x => ‖D1 r x‖ₑ) ≤ L1 * BB * ENNReal.ofReal ‖yy‖ := fun r hr =>
    hlip bb vv h NN hN BB hB hb r hr yy
  have hSt : L1 * BB * ENNReal.ofReal ‖yy‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hL1 hB) ENNReal.ofReal_ne_top
  have key := gronwall (NN := NN) (DD := fun t x => D1 t (x + zz) - D1 t x) (ss := ss) (bb := b')
    (AA := C1 * BB * (ENNReal.ofReal ‖yy‖ * ENNReal.ofReal ‖zz‖))
    (cc := mass kk * ENNReal.ofReal (2 * MM))
    (BB := L1 * BB * ENNReal.ofReal ‖yy‖ + L1 * BB * ENNReal.ofReal ‖yy‖)
    (ENNReal.add_ne_top.2 ⟨hSt, hSt⟩) ?_ ?_ ?_ t htb
  · refine key.trans (le_of_eq ?_)
    rw [hss, sub_sub_cancel, ENNReal.ofReal_mul (norm_nonneg _)]; ring
  · intro r hr
    have c1 := cD r (hin r hr)
    have m2 : Measurable fun x => ‖D1 r (x + zz)‖ₑ :=
      (c1.comp (by fun_prop : Continuous fun x : E3 => x + zz)).enorm.measurable
    refine (hN.mono fun x => enorm_sub_le).trans ((hN.add m2 c1.enorm.measurable).trans
      (add_le_add ?_ (nD r (hin r hr))))
    rw [hN.shift_add fun x => ‖D1 r x‖ₑ]; exact nD r (hin r hr)
  · intro beta mb hbeta r hr
    have hsm : ss ∈ Ioo am bb := ⟨hs1, hr.1.trans (hin r hr).2⟩
    have hrT : r - ss ≤ T0 := by linarith [hr.2.trans_le (min_le_right bb (ss + T0))]
    refine (r1.space_le hN (kk := fun z => ENNReal.ofReal (kk z)) hK.meas.ennreal_ofReal
      (beta := fun r => ENNReal.ofReal (2 * MM) * beta r
        + ENNReal.ofReal (Ls * ‖zz‖) * (2 * (L1 * BB * ENNReal.ofReal ‖yy‖))) (by fun_prop) zz hs1
      hr.1 hr.2 fun z q hq => ?_).trans ?_
    · have hq' := hin q hq
      have c1 := cD q hq'
      have mD : Measurable fun x => ‖D1 q (x + zz) - D1 q x‖ₑ :=
        ((c1.comp (by fun_prop : Continuous fun x : E3 => x + zz)).sub c1).enorm.measurable
      have m1 := c1.enorm.measurable
      have m2 : Measurable fun x => ‖D1 q (x + zz)‖ₑ :=
        (c1.comp (by fun_prop : Continuous fun x : E3 => x + zz)).enorm.measurable
      have m12 : Measurable fun x => ‖D1 q x‖ₑ + ‖D1 q (x + zz)‖ₑ := m1.add m2
      have pt : ∀ x, ‖KK z (vv q (x + zz + yy)) (vv q (x + zz + yy))
            - KK z (vv q (x + zz)) (vv q (x + zz))
            - (KK z (vv q (x + yy)) (vv q (x + yy)) - KK z (vv q x) (vv q x))‖ₑ
          ≤ ENNReal.ofReal (kk z) * (ENNReal.ofReal (2 * MM) * ‖D1 q (x + zz) - D1 q x‖ₑ
            + ENNReal.ofReal (Ls * ‖zz‖) * (‖D1 q x‖ₑ + ‖D1 q (x + zz)‖ₑ)) := fun x => by
        refine quad_diff_two_ele (hK.le z) (h.le q (hin' q hq') _) (h.le q (hin' q hq') _) ?_ ?_
        · have := hsup bb vv h q hq' zz (x + yy)
          rwa [show x + yy + zz = x + zz + yy by abel] at this
        · exact hsup bb vv h q hq' zz x
      refine (hN.mono pt).trans ?_
      rw [hN.smul _ (ff := fun x => ENNReal.ofReal (2 * MM) * ‖D1 q (x + zz) - D1 q x‖ₑ
        + ENNReal.ofReal (Ls * ‖zz‖) * (‖D1 q x‖ₑ + ‖D1 q (x + zz)‖ₑ))
        ((mD.const_mul _).add (m12.const_mul _))]
      gcongr
      refine (hN.add (mD.const_mul _) (m12.const_mul _)).trans (add_le_add ?_ ?_)
      · rw [hN.smul _ mD]; gcongr; exact hbeta q hq
      · rw [hN.smul _ (ff := fun x => ‖D1 q x‖ₑ + ‖D1 q (x + zz)‖ₑ) m12]
        gcongr
        refine (hN.add m1 m2).trans ?_
        rw [two_mul]
        refine add_le_add (nD q hq') ?_
        rw [hN.shift_add fun x => ‖D1 q x‖ₑ]; exact nD q hq'
    · have htau : 0 < r - ss := by linarith [hr.1]
      rw [ofReal_div_sqrt (norm_nonneg _)]
      simp only [mul_add]
      rw [lintegral_add_left (by fun_prop), lintegral_inv_sqrt_const htau.le _ (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hSt))]
      have e1 : ∫⁻ c in Ioo (0 : ℝ) (r - ss), ENNReal.ofReal (√c)⁻¹
          * (ENNReal.ofReal (2 * MM) * beta (r - c))
          = ENNReal.ofReal (2 * MM) * ∫⁻ c in Ioo (0 : ℝ) (r - ss), ENNReal.ofReal (√c)⁻¹
          * beta (r - c) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun c => ?_
        ring
      rw [e1]
      have b1 : ENNReal.ofReal ‖zz‖ * ENNReal.ofReal (√(r - ss))⁻¹ * cg * NN (fun x => ‖D1 ss x‖ₑ)
          ≤ ENNReal.ofReal ‖zz‖ * ENNReal.ofReal (√(r - ss))⁻¹ * cg
            * (L1 * BB * ENNReal.ofReal ‖yy‖) := by gcongr; exact nD ss hsm
      have b2 := const_source_le htau hrT (ENNReal.ofReal (Ls * ‖zz‖)
        * (2 * (L1 * BB * ENNReal.ofReal ‖yy‖)))
      calc _ ≤ ENNReal.ofReal ‖zz‖ * ENNReal.ofReal (√(r - ss))⁻¹ * cg
            * (L1 * BB * ENNReal.ofReal ‖yy‖)
            + mass kk * (ENNReal.ofReal (2 * MM) * (∫⁻ c in Ioo (0 : ℝ) (r - ss),
                ENNReal.ofReal (√c)⁻¹ * beta (r - c))
              + ENNReal.ofReal (2 * T0) * (ENNReal.ofReal (Ls * ‖zz‖)
                * (2 * (L1 * BB * ENNReal.ofReal ‖yy‖))) * ENNReal.ofReal (√(r - ss))⁻¹) :=
            add_le_add b1 (by
                rw [← mass]
                exact mul_le_mul_right (add_le_add_right b2 _) _)
        _ = _ := by
            rw [hC1, ENNReal.ofReal_mul hLs]; ring
  · refine le_trans ?_ hT6
    gcongr
    linarith [min_le_right bb (ss + T0)]

/-- First differences in time. -/
theorem exists_time_lip (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') :
    ∃ LL : ℝ≥0∞, LL ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ →
      (∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) → ∀ hh, 0 < hh → ∀ t ∈ Ioo aa' bb,
        t + hh < bb → NN (fun x => ‖vv (t + hh) x - vv t x‖ₑ) ≤ LL * BB * ENNReal.ofReal hh := by
  set am := (aa + aa') / 2 with ham
  have ha1 : aa < am := by linarith
  have ha2 : am < aa' := by linarith
  obtain ⟨L2, hL2, hsec⟩ := exists_space_second hK hM ha1
  have hc : mass kk * ENNReal.ofReal (2 * MM) < ⊤ := ENNReal.mul_lt_top hK.mass_lt ENNReal.ofReal_lt_top
  obtain ⟨T0, hT, hTd, hT6⟩ := exists_step hc (sub_pos.2 ha2)
  set C1 : ℝ≥0∞ := L2 * momTwo * ENNReal.ofReal √T0 + mass kk * ENNReal.ofReal MM with hC1
  have hC1' : C1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top hL2
    momTwo_lt.ne) ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hK.mass_lt.ne ENNReal.ofReal_ne_top⟩
  refine ⟨2 * C1 * ENNReal.ofReal (√(T0 / 2))⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    hC1') ENNReal.ofReal_ne_top, fun bb vv h NN hN BB hB hb hh h0 t ht hth => ?_⟩
  set ss := t - T0 / 2 with hss
  have hs1 : am < ss := by linarith [ht.1]
  have hs2 : ss < t := by linarith
  set b' := min (bb - hh) (ss + T0) with hb'
  have hbb : b' + hh ≤ bb := by linarith [min_le_left (bb - hh) (ss + T0)]
  have htb : t ∈ Ioo ss b' := ⟨hs2, lt_min (by linarith) (by linarith)⟩
  have hrep := (h.rep hK hM).mono le_rfl hbb
  have hin : ∀ r ∈ Ioo ss b', r ∈ Ioo aa bb ∧ r + hh ∈ Ioo aa bb := fun r hr =>
    ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have key := gronwall (NN := NN) (DD := fun t x => vv (t + hh) x - vv t x) (ss := ss) (bb := b')
    (AA := C1 * BB * ENNReal.ofReal hh) (cc := mass kk * ENNReal.ofReal (2 * MM)) (BB := BB + BB)
    (ENNReal.add_ne_top.2 ⟨hB, hB⟩) ?_ ?_ ?_ t htb
  · refine key.trans (le_of_eq ?_)
    rw [hss, sub_sub_cancel]; ring
  · intro r hr
    refine (hN.mono fun x => enorm_sub_le).trans ((hN.add
      (h.slice (hin r hr).2).cont.enorm.measurable (h.slice (hin r hr).1).cont.enorm.measurable).trans
      (add_le_add (hb _ (hin r hr).2) (hb _ (hin r hr).1)))
  · intro beta mb hbeta r hr
    have hsm : ss ∈ Ioo am bb := ⟨hs1, by linarith [hr.1, (hin r hr).1.2]⟩
    have htau : 0 < r - ss := by linarith [hr.1]
    have hrT : r - ss ≤ T0 := by linarith [hr.2.trans_le (min_le_right (bb - hh) (ss + T0))]
    refine (hrep.time_le hN (kk := fun z => ENNReal.ofReal (kk z)) hK.meas.ennreal_ofReal
      (beta := fun r => ENNReal.ofReal (2 * MM) * beta r) (by fun_prop) h0 (ha1.trans hs1) hr.1
      (by linarith [hr.2]) (CC := L2 * BB) (b1 := ENNReal.ofReal MM * BB) ?_ ?_ ?_).trans ?_
    · intro yy zz
      refine (le_of_eq ?_).trans (hsec bb vv h NN hN BB hB hb ss hsm yy zz)
      congr 1; funext x; congr 1
      rw [show x + zz + yy = x + yy + zz by abel]; abel
    · intro z q hq
      have hq' : q ∈ Ioo aa bb := ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have m1 := (h.slice hq').cont.enorm.measurable
      have pt : ∀ x, ‖KK z (vv q x) (vv q x)‖ₑ
          ≤ ENNReal.ofReal (kk z) * (ENNReal.ofReal MM * ‖vv q x‖ₑ) := fun x => by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (hK.nonneg z)]
        refine ENNReal.ofReal_le_ofReal ((bil_le' (hK.le z) _ _).trans ?_)
        rw [← mul_assoc]
        have := h.le q hq' x
        have := hK.nonneg z
        gcongr
      refine (hN.mono pt).trans ?_
      rw [hN.smul _ (ff := fun x => ENNReal.ofReal MM * ‖vv q x‖ₑ) (m1.const_mul _), hN.smul _ m1]
      gcongr; exact hb q hq'
    · intro z q hq
      rw [add_sub_cancel_right] at hq
      have hq' := hin q hq
      have mD : Measurable fun x => ‖vv (q + hh) x - vv q x‖ₑ :=
        ((h.slice hq'.2).cont.sub (h.slice hq'.1).cont).enorm.measurable
      refine (hN.mono fun x => quad_sub_ele (hK.le z) (h.le _ hq'.2 _) (h.le q hq'.1 _)).trans ?_
      rw [hN.smul _ (ff := fun x => ENNReal.ofReal (2 * MM) * ‖vv (q + hh) x - vv q x‖ₑ)
        (mD.const_mul _), hN.smul _ mD]
      gcongr
      exact hbeta q hq
    · have e1 : ∫⁻ c in Ioo (0 : ℝ) (r - ss), ENNReal.ofReal (√c)⁻¹
          * (ENNReal.ofReal (2 * MM) * beta (r - c))
          = ENNReal.ofReal (2 * MM) * ∫⁻ c in Ioo (0 : ℝ) (r - ss), ENNReal.ofReal (√c)⁻¹
          * beta (r - c) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun c => ?_
        ring
      have w1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal √T0 * ENNReal.ofReal (√(r - ss))⁻¹ := by
        have q1 : 0 < √(r - ss) := Real.sqrt_pos.2 htau
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, one_le_div q1]
        exact Real.sqrt_le_sqrt hrT
      rw [e1, ENNReal.ofReal_mul h0.le]
      have b1 : L2 * BB * ENNReal.ofReal hh * momTwo ≤ L2 * BB * ENNReal.ofReal hh * momTwo
          * (ENNReal.ofReal √T0 * ENNReal.ofReal (√(r - ss))⁻¹) := le_mul_of_one_le_right zero_le w1
      calc _ ≤ L2 * BB * ENNReal.ofReal hh * momTwo
              * (ENNReal.ofReal √T0 * ENNReal.ofReal (√(r - ss))⁻¹)
            + mass kk * (ENNReal.ofReal MM * BB * (ENNReal.ofReal hh * ENNReal.ofReal (√(r - ss))⁻¹))
            + mass kk * (ENNReal.ofReal (2 * MM) * ∫⁻ c in Ioo (0 : ℝ) (r - ss),
                ENNReal.ofReal (√c)⁻¹ * beta (r - c)) :=
            add_le_add (add_le_add b1 le_rfl) le_rfl
        _ = _ := by rw [hC1]; ring
  · refine le_trans ?_ hT6
    gcongr
    linarith [min_le_right (bb - hh) (ss + T0)]

/-- The Lipschitz bound in time in the supremum norm as a bound for real numbers. -/
theorem exists_time_lip_sup (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') :
    ∃ LL : ℝ, 0 ≤ LL ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ hh, 0 < hh → ∀ t ∈ Ioo aa' bb,
      t + hh < bb → ∀ x, ‖vv (t + hh) x - vv t x‖ ≤ LL * hh := by
  obtain ⟨LL, hL, h⟩ := exists_time_lip hK hM ha
  have hfin : LL * ENNReal.ofReal MM ≠ ⊤ := ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top
  refine ⟨(LL * ENNReal.ofReal MM).toReal, ENNReal.toReal_nonneg, fun bb vv hv hh h0 t ht hth x => ?_⟩
  have h1 := h bb vv hv supN isNorm_sup (ENNReal.ofReal MM) ENNReal.ofReal_ne_top
    (fun t ht => sup_le_of_le (hv.le t ht)) hh h0 t ht hth
  have h2 := (le_iSup (fun x => ‖vv (t + hh) x - vv t x‖ₑ) x).trans h1
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- Second differences in time, when the second spatial differences of the first differences in time
are under control. -/
theorem exists_time_second (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') {C3 : ℝ≥0∞}
    (hC3 : C3 ≠ ⊤) :
    ∃ LL : ℝ≥0∞, LL ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ →
      (∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) →
      (∀ hh, 0 < hh → ∀ t ∈ Ioo aa bb, t + hh < bb → ∀ yy zz,
        NN (fun x => ‖(vv (t + hh) (x + yy + zz) - vv t (x + yy + zz))
          - (vv (t + hh) (x + yy) - vv t (x + yy)) - (vv (t + hh) (x + zz) - vv t (x + zz))
          + (vv (t + hh) x - vv t x)‖ₑ) ≤ C3 * BB * ENNReal.ofReal hh * ENNReal.ofReal (‖yy‖ * ‖zz‖)) →
      ∀ hh h', 0 < hh → 0 < h' → ∀ t ∈ Ioo aa' bb, t + hh + h' < bb →
        NN (fun x => ‖vv (t + h' + hh) x - vv (t + h') x - (vv (t + hh) x - vv t x)‖ₑ)
          ≤ LL * BB * ENNReal.ofReal (hh * h') := by
  set am := (aa + aa') / 2 with ham
  have ha1 : aa < am := by linarith
  have ha2 : am < aa' := by linarith
  obtain ⟨L1, hL1, hlip⟩ := exists_time_lip hK hM ha1
  obtain ⟨Ls, hLs, hsup⟩ := exists_time_lip_sup hK hM ha1
  have hc : mass kk * ENNReal.ofReal (2 * MM) < ⊤ := ENNReal.mul_lt_top hK.mass_lt ENNReal.ofReal_lt_top
  obtain ⟨T0, hT, hTd, hT6⟩ := exists_step hc (sub_pos.2 ha2)
  set C1 : ℝ≥0∞ := C3 * momTwo * ENNReal.ofReal √T0 + mass kk * (ENNReal.ofReal (2 * MM) * L1)
    + mass kk * (ENNReal.ofReal (2 * T0) * (ENNReal.ofReal Ls * (2 * L1))) with hC1
  have hC1' : C1 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top hC3
      momTwo_lt.ne) ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hK.mass_lt.ne (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hL1)⟩, ENNReal.mul_ne_top hK.mass_lt.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) hL1)))⟩
  refine ⟨2 * C1 * ENNReal.ofReal (√(T0 / 2))⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    hC1') ENNReal.ofReal_ne_top, fun bb vv h NN hN BB hB hb h3 hh h' h0 h0' t ht hth => ?_⟩
  set ss := t - T0 / 2 with hss
  have hs1 : am < ss := by linarith [ht.1]
  have hs2 : ss < t := by linarith
  set b' := min (bb - hh - h') (ss + T0) with hb'
  have hbb : b' + h' ≤ bb - hh := by linarith [min_le_left (bb - hh - h') (ss + T0)]
  have htb : t ∈ Ioo ss b' := ⟨hs2, lt_min (by linarith) (by linarith)⟩
  have hrep := h.rep hK hM
  let D1 : ℝ → E3 → VV := fun t x => vv (t + hh) x - vv t x
  have r1 : Rep am (b' + h') D1 fun z r x => KK z (vv (r + hh) x) (vv (r + hh) x)
      - KK z (vv r x) (vv r x) :=
    ((hrep.shift_time h0.le).sub (hrep.mono le_rfl (by linarith))).mono ha1.le hbb
  have hin : ∀ r ∈ Ioo am (b' + h'), r ∈ Ioo am bb ∧ r + hh < bb := fun r hr =>
    ⟨⟨hr.1, by linarith [hr.2]⟩, by linarith [hr.2]⟩
  have hsi : ∀ {r}, r ∈ Ioo am bb → r ∈ Ioo aa bb := fun hr => ⟨ha1.trans hr.1, hr.2⟩
  have cD : ∀ r ∈ Ioo am (b' + h'), Continuous (D1 r) := fun r hr => by
    have q := hin r hr
    exact (h.slice ⟨by linarith [q.1.1], q.2⟩).cont.sub (h.slice (hsi q.1)).cont
  have nD : ∀ r ∈ Ioo am (b' + h'), NN (fun x => ‖D1 r x‖ₑ) ≤ L1 * BB * ENNReal.ofReal hh :=
    fun r hr => hlip bb vv h NN hN BB hB hb hh h0 r (hin r hr).1 (hin r hr).2
  have hin2 : ∀ r ∈ Ioo ss b', r ∈ Ioo am (b' + h') ∧ r + h' ∈ Ioo am (b' + h') := fun r hr =>
    ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hSt : L1 * BB * ENNReal.ofReal hh ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hL1 hB) ENNReal.ofReal_ne_top
  have key := gronwall (NN := NN) (DD := fun t x => D1 (t + h') x - D1 t x) (ss := ss) (bb := b')
    (AA := C1 * BB * (ENNReal.ofReal hh * ENNReal.ofReal h'))
    (cc := mass kk * ENNReal.ofReal (2 * MM))
    (BB := L1 * BB * ENNReal.ofReal hh + L1 * BB * ENNReal.ofReal hh)
    (ENNReal.add_ne_top.2 ⟨hSt, hSt⟩) ?_ ?_ ?_ t htb
  · refine key.trans (le_of_eq ?_)
    rw [hss, sub_sub_cancel, ENNReal.ofReal_mul h0.le]; ring
  · intro r hr
    exact (hN.mono fun x => enorm_sub_le).trans ((hN.add (cD _ (hin2 r hr).2).enorm.measurable
      (cD _ (hin2 r hr).1).enorm.measurable).trans
      (add_le_add (nD _ (hin2 r hr).2) (nD r (hin2 r hr).1)))
  · intro beta mb hbeta r hr
    have hsm : ss ∈ Ioo am (b' + h') := ⟨hs1, by linarith [hr.1, hr.2]⟩
    have htau : 0 < r - ss := by linarith [hr.1]
    have hrT : r - ss ≤ T0 := by linarith [hr.2.trans_le (min_le_right (bb - hh - h') (ss + T0))]
    refine (r1.time_le hN (kk := fun z => ENNReal.ofReal (kk z)) hK.meas.ennreal_ofReal
      (beta := fun r => ENNReal.ofReal (2 * MM) * beta r
        + ENNReal.ofReal (Ls * h') * (2 * (L1 * BB * ENNReal.ofReal hh))) (by fun_prop) h0' hs1
      hr.1 (by linarith [hr.2]) (CC := C3 * BB * ENNReal.ofReal hh)
      (b1 := ENNReal.ofReal (2 * MM) * (L1 * BB * ENNReal.ofReal hh)) ?_ ?_ ?_).trans ?_
    · exact h3 hh h0 ss (hsi (hin ss hsm).1) (hin ss hsm).2
    · intro z q hq
      have hq' : q ∈ Ioo am (b' + h') := ⟨by linarith [hq.1], hq.2⟩
      have mD := (cD q hq').enorm.measurable
      have hq2 := hin q hq'
      refine (hN.mono fun x => quad_sub_ele (hK.le z) (h.le _ ⟨by linarith [hq2.1.1], hq2.2⟩ _)
        (h.le q (hsi hq2.1) _)).trans ?_
      rw [hN.smul _ (ff := fun x => ENNReal.ofReal (2 * MM) * ‖D1 q x‖ₑ) (mD.const_mul _),
        hN.smul _ mD]
      gcongr
      exact nD q hq'
    · intro z q hq
      rw [add_sub_cancel_right] at hq
      have hq2 := hin2 q hq
      have m1 := (cD q hq2.1).enorm.measurable
      have m2 := (cD _ hq2.2).enorm.measurable
      have mD : Measurable fun x => ‖D1 (q + h') x - D1 q x‖ₑ :=
        ((cD _ hq2.2).sub (cD q hq2.1)).enorm.measurable
      have m12 : Measurable fun x => ‖D1 q x‖ₑ + ‖D1 (q + h') x‖ₑ := m1.add m2
      have w1 := hin q hq2.1
      have w2 := hin _ hq2.2
      have pt : ∀ x, ‖KK z (vv (q + h' + hh) x) (vv (q + h' + hh) x)
            - KK z (vv (q + h') x) (vv (q + h') x)
            - (KK z (vv (q + hh) x) (vv (q + hh) x) - KK z (vv q x) (vv q x))‖ₑ
          ≤ ENNReal.ofReal (kk z) * (ENNReal.ofReal (2 * MM) * ‖D1 (q + h') x - D1 q x‖ₑ
            + ENNReal.ofReal (Ls * h') * (‖D1 q x‖ₑ + ‖D1 (q + h') x‖ₑ)) := fun x => by
        refine quad_diff_two_ele (hK.le z) (h.le q (hsi w1.1) _)
          (h.le _ ⟨by linarith [w1.1.1], w2.2⟩ _) ?_ ?_
        · have := hsup bb vv h h' h0' (q + hh) ⟨by linarith [w1.1.1], w1.2⟩
            (by linarith [w2.2]) x
          rwa [show q + hh + h' = q + h' + hh by ring] at this
        · exact hsup bb vv h h' h0' q w1.1 w2.1.2 x
      refine (hN.mono pt).trans ?_
      rw [hN.smul _ (ff := fun x => ENNReal.ofReal (2 * MM) * ‖D1 (q + h') x - D1 q x‖ₑ
        + ENNReal.ofReal (Ls * h') * (‖D1 q x‖ₑ + ‖D1 (q + h') x‖ₑ))
        ((mD.const_mul _).add (m12.const_mul _))]
      gcongr
      refine (hN.add (mD.const_mul _) (m12.const_mul _)).trans (add_le_add ?_ ?_)
      · rw [hN.smul _ mD]; gcongr; exact hbeta q hq
      · rw [hN.smul _ (ff := fun x => ‖D1 q x‖ₑ + ‖D1 (q + h') x‖ₑ) m12]
        gcongr
        refine (hN.add m1 m2).trans ?_
        rw [two_mul]
        exact add_le_add (nD q hq2.1) (nD _ hq2.2)
    · simp only [mul_add]
      rw [lintegral_add_left (by fun_prop), lintegral_inv_sqrt_const htau.le _ (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hSt))]
      have e1 : ∫⁻ c in Ioo (0 : ℝ) (r - ss), ENNReal.ofReal (√c)⁻¹
          * (ENNReal.ofReal (2 * MM) * beta (r - c))
          = ENNReal.ofReal (2 * MM) * ∫⁻ c in Ioo (0 : ℝ) (r - ss), ENNReal.ofReal (√c)⁻¹
          * beta (r - c) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun c => ?_
        ring
      have w1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal √T0 * ENNReal.ofReal (√(r - ss))⁻¹ := by
        have q1 : 0 < √(r - ss) := Real.sqrt_pos.2 htau
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, one_le_div q1]
        exact Real.sqrt_le_sqrt hrT
      rw [e1, ENNReal.ofReal_mul h0'.le]
      have b1 : C3 * BB * ENNReal.ofReal hh * ENNReal.ofReal h' * momTwo
          ≤ C3 * BB * ENNReal.ofReal hh * ENNReal.ofReal h' * momTwo
          * (ENNReal.ofReal √T0 * ENNReal.ofReal (√(r - ss))⁻¹) := le_mul_of_one_le_right zero_le w1
      have b2 := const_source_le htau hrT (ENNReal.ofReal (Ls * h')
        * (2 * (L1 * BB * ENNReal.ofReal hh)))
      calc _ ≤ C3 * BB * ENNReal.ofReal hh * ENNReal.ofReal h' * momTwo
              * (ENNReal.ofReal √T0 * ENNReal.ofReal (√(r - ss))⁻¹)
            + mass kk * (ENNReal.ofReal (2 * MM) * (L1 * BB * ENNReal.ofReal hh)
              * (ENNReal.ofReal h' * ENNReal.ofReal (√(r - ss))⁻¹))
            + mass kk * (ENNReal.ofReal (2 * MM) * (∫⁻ c in Ioo (0 : ℝ) (r - ss),
                ENNReal.ofReal (√c)⁻¹ * beta (r - c))
              + ENNReal.ofReal (2 * T0) * (ENNReal.ofReal (Ls * h')
                * (2 * (L1 * BB * ENNReal.ofReal hh))) * ENNReal.ofReal (√(r - ss))⁻¹) :=
            add_le_add (add_le_add b1 le_rfl)
              (by
                rw [← mass]
                exact mul_le_mul_right (add_le_add_right b2 _) _)
        _ = _ := by
            rw [hC1, ENNReal.ofReal_mul hLs]; ring
  · refine le_trans ?_ hT6
    gcongr
    linarith [min_le_right (bb - hh - h') (ss + T0)]

end NoFeller.Ray
