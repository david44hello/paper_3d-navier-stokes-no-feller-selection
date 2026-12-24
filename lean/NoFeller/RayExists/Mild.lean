-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RepDiff
public import NoFeller.RayExists.SecondDiff

@[expose] public section

/-!
# Bounded mild solutions of bilinear systems: difference bounds in space and time

`v(t) = e^{(t-s)Δ} v(s) + ∫_s^t (t-r)^{-1/2} ∫ K(z)(v, v)(r, x - √(t-r) z) dz dr` with an integrable
bilinear kernel `K`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-- Bilinear maps. -/
abbrev Bil (VV : Type) [NormedAddCommGroup VV] [NormedSpace ℝ VV] := VV →L[ℝ] VV →L[ℝ] VV

/-- A bilinear kernel with the integrable majorant `k`. Measurability is recorded through the values of
the kernel. -/
structure Ker (KK : E3 → Bil VV) (kk : E3 → ℝ) : Prop where
  sm : ∀ {Al : Type} [MeasurableSpace Al] {gg : Al → E3} {uu ww : Al → VV}, Measurable gg →
    StronglyMeasurable uu → StronglyMeasurable ww → StronglyMeasurable fun aa => KK (gg aa) (uu aa) (ww aa)
  int : Integrable kk
  meas : Measurable kk
  le : ∀ z, ‖KK z‖ ≤ kk z

/-- A mild solution on `(a, b)` with the bound `M`. -/
structure Mild (KK : E3 → Bil VV) (aa bb MM : ℝ) (vv : ℝ → E3 → VV) : Prop where
  sm : StronglyMeasurable (Function.uncurry vv)
  cont : ContinuousOn (Function.uncurry vv) (Ioo aa bb ×ˢ univ)
  le : ∀ t ∈ Ioo aa bb, ∀ x, ‖vv t x‖ ≤ MM
  eq : ∀ s t, aa < s → s < t → t < bb → ∀ x, vv t x = ht (t - s) (vv s) x
    + pot (fun z r x => KK z (vv r x) (vv r x)) (t - s) t x

/-- The total mass of the majorant. -/
noncomputable def mass (kk : E3 → ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (kk z)

theorem Ker.mass_lt {KK : E3 → Bil VV} {kk : E3 → ℝ} (hK : Ker KK kk) : mass kk < ⊤ :=
  hK.int.lintegral_lt_top

theorem Ker.nonneg {KK : E3 → Bil VV} {kk : E3 → ℝ} (hK : Ker KK kk) (z : E3) : 0 ≤ kk z :=
  (KK z).opNorm_nonneg.trans (hK.le z)

theorem bil_le (BB : Bil VV) (uu ww : VV) : ‖BB uu ww‖ ≤ ‖BB‖ * ‖uu‖ * ‖ww‖ := BB.le_opNorm₂ uu ww

theorem bil_le' {BB : Bil VV} {k0 : ℝ} (hk : ‖BB‖ ≤ k0) (uu ww : VV) :
    ‖BB uu ww‖ ≤ k0 * ‖uu‖ * ‖ww‖ := (bil_le BB uu ww).trans (by gcongr)

theorem dom1_bil {KK : E3 → Bil VV} {kk : E3 → ℝ} (hK : Ker KK kk) {uu ww : ℝ → E3 → VV}
    {aa bb MM M' : ℝ} (hu : StronglyMeasurable (Function.uncurry uu))
    (hw : StronglyMeasurable (Function.uncurry ww))
    (h0 : 0 ≤ MM) (bu : ∀ t ∈ Ioo aa bb, ∀ x, ‖uu t x‖ ≤ MM)
    (bw : ∀ t ∈ Ioo aa bb, ∀ x, ‖ww t x‖ ≤ M') :
    Dom1 aa bb (fun z r x => KK z (uu r x) (ww r x)) fun z => kk z * (MM * M') :=
  ⟨hK.sm (gg := fun qq : E3 × ℝ × E3 => qq.1) (uu := fun qq => uu qq.2.1 qq.2.2)
      (ww := fun qq => ww qq.2.1 qq.2.2) measurable_fst (hu.comp_measurable measurable_snd)
      (hw.comp_measurable measurable_snd),
    hK.int.mul_const _, hK.meas.mul_const _, fun z r hr x => by
    refine (bil_le' (hK.le z) _ _).trans ?_
    rw [← mul_assoc]
    have := bu r hr x
    have := bw r hr x
    have := hK.nonneg z
    gcongr⟩

variable {KK : E3 → Bil VV} {kk : E3 → ℝ} {aa bb MM : ℝ} {vv : ℝ → E3 → VV}

theorem Mild.rep (hK : Ker KK kk) (hM : 0 ≤ MM) (h : Mild KK aa bb MM vv) :
    Rep aa bb vv fun z r x => KK z (vv r x) (vv r x) :=
  ⟨h.cont, ⟨MM, h.le⟩, ⟨_, dom1_bil hK h.sm h.sm hM h.le h.le⟩, h.eq⟩

theorem Mild.slice (h : Mild KK aa bb MM vv) {tt : ℝ} (ht : tt ∈ Ioo aa bb) : CB (vv tt) MM :=
  ⟨slice_cont h.cont ht, h.le tt ht⟩

theorem Mild.mono {aa' bb' : ℝ} (h : Mild KK aa bb MM vv) (ha : aa ≤ aa') (hb : bb' ≤ bb) :
    Mild KK aa' bb' MM vv :=
  ⟨h.sm, h.cont.mono (prod_mono (Ioo_subset_Ioo ha hb) subset_rfl),
    fun t ht => h.le t (Ioo_subset_Ioo ha hb ht),
    fun s t h1 h2 h3 => h.eq s t (ha.trans_lt h1) h2 (h3.trans_le hb)⟩

/-! ### Algebra of differences of a quadratic map -/

theorem quad_sub (BB : Bil VV) (uu ww : VV) :
    BB uu uu - BB ww ww = BB (uu - ww) uu + BB ww (uu - ww) := by
  simp only [map_sub, sub_apply]; abel

theorem quad_sub_ele {BB : Bil VV} {k0 : ℝ} (hk : ‖BB‖ ≤ k0) {uu ww : VV} {MM : ℝ} (hu : ‖uu‖ ≤ MM) (hw : ‖ww‖ ≤ MM) :
    ‖BB uu uu - BB ww ww‖ₑ ≤ ENNReal.ofReal k0 * (ENNReal.ofReal (2 * MM) * ‖uu - ww‖ₑ) := by
  have h0 : 0 ≤ MM := (norm_nonneg _).trans hu
  have k1 : 0 ≤ k0 := BB.opNorm_nonneg.trans hk
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul k1, quad_sub]
  refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans ?_)
  have h1 := bil_le' hk (uu - ww) uu
  have h2 := bil_le' hk ww (uu - ww)
  have h3 : k0 * ‖uu - ww‖ * ‖uu‖ ≤ k0 * ‖uu - ww‖ * MM := by gcongr
  have h4 : k0 * ‖ww‖ * ‖uu - ww‖ ≤ k0 * MM * ‖uu - ww‖ := by gcongr
  linarith

theorem quad_diff_two (BB : Bil VV) (a0 b0 c0 d0 : VV) :
    BB d0 d0 - BB c0 c0 - (BB b0 b0 - BB a0 a0)
      = BB (d0 - c0 - (b0 - a0)) d0 + BB (b0 - a0) (d0 - b0) + BB (c0 - a0) (d0 - c0)
        + BB a0 (d0 - c0 - (b0 - a0)) := by
  simp only [map_sub, sub_apply]; abel

theorem quad_diff_two_ele {BB : Bil VV} {k0 : ℝ} (hk : ‖BB‖ ≤ k0) {a0 b0 c0 d0 : VV} {MM LL : ℝ} (ha : ‖a0‖ ≤ MM)
    (hd : ‖d0‖ ≤ MM) (h1 : ‖d0 - b0‖ ≤ LL) (h2 : ‖c0 - a0‖ ≤ LL) :
    ‖BB d0 d0 - BB c0 c0 - (BB b0 b0 - BB a0 a0)‖ₑ
      ≤ ENNReal.ofReal k0 * (ENNReal.ofReal (2 * MM) * ‖d0 - c0 - (b0 - a0)‖ₑ
        + ENNReal.ofReal LL * (‖b0 - a0‖ₑ + ‖d0 - c0‖ₑ)) := by
  have h0 : 0 ≤ MM := (norm_nonneg _).trans ha
  have hL : 0 ≤ LL := (norm_nonneg _).trans h1
  have k1 : 0 ≤ k0 := BB.opNorm_nonneg.trans hk
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul k1, quad_diff_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have p0 := norm_add₄_le (a := BB (d0 - c0 - (b0 - a0)) d0) (b := BB (b0 - a0) (d0 - b0))
    (c := BB (c0 - a0) (d0 - c0)) (d := BB a0 (d0 - c0 - (b0 - a0)))
  have p1 := (bil_le' hk (d0 - c0 - (b0 - a0)) d0).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have p2 := (bil_le' hk (b0 - a0) (d0 - b0)).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have p3 := bil_le' hk (c0 - a0) (d0 - c0)
  have p3' : k0 * ‖c0 - a0‖ * ‖d0 - c0‖ ≤ k0 * LL * ‖d0 - c0‖ := by gcongr
  have p4 := bil_le' hk a0 (d0 - c0 - (b0 - a0))
  have p4' : k0 * ‖a0‖ * ‖d0 - c0 - (b0 - a0)‖ ≤ k0 * MM * ‖d0 - c0 - (b0 - a0)‖ := by gcongr
  linarith

/-! ### The length of a time step -/

/-- A time step on which the Grönwall lemma works. -/
theorem exists_step {cc : ℝ≥0∞} (hc : cc < ⊤) {del : ℝ} (hd : 0 < del) :
    ∃ T0 : ℝ, 0 < T0 ∧ T0 ≤ del ∧ cc * 6 * ENNReal.ofReal √T0 ≤ 1 / 2 := by
  set aa : ℝ := (cc * 6).toReal with ha
  have h6 : cc * 6 ≠ ⊤ := ENNReal.mul_ne_top hc.ne (by norm_num)
  have ha0 : 0 ≤ aa := ENNReal.toReal_nonneg
  refine ⟨min del ((2 * (aa + 1))⁻¹ ^ 2), lt_min hd (by positivity), min_le_left _ _, ?_⟩
  have h1 : √(min del ((2 * (aa + 1))⁻¹ ^ 2)) ≤ (2 * (aa + 1))⁻¹ :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans (by rw [Real.sqrt_sq (by positivity)])
  rw [← ENNReal.ofReal_toReal h6, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h2]
  refine ENNReal.ofReal_le_ofReal ?_
  calc aa * √(min del ((2 * (aa + 1))⁻¹ ^ 2)) ≤ aa * (2 * (aa + 1))⁻¹ := by gcongr
    _ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem ofReal_div_sqrt {yy tau : ℝ} (hy : 0 ≤ yy) :
    ENNReal.ofReal (yy / √tau) = ENNReal.ofReal yy * ENNReal.ofReal (√tau)⁻¹ := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hy]

/-- The norm of a translate. -/
theorem IsNorm.shift_add {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) (ff : E3 → ℝ≥0∞) (yy : E3) :
    NN (fun x => ff (x + yy)) = NN ff := by
  have := hN.shift ff (-yy)
  simpa only [sub_neg_eq_add] using this

/-! ### First differences in space -/

/-- A bounded mild solution is Lipschitz in space after a positive time, in every norm in which it is
bounded, with a constant that depends on the kernel, the bound and the two initial times. -/
theorem exists_space_lip (hK : Ker KK kk) (hM : 0 ≤ MM) {aa aa' : ℝ} (ha : aa < aa') :
    ∃ LL : ℝ≥0∞, LL ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv → ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ →
      (∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) → ∀ t ∈ Ioo aa' bb, ∀ yy,
        NN (fun x => ‖vv t (x + yy) - vv t x‖ₑ) ≤ LL * BB * ENNReal.ofReal ‖yy‖ := by
  have hc : mass kk * ENNReal.ofReal (2 * MM) < ⊤ := ENNReal.mul_lt_top hK.mass_lt ENNReal.ofReal_lt_top
  obtain ⟨T0, hT, hTd, hT6⟩ := exists_step hc (sub_pos.2 ha)
  refine ⟨2 * cg * ENNReal.ofReal (√(T0 / 2))⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    cg_lt.ne) ENNReal.ofReal_ne_top, fun bb vv h NN hN BB hB hb t ht yy => ?_⟩
  set ss := t - T0 / 2 with hss
  have hs1 : aa < ss := by linarith [ht.1]
  have hs2 : ss < t := by linarith
  set b' := min bb (ss + T0) with hb'
  have htb : t ∈ Ioo ss b' := ⟨hs2, lt_min ht.2 (by linarith)⟩
  have hrep := h.rep hK hM
  have key := gronwall (NN := NN) (DD := fun t x => vv t (x + yy) - vv t x) (ss := ss) (bb := b')
    (AA := ENNReal.ofReal ‖yy‖ * cg * BB) (cc := mass kk * ENNReal.ofReal (2 * MM)) (BB := BB + BB)
    (ENNReal.add_ne_top.2 ⟨hB, hB⟩) ?_ ?_ ?_ t htb
  · refine key.trans (le_of_eq ?_)
    rw [hss, sub_sub_cancel]; ring
  · intro r hr
    have hr' : r ∈ Ioo aa bb := ⟨hs1.trans hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have m1 := (h.slice hr').cont
    have m2 : Measurable fun x => ‖vv r (x + yy)‖ₑ :=
      (m1.comp (by fun_prop : Continuous fun x : E3 => x + yy)).enorm.measurable
    refine (hN.mono fun x => enorm_sub_le).trans ((hN.add m2 m1.enorm.measurable).trans
      (add_le_add ?_ (hb r hr')))
    rw [hN.shift_add fun x => ‖vv r x‖ₑ]; exact hb r hr'
  · intro beta mb hbeta r hr
    have hr' : r < bb := hr.2.trans_le (min_le_left _ _)
    have hsm : ss ∈ Ioo aa bb := ⟨hs1, hr.1.trans hr'⟩
    refine ((hrep.mono le_rfl (min_le_left bb (ss + T0))).space_le hN (kk := fun z => ENNReal.ofReal (kk z))
      hK.meas.ennreal_ofReal (beta := fun r => ENNReal.ofReal (2 * MM) * beta r) (by fun_prop) yy hs1 hr.1 hr.2
      fun z q hq => ?_).trans ?_
    · have hq' : q ∈ Ioo aa bb := ⟨hs1.trans hq.1, hq.2.trans_le (min_le_left _ _)⟩
      have mD : Measurable fun x => ‖vv q (x + yy) - vv q x‖ₑ := by
        have m1 := (h.slice hq').cont
        exact ((m1.comp (by fun_prop : Continuous fun x : E3 => x + yy)).sub m1).enorm.measurable
      refine (hN.mono fun x => quad_sub_ele (hK.le z) (h.le q hq' _) (h.le q hq' _)).trans ?_
      rw [hN.smul _ (ff := fun x => ENNReal.ofReal (2 * MM) * ‖vv q (x + yy) - vv q x‖ₑ)
        (mD.const_mul _), hN.smul _ mD]
      gcongr
      exact hbeta q hq
    · rw [ofReal_div_sqrt (norm_nonneg _)]
      refine add_le_add ?_ (le_of_eq ?_)
      · calc ENNReal.ofReal ‖yy‖ * ENNReal.ofReal (√(r - ss))⁻¹ * cg * NN (fun x => ‖vv ss x‖ₑ)
            ≤ ENNReal.ofReal ‖yy‖ * ENNReal.ofReal (√(r - ss))⁻¹ * cg * BB := by
              gcongr; exact hb ss hsm
          _ = _ := by ring
      · rw [mass, mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun c => ?_
        ring
  · refine le_trans ?_ hT6
    gcongr
    linarith [min_le_right bb (ss + T0)]

end NoFeller.Ray
