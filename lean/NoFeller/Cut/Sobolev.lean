-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Rep

@[expose] public section

/-!
# The Sobolev norm through the modulus of translation
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable (D : Dom)

/-- The square of the modulus of translation. -/
noncomputable def Md (y : E3) (w : E3 → E3) : ℝ≥0∞ :=
  ∫⁻ x, ‖D.ext w (x + y) - D.ext w x‖ₑ ^ 2 ∂D.vol

/-- The integer part of a point. -/
noncomputable def ipart (x : E3) : E3 := WithLp.toLp 2 fun i => ((⌊x i + 1 / 2⌋ : ℤ) : ℝ)

/-- The periodic extension from the cube. -/
noncomputable def perx (w : E3 → E3) (x : E3) : E3 := w (WithLp.toLp 2 fun i => x i - ⌊x i + 1 / 2⌋)

theorem perx_eq (w : E3 → E3) (x : E3) : perx w x = w (x - ipart x) := rfl

theorem measurable_ipart : Measurable ipart := by
  have h : Measurable fun x : E3 => fun i : Fin 3 => ((⌊x i + 1 / 2⌋ : ℤ) : ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun x : E3 => x i + 1 / 2 :=
      ((smooth_coord i).continuous.measurable).add_const _
    exact (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp h1.floor
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp h

theorem measurable_ext {w : E3 → E3} (hw : Measurable w) : Measurable (D.ext w) := by
  have h : Measurable (perx w) := hw.comp (measurable_id.sub measurable_ipart)
  cases D
  · exact hw
  · exact h
  · exact h

theorem ipart_zero {x : E3} (hx : x ∈ cube) : ipart x = 0 := by
  ext i
  have h1 : ⌊x i + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  change ((⌊x i + 1 / 2⌋ : ℤ) : ℝ) = 0
  rw [h1]; simp

theorem sub_ipart_mem (x : E3) : x - ipart x ∈ cube := fun i => by
  change x i - ((⌊x i + 1 / 2⌋ : ℤ) : ℝ) ∈ _
  have h1 := Int.floor_le (x i + 1 / 2)
  have h2 := Int.lt_floor_add_one (x i + 1 / 2)
  exact ⟨by linarith, by linarith⟩

theorem measurable_cube : MeasurableSet cube := by
  have : cube = ⋂ i, (fun x : E3 => x i) ⁻¹' Ico (-(1 / 2) : ℝ) (1 / 2) := by
    ext x; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i => (smooth_coord i).continuous.measurable measurableSet_Ico

/-- The shifts that occur for points of the cube moved by less than one. -/
noncomputable def shf (k : Fin 3 → Fin 3) : E3 := WithLp.toLp 2 fun i => ((k i : ℕ) : ℝ) - 1

theorem ipart_shift {x y : E3} (hx : x ∈ cube) (hy : y ∈ ball (0 : E3) 1) :
    ∃ k, ipart (x + y) = shf k := by
  have h : ∀ i, ∃ k : Fin 3, ((⌊(x + y) i + 1 / 2⌋ : ℤ) : ℝ) = ((k : ℕ) : ℝ) - 1 := by
    intro i
    have h1 := abs_lt.1 ((abs_coord_le y i).trans_lt (mem_ball_zero_iff.1 hy))
    have h2 := hx i
    have h3 : (x + y) i = x i + y i := rfl
    have h4 : -1 ≤ ⌊(x + y) i + 1 / 2⌋ := by
      rw [Int.le_floor, h3]; push_cast; linarith [h2.1]
    have h5 : ⌊(x + y) i + 1 / 2⌋ < 2 := by
      rw [Int.floor_lt, h3]; push_cast; linarith [h2.2]
    obtain h6 | h6 | h6 : ⌊(x + y) i + 1 / 2⌋ = -1 ∨ ⌊(x + y) i + 1 / 2⌋ = 0
        ∨ ⌊(x + y) i + 1 / 2⌋ = 1 := by omega
    · exact ⟨0, by rw [h6]; norm_num⟩
    · exact ⟨1, by rw [h6]; norm_num⟩
    · exact ⟨2, by rw [h6]; norm_num⟩
  choose k hk using h
  refine ⟨k, ?_⟩
  ext i; exact hk i

theorem sq_sub_le (a b : E3) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 := norm_sub_le a b
    nlinarith [norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
  have e : ∀ c : E3, ‖c‖ₑ ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := fun c => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ∀ c : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (2 * c) := fun c => by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [e, e, e, e2, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

theorem shift_bound {w : E3 → E3} (hw : Measurable w) {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    ∫⁻ x, ‖D.ext w (x + y)‖ₑ ^ 2 ∂D.vol ≤ 27 * ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol := by
  have torus : ∫⁻ x in cube, ‖perx w (x + y)‖ₑ ^ 2 ≤ 27 * ∫⁻ x in cube, ‖w x‖ₑ ^ 2 := by
    set g : E3 → ℝ≥0∞ := cube.indicator fun x => ‖w x‖ₑ ^ 2 with hg
    have hgm : Measurable g := (hw.enorm.pow_const 2).indicator measurable_cube
    have pt : ∀ x ∈ cube, ‖perx w (x + y)‖ₑ ^ 2 ≤ ∑ k : Fin 3 → Fin 3, g (x + (y - shf k)) := by
      intro x hx
      obtain ⟨k, hk⟩ := ipart_shift hx hy
      have h1 : x + y - ipart (x + y) = x + (y - shf k) := by rw [hk]; abel
      have h2 : ‖perx w (x + y)‖ₑ ^ 2 = g (x + (y - shf k)) := by
        rw [perx_eq, h1, hg, indicator_of_mem]
        rw [← h1]; exact sub_ipart_mem _
      rw [h2]
      exact Finset.single_le_sum (f := fun k => g (x + (y - shf k))) (fun k _ => zero_le)
        (Finset.mem_univ k)
    calc ∫⁻ x in cube, ‖perx w (x + y)‖ₑ ^ 2
        ≤ ∫⁻ x in cube, ∑ k : Fin 3 → Fin 3, g (x + (y - shf k)) :=
          setLIntegral_mono' measurable_cube pt
      _ ≤ ∫⁻ x, ∑ k : Fin 3 → Fin 3, g (x + (y - shf k)) := setLIntegral_le_lintegral _ _
      _ = ∑ k : Fin 3 → Fin 3, ∫⁻ x, g (x + (y - shf k)) :=
          lintegral_finsetSum _ fun k _ => hgm.comp (measurable_id.add_const _)
      _ = ∑ _k : Fin 3 → Fin 3, ∫⁻ x, g x :=
          Finset.sum_congr rfl fun k _ => lintegral_add_right_eq_self g _
      _ = 27 * ∫⁻ x in cube, ‖w x‖ₑ ^ 2 := by
          rw [Finset.sum_const, hg, lintegral_indicator measurable_cube]
          simp
  have space : ∫⁻ x, ‖w (x + y)‖ₑ ^ 2 ≤ 27 * ∫⁻ x, ‖w x‖ₑ ^ 2 := by
    rw [lintegral_add_right_eq_self fun x => ‖w x‖ₑ ^ 2]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  cases D
  · exact space
  · exact torus
  · exact torus

theorem ext_cube (w : E3 → E3) {x : E3} (hx : x ∈ cube) : D.ext w x = w x := by
  have h : perx w x = w x := by rw [perx_eq, ipart_zero hx, sub_zero]
  cases D
  · rfl
  · exact h
  · exact h

theorem lintegral_ext (w : E3 → E3) :
    ∫⁻ x, ‖D.ext w x‖ₑ ^ 2 ∂D.vol = ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol := by
  have torus : ∀ D : Dom, ∫⁻ x in cube, ‖D.ext w x‖ₑ ^ 2 = ∫⁻ x in cube, ‖w x‖ₑ ^ 2 := fun D =>
    setLIntegral_congr_fun measurable_cube fun x hx => by rw [ext_cube D w hx]
  cases D
  · rfl
  · exact torus _
  · exact torus _

/-- The modulus is bounded by the norm. -/
theorem Md_le {w : E3 → E3} (hw : Measurable w) {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    Md D y w ≤ 56 * ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol := by
  have hm := measurable_ext D hw
  calc Md D y w ≤ ∫⁻ x, (2 * ‖D.ext w (x + y)‖ₑ ^ 2 + 2 * ‖D.ext w x‖ₑ ^ 2) ∂D.vol :=
        lintegral_mono fun x => sq_sub_le _ _
    _ = 2 * (∫⁻ x, ‖D.ext w (x + y)‖ₑ ^ 2 ∂D.vol) + 2 * ∫⁻ x, ‖D.ext w x‖ₑ ^ 2 ∂D.vol := by
        rw [lintegral_add_right _ ((hm.enorm.pow_const 2).const_mul 2),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * (27 * ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol) + 2 * ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol := by
        rw [lintegral_ext]; gcongr; exact shift_bound D hw hy
    _ = 56 * ∫⁻ x, ‖w x‖ₑ ^ 2 ∂D.vol := by ring

theorem ext_sub (v w : E3 → E3) (x : E3) :
    D.ext (fun x => v x - w x) x = D.ext v x - D.ext w x := by
  cases D <;> rfl

/-- The modulus of a sum. -/
theorem Md_split {v w : E3 → E3} (hv : Measurable v) (hw : Measurable w) (y : E3) :
    Md D y v ≤ 2 * Md D y (fun x => v x - w x) + 2 * Md D y w := by
  have hm := measurable_ext D hw
  have hv' := measurable_ext D hv
  calc Md D y v ≤ ∫⁻ x, (2 * ‖D.ext (fun x => v x - w x) (x + y) - D.ext (fun x => v x - w x) x‖ₑ ^ 2
        + 2 * ‖D.ext w (x + y) - D.ext w x‖ₑ ^ 2) ∂D.vol := by
        refine lintegral_mono fun x => ?_
        have e : D.ext v (x + y) - D.ext v x
            = (D.ext (fun x => v x - w x) (x + y) - D.ext (fun x => v x - w x) x)
              - -(D.ext w (x + y) - D.ext w x) := by rw [ext_sub, ext_sub]; abel
        rw [e]
        refine (sq_sub_le _ _).trans (le_of_eq ?_)
        rw [enorm_neg]
    _ = _ := by
        have hm2 : Measurable fun x => 2 * ‖D.ext w (x + y) - D.ext w x‖ₑ ^ 2 :=
          (((hm.comp (measurable_id.add_const y)).sub hm).enorm.pow_const 2).const_mul 2
        rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        rfl

/-! ### Elements of `H` -/

theorem norm_sq_eq (f : D.L2) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂D.vol = ‖f‖ₑ ^ 2 := by
  have h1 : ‖f‖ₑ = eLpNorm f 2 D.vol := Lp.enorm_def f
  rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem Md_H (u v : D.H) {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    Md D y u.1 ≤ 112 * ‖u - v‖ₑ ^ 2 + 2 * Md D y v.1 := by
  have hu : Measurable (u.1 : E3 → E3) := (Lp.stronglyMeasurable u.1).measurable
  have hv : Measurable (v.1 : E3 → E3) := (Lp.stronglyMeasurable v.1).measurable
  refine (Md_split D hu hv y).trans (add_le_add ?_ le_rfl)
  have h1 : ∫⁻ x, ‖u.1 x - v.1 x‖ₑ ^ 2 ∂D.vol = ‖u - v‖ₑ ^ 2 := by
    have h2 : ‖u - v‖ₑ = ‖u.1 - v.1‖ₑ := rfl
    rw [h2, ← norm_sq_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u.1 v.1] with x hx
    rw [hx]; rfl
  calc 2 * Md D y (fun x => u.1 x - v.1 x)
      ≤ 2 * (56 * ∫⁻ x, ‖u.1 x - v.1 x‖ₑ ^ 2 ∂D.vol) := by
        gcongr; exact Md_le D (hu.sub hv) hy
    _ = 112 * ‖u - v‖ₑ ^ 2 := by rw [h1]; ring

/-- The modulus of a localized smooth field. -/
theorem Md_loc {R : ℝ} {V : Fin 3 → E3 → ℝ} (h : Loc R V) (hR : R < 1 / 8) {y : E3}
    (hy : ‖y‖ ≤ 1 / 4) : Md D y (vec V)
      ≤ ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ x, ‖fderiv ℝ (vec V) x‖ₑ ^ 2 := by
  have hs : ContDiff ℝ ∞ (vec V) := smooth_vec fun i => (h.cc i).smooth
  -- on the cube the periodic extension moves as the field on space
  have tor : ∀ x ∈ cube, D.ext (vec V) (x + y) - D.ext (vec V) x = vec V (x + y) - vec V x := by
    intro x hx
    rw [ext_cube D _ hx]
    congr 1
    by_cases hxy : x + y ∈ cube
    · exact ext_cube D _ hxy
    · have torus : perx (vec V) (x + y) = vec V (x + y) := by
        have h1 : ∃ i, ¬ (x + y) i ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
          by_contra h'
          push Not at h'
          exact hxy h'
        obtain ⟨i, hi⟩ := h1
        have h2 := abs_le.1 ((abs_coord_le y i).trans hy)
        have h3 := hx i
        have h4 : (x + y) i = x i + y i := rfl
        have far : ∀ z : E3, 1 / 4 ≤ |z i| → vec V z = 0 := fun z hz =>
          h.vec_off (by linarith [abs_coord_le z i])
        have a1 : vec V (x + y) = 0 := by
          refine far _ ?_
          by_contra h5
          rw [not_le, abs_lt] at h5
          exact hi ⟨by linarith [h5.1], by linarith [h5.2]⟩
        have a2 : perx (vec V) (x + y) = 0 := by
          rw [perx_eq]
          refine far _ ?_
          have h5 : (x + y - ipart (x + y)) i = (x + y) i - ((⌊(x + y) i + 1 / 2⌋ : ℤ) : ℝ) := rfl
          rw [h5]
          rcases lt_or_ge ((x + y) i) (-(1 / 2)) with h6 | h6
          · have h7 : ⌊(x + y) i + 1 / 2⌋ = -1 := by
              rw [Int.floor_eq_iff]; push_cast
              rw [h4] at h6 ⊢; constructor <;> linarith [h3.1]
            rw [h7, h4]; push_cast
            rw [h4] at h6
            refine le_trans ?_ (le_abs_self _); linarith [h3.1]
          · have h6' : 1 / 2 ≤ (x + y) i := by
              by_contra h8
              exact hi ⟨h6, not_le.1 h8⟩
            have h7 : ⌊(x + y) i + 1 / 2⌋ = 1 := by
              rw [Int.floor_eq_iff]; push_cast
              rw [h4] at h6' ⊢; constructor <;> linarith [h3.2]
            rw [h7, h4]; push_cast
            rw [h4] at h6'
            refine le_trans ?_ (neg_le_abs _); linarith [h3.2]
        rw [a1, a2]
      cases D
      · rfl
      · exact torus
      · exact torus
  have step1 : Md D y (vec V) ≤ ∫⁻ x, ‖vec V (x + y) - vec V x‖ₑ ^ 2 := by
    have torus : ∀ D : Dom, (∀ x ∈ cube, D.ext (vec V) (x + y) - D.ext (vec V) x
        = vec V (x + y) - vec V x) → ∫⁻ x in cube, ‖D.ext (vec V) (x + y) - D.ext (vec V) x‖ₑ ^ 2
          ≤ ∫⁻ x, ‖vec V (x + y) - vec V x‖ₑ ^ 2 := fun D tor => by
      refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral cube _)
      exact setLIntegral_congr_fun measurable_cube fun x hx => by rw [tor x hx]
    cases D
    · exact le_rfl
    · exact torus _ tor
    · exact torus _ tor
  refine step1.trans ?_
  set I := (volume : Measure ℝ).restrict (Icc 0 1) with hI
  have hIp : IsProbabilityMeasure I := ⟨by simp [hI]⟩
  have hcf : Continuous (fderiv ℝ (vec V)) := (hs.fderiv_right (m := ∞) (by simp)).continuous
  have ey : ENNReal.ofReal (‖y‖ ^ 2) = ‖y‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have pt : ∀ x, ‖vec V (x + y) - vec V x‖ₑ ^ 2
      ≤ ‖y‖ₑ ^ 2 * ∫⁻ s, ‖fderiv ℝ (vec V) (x + s • y)‖ₑ ^ 2 ∂I := by
    intro x
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => vec V (x + s • y))
        (fderiv ℝ (vec V) (x + s • y) y) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add x
      exact (diff_of_smooth hs _).hasFDerivAt.comp_hasDerivAt s h1
    have hcs : Continuous fun s : ℝ => fderiv ℝ (vec V) (x + s • y) := hcf.comp (by fun_prop)
    have e1 : vec V (x + y) - vec V x = ∫ s, fderiv ℝ (vec V) (x + s • y) y ∂I := by
      rw [hI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          ((hcs.clm_apply continuous_const).intervalIntegrable _ _)]
      simp
    have e2 : ‖vec V (x + y) - vec V x‖ₑ
        ≤ ‖y‖ₑ * ∫⁻ s, 1 * ‖fderiv ℝ (vec V) (x + s • y)‖ₑ ∂I := by
      rw [e1, ← lintegral_const_mul' _ _ enorm_ne_top]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
      rw [one_mul, mul_comm]
      exact ContinuousLinearMap.le_opENorm _ _
    have e3 := lintegral_sq_mul_le (μ := I) (K := fun _ => 1)
      (G := fun s => ‖fderiv ℝ (vec V) (x + s • y)‖ₑ) aemeasurable_const
      hcs.measurable.enorm.aemeasurable
    rw [lintegral_const, measure_univ, one_mul, one_mul] at e3
    refine (pow_le_pow_left' e2 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_right (e3.trans (le_of_eq ?_)) _
    simp only [one_mul]
  calc ∫⁻ x, ‖vec V (x + y) - vec V x‖ₑ ^ 2
      ≤ ∫⁻ x, ‖y‖ₑ ^ 2 * ∫⁻ s, ‖fderiv ℝ (vec V) (x + s • y)‖ₑ ^ 2 ∂I := lintegral_mono pt
    _ = ‖y‖ₑ ^ 2 * ∫⁻ x, ∫⁻ s, ‖fderiv ℝ (vec V) (x + s • y)‖ₑ ^ 2 ∂I :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
    _ = ‖y‖ₑ ^ 2 * ∫⁻ s, (∫⁻ x, ‖fderiv ℝ (vec V) (x + s • y)‖ₑ ^ 2) ∂I := by
        rw [lintegral_lintegral_swap]
        exact ((hcf.measurable.comp (by fun_prop : Measurable fun p : E3 × ℝ =>
          p.1 + p.2 • y)).enorm.pow_const 2).aemeasurable
    _ = ‖y‖ₑ ^ 2 * ∫⁻ x, ‖fderiv ℝ (vec V) x‖ₑ ^ 2 := by
        congr 1
        have : ∀ s : ℝ, ∫⁻ x, ‖fderiv ℝ (vec V) (x + s • y)‖ₑ ^ 2
            = ∫⁻ x, ‖fderiv ℝ (vec V) x‖ₑ ^ 2 := fun s =>
          lintegral_add_right_eq_self (fun x => ‖fderiv ℝ (vec V) x‖ₑ ^ 2) _
        simp only [this]
        rw [lintegral_const, measure_univ, mul_one]
    _ = _ := by rw [ey]

/-! ### The Sobolev norm of a field with a small modulus -/

/-- The integral of the weight. -/
noncomputable def Zs (s : ℝ) : ℝ := ∫ y in ball (0 : E3) 1, ‖y‖ ^ (-(5 / 2 + s))

theorem Zs_int {s : ℝ} (hs' : s < 1 / 2) :
    IntegrableOn (fun y : E3 => ‖y‖ ^ (-(5 / 2 + s))) (ball 0 1) :=
  integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure E3)) (C := 1) (α := 5 / 2 + s)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity), one_mul])
    (by fun_prop : Measurable fun y : E3 => ‖y‖ ^ (-(5 / 2 + s))).aestronglyMeasurable

/-- **Smallness of the Sobolev norm.** -/
theorem sob_small {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) {u : D.H} {K d : ℝ} (hK : 0 ≤ K)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (h1 : ‖u‖ₑ ^ 2 ≤ ENNReal.ofReal (K * d))
    (h2 : ∀ y ∈ ball (0 : E3) 1, Md D y u.1 ≤ ENNReal.ofReal (K * min d ‖y‖)) :
    D.sobNorm s u ≤ ENNReal.ofReal (K * (1 + Zs s) * d ^ (1 / 2 - s)) ^ (1 / 2 : ℝ) := by
  have hZ : 0 ≤ Zs s := integral_nonneg fun y => by positivity
  have he : 0 < 1 / 2 - s := by linarith
  have hdp : 0 ≤ d ^ (1 / 2 - s) := by positivity
  rw [Dom.sobNorm]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have a1 : d ≤ d ^ (1 / 2 - s) := by
    calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ (1 / 2 - s) := Real.rpow_le_rpow_of_exponent_ge' hd hd1 he.le (by linarith)
  have a2 : D.sobSemi s u.1 ≤ ENNReal.ofReal (K * Zs s * d ^ (1 / 2 - s)) := by
    rw [Dom.sobSemi]
    have b1 : ∀ᵐ y : E3 ∂volume.restrict (ball 0 1), ENNReal.ofReal (‖y‖ ^ (-(3 + 2 * s)))
        * ∫⁻ x, ‖D.ext u.1 (x + y) - D.ext u.1 x‖ₑ ^ 2 ∂D.vol
        ≤ ENNReal.ofReal (K * d ^ (1 / 2 - s) * ‖y‖ ^ (-(5 / 2 + s))) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
        ae_restrict_of_ae (Measure.ae_ne volume (0 : E3))] with y hy hy0
      have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
      refine (mul_le_mul_right (h2 y hy) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have b2 : min d ‖y‖ ≤ d ^ (1 / 2 - s) * ‖y‖ ^ (1 / 2 + s) := by
        have hm : 0 ≤ min d ‖y‖ := le_min hd hy'.le
        calc min d ‖y‖ = (min d ‖y‖) ^ (1 / 2 - s) * (min d ‖y‖) ^ (1 / 2 + s) := by
              rw [← Real.rpow_add_of_nonneg hm he.le (by linarith)]
              rw [show (1 / 2 - s + (1 / 2 + s) : ℝ) = 1 by ring, Real.rpow_one]
          _ ≤ d ^ (1 / 2 - s) * ‖y‖ ^ (1 / 2 + s) := by
              refine mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) he.le)
                (Real.rpow_le_rpow hm (min_le_right _ _) (by linarith)) (by positivity) hdp
      calc ‖y‖ ^ (-(3 + 2 * s)) * (K * min d ‖y‖)
          ≤ ‖y‖ ^ (-(3 + 2 * s)) * (K * (d ^ (1 / 2 - s) * ‖y‖ ^ (1 / 2 + s))) := by gcongr
        _ = K * d ^ (1 / 2 - s) * (‖y‖ ^ (-(3 + 2 * s)) * ‖y‖ ^ (1 / 2 + s)) := by ring
        _ = _ := by rw [← Real.rpow_add hy']; congr 2; ring
    calc ENNReal.ofReal s * ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (‖y‖ ^ (-(3 + 2 * s)))
          * ∫⁻ x, ‖D.ext u.1 (x + y) - D.ext u.1 x‖ₑ ^ 2 ∂D.vol
        ≤ 1 * ∫⁻ y in ball (0 : E3) 1,
            ENNReal.ofReal (K * d ^ (1 / 2 - s) * ‖y‖ ^ (-(5 / 2 + s))) := by
          refine mul_le_mul' ?_ (lintegral_mono_ae b1)
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (K * Zs s * d ^ (1 / 2 - s)) := by
          rw [one_mul, ← ofReal_integral_eq_lintegral_ofReal ((Zs_int hs').const_mul _)
            (Eventually.of_forall fun y => by positivity), integral_const_mul]
          congr 1; rw [Zs]; ring
  calc ‖u‖ₑ ^ 2 + D.sobSemi s u.1
      ≤ ENNReal.ofReal (K * d) + ENNReal.ofReal (K * Zs s * d ^ (1 / 2 - s)) := add_le_add h1 a2
    _ = ENNReal.ofReal (K * d + K * Zs s * d ^ (1 / 2 - s)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left a1 hK]

end NoFeller.Cut
