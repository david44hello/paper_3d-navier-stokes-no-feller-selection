-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Norms

@[expose] public section

/-!
# The heat operator on `ℝ³`

`ht t f x = ∫ g(z) f(x - √t z) dz` with the Gaussian `g` of variance two, so `ht t = e^{tΔ}`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The heat kernel at time one. -/
noncomputable def gs (z : E3) : ℝ :=
  (4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 4) * ‖z‖ ^ 2)

theorem gs_pos (z : E3) : 0 < gs z := by unfold gs; positivity

theorem gs_neg (z : E3) : gs (-z) = gs z := by simp [gs]

theorem contDiff_gs : ContDiff ℝ ∞ gs :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem continuous_gs : Continuous gs := contDiff_gs.continuous

theorem integrable_gauss {bb : ℝ} (hb : 0 < bb) :
    Integrable fun z : E3 => Real.exp (-bb * ‖z‖ ^ 2) := by
  by_contra h
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) hb
  rw [integral_undef h] at h1
  have : (0 : ℝ) < (Real.pi / bb) ^ ((Module.finrank ℝ E3 : ℝ) / 2) := by positivity
  linarith

theorem integral_gs : ∫ z, gs z = 1 := by
  unfold gs
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  have h1 : Real.pi / (1 / 4) = 4 * Real.pi := by ring
  have h2 : ((Module.finrank ℝ E3 : ℝ) / 2) = 3 / 2 := by simp
  rw [h1, h2, ← Real.rpow_add (by positivity)]
  norm_num

/-- Every polynomial weight is integrable against the Gaussian. -/
theorem integrable_pow_gs (kk : ℕ) : Integrable fun z : E3 => ‖z‖ ^ kk * gs z := by
  have h0 := (integrable_gauss (bb := 1 / 8) (by norm_num)).const_mul
    ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * (kk.factorial * 8 ^ kk * Real.exp 1))
  refine h0.mono' ((continuous_norm.pow kk).mul continuous_gs).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gs_pos z).le), gs]
  have h1 : ‖z‖ ^ kk ≤ (1 + ‖z‖ ^ 2) ^ kk :=
    pow_le_pow_left₀ hz (by nlinarith [sq_nonneg (‖z‖ - 1)]) kk
  have h2 : (1 + ‖z‖ ^ 2) ^ kk ≤ kk.factorial * 8 ^ kk * Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2) := by
    have h3 := Real.pow_div_factorial_le_exp ((1 + ‖z‖ ^ 2) / 8) (by positivity) kk
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    have h4 : Real.exp ((1 + ‖z‖ ^ 2) / 8) ≤ Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp ((1 + ‖z‖ ^ 2) / 8) * kk.factorial * 8 ^ kk
        ≤ (Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2)) * kk.factorial * 8 ^ kk := by gcongr
      _ = _ := by ring
  calc ‖z‖ ^ kk * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 4) * ‖z‖ ^ 2))
      ≤ (kk.factorial * 8 ^ kk * Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2))
        * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 4) * ‖z‖ ^ 2)) := by
        gcongr; exact h1.trans h2
    _ = (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (kk.factorial * 8 ^ kk * Real.exp 1)
        * (Real.exp (1 / 8 * ‖z‖ ^ 2) * Real.exp (-(1 / 4) * ‖z‖ ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem integrable_gs : Integrable gs := by simpa using integrable_pow_gs 0

/-- The second moment of the Gaussian, as an extended number. -/
noncomputable def momTwo : ℝ≥0∞ := ∫⁻ z : E3, ENNReal.ofReal (‖z‖ ^ 2 * gs z)

theorem momTwo_lt : momTwo < ⊤ := (integrable_pow_gs 2).lintegral_lt_top

theorem lintegral_gs : ∫⁻ z : E3, ENNReal.ofReal (gs z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_gs
    (Eventually.of_forall fun z => (gs_pos z).le), integral_gs, ENNReal.ofReal_one]

/-! ### Differences of the kernel -/

theorem fderiv_gs (z hh : E3) : fderiv ℝ gs z hh = -(1 / 2) * inner ℝ z hh * gs z := by
  have h1 : HasFDerivAt (fun z : E3 => ‖z‖ ^ 2) (2 • (innerSL ℝ z)) z := by
    simpa using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := ((h1.const_mul (-(1 / 4))).exp).const_mul ((4 * Real.pi) ^ (-(3 / 2) : ℝ))
  have h3 : HasFDerivAt gs _ z := h2
  rw [h3.fderiv]
  simp [gs]; ring

/-- The first moment of the Gaussian over two. -/
noncomputable def cg : ℝ≥0∞ := ∫⁻ z : E3, ENNReal.ofReal (‖z‖ * gs z)

theorem cg_lt : cg < ⊤ := by
  have := (integrable_pow_gs 1).lintegral_lt_top
  simpa [cg] using this

theorem lintegral_gs_sub_le (eta : E3) :
    ∫⁻ z : E3, ‖gs (z + eta) - gs z‖ₑ ≤ ENNReal.ofReal ‖eta‖ * cg := by
  have h1 : ∀ z : E3, ‖gs (z + eta) - gs z‖ₑ
      ≤ ∫⁻ th in Icc (0 : ℝ) 1, ENNReal.ofReal ‖eta‖ *
        ENNReal.ofReal (‖z + th • eta‖ * gs (z + th • eta)) := by
    intro z
    have hd : ∀ th ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun th : ℝ => gs (z + th • eta))
        (fderiv ℝ gs (z + th • eta) eta) th := fun th _ => by
      have hl : HasDerivAt (fun th : ℝ => z + th • eta) eta th := by
        simpa using ((hasDerivAt_id th).smul_const eta).const_add z
      exact ((contDiff_gs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt th hl
    have hc : Continuous fun th : ℝ => fderiv ℝ gs (z + th • eta) eta :=
      ((contDiff_gs.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at e
    rw [← e, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun th => ?_)
    rw [fderiv_gs, ← ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := abs_real_inner_le_norm (z + th • eta) eta
    have h3 := gs_pos (z + th • eta)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h3.le, Real.norm_eq_abs (inner ℝ _ _)]
    have h4 : ‖(-(1 / 2) : ℝ)‖ = 1 / 2 := by norm_num
    rw [h4]
    have h5 : 0 ≤ ‖z + th • eta‖ * ‖eta‖ := by positivity
    calc 1 / 2 * |inner ℝ (z + th • eta) eta| * gs (z + th • eta)
        ≤ 1 * (‖z + th • eta‖ * ‖eta‖) * gs (z + th • eta) := by
          gcongr
          linarith [abs_nonneg (inner ℝ (z + th • eta) eta)]
      _ = _ := by ring
  have hm : Measurable (Function.uncurry fun (z : E3) (th : ℝ) => ENNReal.ofReal ‖eta‖ *
      ENNReal.ofReal (‖z + th • eta‖ * gs (z + th • eta))) := by
    have hc : Continuous fun pp : E3 × ℝ => ‖pp.1 + pp.2 • eta‖ * gs (pp.1 + pp.2 • eta) := by
      have := continuous_gs
      fun_prop
    exact (measurable_const.mul hc.measurable.ennreal_ofReal)
  calc ∫⁻ z : E3, ‖gs (z + eta) - gs z‖ₑ
      ≤ ∫⁻ z : E3, ∫⁻ th in Icc (0 : ℝ) 1, ENNReal.ofReal ‖eta‖ *
        ENNReal.ofReal (‖z + th • eta‖ * gs (z + th • eta)) := lintegral_mono h1
    _ = ∫⁻ th in Icc (0 : ℝ) 1, ∫⁻ z : E3, ENNReal.ofReal ‖eta‖ *
        ENNReal.ofReal (‖z + th • eta‖ * gs (z + th • eta)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _th in Icc (0 : ℝ) 1, ENNReal.ofReal ‖eta‖ * cg := by
        refine lintegral_congr fun th => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right_eq_self (fun z : E3 => ENNReal.ofReal (‖z‖ * gs z)) (th • eta), cg]
    _ = _ := by simp

/-! ### The operator -/

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-- `e^{tΔ} f`. -/
noncomputable def ht (tt : ℝ) (ff : E3 → VV) (xx : E3) : VV := ∫ z, gs z • ff (xx - √tt • z)

/-- Continuous and bounded. -/
structure CB (ff : E3 → VV) (BB : ℝ) : Prop where
  cont : Continuous ff
  le : ∀ x, ‖ff x‖ ≤ BB

theorem CB.nonneg {ff : E3 → VV} {BB : ℝ} (h : CB ff BB) : 0 ≤ BB := (norm_nonneg _).trans (h.le 0)

theorem CB.integrable {ff : E3 → VV} {BB : ℝ} (h : CB ff BB) (aa : ℝ) (xx : E3) {kk : E3 → ℝ}
    (hk : Integrable kk) : Integrable fun z => kk z • ff (xx - aa • z) := by
  refine (hk.norm.mul_const BB).mono' (hk.aestronglyMeasurable.smul
    (h.cont.comp (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h.le _) (norm_nonneg _)

theorem CB.comp_add {ff : E3 → VV} {BB : ℝ} (h : CB ff BB) (yy : E3) :
    CB (fun x => ff (x + yy)) BB := ⟨h.cont.comp (by fun_prop), fun x => h.le _⟩

theorem CB.sub {ff gg : E3 → VV} {BB CC : ℝ} (h : CB ff BB) (h' : CB gg CC) :
    CB (fun x => ff x - gg x) (BB + CC) :=
  ⟨h.cont.sub h'.cont, fun x => (norm_sub_le _ _).trans (add_le_add (h.le x) (h'.le x))⟩

theorem ht_sub {ff gg : E3 → VV} {BB CC : ℝ} (h : CB ff BB) (h' : CB gg CC) (tt : ℝ) (xx : E3) :
    ht tt (fun x => ff x - gg x) xx = ht tt ff xx - ht tt gg xx := by
  simp only [ht, smul_sub]
  exact integral_sub (h.integrable _ _ integrable_gs) (h'.integrable _ _ integrable_gs)

theorem ht_comp_add (ff : E3 → VV) (tt : ℝ) (xx yy : E3) :
    ht tt (fun x => ff (x + yy)) xx = ht tt ff (xx + yy) := by
  simp only [ht]; congr 1; funext z; congr 2; abel

theorem norm_ht_le {ff : E3 → VV} {BB : ℝ} (h : CB ff BB) (tt : ℝ) (xx : E3) :
    ‖ht tt ff xx‖ ≤ BB := by
  refine (norm_integral_le_of_norm_le (integrable_gs.mul_const BB)
    (Eventually.of_forall fun z => ?_)).trans (by rw [integral_mul_const, integral_gs, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (gs_pos z).le]
  exact mul_le_mul_of_nonneg_left (h.le _) (gs_pos z).le

theorem continuous_ht {ff : E3 → VV} {BB : ℝ} (h : CB ff BB) :
    Continuous fun pp : ℝ × E3 => ht pp.1 ff pp.2 := by
  refine continuous_of_dominated (bound := fun z => gs z * BB) (fun pp => ?_) (fun pp => ?_)
    (integrable_gs.mul_const BB) (Eventually.of_forall fun z => ?_)
  · exact (h.integrable _ _ integrable_gs).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_of_nonneg (gs_pos z).le]
    exact mul_le_mul_of_nonneg_left (h.le _) (gs_pos z).le
  · exact continuous_const.smul (h.cont.comp (by fun_prop))

/-- Averages of translates. -/
theorem IsNorm.average {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {kk : E3 → ℝ≥0∞}
    (hk : Measurable kk) {ff : E3 → E3 → ℝ≥0∞} (hf : Measurable (Function.uncurry ff))
    {bb : E3 → ℝ≥0∞} (hb : Measurable bb) (h : ∀ z, NN (ff z) ≤ bb z) (cc : E3 → E3)
    (hc : Measurable cc) :
    NN (fun x => ∫⁻ z, kk z * ff z (x - cc z)) ≤ ∫⁻ z, kk z * bb z := by
  refine hN.mink volume (fun z x => kk z * ff z (x - cc z)) (fun z => kk z * bb z) ?_ (hk.mul hb)
    fun z => ?_
  · exact (hk.comp measurable_fst).mul (hf.comp
      (measurable_fst.prodMk (measurable_snd.sub (hc.comp measurable_fst))))
  · have h1 : Measurable (ff z) := hf.comp measurable_prodMk_left
    rw [hN.smul (kk z) (ff := fun x => ff z (x - cc z)) (h1.comp (measurable_id.sub_const _)),
      hN.shift]
    gcongr; exact h z

/-- The heat operator does not increase a norm. -/
theorem IsNorm.ht_le {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {ff : E3 → VV}
    (hf : Continuous ff) (tt : ℝ) :
    NN (fun x => ‖ht tt ff x‖ₑ) ≤ NN fun x => ‖ff x‖ₑ := by
  have h1 : ∀ x, ‖ht tt ff x‖ₑ ≤ ∫⁻ z, ENNReal.ofReal (gs z) * ‖ff (x - √tt • z)‖ₑ := fun x => by
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
    rw [enorm_smul, Real.enorm_of_nonneg (gs_pos z).le]
  refine (hN.mono h1).trans ((hN.average continuous_gs.measurable.ennreal_ofReal
    (ff := fun _ x => ‖ff x‖ₑ) (hf.enorm.measurable.comp measurable_snd)
    (bb := fun _ => NN fun x => ‖ff x‖ₑ) measurable_const (fun _ => le_rfl) (fun z => √tt • z)
    (by fun_prop)).trans ?_)
  rw [lintegral_mul_const _ continuous_gs.measurable.ennreal_ofReal, lintegral_gs, one_mul]

/-- A spatial difference costs `t^{-1/2}`. -/
theorem IsNorm.ht_shift_le {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {ff : E3 → VV} {BB : ℝ}
    (hf : CB ff BB) {tt : ℝ} (ht0 : 0 < tt) (yy : E3) :
    NN (fun x => ‖ht tt ff (x + yy) - ht tt ff x‖ₑ)
      ≤ ENNReal.ofReal (‖yy‖ / √tt) * cg * NN fun x => ‖ff x‖ₑ := by
  have hs : 0 < √tt := Real.sqrt_pos.2 ht0
  set eta : E3 := (√tt)⁻¹ • yy with heta
  have h1 : ∀ x, ht tt ff (x + yy) - ht tt ff x
      = ∫ z, (gs (z + eta) - gs z) • ff (x - √tt • z) := fun x => by
    have e1 : ht tt ff (x + yy) = ∫ z, gs (z + eta) • ff (x - √tt • z) := by
      rw [ht, ← integral_add_right_eq_self _ eta]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      congr 2
      rw [smul_add, heta, smul_inv_smul₀ hs.ne']; abel
    rw [e1, ht, ← integral_sub (hf.integrable _ _ (integrable_gs.comp_add_right eta))
      (hf.integrable _ _ integrable_gs)]
    simp only [sub_smul]
  have hm : Measurable fun z : E3 => ‖gs (z + eta) - gs z‖ₑ :=
    (((continuous_gs.comp (by fun_prop)).sub continuous_gs).enorm).measurable
  have h2 : ∀ x, ‖ht tt ff (x + yy) - ht tt ff x‖ₑ
      ≤ ∫⁻ z, ‖gs (z + eta) - gs z‖ₑ * ‖ff (x - √tt • z)‖ₑ := fun x => by
    rw [h1]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
    rw [enorm_smul]
  refine (hN.mono h2).trans ((hN.average hm (ff := fun _ x => ‖ff x‖ₑ)
    (hf.cont.enorm.measurable.comp measurable_snd) (bb := fun _ => NN fun x => ‖ff x‖ₑ)
    measurable_const (fun _ => le_rfl) (fun z => √tt • z) (by fun_prop)).trans ?_)
  rw [lintegral_mul_const _ hm]
  gcongr
  refine (lintegral_gs_sub_le eta).trans (le_of_eq ?_)
  rw [heta, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div]

/-- A difference in time costs nothing if the second spatial differences are bounded. -/
theorem IsNorm.ht_time_le {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) {ff : E3 → VV} {BB : ℝ}
    (hf : CB ff BB) {CC : ℝ≥0∞} (h2 : ∀ yy zz : E3,
      NN (fun x => ‖ff (x + yy + zz) - ff (x + yy) - ff (x + zz) + ff x‖ₑ)
        ≤ CC * ENNReal.ofReal (‖yy‖ * ‖zz‖)) {tt hh : ℝ} (ht0 : 0 ≤ tt) (hh0 : 0 ≤ hh) :
    NN (fun x => ‖ht (tt + hh) ff x - ht tt ff x‖ₑ) ≤ CC * ENNReal.ofReal hh * momTwo := by
  set al := √tt with hal
  set be := √(tt + hh) with hbe
  have hab : al ≤ be := Real.sqrt_le_sqrt (by linarith)
  have hal0 : 0 ≤ al := Real.sqrt_nonneg _
  have hq : (be - al) * (al + be) = hh := by
    have e1 : al ^ 2 = tt := Real.sq_sqrt ht0
    have e2 : be ^ 2 = tt + hh := Real.sq_sqrt (by positivity)
    nlinarith
  -- the symmetrized integrand is a second difference
  let DD : E3 → E3 → VV := fun z x => ff (x + (be - al) • z + (al + be) • z)
    - ff (x + (be - al) • z) - ff (x + (al + be) • z) + ff x
  have e : ∀ x, ht (tt + hh) ff x - ht tt ff x = ∫ z, ((1 / 2) * gs z) • DD z (x - be • z) := by
    intro x
    have i1 := hf.integrable be x integrable_gs
    have i2 := hf.integrable al x integrable_gs
    have i3 : Integrable fun z => gs z • ff (x + be • z) := by
      have := hf.integrable (-be) x integrable_gs
      simpa [sub_neg_eq_add] using this
    have i4 : Integrable fun z => gs z • ff (x + al • z) := by
      have := hf.integrable (-al) x integrable_gs
      simpa [sub_neg_eq_add] using this
    have r1 : ∫ z, gs z • ff (x + be • z) = ht (tt + hh) ff x := by
      rw [ht, ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [gs_neg, smul_neg, ← hbe, sub_neg_eq_add, ← sub_eq_add_neg]
    have r2 : ∫ z, gs z • ff (x + al • z) = ht tt ff x := by
      rw [ht, ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [gs_neg, smul_neg, ← hal, sub_neg_eq_add, ← sub_eq_add_neg]
    have r3 : ∫ z, ((1 / 2) * gs z) • DD z (x - be • z)
        = (1 / 2 : ℝ) • ((∫ z, gs z • ff (x + be • z)) - (∫ z, gs z • ff (x - al • z))
          - (∫ z, gs z • ff (x + al • z)) + ∫ z, gs z • ff (x - be • z)) := by
      have q1 := integral_sub i3 i2
      have q2 := integral_sub (i3.sub i2) i4
      have q3 := integral_add ((i3.sub i2).sub i4) i1
      simp only [Pi.sub_apply] at q1 q2 q3
      rw [← q1, ← q2, ← q3, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [DD]
      have p1 : x - be • z + (be - al) • z + (al + be) • z = x + be • z := by
        simp only [sub_smul, add_smul]; abel
      have p2 : x - be • z + (be - al) • z = x - al • z := by simp only [sub_smul]; abel
      have p3 : x - be • z + (al + be) • z = x + al • z := by simp only [add_smul]; abel
      rw [p1, p2, p3, mul_smul]
      simp only [smul_sub, smul_add]
    rw [r3, r1, r2]
    have s1 : (∫ z, gs z • ff (x - al • z)) = ht tt ff x := rfl
    have s2 : (∫ z, gs z • ff (x - be • z)) = ht (tt + hh) ff x := rfl
    rw [s1, s2]
    module
  have mD : Measurable (Function.uncurry fun (z x : E3) => ‖DD z x‖ₑ) := by
    have : Continuous (Function.uncurry DD) := by
      have := hf.cont
      simp only [DD, Function.uncurry_def]
      fun_prop
    exact this.enorm.measurable
  have mk : Measurable fun z : E3 => ENNReal.ofReal (gs z) :=
    continuous_gs.measurable.ennreal_ofReal
  have h3 : ∀ x, ‖ht (tt + hh) ff x - ht tt ff x‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (gs z) * ‖DD z (x - be • z)‖ₑ := fun x => by
    rw [e]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
    rw [enorm_smul, Real.enorm_of_nonneg (mul_nonneg (by norm_num) (gs_pos z).le)]
    gcongr
    linarith [gs_pos z]
  refine (hN.mono h3).trans ((hN.average mk (ff := fun z x => ‖DD z x‖ₑ) mD
    (bb := fun z => CC * ENNReal.ofReal (hh * ‖z‖ ^ 2)) (by fun_prop) (fun z => ?_)
    (fun z => be • z) (by fun_prop)).trans (le_of_eq ?_))
  · refine (h2 ((be - al) • z) ((al + be) • z)).trans (le_of_eq ?_)
    congr 2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by positivity), ← hq]
    ring
  · rw [momTwo, ← lintegral_const_mul _ (by have := continuous_gs; fun_prop)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul hh0, ENNReal.ofReal_mul (by positivity : 0 ≤ ‖z‖ ^ 2)]
    ring

end NoFeller.Ray
