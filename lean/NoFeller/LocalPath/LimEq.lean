-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.LimBuild
import Mathlib

@[expose] public section

/-!
# The equation of the limit
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The linear drift is measurable in time. -/
theorem linD_meas {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {μ : Measure ℝ} [SFinite μ] {z V : ℝ → E3 → E3}
    (hz : AEStronglyMeasurable (fun p : ℝ × E3 => z p.1 p.2) (μ.prod (volume.restrict (Metric.ball (0 : E3) (2 ^ m)))))
    (hV : AEStronglyMeasurable (fun p : ℝ × E3 => V p.1 p.2) (μ.prod (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))) :
    AEStronglyMeasurable (fun τ => linD (z τ) (V τ) η) μ := by
  set ν : Measure E3 := volume.restrict (Metric.ball (0 : E3) (2 ^ m)) with hν
  have hDc : Continuous fun p : ℝ × E3 => fderiv ℝ η p.2 := (hη.test.1.continuous_fderiv (by simp)).comp continuous_snd
  have hLc : Continuous fun p : ℝ × E3 => lap3 η p.2 := (contDiff_lapG hη.test.1).continuous.comp continuous_snd
  have mapp : ∀ {f : ℝ × E3 → E3}, AEStronglyMeasurable f (μ.prod ν) → AEStronglyMeasurable (fun p : ℝ × E3 => fderiv ℝ η p.2 (f p)) (μ.prod ν) :=
    fun hf => by
      have h1 : AEStronglyMeasurable (fun p : ℝ × E3 => (fderiv ℝ η p.2, _)) (μ.prod ν) := hDc.aestronglyMeasurable.prodMk hf
      exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable h1
  have hF : AEStronglyMeasurable (fun p : ℝ × E3 => (inner ℝ (z p.1 p.2) (lap3 η p.2) + inner ℝ (V p.1 p.2) (fderiv ℝ η p.2 (z p.1 p.2))
      + inner ℝ (z p.1 p.2) (fderiv ℝ η p.2 (V p.1 p.2)) : ℝ)) (μ.prod ν) :=
    ((hz.inner hLc.aestronglyMeasurable).add (hV.inner (mapp hz))).add (hz.inner (mapp hV))
  have h1 := hF.integral_prod_right'
  refine h1.congr (Eventually.of_forall fun τ => ?_)
  simp only [linD]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [ae_ne_sphere (show (0 : ℝ) < 2 ^ m by positivity)] with y hy hyb
  have h2 : (2 : ℝ) ^ m < ‖y‖ := lt_of_le_of_ne (by simpa using hyb) (Ne.symm hy)
  have h3 : η =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with x hx using hη.supp x (le_of_lt hx)
  have h4 : lap3 η y = 0 := by
    rw [lap3_congr h3]
    simp [lap3]
  rw [h4, hη.fderiv_zero h2.le]
  simp

/-- The linear drift is integrable in time. -/
theorem linD_intg {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {a s : ℝ} {z V : ℝ → E3 → E3} {B : ℝ} (hB : 0 ≤ B)
    (hz : MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo a s)).prod (volume.restrict (Metric.ball (0 : E3) (2 ^ m)))))
    (hzs : ∀ τ ∈ Ioo a s, MemLp (z τ) 2 (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hV : Measurable (Function.uncurry V)) (hVb : ∀ τ ∈ Ioo a s, ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V τ y‖ ≤ B) :
    Integrable (fun τ => linD (z τ) (V τ) η) (volume.restrict (Ioo a s)) := by
  refine ⟨linD_meas hη hz.aestronglyMeasurable hV.aestronglyMeasurable, ?_⟩
  have hfb : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball (0 : E3) (2 ^ m))) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfa : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a s)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have h1 := (hz.integrable (by norm_num)).2
  rw [HasFiniteIntegral, lintegral_prod _ hz.aestronglyMeasurable.enorm] at h1
  have h2 : ∫⁻ τ in Ioo a s, ‖linD (z τ) (V τ) η‖ₑ ≤ ENNReal.ofReal (L * (1 + 2 * B)) * ∫⁻ τ in Ioo a s, ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z τ y‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo fun τ hτ => (linD_le hη hB (hzs τ hτ) hV.of_uncurry_left.aestronglyMeasurable (hVb τ hτ)).2
  exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)

theorem VR_meas {V : ℝ → E3 → E3} (hV : Measurable (Function.uncurry V)) (r : ℝ) : Measurable (Function.uncurry (VR V r)) := by
  have h1 : Measurable fun p : ℝ × E3 => (r ^ 2 * p.1, r • p.2) := (measurable_fst.const_mul _).prodMk (measurable_snd.const_smul r)
  exact (hV.comp h1).const_smul r

/-- Cauchy–Schwarz against one on the time cylinder. -/
theorem cyl_cs {F : ℝ × E3 → E3} {a s R : ℝ}
    (hF : AEStronglyMeasurable F ((volume.restrict (Ioo a s)).prod (volume.restrict (Metric.ball (0 : E3) R)))) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ G : ℝ × E3 → E3, AEStronglyMeasurable G ((volume.restrict (Ioo a s)).prod (volume.restrict (Metric.ball (0 : E3) R))) →
      ∫⁻ τ in Ioo a s, ∫⁻ y in Metric.ball (0 : E3) R, ‖G (τ, y)‖ₑ ≤ (∫⁻ τ in Ioo a s, mss R fun y => G (τ, y)) ^ (1 / 2 : ℝ) * c := by
  set π := ((volume : Measure ℝ).restrict (Ioo a s)).prod ((volume : Measure E3).restrict (Metric.ball (0 : E3) R)) with hπ
  have hfb : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball (0 : E3) R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfa : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a s)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  refine ⟨(∫⁻ _p, (1 : ℝ≥0∞) ^ 2 ∂π) ^ (1 / 2 : ℝ), ?_, fun G hG => ?_⟩
  · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [one_pow, lintegral_one]
    exact measure_ne_top _ _
  · have h1 := hold2' (μ := π) (f := fun p => ‖G p‖ₑ) (g := fun _ => 1) hG.enorm aemeasurable_const le_rfl le_rfl
    simp only [mul_one] at h1
    rw [hπ, lintegral_prod _ hG.enorm, ← hπ] at h1
    refine h1.trans (le_of_eq ?_)
    congr 2
    exact lintegral_prod _ (hG.enorm.pow_const 2)

/-- The integral over the time cylinder is finite. -/
theorem cyl_fin {z : ℝ → E3 → E3} {a s R : ℝ}
    (hz : MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo a s)).prod (volume.restrict (Metric.ball (0 : E3) R)))) :
    ∫⁻ τ in Ioo a s, ∫⁻ y in Metric.ball (0 : E3) R, ‖z τ y‖ₑ ≠ ⊤ := by
  have hfb : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball (0 : E3) R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfa : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a s)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have h1 := (hz.integrable (by norm_num)).2
  rw [HasFiniteIntegral, lintegral_prod _ hz.aestronglyMeasurable.enorm] at h1
  exact h1.ne

/-- The difference of the time integrals of two linear drifts. -/
theorem drift_diff {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {a s : ℝ} {z z' V V' : ℝ → E3 → E3} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hz : MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo a s)).prod (volume.restrict (Metric.ball (0 : E3) (2 ^ m)))))
    (hzs : ∀ τ ∈ Ioo a s, MemLp (z τ) 2 (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hz' : MemLp (fun p : ℝ × E3 => z' p.1 p.2) 2 ((volume.restrict (Ioo a s)).prod (volume.restrict (Metric.ball (0 : E3) (2 ^ m)))))
    (hzs' : ∀ τ ∈ Ioo a s, MemLp (z' τ) 2 (volume.restrict (Metric.ball (0 : E3) (2 ^ m))))
    (hV : Measurable (Function.uncurry V)) (hVb : ∀ τ ∈ Ioo a s, ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V τ y‖ ≤ B)
    (hV' : Measurable (Function.uncurry V')) (hVb' : ∀ τ ∈ Ioo a s, ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V' τ y‖ ≤ B)
    (hVV : ∀ τ ∈ Ioo a s, ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V τ y - V' τ y‖ ≤ δ) :
    ‖(∫ τ in Ioo a s, linD (z τ) (V τ) η) - ∫ τ in Ioo a s, linD (z' τ) (V' τ) η‖ₑ
      ≤ ENNReal.ofReal (L * (1 + 2 * B)) * (∫⁻ τ in Ioo a s, ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z τ y - z' τ y‖ₑ)
        + ENNReal.ofReal (2 * L * δ) * ∫⁻ τ in Ioo a s, ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z' τ y‖ₑ := by
  rw [← integral_sub (linD_intg hη hB hz hzs hV hVb) (linD_intg hη hB hz' hzs' hV' hVb')]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have m1 : AEMeasurable (fun τ => ENNReal.ofReal (L * (1 + 2 * B)) * ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z τ y - z' τ y‖ₑ) (volume.restrict (Ioo a s)) :=
    ((hz.aestronglyMeasurable.sub hz'.aestronglyMeasurable).enorm.lintegral_prod_right').const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' m1]
  exact setLIntegral_mono' measurableSet_Ioo fun τ hτ => linD_diff hη hB hδ (hzs τ hτ) (hzs' τ hτ)
    hV.of_uncurry_left.aestronglyMeasurable hV'.of_uncurry_left.aestronglyMeasurable (hVb τ hτ) (hVb' τ hτ) (hVV τ hτ)

namespace Ext

variable {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} {X : PSeq d d₁ κ C₁ Vv} {σ0 S0 : ℝ} {z : ℝ → E3 → E3} (E : Ext X σ0 S0 z)
include E

/-- The time integrals of the linear drift converge. -/
theorem drift_lim (hd : 0 ≤ d) {V : ℝ → E3 → E3} (H : BConv X V) (hVm : Measurable (Function.uncurry V)) {η : E3 → E3} {m : ℕ} {L : ℝ}
    (hη : TestB η m L) {a s : ℝ} (ha : σ0 < a) (has : a ≤ s) (hs : s < S0) :
    Tendsto (fun n => ∫ τ in a..s, linD (X.z n τ) (VR (X.V n) (X.r n) τ) η) atTop (𝓝 (∫ τ in a..s, linD (z τ) (V τ) η)) := by
  have hC := (X.P 0).C₁_pos
  have hσ0 := E.σ0_nonneg
  have hS1 := E.S0_le
  have ha0 : 0 < a := hσ0.trans_lt ha
  have hM : (0 : ℝ) < 2 ^ m := by positivity
  have hL := hη.L_nonneg
  have hsa : 0 < √a := Real.sqrt_pos.2 ha0
  set B : ℝ := C₁ / √a with hBdef
  have hB : 0 ≤ B := by positivity
  set ν : Measure E3 := (volume : Measure E3).restrict (Metric.ball (0 : E3) (2 ^ m)) with hν
  have hin : ∀ τ ∈ Ioo a s, τ ∈ Ioc (0 : ℝ) 1 := fun τ hτ => ⟨ha0.trans hτ.1, (hτ.2.trans hs).le.trans hS1⟩
  have hBle : ∀ τ ∈ Ioo a s, ∀ y : E3, C₁ / (√τ + ‖y‖) ≤ B := fun τ hτ y => by
    refine div_le_div_of_nonneg_left hC.le hsa ?_
    have := Real.sqrt_le_sqrt hτ.1.le
    linarith [norm_nonneg y]
  have hVb : ∀ τ ∈ Ioo a s, ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖V τ y‖ ≤ B := fun τ hτ y _ => (H.size (hin τ hτ) y).trans (hBle τ hτ y)
  have hzj : MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo a s)).prod ν) :=
    (E.joint _ hM).mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo ha.le hs.le) le_rfl) le_rfl)
  have hzs : ∀ τ ∈ Ioo a s, MemLp (z τ) 2 ν := fun τ hτ => E.slice τ ⟨(ha.trans hτ.1).le, (hτ.2.trans hs).le⟩ _ hM
  obtain ⟨c, hc, hcs⟩ := cyl_cs hzj.aestronglyMeasurable
  set Z : ℝ≥0∞ := ∫⁻ τ in Ioo a s, ∫⁻ y in Metric.ball (0 : E3) (2 ^ m), ‖z τ y‖ₑ with hZ
  have hZt : Z ≠ ⊤ := cyl_fin hzj
  set c1 : ℝ≥0∞ := ENNReal.ofReal (L * (1 + 2 * B)) with hc1
  have hD : Tendsto (fun n => c1 * ((∫⁻ τ in Ioo a s, mss (2 ^ m) fun y => X.z n τ y - z τ y) ^ (1 / 2 : ℝ) * c)) atTop (𝓝 0) := by
    have h1 := (E.strong_in hd hσ0 hS1 ha hs hM).ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := c1) (ENNReal.Tendsto.mul_const (b := c) h1 (Or.inr hc)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [zero_mul, mul_zero] at h2
  rw [Metric.tendsto_nhds]
  intro e he
  set δ : ℝ := e / (4 * (2 * L + 1) * (Z.toReal + 1)) with hδ
  have hZ0 : 0 ≤ Z.toReal := ENNReal.toReal_nonneg
  have hδ0 : 0 < δ := by positivity
  have hδZ : 2 * L * δ * Z.toReal ≤ e / 4 := by
    have h1 : 4 * (2 * L + 1) * (Z.toReal + 1) * δ = e := by rw [hδ]; field_simp
    have h2 : 0 ≤ δ * Z.toReal := by positivity
    have h3 : 0 ≤ L * δ := by positivity
    nlinarith
  filter_upwards [H (2 ^ m) a ha0 δ hδ0, hD.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal (e / 4) by simpa using by linarith),
    E.σ_lim.eventually_lt_const ha, E.S_lim.eventually_const_lt hs,
    X.r_lim.eventually_lt_const (show (0 : ℝ) < 1 / (4 * 2 ^ m) by positivity)] with n h1 h2 h3 h4 h5
  have hr0 := X.r_pos n
  have hr1 : X.r n ≤ 1 := (rad_le _).trans (by norm_num)
  have hVbn : ∀ τ ∈ Ioo a s, ∀ y ∈ Metric.ball (0 : E3) (2 ^ m), ‖VR (X.V n) (X.r n) τ y‖ ≤ B := fun τ hτ y hy => by
    refine (VR_size (X.P n) hr0 (hin τ hτ).1 ?_ ?_).trans (hBle τ hτ y)
    · have := pow_le_one₀ hr0.le hr1 (n := 2)
      nlinarith [(hin τ hτ).2, (hin τ hτ).1]
    · rw [mem_ball_zero_iff] at hy
      rw [lt_div_iff₀ (by positivity)] at h5
      nlinarith [norm_nonneg y]
  have hsub : ∀ τ ∈ Ioo a s, τ ∈ Icc (X.σ n) (X.S n) := fun τ hτ => ⟨(h3.trans hτ.1).le, (hτ.2.trans h4).le⟩
  have hznj : MemLp (fun p : ℝ × E3 => X.z n p.1 p.2) 2 ((volume.restrict (Ioo a s)).prod ν) :=
    (X.z_joint hd n hM.le).mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo h3.le h4.le) le_rfl) le_rfl)
  have hzns : ∀ τ ∈ Ioo a s, MemLp (X.z n τ) 2 ν := fun τ hτ => ((X.P n).zR_mem hr0 (hsub τ hτ)).restrict _
  have hVnm := VR_meas (X.P n).V_meas (X.r n)
  rw [dist_eq_norm, intervalIntegral.integral_of_le has, intervalIntegral.integral_of_le has, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hdm : AEStronglyMeasurable (fun p : ℝ × E3 => X.z n p.1 p.2 - z p.1 p.2) ((volume.restrict (Ioo a s)).prod ν) :=
    hznj.aestronglyMeasurable.sub hzj.aestronglyMeasurable
  have key := drift_diff hη hB hδ0.le hznj hzns hzj hzs hVnm hVbn hVm hVb
    fun τ hτ y hy => h1 τ ⟨hτ.1.le, (hin τ hτ).2⟩ y (mem_ball_zero_iff.1 hy).le
  have key2 : ENNReal.ofReal (2 * L * δ) * Z ≤ ENNReal.ofReal (e / 4) := by
    rw [← ENNReal.ofReal_toReal hZt, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hδZ
  replace key := key.trans (add_le_add ((mul_le_mul_right (hcs _ hdm) _).trans h2.le) key2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at key
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

/-- **The equation of the limit.** -/
theorem equation (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d < d₁) (hκ : 0 < κ) {V : ℝ → E3 → E3} (H : BConv X V)
    (hVm : Measurable (Function.uncurry V)) {η : E3 → E3} (hη : IsSmoothCompactSolenoidal η) {a s : ℝ} (ha : σ0 < a) (has : a ≤ s) (hs : s < S0) :
    ∫ y, inner ℝ (z s y) (η y) = (∫ y, inner ℝ (z a y) (η y)) + ∫ τ in a..s, linD (z τ) (V τ) η := by
  obtain ⟨m, L, hB⟩ := exists_testB hη.1
  have hdiv : ∀ y, div3 η y = 0 := fun y => by rw [← divVec_eq_div3 (hη.1.1.differentiable (by simp) y)]; exact hη.2 y
  obtain ⟨C, hC, h⟩ := approx_eq (d₁ := d₁) (C₁ := C₁) hd hd1 hdd.le hκ.le hB hdiv
  have l1 := E.conv_at ⟨ha.trans_le has, hs⟩ hη.1
  have l2 := E.conv_at ⟨ha, has.trans_lt hs⟩ hη.1
  have l3 := E.drift_lim (by linarith) H hVm hB ha has hs
  have l4 := ((l1.sub l2).sub l3).abs
  have hr := X.r_lim
  have pw : ∀ p : ℝ, 0 < p → Tendsto (fun n => X.r n ^ p) atTop (𝓝 0) := fun p hp => by
    have := hr.rpow_const (p := p) (Or.inr hp.le)
    rwa [Real.zero_rpow hp.ne'] at this
  have l5 : Tendsto (fun n => C * (X.r n ^ (d - 1 / 2) + X.r n ^ (d₁ - d) + X.r n ^ κ)) atTop (𝓝 0) := by
    have := (((pw (d - 1 / 2) (by linarith)).add (pw (d₁ - d) (by linarith))).add (pw κ hκ)).const_mul C
    simpa only [add_zero, mul_zero] using this
  have l6 : |(∫ y, inner ℝ (z s y) (η y)) - (∫ y, inner ℝ (z a y) (η y)) - ∫ τ in a..s, linD (z τ) (V τ) η| ≤ 0 := by
    refine le_of_tendsto_of_tendsto l4 l5 ?_
    filter_upwards [X.k_lim.eventually_ge_atTop m, E.σ_lim.eventually_lt_const ha, E.S_lim.eventually_const_lt hs] with n h1 h2 h3
    obtain ⟨k', hk'⟩ : ∃ k', X.k n = k' + m := ⟨X.k n - m, by omega⟩
    have h4 := h (X.V n) (X.ε n) (X.T n) (X.P n) k' (by rw [← hk']; exact X.T_le n) a (by rw [← hk']; exact ⟨h2.le, (has.trans_lt h3).le⟩)
      s (by rw [← hk']; exact ⟨(h2.trans_le has).le, h3.le⟩) has
    rw [← hk'] at h4
    exact h4
  have h7 := abs_nonpos_iff.1 l6
  linarith

/-- **The limit object.** -/
theorem limD (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d < d₁) (hκ : 0 < κ) {V : ℝ → E3 → E3} (H : BConv X V)
    (hVm : Measurable (Function.uncurry V)) (hVc : ∀ s, 0 < s → Continuous (V s)) (hlt : σ0 < S0) :
    LimD V d σ0 S0 (C₁ * 2 ^ (2 * d)) C₁ z where
  σ_nonneg := E.σ0_nonneg
  lt := hlt
  S_le := E.S0_le
  M_nonneg := by
    have hC := (X.P 0).C₁_pos
    positivity
  Cv_pos := (X.P 0).C₁_pos
  slice := E.slice
  div := fun _ hs _ hφ => E.div_zero hs hφ
  joint := E.joint
  grow := fun _ hs _ hR hsR => E.growth (by linarith) hs hR hsR
  V_meas := hVm
  V_cont := fun s hs => hVc s (E.σ0_nonneg.trans_lt hs.1)
  V_bd := fun _ hs y => H.size hs y
  eqn := fun _ hη _ _ ha has hs => E.equation hd hd1 hdd hκ H hVm hη ha has hs
  cont := fun η hη => E.cont η hη.1
  init := fun _ hη => E.init_zero hd1 hlt.le hη.1

end Ext

end NoFeller.Pth
