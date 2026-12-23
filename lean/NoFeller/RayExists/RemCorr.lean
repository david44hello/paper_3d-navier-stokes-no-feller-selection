-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RemHeat
public import NoFeller.RayExists.ContRep
import Mathlib

@[expose] public section

/-!
# The heat flow at a fixed time of fields that are small in `L^{11/4}`, and of rescaled fields
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The norm of the Gaussian bound in the dual space. -/
noncomputable def cH (s0 : ℝ) : ℝ≥0∞ :=
  (∫⁻ z : E3, ENNReal.ofReal (ck s0 * Real.exp (-(1 / 4) * ‖z‖ ^ 2)) ^ (11 / 7 : ℝ)) ^ (1 / (11 / 7) : ℝ)

theorem cH_lt {s0 : ℝ} (h : 0 < s0) : cH s0 < ⊤ := by
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have e : ∀ z : E3, ENNReal.ofReal (ck s0 * Real.exp (-(1 / 4) * ‖z‖ ^ 2)) ^ (11 / 7 : ℝ)
      = ENNReal.ofReal (ck s0 ^ (11 / 7 : ℝ) * Real.exp (-(11 / 28) * ‖z‖ ^ 2)) := fun z => by
    have := ck_pos h
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow this.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3; ring
  simp only [e]
  exact (((integrable_gauss (by norm_num : (0 : ℝ) < 11 / 28)).const_mul _).lintegral_lt_top).ne

/-- Hölder's inequality for the heat flow. -/
theorem ht_holder {ff : E3 → E3} (hf : AEStronglyMeasurable ff volume) {s0 t : ℝ} (h0 : 0 < s0) (h1 : s0 ≤ t) (h2 : t ≤ 1) (x : E3) :
    ‖ht t ff x‖ₑ ≤ cH s0 * (∫⁻ y, ‖ff y‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ) := by
  rw [ht_kernel (h0.trans_le h1)]
  let gg : E3 → ℝ≥0∞ := fun y => ENNReal.ofReal (ck s0 * Real.exp (-(1 / 4) * ‖x - y‖ ^ 2))
  have mg : Measurable gg := by fun_prop
  have b1 : ∀ y, ‖hk t (x - y) • ff y‖ₑ ≤ gg y * ‖ff y‖ₑ := fun y => by
    rw [enorm_smul, Real.enorm_of_nonneg (hk_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hk_le h0 h1 h2 _)) le_rfl
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono b1).trans ?_)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E3) (p := 11 / 7) (q := 11 / 4)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) mg.aemeasurable hf.enorm
  refine h.trans (le_of_eq ?_)
  congr 2
  exact lintegral_sub_left_eq_self (fun z : E3 => ENNReal.ofReal (ck s0 * Real.exp (-(1 / 4) * ‖z‖ ^ 2)) ^ (11 / 7 : ℝ)) x

/-- Dilations do not create null sets. -/
theorem qmp_smul {R : ℝ} (hR : 0 < R) : QuasiMeasurePreserving (fun x : E3 => R • x) volume volume :=
  ⟨measurable_const_smul R, by
    rw [Measure.map_addHaar_smul volume hR.ne']
    exact Measure.smul_absolutelyContinuous⟩

theorem cylRad_smul {R : ℝ} (hR : 0 < R) (x : E3) : cylRad (R • x) = R * cylRad x := by
  rw [cylRad, cylRad]
  have : (R • x) 0 ^ 2 + (R • x) 1 ^ 2 = R ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

/-- The physical field of a field below a multiple of `1/ρ`. -/
theorem sg_scale {V1 : E3 → E3} (hV : AEStronglyMeasurable V1 volume) {CA : ℝ} (hdom : ∀ y, ‖V1 y‖ * cylRad y ≤ CA) {nu : ℝ} (hn : 0 < nu)
    {R : ℝ} (hR : 0 < R) : Sg (fun x => (R / nu) • V1 (R • x)) (CA / nu) := by
  have hC : 0 ≤ CA := (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans (hdom 0)
  have m1 : AEStronglyMeasurable (fun x => (R / nu) • V1 (R • x)) volume :=
    (hV.comp_quasiMeasurePreserving (qmp_smul hR)).const_smul (R / nu)
  refine Sg.of_mul m1 (by positivity) (ae_of_all _ fun x => ?_)
  have h1 := hdom (R • x)
  rw [cylRad_smul hR] at h1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), le_div_iff₀ hn]
  calc _ = ‖V1 (R • x)‖ * (R * cylRad x) := by field_simp
    _ ≤ _ := h1

/-- The norm of the physical field of the corrector. -/
theorem corr_norm {w1 : E3 → E3} (hw : AEStronglyMeasurable w1 volume) {nu : ℝ} (hn : 0 < nu) {R : ℝ} (hR : 0 < R) :
    (∫⁻ y, ‖(R / nu) • w1 (R • y)‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ)
      = ENNReal.ofReal nu⁻¹ * (∫⁻ y, ‖w1 y‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ) * ENNReal.ofReal (R ^ (-(1 / 11) : ℝ)) := by
  have hc : 0 < R / nu := by positivity
  have e1 : ∀ y, ‖(R / nu) • w1 (R • y)‖ₑ ^ (11 / 4 : ℝ) = ENNReal.ofReal (R / nu) ^ (11 / 4 : ℝ) * ‖w1 (R • y)‖ₑ ^ (11 / 4 : ℝ) := fun y => by
    rw [enorm_smul, Real.enorm_of_nonneg hc.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have e2 : ∫⁻ y, ‖w1 (R • y)‖ₑ ^ (11 / 4 : ℝ) = ENNReal.ofReal ((R ^ 3)⁻¹) * ∫⁻ y, ‖w1 y‖ₑ ^ (11 / 4 : ℝ) := by
    have m1 : AEMeasurable (fun y => ‖w1 y‖ₑ ^ (11 / 4 : ℝ)) volume := hw.enorm.pow_const _
    obtain ⟨g, mg, hg⟩ := m1
    rw [lintegral_congr_ae hg, lintegral_congr_ae ((qmp_smul hR).ae hg)]
    exact lintegral_comp_smul3 mg hR
  simp only [e1]
  rw [lintegral_const_mul' _ _ (by finiteness), e2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (11 / 4 : ℝ) * (1 / (11 / 4)) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (by positivity)]
  set I := (∫⁻ y, ‖w1 y‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ)
  have e3 : R / nu * ((R ^ 3)⁻¹) ^ (1 / (11 / 4) : ℝ) = nu⁻¹ * R ^ (-(1 / 11) : ℝ) := by
    have : ((R ^ 3)⁻¹) ^ (1 / (11 / 4) : ℝ) = R ^ (-(12 / 11) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le]; norm_num
    rw [this, show (-(1 / 11) : ℝ) = 1 + -(12 / 11) by norm_num, Real.rpow_add hR, Real.rpow_one]; ring
  calc _ = ENNReal.ofReal (R / nu * ((R ^ 3)⁻¹) ^ (1 / (11 / 4) : ℝ)) * I := by rw [ENNReal.ofReal_mul hc.le]; ring
    _ = _ := by rw [e3, ENNReal.ofReal_mul (by positivity)]; ring

/-- **The heat flow of the physical fields at the time zero.** The fields are the sum of a field below a multiple of
`1/ρ`, which converges almost everywhere, and a field in `L^{11/4}`. -/
theorem tendsto_start {nu CA : ℝ} (hn : 0 < nu) {U1 V1 At : E3 → E3} {M : ℝ} (hU : CB U1 M) (hV : AEStronglyMeasurable V1 volume)
    (hdom : ∀ y, ‖V1 y‖ * cylRad y ≤ CA) (hcor : MemLp (fun y => U1 y - V1 y) (11 / 4) (volume : Measure E3))
    {Rn : ℕ → ℝ} (hR : ∀ n, 0 < Rn n) (hRl : Tendsto Rn atTop atTop)
    (hlim : ∀ᵐ x : E3, Tendsto (fun n => (Rn n / nu) • V1 (Rn n • x)) atTop (𝓝 (At x)))
    {sn : ℕ → ℝ} (s0 : ∀ n, 0 < sn n) (sl : Tendsto sn atTop (𝓝 0)) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (x : E3) :
    Tendsto (fun n => ht (t - sn n) (fun x => (Rn n / nu) • U1 (Rn n • x)) x) atTop (𝓝 (ht t At x)) := by
  have hC : 0 ≤ CA := (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans (hdom 0)
  have t1 := tendsto_ht_start (FF := fun n x => (Rn n / nu) • V1 (Rn n • x)) (fun n => sg_scale hV hdom hn (hR n)) sl
    (fun n => (s0 n).le) hlim h0 h1 x
  let ww : ℕ → E3 → E3 := fun n x => (Rn n / nu) • (fun y => U1 y - V1 y) (Rn n • x)
  have mw : ∀ n, AEStronglyMeasurable (ww n) volume := fun n =>
    (hcor.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_smul (hR n))).const_smul (Rn n / nu)
  have ev : ∀ᶠ n in atTop, t / 2 ≤ t - sn n := by
    filter_upwards [sl.eventually_lt_const (show (0 : ℝ) < t / 2 by linarith)] with n hn using by linarith
  set I := (∫⁻ y, ‖U1 y - V1 y‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ) with hI
  have fI : I ≠ ⊤ := by
    have h2 := hcor.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)] at h2
    have e : ((11 / 4 : ℝ≥0∞)).toReal = 11 / 4 := by rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    rw [e] at h2
    exact h2.ne
    exact hcor.aestronglyMeasurable
  have t2 : Tendsto (fun n => ht (t - sn n) (ww n) x) atTop (𝓝 0) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    simp only [sub_zero]
    have p1 : Tendsto (fun n => Rn n ^ (-(1 / 11) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp hRl
    have p2 : Tendsto (fun n => cH (t / 2) * (ENNReal.ofReal nu⁻¹ * I * ENNReal.ofReal (Rn n ^ (-(1 / 11) : ℝ)))) atTop (𝓝 0) := by
      have p3 := (ENNReal.continuous_ofReal.tendsto 0).comp p1
      rw [ENNReal.ofReal_zero] at p3
      have p4 := ENNReal.Tendsto.const_mul (a := cH (t / 2)) (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal nu⁻¹ * I) p3
        (Or.inr (by finiteness))) (Or.inr (cH_lt (half_pos h0)).ne)
      simpa using p4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [ev] with n hn'
    refine (ht_holder (mw n) (half_pos h0) hn' (by linarith [s0 n]) x).trans (le_of_eq ?_)
    rw [← corr_norm hcor.aestronglyMeasurable hn (hR n)]
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine t3.congr' ?_
  filter_upwards [ev] with n hn'
  have tp : 0 < t - sn n := by linarith
  have tl : t - sn n ≤ 1 := by linarith [s0 n]
  have i1 := (sg_scale hV hdom hn (hR n)).integrable tp tl x
  have i0 : Integrable fun y => hk (t - sn n) (x - y) • ((Rn n / nu) • U1 (Rn n • y)) := by
    have c0 : Continuous fun y : E3 => (Rn n / nu) • U1 (Rn n • y) := by
      have := hU.cont
      fun_prop
    refine ((integrable_hk tp x).mul_const (Rn n / nu * M)).mono' (((continuous_hk _).comp
      (by fun_prop : Continuous fun y : E3 => x - y)).smul c0).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have := hR n
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hk_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ Rn n / nu)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hU.le _) (by positivity)) (hk_nonneg _)
  rw [ht_kernel tp, ht_kernel tp, ht_kernel tp]
  have e : ∀ y, hk (t - sn n) (x - y) • ww n y = hk (t - sn n) (x - y) • ((Rn n / nu) • U1 (Rn n • y))
      - hk (t - sn n) (x - y) • ((Rn n / nu) • V1 (Rn n • y)) := fun y => by simp only [ww]; rw [smul_sub, smul_sub]
  simp only [e]
  rw [integral_sub i0 i1]; abel

end NoFeller.Ray
