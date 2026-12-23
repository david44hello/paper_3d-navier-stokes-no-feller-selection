-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RemCore
public import NoFeller.RayExists.RemFour
public import NoFeller.RayExists.AtTime
import Mathlib

@[expose] public section

/-!
# From the similarity variables to the physical field
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The physical field at a positive time. -/
noncomputable def pf (nu : ℝ) (Us : ℝ → E3 → E3) (p : ℝ × E3) : E3 := (√(nu * p.1))⁻¹ • Us (Real.log p.1) (√(nu / p.1) • p.2)

/-- The physical field on `(0, 1)`. -/
noncomputable def vsf (nu : ℝ) (Us : ℝ → E3 → E3) (t : ℝ) (x : E3) : E3 := (Ioo (0 : ℝ) 1).indicator (fun t => pf nu Us (t, x)) t

variable {nu per MM : ℝ} {Us : ℝ → E3 → E3}

theorem vsf_of_mem {t : ℝ} (ht0 : t ∈ Ioo (0 : ℝ) 1) (x : E3) : vsf nu Us t x = pf nu Us (t, x) := indicator_of_mem ht0 _

theorem vsf_coord (t : ℝ) (x : E3) (i : Fin 3) : vsf nu Us t x i = phys nu (fun i tau y => Us tau y i) i t x := by
  by_cases h : t ∈ Ioo (0 : ℝ) 1
  · rw [vsf, phys, indicator_of_mem h, indicator_of_mem h, pf, PiLp.smul_apply, smul_eq_mul]
  · rw [vsf, phys, indicator_of_notMem h, indicator_of_notMem h]; rfl

theorem cont_pf (hn : 0 < nu) (hs : ContDiff ℝ ∞ (Function.uncurry Us)) : ContinuousOn (pf nu Us) (Ioo 0 1 ×ˢ univ) := by
  have c0 : ContinuousOn (fun p : ℝ × E3 => p.1) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)) := continuous_fst.continuousOn
  have ne : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3), p.1 ≠ 0 := fun p hp => hp.1.1.ne'
  have c1 : ContinuousOn (fun p : ℝ × E3 => (√(nu * p.1))⁻¹) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul c0)).inv₀ fun p hp =>
      (Real.sqrt_pos.2 (mul_pos hn hp.1.1)).ne'
  have c2 : ContinuousOn (fun p : ℝ × E3 => √(nu / p.1)) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div c0 ne)
  have c3 : ContinuousOn (fun p : ℝ × E3 => (Real.log p.1, √(nu / p.1) • p.2)) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)) :=
    (c0.log ne).prodMk (c2.smul continuous_snd.continuousOn)
  exact c1.smul (hs.continuous.comp_continuousOn c3)

/-- **The physical field is a mild solution** on `(s₀, 1)` for every positive `s₀`. -/
theorem mild_vsf (hn : 0 < nu) (hP : 0 < per) (hs : ContDiff ℝ ∞ (Function.uncurry Us))
    (hw : SimWeak nu per MM fun i tau y => Us tau y i) {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1) :
    ∃ M, 0 ≤ M ∧ Mild KO s0 1 M (vsf nu Us) := by
  have hM : 0 ≤ MM := (abs_nonneg _).trans (hw.bd 0 0 0)
  set M1 := (√(nu * (s0 / 2)))⁻¹ * MM with hM1
  have hb : ∀ i, ∀ t ∈ Ioo (s0 / 2) 1, ∀ x, |phys nu (fun i tau y => Us tau y i) i t x| ≤ M1 := by
    intro i t ht x
    have t0 : 0 < t := by linarith [ht.1]
    rw [phys, indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨t0, ht.2⟩), abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (hw.bd _ _ _) (abs_nonneg _) (by positivity)
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.1.le hn.le))
  obtain ⟨s1, hs1, hs2, -, vv, hv, hae⟩ := (hw.physWeak hn hP).exists_rep (s0 := s0 / 2) (by linarith) (by linarith)
    (by positivity : 0 ≤ M1) hb (del := s0 / 2) (by linarith)
  have hs0 : s1 < s0 := by linarith
  have s10 : 0 < s1 := by linarith
  have oS : IsOpen (Ioo s1 1 ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  have sub : Ioo s1 1 ×ˢ (univ : Set E3) ⊆ Ioo 0 1 ×ˢ univ := prod_mono (Ioo_subset_Ioo_left s10.le) subset_rfl
  have c1 : ContinuousOn (Function.uncurry (vsf nu Us)) (Ioo s1 1 ×ˢ univ) :=
    ((cont_pf hn hs).mono sub).congr fun p hp => vsf_of_mem (sub hp).1 p.2
  have eq := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ).prod (volume : Measure E3))
    (f := Function.uncurry (vsf nu Us)) (g := Function.uncurry vv) ((ae_restrict_iff' oS.measurableSet).2 (by
      filter_upwards [hae] with p hp hpS
      ext i
      change vsf nu Us p.1 p.2 i = vv p.1 p.2 i
      rw [vsf_coord, hp hpS.1 i])) oS c1 hv.cont
  have e : ∀ t ∈ Ioo s1 1, vsf nu Us t = vv t := fun t ht => funext fun x => eq (show (t, x) ∈ Ioo s1 1 ×ˢ univ from ⟨ht, mem_univ _⟩)
  refine ⟨3 * M1, by positivity, sm_strip (cont_pf hn hs), c1.mono (prod_mono (Ioo_subset_Ioo_left hs0.le) subset_rfl), ?_, ?_⟩
  · intro t ht x
    have ht' : t ∈ Ioo s1 1 := ⟨hs0.trans ht.1, ht.2⟩
    rw [e t ht']; exact hv.le t ht' x
  · intro s t h2 h3 h4 x
    have hs' : s ∈ Ioo s1 1 := ⟨hs0.trans h2, h3.trans h4⟩
    have ht' : t ∈ Ioo s1 1 := ⟨hs'.1.trans h3, h4⟩
    rw [e t ht', e s hs', hv.eq s t hs'.1 h3 h4 x]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
    have hr : t - p.1 ∈ Ioo s1 1 := ⟨by linarith [hp.1.2, hs'.1], by linarith [hp.1.1]⟩
    simp only
    rw [e _ hr]

/-- Discrete scaling. -/
theorem pf_scale (hP : ∀ tau, Us (tau + per) = Us tau) (m : ℕ) {t : ℝ} (ht : 0 < t) (x : E3) :
    pf nu Us (t, x) = Real.exp (m * per / 2) • pf nu Us (t * Real.exp (m * per), Real.exp (m * per / 2) • x) := by
  have hPm : ∀ (m : ℕ) tau, Us (tau + m * per) = Us tau := by
    intro m
    induction m with
    | zero => intro tau; simp
    | succ m ih => intro tau; rw [← ih tau, ← hP (tau + m * per)]; congr 1; push_cast; ring
  set R := Real.exp (m * per / 2) with hR
  have R0 : 0 < R := Real.exp_pos _
  have e1 : Real.exp (m * per) = R ^ 2 := by rw [hR, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.log (t * R ^ 2) = Real.log t + m * per := by
    rw [← e1, Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]
  have e3 : √(nu * (t * R ^ 2)) = √(nu * t) * R := by rw [← mul_assoc, Real.sqrt_mul' _ (sq_nonneg R), Real.sqrt_sq R0.le]
  have e4 : √(nu / (t * R ^ 2)) = √(nu / t) * R⁻¹ := by
    rw [← div_div, div_eq_mul_inv (nu / t), Real.sqrt_mul' _ (by positivity), Real.sqrt_inv, Real.sqrt_sq R0.le]
  simp only [pf]
  rw [e1, e2, hPm, e3, e4, smul_smul, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ R0.ne', mul_one]
  congr 1
  rw [mul_comm R, mul_assoc, inv_mul_cancel₀ R0.ne', mul_one]

/-- **The rate in `L⁴`** at the time zero. -/
theorem four_vsf (hn : 0 < nu) (hP : 0 < per) (hP1 : per ≤ 1) (hs : ContDiff ℝ ∞ (Function.uncurry Us))
    (hper : ∀ tau, Us (tau + per) = Us tau) (hw : SimWeak nu per MM fun i tau y => Us tau y i) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, fourN (fun x => ‖vsf nu Us t x‖ₑ) ^ 2 ≤ B * ENNReal.ofReal (√t)⁻¹ := by
  have a0 : 0 < Real.exp (-3) := Real.exp_pos _
  have a1 : Real.exp (-2) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have a2 : Real.exp (-3) < Real.exp (-2) := Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨M, hM, hm⟩ := mild_vsf hn hP hs hw a0 (a2.trans a1)
  have h4 := four_of_ae (hw.physWeak hn hP) (vv := vsf nu Us) (a := Real.exp (-3)) (ae_of_all _ fun p _ i => vsf_coord p.1 p.2 i)
  obtain ⟨B4, hB, hB4⟩ := exists_four ker_KO hM hm h4 a2 a1.le (by linarith)
  refine ⟨B4 ^ 2, by finiteness, fun t ht => ?_⟩
  -- a time in the window
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, -2 < Real.log t + m * per ∧ Real.log t + m * per < 0 := by
    have hl : Real.log t < 0 := Real.log_neg ht.1 ht.2
    rcases lt_or_ge (-2) (Real.log t) with h | h
    · exact ⟨0, by simpa using h, by simpa using hl⟩
    refine ⟨⌊(-1 - Real.log t) / per⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one ((-1 - Real.log t) / per)
      rw [div_lt_iff₀ hP] at this
      linarith
    · have := Nat.floor_le (show 0 ≤ (-1 - Real.log t) / per from div_nonneg (by linarith) hP.le)
      rw [le_div_iff₀ hP] at this
      linarith
  set R := Real.exp (m * per / 2) with hR
  have R0 : 0 < R := Real.exp_pos _
  have R1 : 1 ≤ R := Real.one_le_exp (by positivity)
  set t' := t * Real.exp (m * per) with ht'
  have e1 : t' = Real.exp (Real.log t + m * per) := by rw [Real.exp_add, Real.exp_log ht.1]
  have tI : t' ∈ Ioo (Real.exp (-2)) 1 := by
    rw [e1]; exact ⟨Real.exp_lt_exp.2 hm1, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hm2⟩
  have tI0 : t' ∈ Ioo (0 : ℝ) 1 := ⟨(Real.exp_pos _).trans tI.1, tI.2⟩
  have e2 : ∀ x, vsf nu Us t x = R • vsf nu Us t' (R • x) := fun x => by
    rw [vsf_of_mem ht, vsf_of_mem tI0]; exact pf_scale hper m ht.1 x
  have cw : Continuous (vsf nu Us t') := (hm.slice ⟨a2.trans tI.1, tI.2⟩).cont
  have i1 : ∫⁻ x, ‖vsf nu Us t x‖ₑ ^ (4 : ℝ) ≤ ENNReal.ofReal R * B4 ^ (4 : ℝ) := by
    have h5 := hB4 t' tI
    rw [lpN_le_iff (by norm_num)] at h5
    have mw : Measurable fun x => ‖vsf nu Us t' x‖ₑ ^ (4 : ℝ) := cw.enorm.measurable.pow_const _
    calc _ = ∫⁻ x, ENNReal.ofReal R ^ (4 : ℝ) * (fun y => ‖vsf nu Us t' y‖ₑ ^ (4 : ℝ)) (R • x) := by
          refine lintegral_congr fun x => ?_
          rw [e2 x, enorm_smul, Real.enorm_of_nonneg R0.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      _ = ENNReal.ofReal R ^ (4 : ℝ) * (ENNReal.ofReal ((R ^ 3)⁻¹) * ∫⁻ x, ‖vsf nu Us t' x‖ₑ ^ (4 : ℝ)) := by
          rw [lintegral_const_mul' _ _ (by finiteness), lintegral_comp_smul3 mw R0]
      _ = ENNReal.ofReal R * ∫⁻ x, ‖vsf nu Us t' x‖ₑ ^ (4 : ℝ) := by
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos R0, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp
      _ ≤ _ := by gcongr
  have R2 : R ≤ (√t)⁻¹ := by
    rw [le_inv_comm₀ R0 (Real.sqrt_pos.2 ht.1), Real.sqrt_le_left (by positivity), inv_pow, le_inv_comm₀ ht.1 (by positivity)]
    have : R ^ 2 = Real.exp (m * per) := by rw [hR, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, le_inv_comm₀ (Real.exp_pos _) ht.1, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact tI.2.le
  have R3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal R1
  calc _ = (∫⁻ x, ‖vsf nu Us t x‖ₑ ^ (4 : ℝ)) ^ (1 / 2 : ℝ) := by
        simp only [lpN]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ (ENNReal.ofReal R * B4 ^ (4 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal R ^ (1 / 2 : ℝ) * B4 ^ 2 := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num
    _ ≤ ENNReal.ofReal R * B4 ^ 2 := by
        gcongr
        exact (ENNReal.rpow_le_rpow_of_exponent_le R3 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (le_of_eq (ENNReal.rpow_one _))
    _ ≤ _ := by rw [mul_comm]; gcongr

end NoFeller.Ray
