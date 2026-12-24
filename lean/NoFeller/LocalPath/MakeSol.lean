-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DtoE
import Mathlib

@[expose] public section

/-!
# The solution near the center, from the path on the domain
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem shift_mp (ε t : ℝ) : MeasurePreserving (fun s : ℝ => s - ε) ((volume : Measure ℝ).restrict (Icc ε (ε + t))) ((volume : Measure ℝ).restrict (Icc 0 t)) := by
  have h1 := (measurePreserving_sub_right (volume : Measure ℝ) ε).restrict_preimage (s := Icc 0 t) measurableSet_Icc
  have h2 : (fun s : ℝ => s - ε) ⁻¹' Icc 0 t = Icc ε (ε + t) := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  rwa [h2] at h1

theorem ae_shift (ε : ℝ) {t : ℝ} {Q : ℝ → Prop} (h : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 t)), Q r) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc ε (ε + t))), Q (s - ε) := (shift_mp ε t).quasiMeasurePreserving.ae h

theorem lint_shift (ε t : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ s in Icc ε (ε + t), f (s - ε) = ∫⁻ r in Icc 0 t, f r :=
  (shift_mp ε t).lintegral_comp hf

theorem int_shift (ε : ℝ) (t : ℝ≥0) (f : ℝ≥0 → ℝ) : timeInt t f = ∫ s in ε..(ε + t), f (s - ε).toNNReal := by
  have h1 := intervalIntegral.integral_comp_sub_right (fun r : ℝ => f r.toNNReal) (a := ε) (b := ε + t) ε
  rw [h1, sub_self, add_sub_cancel_left, intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc]
  rfl

theorem onB_joint {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] {f : ℝ → E3 → F} (hf : Measurable (Function.uncurry f)) (ε : ℝ) :
    Measurable (Function.uncurry fun s x => onB (1 / 4) (f (s - ε)) x) := by
  have h1 : Measurable fun q : ℝ × E3 => f (q.1 - ε) q.2 := hf.comp ((measurable_fst.sub_const ε).prodMk measurable_snd)
  have h2 : MeasurableSet {q : ℝ × E3 | q.2 ∈ Metric.ball (0 : E3) (1 / 4)} := measurable_snd measurableSet_ball
  have h3 := h1.indicator h2
  convert h3 using 1
  funext q
  by_cases hq : q.2 ∈ Metric.ball (0 : E3) (1 / 4)
  · rw [indicator_of_mem (show q ∈ {q : ℝ × E3 | q.2 ∈ Metric.ball (0 : E3) (1 / 4)} from hq)]
    exact onB_in _ hq
  · rw [indicator_of_notMem (show q ∉ {q : ℝ × E3 | q.2 ∈ Metric.ball (0 : E3) (1 / 4)} from hq)]
    exact onB_out _ hq

variable {D : Dom} {h : D.H} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}

/-- The fields near the center that belong to a path. -/
structure Near (D : Dom) (u M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (ε : ℝ) (uL mL : ℝ → E3 → E3) (gL : ℝ → Fin 3 → E3 → E3) (pL : ℝ → E3 → ℝ) : Prop where
  u_ae : ∀ s, uL s =ᵐ[volume] onB (1 / 4) (u (s - ε).toNNReal).1
  m_ae : ∀ s, mL s =ᵐ[volume] onB (1 / 4) (M (s - ε).toNNReal).1
  g_ae : ∀ s j, gL s j =ᵐ[volume] onB (1 / 4) (D.wgrad (u (s - ε).toNNReal).1 j)
  p_eq : ∀ s, pL s = onB (1 / 4) (p (s - ε).toNNReal)
  u_zero : ∀ s x, 1 / 4 ≤ ‖x‖ → uL s x = 0

theorem lint_dom_norm (v : D.H) : ∫⁻ x, ‖v.1 x‖ₑ ^ 2 ∂D.vol = ‖v‖ₑ ^ 2 := (enorm_sq_L2 v.1).symm

theorem lint_near {v : E3 → E3} {w : E3 → E3} (hw : w =ᵐ[volume] onB (1 / 4) v) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x, ‖w x‖ₑ ^ n ≤ ∫⁻ x, ‖v x‖ₑ ^ n ∂D.vol := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (onB_lint (D := D) v hn)
  filter_upwards [hw] with x hx
  rw [hx]

/-- **The solution near the center.** -/
theorem PathD.near (P : PathD D h u M p) (h0 : u 0 = h) (hM : M 0 = 0) (ε : ℝ) :
    ∃ (uL mL : ℝ → E3 → E3) (gL : ℝ → Fin 3 → E3 → E3) (pL : ℝ → E3 → ℝ), Near D u M p ε uL mL gL pL ∧
      ∀ t : ℝ≥0, SolP ε (ε + t) uL mL gL pL := by
  obtain ⟨v, g, hv, hg, hvU, hgU⟩ := exists_versions P.U_meas
  obtain ⟨vM, -, hvM, -, hvMU, -⟩ := exists_versions (P.M_meas.comp measurable_real_toNNReal)
  have N : Near D u M p ε (fun s => onB (1 / 4) (v (s - ε))) (fun s => onB (1 / 4) (vM (s - ε))) (fun s j => onB (1 / 4) (g (s - ε) j))
      fun s => onB (1 / 4) (p (s - ε).toNNReal) :=
    ⟨fun s => onB_ae (hvU _), fun s => onB_ae (hvMU _), fun s j => onB_ae (hgU _ j), fun s => rfl, fun s x hx => onB_out _ (by simpa using hx)⟩
  refine ⟨_, _, _, _, N, fun t => ?_⟩
  have hpm : Measurable (Function.uncurry fun (r : ℝ) x => p r.toNNReal x) :=
    P.p_meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hle : ∀ s ∈ Icc ε (ε + (t : ℝ)), (s - ε).toNNReal ≤ t := fun s hs => Real.toNNReal_le_iff_le_coe.2 (by linarith [hs.2])
  have hgood := ae_shift ε (P.good t)
  obtain ⟨B, hB, hBu⟩ := P.u_bound t
  have := completeSpace_H D
  obtain ⟨B', hB', hBM⟩ := weakCurve_bounded P.M_cont (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))
  have mD : Measurable fun r : ℝ => D.dissip (u r.toNNReal) := (measurable_dissip D).comp P.U_meas
  have fn : ∀ {w : D.H} {B : ℝ}, 0 ≤ B → ‖w‖ ≤ B → ‖w‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) := fun hB hw => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hw 2)
  constructor
  case u_meas => exact onB_joint hv ε
  case m_meas => exact onB_joint hvM ε
  case g_meas => exact fun j => onB_joint (f := fun s => g s j) (hg j) ε
  case p_meas => exact onB_joint hpm ε
  case u_mem => exact fun s _ => (memLp_congr_ae (N.u_ae s)).2 (onB_memLp (by norm_num) (Lp.memLp _))
  case m_mem => exact fun s _ => (memLp_congr_ae (N.m_ae s)).2 (onB_memLp (by norm_num) (Lp.memLp _))
  case u_bd =>
    refine ⟨B ^ 2, fun s hs => (lint_near (D := D) (N.u_ae s) two_ne_zero).trans ?_⟩
    rw [lint_dom_norm]
    exact fn hB (hBu _ (hle s hs))
  case m_bd =>
    refine ⟨B' ^ 2, fun s hs => (lint_near (D := D) (N.m_ae s) two_ne_zero).trans ?_⟩
    rw [lint_dom_norm]
    exact fn hB' (hBM _ ⟨zero_le, hle s hs⟩)
  case slice =>
    filter_upwards [hgood] with s hs
    obtain ⟨G, hG, -⟩ := exists_weakGrad hs.2
    refine ⟨fld_of_dom _ hG (N.u_ae s) fun j => ?_, (lint_near (D := D) (N.u_ae s) (by norm_num)).trans_lt hs.1.four, onB_memLp (by norm_num) hs.1.press.mem⟩
    have := N.g_ae s j
    rwa [wgrad_eq hG] at this
  case g_fin =>
    have h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc ε (ε + (t : ℝ)))), ∑ j, ∫⁻ x, ‖onB (1 / 4) (g (s - ε) j) x‖ₑ ^ 2 ≤ D.dissip (u (s - ε).toNNReal) := by
      filter_upwards [hgood] with s hs
      obtain ⟨G, hG, hd⟩ := exists_weakGrad hs.2
      rw [hd]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := N.g_ae s j
      rw [wgrad_eq hG] at h2
      exact (lint_near (D := D) h2 two_ne_zero).trans (le_of_eq (enorm_sq_L2 (G j)).symm)
    refine (lintegral_mono_ae h1).trans_lt ?_
    rw [lint_shift ε t mD]
    exact P.diss t
  case four_fin =>
    have h1 : ∀ s, (∫⁻ x, ‖onB (1 / 4) (v (s - ε)) x‖ₑ ^ 4) ^ (1 / 2 : ℝ) ≤ x4 D (u (s - ε).toNNReal).1 := fun s =>
      ENNReal.rpow_le_rpow (lint_near (D := D) (N.u_ae s) (by norm_num)) (by norm_num)
    refine (lintegral_mono h1).trans_lt ?_
    rw [lint_shift ε t P.x4_meas]
    exact P.x4_fin t
  case p_fin =>
    have h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc ε (ε + (t : ℝ)))),
        (∫⁻ x, ‖onB (1 / 4) (p (s - ε).toNNReal) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 9 * x4 D (u (s - ε).toNNReal).1 := by
      filter_upwards [hgood] with s hs
      refine le_trans ?_ (press_le hs.1.press hs.1.four)
      rw [← sqrt_sq' (eLpNorm _ 2 D.vol), lint_sq hs.1.press.mem.aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow (onB_lint _ two_ne_zero) (by norm_num)
    refine (lintegral_mono_ae h1).trans_lt ?_
    have h2 := lint_shift ε t (P.x4_meas.const_mul 9)
    rw [h2, lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_lt_top (by norm_num) (P.x4_fin t)
  case m_zero =>
    intro φ hφ
    have h1 := pair_loc (D := D) (N.m_ae ε) hφ
    rw [← h1, sub_self, Real.toNNReal_zero, hM]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero E3 2 D.vol] with x hx
    have h2 : (((0 : D.H) : D.L2) : E3 → E3) x = 0 := by
      rw [show ((0 : D.H) : D.L2) = 0 from rfl, hx]
      rfl
    rw [h2]
    simp
  case eqn =>
    intro φ hφ s hs
    have hs0 : 0 ≤ s - ε := by linarith [hs.1]
    have h1 := P.all (s - ε).toNNReal (hφ.test (D := D))
    have e1 := pair_loc (D := D) (N.u_ae s) hφ
    have e2 := pair_loc (D := D) (N.m_ae s) hφ
    have e3 := pair_loc (D := D) (N.u_ae ε) hφ
    have h5 : (ε - ε).toNNReal = 0 := by simp
    rw [h5, h0] at e3
    rw [← e1, ← e2, ← e3]
    refine h1.trans ?_
    congr 2
    rw [int_shift ε, Real.coe_toNNReal _ hs0, add_sub_cancel]
    refine intervalIntegral.integral_congr_ae ?_
    have h2 := (ae_restrict_iff' measurableSet_Icc).1 hgood
    filter_upwards [h2] with r hr hrI
    rw [uIoc_of_le hs.1] at hrI
    have h3 := (hr ⟨hrI.1.le, hrI.2.trans hs.2⟩).1
    exact rhs_loc h3 (N.u_ae r) (Eventually.of_forall fun x => rfl) hφ

end NoFeller.Pth
