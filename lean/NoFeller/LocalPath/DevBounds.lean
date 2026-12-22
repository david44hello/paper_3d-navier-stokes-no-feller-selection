-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevFields
import Mathlib

@[expose] public section

/-!
# Bounds in time and the equation of the deviation
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {lam : ℝ} {Q : Profile lam} {ρ : ℝ} {ι : Type}

/-- The pairing of the background with a test, in time. -/
theorem V_pair (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {ε T : ℝ} (hεT : ε ≤ T) (hI : Icc ε T ⊆ Ioo 0 1) {φ : E3 → E3} (hφ : CTest φ) :
    ContinuousOn (fun s => ∫ x, (inner ℝ (F.V b s x) (φ x) : ℝ)) (Icc ε T) ∧
    IntervalIntegrable (fun s => ∫ x, (inner ℝ (dtV (F.V b) s x) (φ x) : ℝ)) volume ε T ∧
    ∀ s ∈ Icc ε T, ∫ x, (inner ℝ (F.V b s x) (φ x) : ℝ) = (∫ x, (inner ℝ (F.V b ε x) (φ x) : ℝ)) + ∫ r in ε..s, ∫ x, (inner ℝ (dtV (F.V b) r x) (φ x) : ℝ) := by
  have hJ := V_jt F hρ' hb
  have hM := hJ.movTest hI
  have hc : IntegrableOn φ (Metric.closedBall (0 : E3) (1 / 8)) := (hφ.1.1.continuous.integrable_of_hasCompactSupport hφ.1.2).integrableOn
  have e1 : ∀ s, ∫ x, (inner ℝ (F.V b s x) (φ x) : ℝ) = ∫ x, inner ℝ (φ x) (Function.uncurry (F.V b) (s, x)) := fun s =>
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  have e2 : ∀ s, ∫ x, (inner ℝ (dtV (F.V b) s x) (φ x) : ℝ) = ∫ x, inner ℝ (φ x) (fderiv ℝ (Function.uncurry (F.V b)) (s, x) (1, 0)) := fun s =>
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  simp only [e1, e2]
  have h1 := hM.contOn hc
  refine ⟨fun s hs => (hM.hasDeriv hc hs).continuousWithinAt, h1.intervalIntegrable_of_Icc hεT, fun s hs => ?_⟩
  have hsub : Icc ε s ⊆ Icc ε T := Icc_subset_Icc_right hs.2
  exact MovPair.ftc (fun q hq => (hM.hasDeriv hc (hsub hq)).mono hsub) (h1.mono hsub) (left_mem_Icc.2 hs.1)

/-- The constants of the class of paths. -/
theorem top_const (F : CutFamily Q D ρ) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (_h0 : 0 < lam) (_h8 : lam < 1 / 8) (Φ : Diffusion D ι) {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ T : ℝ}
    {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ} {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3}
    {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ} {Dm : ℝ → Fin 3 → E3 → E3}, Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm →
      ∀ t ∈ Icc (ε : ℝ) T, ∫⁻ s in Ioo (ε : ℝ) t, topS (fun x => uL s x - Vc F b s x) (fun x => pL s x - pV s x) ≤ ENNReal.ofReal (C * t ^ (1 / 4 : ℝ)) := by
  have hC := C_nonneg F
  obtain ⟨c1, hc1, k1⟩ := x4_short D |B| |B| (abs_nonneg _) (abs_nonneg _)
  obtain ⟨c2, hc2, k2⟩ := x4_short D (6 * F.C ^ 2) ((‖F.ψ‖ + F.C) ^ 2) (by positivity) (by positivity)
  obtain ⟨c3, hc3, k3⟩ := x4_short D (Raw.aW F B) (Raw.bW F B) (by rw [Raw.aW]; positivity) (by rw [Raw.bW]; positivity)
  refine ⟨9 * c1 + 9 * (c2 + √(6 * F.C)) + c3, by positivity, ?_⟩
  intro h0 h8 Φ b ε h a κ Λ T u M p N hρ' hb uL mL gL pL pV Dm R t ht
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 R.ε_pos
  have ht0 : 0 < t := hε.trans_le ht.1
  have ht1 : t ≤ 1 := ht.2.trans R.T_lt.le
  have hsub : Ioo (ε : ℝ) t ⊆ Ioo ε T := Ioo_subset_Ioo_right ht.2
  have hin : ∀ s ∈ Ioo (ε : ℝ) t, s ∈ Icc (ε : ℝ) T := fun s hs => Ioo_subset_Icc_self (hsub hs)
  have j1 := k1 _ R.UD_meas ε t hε ht.1 ht1 (fun s hs => R.u_sq (hin s hs)) ((lintegral_mono_set hsub).trans R.u_dis)
  have j2 := k2 _ (VH'_meas F hb) ε t hε ht.1 ht1 (fun s hs => Raw.V_sq F hb (R.time (hin s hs))) (Raw.V_dis F hρ' hb hε.le ht.1 ht1)
  have j3 := k3 _ R.WD_meas ε t hε ht.1 ht1 (fun s hs => R.w_sq (hin s hs)) ((lintegral_mono_set hsub).trans R.w_dis)
  have j4 := defect_time1 F h0 h8 hb hε ht.1 ht1
  have mU : Measurable fun s => 9 * x4 D (Raw.UD ε u s).1 := (x4_curve R.UD_meas).const_mul 9
  have mV : Measurable fun s => x4 D (VH' F b s).1 := x4_curve (VH'_meas F hb)
  have mW : Measurable fun s => x4 D (Raw.WD F b ε u s).1 := x4_curve R.WD_meas
  have h9 : ENNReal.ofReal 9 = 9 := by norm_num
  have ht4 : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
  calc ∫⁻ s in Ioo (ε : ℝ) t, topS (fun x => uL s x - Vc F b s x) (fun x => pL s x - pV s x)
      ≤ ∫⁻ s in Ioo (ε : ℝ) t, (9 * x4 D (Raw.UD ε u s).1 + 9 * (x4 D (VH' F b s).1 + ∑ j, ‖F.defect b s j‖ₑ) + x4 D (Raw.WD F b ε u s).1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub R.slices] with s hs using hs.2.1
    _ = 9 * (∫⁻ s in Ioo (ε : ℝ) t, x4 D (Raw.UD ε u s).1) + 9 * ((∫⁻ s in Ioo (ε : ℝ) t, x4 D (VH' F b s).1) + ∫⁻ s in Ioo (ε : ℝ) t, ∑ j, ‖F.defect b s j‖ₑ)
          + ∫⁻ s in Ioo (ε : ℝ) t, x4 D (Raw.WD F b ε u s).1 := by
        rw [lintegral_add_right _ mW, lintegral_add_left mU, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num), lintegral_add_left mV]
    _ ≤ 9 * ENNReal.ofReal (c1 * t ^ (1 / 4 : ℝ)) + 9 * (ENNReal.ofReal (c2 * t ^ (1 / 4 : ℝ)) + ENNReal.ofReal (√(6 * F.C) * t ^ (1 / 4 : ℝ)))
          + ENNReal.ofReal (c3 * t ^ (1 / 4 : ℝ)) :=
        add_le_add (add_le_add (mul_le_mul_right j1 _) (mul_le_mul_right (add_le_add j2 j4) _)) j3
    _ = _ := by
        rw [← h9, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

namespace Raw

variable {F : CutFamily Q D ρ} {Φ : Diffusion D ι} {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ}
    {Dm : ℝ → Fin 3 → E3 → E3} (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm)

include R in
theorem D_time (h0 : 0 < lam) (h8 : lam < 1 / 8) {t : ℝ} (ht : t ∈ Icc (ε : ℝ) T) :
    ∫⁻ s in Ioo (ε : ℝ) t, ∑ j, ∫⁻ x, ‖Dm s j x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * F.C * t ^ (1 / 2 + 4 * lam)) := by
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 R.ε_pos
  refine le_trans (lintegral_mono_ae ?_) (defect_time F h0 h8 hb hε ht.1 (ht.2.trans R.T_lt.le))
  have hsub : Ioo (ε : ℝ) t ⊆ Ioo 0 1 := fun s hs => R.time ⟨hs.1.le, hs.2.le.trans ht.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub R.link] with s hs
  refine Finset.sum_le_sum fun j _ => ?_
  rw [enorm_sq_L2]
  exact lint_near (D := D) (hs.1 j) two_ne_zero

include R in
theorem u_pair {φ : E3 → E3} (hφ : CTest φ) (s : ℝ) : ∫ x, (inner ℝ (uL s x) (φ x) : ℝ) = D.pair (u (s - ε).toNNReal) (D.ext φ) :=
  (pair_loc (D := D) (R.near.u_ae s) hφ).symm

/-- The integrand splits. -/
theorem w_split {f V : E3 → E3} (hf : MemLp f 2 (volume : Measure E3)) (hV : MemLp V 2 (volume : Measure E3)) {φ : E3 → E3} (hφ : CTest φ) :
    ∫ x, (inner ℝ (f x - V x) (φ x) : ℝ) = (∫ x, (inner ℝ (f x) (φ x) : ℝ)) - ∫ x, (inner ℝ (V x) (φ x) : ℝ) := by
  simp only [inner_sub_left]
  exact integral_sub (integrable_inner_test' hf hφ.1.1.continuous hφ.1.2) (integrable_inner_test' hV hφ.1.1.continuous hφ.1.2)

include R in
theorem w_eqn {φ : E3 → E3} (hφ : CTest φ) {s : ℝ} (hs : s ∈ Icc (ε : ℝ) T) : ∫ x, (inner ℝ (uL s x - Vc F b s x) (φ x) : ℝ)
    = (∫ x, (inner ℝ (uL ε x - Vc F b ε x) (φ x) : ℝ))
      + (∫ r in (ε : ℝ)..s, fluxT (Vc F b r) (fun x => uL r x - Vc F b r x) (Dm r) (fun x => pL r x - pV r x) φ) + ∫ x, (inner ℝ (mL s x) (φ x) : ℝ) := by
  have S := R.solT R.ε_le
  have hI : Icc (ε : ℝ) T ⊆ Ioo 0 1 := fun s hs => R.time hs
  have hεI : (ε : ℝ) ∈ Icc (ε : ℝ) T := left_mem_Icc.2 R.ε_le
  obtain ⟨-, i1, e1⟩ := V_pair F hρ' hb R.ε_le hI hφ
  have hVe : ∀ s ∈ Icc (ε : ℝ) T, Vc F b s = F.V b s := fun s hs => Vc_eq F b (Ioo_subset_Ioc_self (hI hs))
  have mV : ∀ s ∈ Icc (ε : ℝ) T, MemLp (Vc F b s) 2 (volume : Measure E3) := fun s hs => by
    rw [hVe s hs]
    exact (V_bgf F hρ' hb (Ioo_subset_Ioc_self (hI hs))).fld.mem
  have e2 := S.eqn φ hφ s hs
  rw [w_split (S.u_mem s hs) (mV s hs) hφ, w_split (S.u_mem ε hεI) (mV ε hεI) hφ, hVe s hs, hVe ε hεI, e1 s hs, e2]
  have i2 : IntervalIntegrable (fun r => driftP (uL r) (pL r) φ) volume ε T := by
    refine (S.heatL_int R.ε_le hφ.1 (hφ.2.trans Metric.ball_subset_closedBall)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 S.drift_heat] with r hr hrI
    rw [uIoc_of_le R.ε_le] at hrI
    exact (hr (Ioc_subset_Icc_self hrI) φ hφ.1).symm
  have hsub : uIcc (ε : ℝ) s ⊆ uIcc (ε : ℝ) T := by
    rw [uIcc_of_le hs.1, uIcc_of_le R.ε_le]
    exact Icc_subset_Icc_right hs.2
  have e3 : ∫ r in (ε : ℝ)..s, fluxT (Vc F b r) (fun x => uL r x - Vc F b r x) (Dm r) (fun x => pL r x - pV r x) φ
      = (∫ r in (ε : ℝ)..s, driftP (uL r) (pL r) φ) - ∫ r in (ε : ℝ)..s, ∫ x, (inner ℝ (dtV (F.V b) r x) (φ x) : ℝ) := by
    rw [← intervalIntegral.integral_sub (i2.mono_set hsub) (i1.mono_set hsub)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 S.slice, (ae_restrict_iff' measurableSet_Ioo).1 R.bg.beq] with r h1 h2 hrI
    rw [uIoc_of_le hs.1] at hrI
    have hr : r ∈ Icc (ε : ℝ) T := ⟨hrI.1.le, hrI.2.trans hs.2⟩
    rw [hVe r hr]
    exact fluxT_dev (R.bg.bgf r (hI hr)) (h2 (hI hr)) (h1 hr).1.mem (h1 hr).2.2 hφ
  rw [e3]
  ring

include R in
theorem w_cont {φ : E3 → E3} (hφ : CTest φ) : ContinuousOn (fun s => ∫ x, (inner ℝ (uL s x - Vc F b s x) (φ x) : ℝ)) (Icc (ε : ℝ) T) := by
  have S := R.solT R.ε_le
  have hI : Icc (ε : ℝ) T ⊆ Ioo 0 1 := fun s hs => R.time hs
  have h1 := (V_pair F hρ' hb R.ε_le hI hφ).1
  have h2 : Continuous fun s : ℝ => D.pair (u (s - ε).toNNReal) (D.ext φ) :=
    (weak_pair R.pd.weakCont (hφ.test (D := D))).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  refine (h2.continuousOn.sub h1).congr fun s hs => ?_
  have hVe := Vc_eq F b (Ioo_subset_Ioc_self (hI hs))
  rw [hVe, w_split (S.u_mem s hs) (V_bgf F hρ' hb (Ioo_subset_Ioc_self (hI hs))).fld.mem hφ, R.u_pair hφ]
  rfl

include R in
theorem m_bound {φ : E3 → E3} (hφ : CTest φ) {s : ℝ} (hs : s ∈ Icc (ε : ℝ) T) (hκ : 0 ≤ 1 / 2 + 2 * a + κ) :
    |∫ x, (inner ℝ (mL s x) (φ x) : ℝ)| ≤ s ^ ((1 / 2 + 2 * a + κ) / 2) * √(∫ x, ‖φ x‖ ^ 2) := by
  have S := R.solT R.ε_le
  have hs0 : 0 < s := (R.time hs).1
  have hse : 0 ≤ s - ε := by linarith [hs.1]
  have hsε : s - ε ≤ s := by linarith [NNReal.coe_nonneg ε]
  have h1 := R.path.M_small (s - ε).toNNReal (by rw [Real.coe_toNNReal _ hse]; linarith [hs.2])
  rw [Real.coe_toNNReal _ hse] at h1
  have h2 : ‖M (s - ε).toNNReal‖ ≤ s ^ ((1 / 2 + 2 * a + κ) / 2) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hs0.le _) two_ne_zero).1 (h1.trans ?_)
    rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
    refine (Real.rpow_le_rpow hse hsε hκ).trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have h3 : MemLp φ 2 (volume : Measure E3) := cont_mem hφ.1.1.continuous hφ.1.2
  have hm := S.m_mem s hs
  refine (pair_l2 hm h3).trans ?_
  have e1 : (eLpNorm φ 2 volume).toReal = √(∫ x, ‖φ x‖ ^ 2) := by rw [← norm_toLp_sqrt h3, Lp.norm_toLp]
  rw [e1]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) (Real.sqrt_nonneg _)
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
  rw [ofReal_norm, ← sqrt_sq' (eLpNorm (mL s) 2 volume), lint_sq hm.aestronglyMeasurable, ← sqrt_sq' ‖M (s - ε).toNNReal‖ₑ, ← lint_dom_norm]
  exact ENNReal.rpow_le_rpow (lint_near (D := D) (R.near.m_ae s) two_ne_zero) (by norm_num)

end Raw

end NoFeller.Pth
