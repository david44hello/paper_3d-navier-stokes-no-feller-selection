-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevBounds
import Mathlib

@[expose] public section

/-!
# The energy inequality of the deviation of a path, with its error terms
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {lam : ℝ} {Q : Profile lam} {ρ : ℝ} {ι : Type}

/-- The localized energy of a sum. -/
theorem en_add {k : ℕ} {u V : E3 → E3} (hu : MemLp u 2 (volume : Measure E3)) (hV : MemLp V 2 (volume : Measure E3)) {C : ℝ} (hC : 0 ≤ C)
    (h : mss (rad k) V ≤ ENNReal.ofReal C) : enW k u ≤ 2 * enW k (fun x => u x - V x) + C := by
  have hr := rad_pos k
  have hi : ∀ {f : E3 → E3}, MemLp f 2 (volume : Measure E3) → Integrable fun x => cutR (rad k) x * (‖f x‖ ^ 2 / 2) := fun {f} hf => by
    refine ((int_inner (cs_smul hf (rad_wt k).smooth.continuous (rad_wt k).compact) hf).const_mul (1 / 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    ring
  have h1 : enW k V ≤ C / 2 := by
    refine real_le_of_lint (fun x => mul_nonneg (cutR_nonneg _ _) (by positivity)) (by positivity) ?_
    calc ∫⁻ x, ENNReal.ofReal (cutR (rad k) x * (‖V x‖ ^ 2 / 2)) ≤ ∫⁻ x in Metric.ball (0 : E3) (rad k), ENNReal.ofReal (1 / 2) * ‖V x‖ₑ ^ 2 := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.ball (0 : E3) (rad k)
          · rw [indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_right (cutR_le_one (rad k) x) (show 0 ≤ ‖V x‖ ^ 2 / 2 by positivity)
            linarith
          · rw [indicator_of_notMem hx, cutR_zero hr (by simpa using hx)]
            simp
      _ = ENNReal.ofReal (1 / 2) * mss (rad k) V := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine (mul_le_mul_right h _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have h2 : enW k u ≤ 2 * enW k (fun x => u x - V x) + 2 * enW k V := by
    have j1 : Integrable fun x => 2 * (cutR (rad k) x * (‖u x - V x‖ ^ 2 / 2)) := (hi (hu.sub hV)).const_mul 2
    have j2 : Integrable fun x => 2 * (cutR (rad k) x * (‖V x‖ ^ 2 / 2)) := (hi hV).const_mul 2
    rw [enW, enW, enW, ← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
    refine integral_mono (hi hu) (j1.add j2) fun x => ?_
    have h3 : ‖u x‖ ^ 2 ≤ 2 * ‖u x - V x‖ ^ 2 + 2 * ‖V x‖ ^ 2 := by
      have h4 : ‖u x‖ ≤ ‖u x - V x‖ + ‖V x‖ := by
        have := norm_add_le (u x - V x) (V x)
        rwa [sub_add_cancel] at this
      nlinarith [norm_nonneg (u x), sq_nonneg (‖u x - V x‖ - ‖V x‖)]
    have h5 := mul_le_mul_of_nonneg_left h3 (cutR_nonneg (rad k) x)
    simp only [Pi.add_apply]
    linarith
  linarith

namespace Raw

variable {F : CutFamily Q D ρ} {Φ : Diffusion D ι} {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ}
    {Dm : ℝ → Fin 3 → E3 → E3} (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm)

theorem coe_time (_ : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm) {t : ℝ} (ht : t ∈ Icc (ε : ℝ) T) : (((t - ε).toNNReal : ℝ≥0) : ℝ) = t - ε ∧ (((t - ε).toNNReal : ℝ≥0) : ℝ) ≤ T :=
  ⟨Real.coe_toNNReal _ (by linarith [ht.1]), by
    rw [Real.coe_toNNReal _ (by linarith [ht.1])]
    linarith [ht.2, NNReal.coe_nonneg ε]⟩

include R in
/-- The correction term. -/
theorem G_time [Countable ι] (hκ : 0 ≤ 1 / 2 + 2 * a + κ) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (ε : ℝ) T) :
    IntervalIntegrable (fun s => Gk Φ k (UD ε u s)) volume ε t ∧ ∫ s in (ε : ℝ)..t, Gk Φ k (UD ε u s) ≤ t ^ (1 / 2 + 2 * a + κ) := by
  obtain ⟨e1, e2⟩ := R.coe_time ht
  have ht0 : 0 < t := (R.time ht).1
  have h1 := R.path.cov_small (t - ε).toNNReal e2
  rw [e1] at h1
  have mG : Measurable fun r : ℝ => ‖Φ.G (u r.toNNReal)‖ₑ ^ 2 := (measurable_normG Φ).comp R.pd.U_meas
  have h2 := lint_shift ε (t - ε) mG
  rw [add_sub_cancel] at h2
  have h3 : ∫⁻ s in Icc (ε : ℝ) t, ‖Gk Φ k (UD ε u s)‖ₑ ≤ ENNReal.ofReal (t ^ (1 / 2 + 2 * a + κ)) := by
    refine (lintegral_mono fun s => Gk_enorm Φ k _).trans (h2.le.trans ?_)
    rw [timeLInt, e1] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [NNReal.coe_nonneg ε]) hκ))
  have hm : Measurable fun s => Gk Φ k (UD ε u s) := (Gk_meas Φ k).comp R.UD_meas
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact ⟨hm.aestronglyMeasurable, h3.trans_lt ENNReal.ofReal_lt_top⟩
  · exact (abs_le.1 (abs_int_le ht.1 _ (Real.rpow_nonneg ht0.le _) ((lintegral_mono_set Ioo_subset_Icc_self).trans h3))).2

/-- The error terms. -/
noncomputable def Er (_ : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm) (k : ℕ) (t : ℝ) : ℝ :=
  (∫ s in (ε : ℝ)..t, Gk Φ k (UD ε u s)) - F.crossNoise b ε M k (t - ε).toNNReal

theorem Er_small [Countable ι] (ha : 0 ≤ a) (hκ : 0 < κ) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (ε : ℝ) T) (hk : t ≤ rad k ^ 2) :
    R.Er k t ≤ 2 * rad k ^ (2 * (1 / 2 + 2 * a) + κ) := by
  obtain ⟨e1, e2⟩ := R.coe_time ht
  have ht0 : 0 < t := (R.time ht).1
  have hr := rad_pos k
  have h1 := (R.G_time (by linarith) k ht).2
  have h2 := R.path.cross_small k (t - ε).toNNReal e2 (by rw [e1]; linarith [NNReal.coe_nonneg ε]) (by rw [e1]; linarith [(R.time ht).2])
  have h3 : t ^ (1 / 2 + 2 * a + κ) ≤ rad k ^ (2 * (1 / 2 + 2 * a) + κ) := by
    calc t ^ (1 / 2 + 2 * a + κ) ≤ (rad k ^ 2) ^ (1 / 2 + 2 * a + κ) := Real.rpow_le_rpow ht0.le hk (by linarith)
      _ = rad k ^ (2 * (1 / 2 + 2 * a + κ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr ((rad_le k).trans (by norm_num)) (by linarith)
  have h4 := (abs_le.1 h2).1
  rw [Er]
  linarith

include R in
/-- The localized flux and dissipation are integrable in time. -/
theorem dev_int (k : ℕ) : IntervalIntegrable (fun s => diW k fun j x => gL s j x - gVm F b s j x) volume ε T ∧
    IntervalIntegrable (fun s => fluxA (cutR (rad k)) (Vc F b s) (fun x => uL s x - Vc F b s x) (fun j x => gL s j x - gVm F b s j x) (Dm s)
      fun x => pL s x - pV s x) volume ε T := by
  have S := R.solT R.ε_le
  have hI : Icc (ε : ℝ) T ⊆ Ioo 0 1 := fun s hs => R.time hs
  have hu : uIoc (ε : ℝ) T ⊆ Icc ε T := by
    rw [uIoc_of_le R.ε_le]
    exact Ioc_subset_Icc_self
  constructor
  · refine (S.disW_int R.ε_le (rad_wt k) R.bg hI).congr fun s hs => ?_
    simp only [diW, gVm_eq F b (hI (hu hs))]
  · refine (S.energy_w R.ε_le (rad_wt k) R.bg hI).1.congr fun s hs => ?_
    simp only [gVm_eq F b (hI (hu hs)), Vc_eq F b (Ioo_subset_Ioc_self (hI (hu hs)))]

/-- **The energy inequality with its error terms.** -/
theorem dev_energy [Countable ι] (hκ : 0 ≤ 1 / 2 + 2 * a + κ) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (ε : ℝ) T) :
    enW k (fun x => uL t x - Vc F b t x) + (∫ s in (ε : ℝ)..t, diW k fun j x => gL s j x - gVm F b s j x)
      ≤ enW k (fun x => uL ε x - Vc F b ε x)
        + (∫ s in (ε : ℝ)..t, fluxA (cutR (rad k)) (Vc F b s) (fun x => uL s x - Vc F b s x) (fun j x => gL s j x - gVm F b s j x) (Dm s)
            fun x => pL s x - pV s x) + N k (t - ε).toNNReal + R.Er k t := by
  obtain ⟨e1, e2⟩ := R.coe_time ht
  have S := R.solT ht.1
  have hI : Icc (ε : ℝ) t ⊆ Ioo 0 1 := fun s hs => R.time ⟨hs.1, hs.2.trans ht.2⟩
  have hεt : (ε : ℝ) + ((t - ε).toNNReal : ℝ) = t := R.end_eq ht.1
  have h1 := energy_near (R.path.energy k (t - ε).toNNReal) R.near
  rw [hεt, R.path.N_zero k, sub_zero] at h1
  have h2 := (S.energy_w ht.1 (rad_wt k) R.bg hI).2 (fun s => Gk Φ k (UD ε u s)) (N k (t - ε).toNNReal) (R.G_time hκ k ht).1 h1
  have h3 := cross_near F hb ε (t - ε).toNNReal R.ε_pos (by rw [hεt]; exact (R.time ht).2) k R.near
  rw [hεt] at h3
  have hu : uIcc (ε : ℝ) t ⊆ Icc ε t := by rw [uIcc_of_le ht.1]
  have e3 : ∫ s in (ε : ℝ)..t, diW k (fun j x => gL s j x - gVm F b s j x) = ∫ s in (ε : ℝ)..t, ∫ x, cutR (rad k) x * ∑ j, ‖gL s j x - pdv (F.V b s) j x‖ ^ 2 :=
    intervalIntegral.integral_congr fun s hs => by simp only [diW, gVm_eq F b (hI (hu hs))]
  have e4 : ∫ s in (ε : ℝ)..t, fluxA (cutR (rad k)) (Vc F b s) (fun x => uL s x - Vc F b s x) (fun j x => gL s j x - gVm F b s j x) (Dm s) (fun x => pL s x - pV s x)
      = ∫ s in (ε : ℝ)..t, fluxA (cutR (rad k)) (F.V b s) (fun x => uL s x - F.V b s x) (fun j x => gL s j x - pdv (F.V b s) j x) (Dm s) fun x => pL s x - pV s x :=
    intervalIntegral.integral_congr fun s hs => by simp only [gVm_eq F b (hI (hu hs)), Vc_eq F b (Ioo_subset_Ioc_self (hI (hu hs)))]
  rw [e3, e4, Vc_eq F b (Ioo_subset_Ioc_self (hI (right_mem_Icc.2 ht.1))), Vc_eq F b (Ioo_subset_Ioc_self (hI (left_mem_Icc.2 ht.1))), Er, h3]
  rw [enW, enW]
  linarith

include R in
/-- The noise is small as long as the localized energy of the deviation is. -/
theorem N_bound {CV K : ℝ} (hCV : 0 ≤ CV) (hV : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → mss r (F.V b s) ≤ ENNReal.ofReal (CV * r)) (hΛ : 2 * K + CV ≤ Λ)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (ε : ℝ) T) (hk : t ≤ rad k ^ 2) (hE : ∀ s ∈ Icc (ε : ℝ) t, enW k (fun x => uL s x - Vc F b s x) ≤ K * rad k) :
    N k (t - ε).toNNReal ≤ rad k ^ (2 * (1 / 2 + 2 * a) + κ) := by
  obtain ⟨e1, e2⟩ := R.coe_time ht
  have hr := rad_pos k
  refine (le_abs_self _).trans (R.path.noise_small k _ e2 (by rw [e1]; linarith [NNReal.coe_nonneg ε]) fun r hr' => ?_)
  have hr1 : (r : ℝ) ≤ t - ε := by
    rw [← e1]
    exact_mod_cast hr'
  have hs : (ε : ℝ) + r ∈ Icc (ε : ℝ) t := ⟨by linarith [NNReal.coe_nonneg r], by linarith⟩
  have hsT : (ε : ℝ) + r ∈ Icc (ε : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  have hs' := Ioo_subset_Ioc_self (R.time hsT)
  have h1 := en_dom k (u r) (w := uL (ε + r)) (by
    have := R.near.u_ae (ε + r)
    rwa [add_sub_cancel_left, Real.toNNReal_coe] at this)
  rw [h1]
  have h2 := en_add (k := k) ((R.solT R.ε_le).u_mem _ hsT) (V_bgf F hρ' hb hs').fld.mem (mul_nonneg hCV hr.le) (hV _ hs' _ hr)
  have h3 := hE _ hs
  rw [Vc_eq F b hs'] at h3
  nlinarith

end Raw

end NoFeller.Pth
