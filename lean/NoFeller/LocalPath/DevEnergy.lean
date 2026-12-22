-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevSlice
public import NoFeller.Stopped.StopEnergyMom
public import NoFeller.Local.Interface
import Mathlib

@[expose] public section

/-!
# The energy inequality of the path, near the center
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {ι : Type} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}

theorem cutAt_eq (k : ℕ) : D.cutAt k = D.ext (cutR (rad k)) := rfl

theorem rad_sup (k : ℕ) : tsupport (cutR (rad k)) ⊆ Metric.ball 0 (1 / 4) := (rad_wt k).supp.trans (Metric.ball_subset_ball (by norm_num))

theorem en_dom (k : ℕ) (v : D.H) {w : E3 → E3} (hw : w =ᵐ[volume] onB (1 / 4) v.1) : D.energyOn (D.cutAt k) v = enW k w := by
  refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
  · rw [cutAt_eq, (scal_on (rad_sup k) hx).1, (scal_off (rad_sup k) hb).1, zero_mul]
  · rw [(scal_off (rad_sup k) hb).1, zero_mul]
  · filter_upwards [loc_ae (D := D) hw, ae_mem_cell D] with x hx hc hb
    rw [cutAt_eq, (scal_on (rad_sup k) hc).1, hx hb]

theorem di_dom (k : ℕ) (v : D.H) {g : Fin 3 → E3 → E3} (hg : ∀ j, g j =ᵐ[volume] onB (1 / 4) (D.wgrad v.1 j)) : D.dissipOn (D.cutAt k) v = diW k g := by
  refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
  · rw [cutAt_eq, (scal_on (rad_sup k) hx).1, (scal_off (rad_sup k) hb).1, zero_mul]
  · rw [(scal_off (rad_sup k) hb).1, zero_mul]
  · filter_upwards [ae_all_iff.2 fun j => loc_ae (D := D) (hg j), ae_mem_cell D] with x hx hc hb
    rw [cutAt_eq, (scal_on (rad_sup k) hc).1]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hx j hb]

theorem fl_dom (k : ℕ) (v : D.H) {q : E3 → ℝ} {w : E3 → E3} {pL : E3 → ℝ} (hw : w =ᵐ[volume] onB (1 / 4) v.1) (hp : pL =ᵐ[volume] onB (1 / 4) q) :
    D.fluxOn (D.cutAt k) v q
      = ∫ x, (‖w x‖ ^ 2 / 2 * lapS (cutR (rad k)) x + (‖w x‖ ^ 2 / 2 + pL x) * fderiv ℝ (cutR (rad k)) x (w x)) := by
  refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
  · obtain ⟨h1, h2, h3, h4⟩ := scal_on (rad_sup k) hx
    obtain ⟨k1, k2, k3, k4⟩ := scal_off (rad_sup k) hb
    rw [cutAt_eq, h2, h4, k2, k4]
    simp
  · obtain ⟨k1, k2, k3, k4⟩ := scal_off (rad_sup k) hb
    rw [k2, k4]
    simp
  · filter_upwards [loc_ae (D := D) hw, loc_ae (D := D) hp, ae_mem_cell D] with x hx hq hc hb
    obtain ⟨h1, h2, h3, h4⟩ := scal_on (rad_sup k) hc
    rw [cutAt_eq, h2, h4, hx hb, hq hb]

theorem pair_dom (k : ℕ) (v : D.H) (f : E3 → E3) {w : E3 → E3} (hw : w =ᵐ[volume] onB (1 / 4) v.1) :
    D.pair v (fun x => D.cutAt k x • D.ext f x) = ∫ x, (inner ℝ (w x) (cutR (rad k) x • f x) : ℝ) := by
  refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
  · change (inner ℝ (v.1 x) (D.ext (cutR (rad k)) x • D.ext f x) : ℝ) = 0
    rw [(scal_on (rad_sup k) hx).1, (scal_off (rad_sup k) hb).1, zero_smul, inner_zero_right]
  · rw [(scal_off (rad_sup k) hb).1, zero_smul, inner_zero_right]
  · filter_upwards [loc_ae (D := D) hw, ae_mem_cell D] with x hx hc hb
    change (inner ℝ (v.1 x) (D.ext (cutR (rad k)) x • D.ext f x) : ℝ) = _
    rw [(scal_on (rad_sup k) hc).1, hx hb, ext_apply_cell D _ hc]

/-! ### The correction term -/

/-- The local energy of the noise coefficients. -/
noncomputable def Gk (Φ : Diffusion D ι) (k : ℕ) (v : D.H) : ℝ := ∑' i, D.energyOn (D.cutAt k) (Φ.G v i)

theorem cutAt_test (k : ℕ) : D.IsTest (D.cutAt k) := isTest_ext D (rad_wt k).smooth ((rad_sup k).trans (Metric.ball_subset_ball (by norm_num)))

theorem cutAt_bd (k : ℕ) (x : E3) : 0 ≤ D.cutAt k x ∧ D.cutAt k x ≤ 1 := by
  rw [cutAt_eq]
  cases D <;> exact ⟨cutR_nonneg _ _, cutR_le_one _ _⟩

theorem energyOn_cont (k : ℕ) : Continuous fun v : D.H => D.energyOn (D.cutAt k) v := by
  have h1 : MemLp (fun x => (D.cutAt k x / 2) • ContinuousLinearMap.id ℝ E3) ∞ D.vol := by
    refine memLp_top_of_cont (((cutAt_test k).smooth.continuous.div_const 2).smul continuous_const) (C := ‖ContinuousLinearMap.id ℝ E3‖) fun x => ?_
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have := cutAt_bd (D := D) k x
    rw [Real.norm_of_nonneg (by linarith [this.1])]
    linarith [this.2]
  have h2 := continuous_quad (D := D) (a := fun _ => 0) (MemLp.zero' (p := 2) (μ := D.vol)) h1
  refine h2.congr fun v => ?_
  rw [quad, Dom.energyOn]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_zero_right, zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem energyOn_bd (k : ℕ) (v : D.H) : 0 ≤ D.energyOn (D.cutAt k) v ∧ D.energyOn (D.cutAt k) v ≤ ‖v‖ ^ 2 := by
  constructor
  · exact integral_nonneg fun x => mul_nonneg (cutAt_bd k x).1 (by positivity)
  · rw [← show ∫ x, ‖v.1 x‖ ^ 2 ∂D.vol = ‖v‖ ^ 2 from integral_norm_sq v.1]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (cutAt_bd k x).1 (by positivity)) (integrable_norm_sq v.1) (Eventually.of_forall fun x => ?_)
    have h1 := cutAt_bd (D := D) k x
    have h2 := mul_le_mul_of_nonneg_right h1.2 (show 0 ≤ ‖v.1 x‖ ^ 2 / 2 by positivity)
    have h3 : 0 ≤ ‖v.1 x‖ ^ 2 := by positivity
    simp only
    linarith

theorem Gk_meas [Countable ι] (Φ : Diffusion D ι) (k : ℕ) : Measurable (Gk Φ k) := by
  have h1 : Gk Φ k = fun v => (∑' i, ENNReal.ofReal (D.energyOn (D.cutAt k) (Φ.G v i))).toReal := by
    funext v
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun i => (ENNReal.toReal_ofReal (energyOn_bd k _).1).symm
  rw [h1]
  refine (Measurable.tsum fun i => ?_).ennreal_toReal
  have h2 : Continuous fun v => Φ.G v i :=
    (lp.lipschitzWith_one_eval (E := fun _ : ι => D.H) 2 i).continuous.comp (continuous_G Φ)
  exact ((energyOn_cont k).comp h2).measurable.ennreal_ofReal

theorem Gk_bd (Φ : Diffusion D ι) (k : ℕ) (v : D.H) : 0 ≤ Gk Φ k v ∧ ENNReal.ofReal (Gk Φ k v) ≤ ‖Φ.G v‖ₑ ^ 2 := by
  have hs : HasSum (fun i => ‖Φ.G v i‖ ^ 2) (‖Φ.G v‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) (Φ.G v)
    simpa using this
  refine ⟨tsum_nonneg fun i => (energyOn_bd k _).1, ?_⟩
  have h2 : Gk Φ k v ≤ ‖Φ.G v‖ ^ 2 := by
    rw [← hs.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun i => (energyOn_bd k _).1) (fun i => (energyOn_bd k _).2) hs.summable).tsum_le_tsum (fun i => (energyOn_bd k _).2) hs.summable
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem Gk_enorm (Φ : Diffusion D ι) (k : ℕ) (v : D.H) : ‖Gk Φ k v‖ₑ ≤ ‖Φ.G v‖ₑ ^ 2 := by
  rw [← ofReal_norm, Real.norm_of_nonneg (Gk_bd Φ k v).1]
  exact (Gk_bd Φ k v).2

/-! ### Time -/

theorem intFrom_shift (ε : ℝ) (t : ℝ≥0) (f : ℝ≥0 → ℝ) : timeIntFrom 0 t f = ∫ s in ε..(ε + t), f (s - ε).toNNReal := by
  rw [← int_shift ε t f, timeIntFrom, timeInt, integral_Icc_eq_integral_Ioc]
  rfl

/-- **The energy inequality of `u` near the center.** -/
theorem energy_near {Φ : Diffusion D ι} {k : ℕ} {Nk : ℝ≥0 → ℝ} {t : ℝ≥0} (H : EnergyIneq Φ (D.cutAt k) u p Nk 0 t) {ε : ℝ}
    {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL : ℝ → E3 → ℝ} (N : Near D u M p ε uL mL gL pL) :
    enW k (uL (ε + t)) + (∫ s in ε..(ε + t), diW k (gL s))
      ≤ enW k (uL ε) + (∫ s in ε..(ε + t), ((∫ x, (‖uL s x‖ ^ 2 / 2 * lapS (cutR (rad k)) x
          + (‖uL s x‖ ^ 2 / 2 + pL s x) * fderiv ℝ (cutR (rad k)) x (uL s x))) + Gk Φ k (u (s - ε).toNNReal))) + (Nk t - Nk 0) := by
  have e1 := en_dom k (u t) (w := uL (ε + t)) (by
    have := N.u_ae (ε + t)
    rwa [add_sub_cancel_left, Real.toNNReal_coe] at this)
  have e2 := en_dom k (u 0) (w := uL ε) (by
    have := N.u_ae ε
    rwa [sub_self, Real.toNNReal_zero] at this)
  have e3 : ∀ s, D.dissipOn (D.cutAt k) (u (s - ε).toNNReal) = diW k (gL s) := fun s => di_dom k _ (N.g_ae s)
  have e4 : ∀ s, D.fluxOn (D.cutAt k) (u (s - ε).toNNReal) (p (s - ε).toNNReal)
      = ∫ x, (‖uL s x‖ ^ 2 / 2 * lapS (cutR (rad k)) x + (‖uL s x‖ ^ 2 / 2 + pL s x) * fderiv ℝ (cutR (rad k)) x (uL s x)) := fun s =>
    fl_dom k _ (N.u_ae s) (by rw [N.p_eq s])
  rw [EnergyIneq, intFrom_shift ε, intFrom_shift ε, e1, e2] at H
  simp only [e3, e4] at H
  exact H

/-- The noise tested with the localized background, near the center. -/
theorem cross_near {lam : ℝ} {Q : Profile lam} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (ε t : ℝ≥0) (hε : 0 < ε)
    (ht : (ε : ℝ) + t < 1) (k : ℕ) {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL : ℝ → E3 → ℝ} (N : Near D u M p ε uL mL gL pL) :
    F.crossNoise b ε M k t = (∫ x, (inner ℝ (mL (ε + t) x) (cutR (rad k) x • F.V b (ε + t) x) : ℝ))
      - ∫ s in (ε : ℝ)..(ε + t), ∫ x, (inner ℝ (mL s x) (cutR (rad k) x • dtV (F.V b) s x) : ℝ) := by
  have hε' : (0 : ℝ) < ε := hε
  rw [CutFamily.crossNoise]
  congr 1
  · refine pair_dom k (M t) _ ?_
    have := N.m_ae (ε + t)
    rwa [add_sub_cancel_left, Real.toNNReal_coe] at this
  · rw [int_shift ε t]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith [t.2] : (ε : ℝ) ≤ ε + t)] at hs
    have hs0 : 0 ≤ s - ε := by linarith [hs.1]
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hε'.trans_le hs.1, hs.2.trans_lt ht⟩
    rw [Real.coe_toNNReal _ hs0, add_sub_cancel, pair_dom k _ _ (N.m_ae s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dtV_eq F hb hsI]

end NoFeller.Pth
