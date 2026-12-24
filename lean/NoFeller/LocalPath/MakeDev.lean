-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevNoise
public import NoFeller.LocalPath.Boot
import Mathlib

@[expose] public section

/-!
# The deviation of a path satisfies the hypotheses of the continuity argument
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {lam : ℝ} {Q : Profile lam} {ρ : ℝ} {ι : Type}

/-- Fields without divergence on the domain have none near the center. -/
theorem div_of_dom (v : D.H) {w : E3 → E3} (hw : w =ᵐ[volume] onB (1 / 4) v.1) {φ : E3 → ℝ} (h1 : ContDiff ℝ ∞ φ)
    (h3 : tsupport φ ⊆ Metric.ball 0 (1 / 4)) : ∫ x, fderiv ℝ φ x (w x) = 0 := by
  have hs : tsupport φ ⊆ Metric.ball 0 (1 / 2) := h3.trans (Metric.ball_subset_ball (by norm_num))
  have h4 := pair_grad v (isTest_ext D h1 hs)
  rw [Dom.pair] at h4
  rw [← h4]
  refine (int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_).symm
  · rw [inner_gradient_right, (scal_on h3 hx).2.1, (scal_off h3 hb).2.1]
    simp
  · rw [(scal_off h3 hb).2.1]
    rfl
  · filter_upwards [loc_ae (D := D) hw, ae_mem_cell D] with x hx hc hb
    rw [inner_gradient_right, (scal_on h3 hc).2.1, ← hx hb]
    simp

namespace Raw

variable {F : CutFamily Q D ρ} {Φ : Diffusion D ι} {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ}
    {Dm : ℝ → Fin 3 → E3 → E3}

/-- The mass of the deviation at the initial time. -/
theorem w_init (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm) {g : D.H} (hε : 0 < (ε : ℝ)) (hh : h = F.VH b ε + D.mollH ε hε g) {Cg : ℝ}
    (hg : ∀ ε (hε : 0 < ε), ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ε ≤ 1 / 8 →
      ∫⁻ x in Metric.ball (0 : E3) r, ‖(D.mollH ε hε g).1 x‖ₑ ^ 2 ∂D.vol ≤ ENNReal.ofReal (Cg * (r + ε) ^ 3)) (hε8 : (ε : ℝ) ≤ 1 / 8) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    mss r (fun x => uL ε x - Vc F b ε x) ≤ ENNReal.ofReal (Cg * (r + ε) ^ 3) := by
  have hεI : (ε : ℝ) ∈ Icc (ε : ℝ) T := left_mem_Icc.2 R.ε_le
  have h1 := R.w_ae hεI
  have h2 : WD F b ε u ε = D.mollH ε hε g := by
    rw [WD, sub_self, Real.toNNReal_zero, R.path.initial, hh, VH'_eq F (Ioo_subset_Ioc_self (R.time hεI)), add_sub_cancel_left]
  rw [h2] at h1
  refine le_trans (le_of_eq ?_) (hg ε hε r hr hr4 hε8)
  rw [lintegral_ball_dom (by linarith)]
  refine setLIntegral_congr_fun_ae measurableSet_ball ?_
  filter_upwards [h1] with x hx hb'
  rw [hx, onB_in _ (Metric.ball_subset_ball hr4 hb')]

/-- **The deviation of a path.** -/
noncomputable def dev [Countable ι] (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm) (h0 : 0 < lam) (h8 : lam < 1 / 8) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hT : √T ≤ 1 / 16) {C₂ K₀ K B₁ CV Ct : ℝ} (hC₂ : 2 * F.C ≤ C₂) (hCt : Ct ≤ C₂) (hbW : bW F B ≤ B₁) (haW : aW F B ≤ B₁)
    (htop : ∀ t ∈ Icc (ε : ℝ) T, ∫⁻ s in Ioo (ε : ℝ) t, topS (fun x => uL s x - Vc F b s x) (fun x => pL s x - pV s x) ≤ ENNReal.ofReal (Ct * t ^ (1 / 4 : ℝ)))
    (hin : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → mss r (fun x => uL ε x - Vc F b ε x) ≤ ENNReal.ofReal (K₀ * (r + ε) ^ 3))
    (hCV : 0 ≤ CV) (hV : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → mss r (F.V b s) ≤ ENNReal.ofReal (CV * r)) (hΛ : 2 * K + CV ≤ Λ) :
    Dev (1 / 2 + 2 * a) (1 / 2 + 4 * lam) κ C₂ K₀ K B₁ (Vc F b) ε T where
  w := fun s x => uL s x - Vc F b s x
  g := fun s j x => gL s j x - gVm F b s j x
  q := fun s x => pL s x - pV s x
  Df := Dm
  mm := fun s φ => ∫ x, inner ℝ (mL s x) (φ x)
  N := fun k t => N k (t - ε).toNNReal
  E := R.Er
  ε_pos := NNReal.coe_pos.2 R.ε_pos
  ε_le := R.ε_le
  T_le := hT
  w_meas := (R.solT R.ε_le).u_meas.sub (Vc_meas F hb)
  g_meas := fun j => ((R.solT R.ε_le).g_meas j).sub (gVm_meas F hρ' hb j)
  q_meas := (R.solT R.ε_le).p_meas.sub R.mpV
  D_meas := R.mDm
  V_meas := Vc_meas F hb
  w_zero := fun s x hx => by
    have h1 : Vc F b s x = 0 := by
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [Vc_eq F b hs]
        exact V_zero F hb hs (by linarith)
      · rw [Vc, ite_eq_right hs]
    rw [R.near.u_zero s x hx, h1, sub_zero]
  slice := by
    filter_upwards [R.slices] with s hs using hs.1
  w_mem := fun s hs => (memLp_congr_ae (R.w_ae hs)).2 (onB_memLp (by norm_num) (Lp.memLp _))
  div := fun s hs φ h1 _ h3 => div_of_dom _ (R.w_ae hs) h1 h3
  tot := fun s hs => by
    refine (lint_near (D := D) (R.w_ae hs) two_ne_zero).trans ?_
    rw [lint_dom_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((R.w_sq hs).trans hbW)
  totg := by
    refine le_trans (lintegral_mono_ae ?_) (R.w_dis.trans (ENNReal.ofReal_le_ofReal haW))
    filter_upwards [R.slices] with s hs using hs.2.2
  V_bd := fun s hs x _ => by
    rw [Vc_eq F b hs]
    refine (F.size b hb s hs x).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [C_nonneg F]
  D_bd := fun t ht => (R.D_time h0 h8 ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg (R.time ht).1.le _)))
  top_bd := fun t ht => (htop t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCt (Real.rpow_nonneg (R.time ht).1.le _)))
  eqn := fun φ hφ s hs => R.w_eqn hφ hs
  cont := fun φ hφ => R.w_cont hφ
  mm_bd := fun φ hφ s hs => R.m_bound hφ hs (by linarith)
  init := hin
  dis_int := fun k => (R.dev_int k).1
  flux_int := fun k => (R.dev_int k).2
  energy := fun k t ht => R.dev_energy (by linarith) k ht
  N_cont := fun k => ((R.path.N_cont k).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousOn
  N_small := fun k t ht hk hE => R.N_bound hCV hV hΛ k ht hk hE
  E_small := fun k t ht hk => R.Er_small ha hκ k ht hk

end Raw

end NoFeller.Pth
