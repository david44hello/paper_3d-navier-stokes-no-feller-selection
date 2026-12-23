-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockNorm
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the equation of the rescaled path
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c K₀ x : ℝ}

theorem lb_add_sq_le {G : Type*} [NormedAddCommGroup G] (u v : G) :
    ‖u + v‖ₑ ^ 2 ≤ 2 * (‖u‖ₑ ^ 2 + ‖v‖ₑ ^ 2) := by
  have h : ‖u + v‖₊ ^ 2 ≤ 2 * (‖u‖₊ ^ 2 + ‖v‖₊ ^ 2) := by
    have h1 : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have := norm_add_le u v
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
    exact_mod_cast h1
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

namespace Raw

variable (R : Raw F f a N c K₀ x)

theorem lin_zoom {n : ℕ} (hn : tsupport (rtest R.T n) ⊆ Metric.ball 0 (1 / 2)) {s : ℝ}
    (hs : s ∈ Ioo (R.q / R.T) (R.h / R.T)) :
    linD (zL D R.T_pos (R.z s).1) (Vr F f R.b R.T s) (testSeq n)
      = R.T * R.k * linF F f R.b (R.T * s) (R.w (R.T * s)) (D.ext (rtest R.T n)) := by
  rw [← linF_zoom F R.T_pos (R.sub_unit hs) _ hn, R.z_in hs, lb_linF_smul, mul_assoc]

theorem lin_int (ha : 0 < a) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {n : ℕ}
    (hn : tsupport (rtest R.T n) ⊆ Metric.ball 0 (1 / 2)) :
    IntegrableOn (fun s => linD (zL D R.T_pos (R.z s).1) (Vr F f R.b R.T s) (testSeq n))
      (Ioo (R.q / R.T) (R.h / R.T)) := by
  have h1 := (R.linF_int ha hρ' hf (rtest_solTest (D := D) R.T_pos hn).1).integrable_indicator measurableSet_Ioo
  have h2 := ((h1.comp_mul_left' R.T_pos.ne').const_mul (R.T * R.k)).integrableOn
    (s := Ioo (R.q / R.T) (R.h / R.T))
  refine h2.congr_fun (fun s hs => ?_) measurableSet_Ioo
  rw [R.lin_zoom hn hs]
  simp only [indicator_of_mem ((R.mem_iff s).2 hs)]

theorem lin_eq {n : ℕ} (hn : tsupport (rtest R.T n) ⊆ Metric.ball 0 (1 / 2)) {s : ℝ}
    (hs : s ∈ Ioo (R.q / R.T) (R.h / R.T)) :
    ∫ r in (R.q / R.T)..s, linD (zL D R.T_pos (R.z r).1) (Vr F f R.b R.T r) (testSeq n)
      = R.k * ∫ r in R.q..(R.T * s), linF F f R.b r (R.w r) (D.ext (rtest R.T n)) := by
  have hT := R.T_pos
  have h1 : ∫ r in (R.q / R.T)..s, linD (zL D R.T_pos (R.z r).1) (Vr F f R.b R.T r) (testSeq n)
      = ∫ r in (R.q / R.T)..s, R.T * R.k * linF F f R.b (R.T * r) (R.w (R.T * r)) (D.ext (rtest R.T n)) := by
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => R.lin_zoom hn ⟨hr.1, hr.2.trans_lt hs.2⟩
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun r => linF F f R.b r (R.w r) (D.ext (rtest R.T n))) hT.ne', mul_div_cancel₀ _ hT.ne', smul_eq_mul]
  field_simp

/-- The noise after rescaling. -/
theorem noise_sq (n : ℕ) : ∫⁻ s in Ioo (R.q / R.T) (R.h / R.T), ‖R.k * R.ν n (R.T * s)‖ₑ ^ 2
    ≤ ENNReal.ofReal (K₀ * x / wgt n) := by
  have hT := R.T_pos
  have hP := R.P_pos
  have hg := wgt_pos n
  have h1 : ∀ r, ‖R.k * r‖ₑ ^ 2 = ENNReal.ofReal (R.k ^ 2) * ‖r‖ₑ ^ 2 := fun r => by
    rw [enorm_mul, mul_pow, Real.enorm_of_nonneg R.k_pos.le, ENNReal.ofReal_pow R.k_pos.le]
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lb_time_Ioo hT _ _ fun r => ‖R.ν n r‖ₑ ^ 2]
  have h2 : ∫⁻ r in Ioo R.q R.h, ‖R.ν n r‖ₑ ^ 2 ≤ ENNReal.ofReal ((wgt n)⁻¹ * (K₀ * x * R.P * R.T)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    calc _ = ENNReal.ofReal (wgt n)⁻¹ * (ENNReal.ofReal (wgt n) * ∫⁻ r in Ioo R.q R.h, ‖R.ν n r‖ₑ ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hg.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr; exact R.noi n
  calc _ ≤ ENNReal.ofReal (R.k ^ 2) * (ENNReal.ofReal R.T⁻¹
        * ENNReal.ofReal ((wgt n)⁻¹ * (K₀ * x * R.P * R.T))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc _ = (R.k ^ 2 * R.P) * (R.T⁻¹ * R.T) * (K₀ * x * (wgt n)⁻¹) := by ring
          _ = _ := by rw [R.k_sq_mul, inv_mul_cancel₀ hT.ne', one_mul, one_mul, div_eq_mul_inv]

theorem noise0_sq {n : ℕ} (hn : tsupport (rtest R.T n) ⊆ Metric.ball 0 (1 / 2)) :
    ‖R.k * R.ν n R.q‖ₑ ^ 2 ≤ ENNReal.ofReal (K₀ * x / wgt n) := by
  have hg := wgt_pos n
  rw [enorm_mul, mul_pow, Real.enorm_of_nonneg R.k_pos.le, ← ENNReal.ofReal_pow R.k_pos.le]
  have h2 : ‖R.ν n R.q‖ₑ ^ 2 ≤ ENNReal.ofReal ((wgt n)⁻¹ * (K₀ * x * R.P)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    calc _ = ENNReal.ofReal (wgt n)⁻¹ * (ENNReal.ofReal (wgt n) * ‖R.ν n R.q‖ₑ ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hg.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr; exact R.noi0 n hn
  calc _ ≤ ENNReal.ofReal (R.k ^ 2) * ENNReal.ofReal ((wgt n)⁻¹ * (K₀ * x * R.P)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc _ = (R.k ^ 2 * R.P) * (K₀ * x * (wgt n)⁻¹) := by ring
          _ = _ := by rw [R.k_sq_mul, one_mul, div_eq_mul_inv]

/-- The first form of the equation: the flux is integrable from the start. -/
theorem good (ha : 0 < a) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hK₀ : 0 ≤ K₀) (hx : 0 < x) {n : ℕ}
    (hn : tsupport (rtest R.T n) ⊆ Metric.ball 0 (1 / 2)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ w : D.H, ‖restF F f R.b r w (D.ext (rtest R.T n))‖ₑ
        ≤ ENNReal.ofReal (K * R.T ^ (-(5 / 4) : ℝ)) * ‖w‖ₑ ^ 2
          + ENNReal.ofReal (K * R.T ^ (-(1 / 2) : ℝ)) * res2 F f R.b r ^ (1 / 2 : ℝ))
    (he : ∀ r ∈ Ioo R.q R.h, D.pair (R.w r) (D.ext (rtest R.T n)) = D.pair (R.w R.q) (D.ext (rtest R.T n))
      + (∫ s in R.q..r, flux F f R.b s (R.w s) (D.ext (rtest R.T n))) + (R.ν n r - R.ν n R.q)) :
    ∃ μ : ℝ → ℝ, ∫⁻ s in Ioo (R.q / R.T) (R.h / R.T), ‖μ s‖ₑ ^ 2
        ≤ ENNReal.ofReal (2 * (K * (R.T ^ a + √(K₀ * x))) ^ 2 + 8 * (K₀ * x / wgt n)) ∧
      ∀ s ∈ Ioo (R.q / R.T) (R.h / R.T), D.pair (R.z s) (D.ext (rtest R.T n))
        = D.pair (R.k • R.w R.q) (D.ext (rtest R.T n))
          + (∫ r in (R.q / R.T)..s, linD (zL D R.T_pos (R.z r).1) (Vr F f R.b R.T r) (testSeq n)) + μ s := by
  set φ := D.ext (rtest R.T n) with hφd
  have hT := R.T_pos
  have hk := R.k_pos
  have hφ : D.IsTest φ := (rtest_solTest hT hn).1
  have hrl := R.rest_lint ha hρ' hf hK₀ hx hK0 hK
  have hri : IntegrableOn (fun r => restF F f R.b r (R.w r) φ) (Ioo R.q R.h) :=
    ⟨(lb_parts F hρ' hf R.hb R.q_pos R.h_le_one R.w_meas hφ).2, hrl.trans_lt ENNReal.ofReal_lt_top⟩
  have hli := R.linF_int ha hρ' hf hφ
  refine ⟨fun s => R.k * (∫ r in R.q..(R.T * s), restF F f R.b r (R.w r) φ)
    + (R.k * R.ν n (R.T * s) + -(R.k * R.ν n R.q)), ?_, fun s hs => ?_⟩
  · have hlen : volume (Ioo (R.q / R.T) (R.h / R.T)) ≤ 1 := by
      rw [Real.volume_Ioo, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (div_le_one hT).2 R.h_le
      have h2 := div_pos R.q_pos hT
      linarith
    have h1 : ∀ s ∈ Ioo (R.q / R.T) (R.h / R.T),
        ‖R.k * (∫ r in R.q..(R.T * s), restF F f R.b r (R.w r) φ)
          + (R.k * R.ν n (R.T * s) + -(R.k * R.ν n R.q))‖ₑ ^ 2
        ≤ (2 * ENNReal.ofReal ((K * (R.T ^ a + √(K₀ * x))) ^ 2) + 4 * ENNReal.ofReal (K₀ * x / wgt n))
          + 4 * ‖R.k * R.ν n (R.T * s)‖ₑ ^ 2 := by
      intro s hs
      have hs1 := (R.mem_iff s).2 hs
      have h2 : ‖R.k * (∫ r in R.q..(R.T * s), restF F f R.b r (R.w r) φ)‖ₑ
          ≤ ENNReal.ofReal (K * (R.T ^ a + √(K₀ * x))) := by
        rw [enorm_mul, Real.enorm_of_nonneg hk.le, intervalIntegral.integral_of_le hs1.1.le]
        calc _ ≤ ENNReal.ofReal R.k * ∫⁻ r in Ioo R.q R.h, ‖restF F f R.b r (R.w r) φ‖ₑ := by
              gcongr
              refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set fun r hr => ?_)
              exact ⟨hr.1, hr.2.trans_lt hs1.2⟩
          _ ≤ ENNReal.ofReal R.k * ENNReal.ofReal (R.k⁻¹ * (K * (R.T ^ a + √(K₀ * x)))) := by gcongr
          _ = _ := by rw [← ENNReal.ofReal_mul hk.le, mul_inv_cancel_left₀ hk.ne']
      refine (lb_add_sq_le _ _).trans ?_
      have h3 : ‖R.k * (∫ r in R.q..(R.T * s), restF F f R.b r (R.w r) φ)‖ₑ ^ 2
          ≤ ENNReal.ofReal ((K * (R.T ^ a + √(K₀ * x))) ^ 2) := by
        rw [ENNReal.ofReal_pow (by positivity)]
        gcongr
      have h4 := lb_add_sq_le (R.k * R.ν n (R.T * s)) (-(R.k * R.ν n R.q))
      rw [enorm_neg] at h4
      have h5 := R.noise0_sq hn
      calc _ ≤ 2 * (ENNReal.ofReal ((K * (R.T ^ a + √(K₀ * x))) ^ 2)
            + 2 * (‖R.k * R.ν n (R.T * s)‖ₑ ^ 2 + ENNReal.ofReal (K₀ * x / wgt n))) := by
            gcongr
            exact h4.trans (by gcongr)
        _ = _ := by ring
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ (by simp)]
    have hg := wgt_pos n
    calc _ ≤ (2 * ENNReal.ofReal ((K * (R.T ^ a + √(K₀ * x))) ^ 2) + 4 * ENNReal.ofReal (K₀ * x / wgt n)) * 1
          + 4 * ENNReal.ofReal (K₀ * x / wgt n) := by gcongr; exact R.noise_sq n
      _ = _ := by
          rw [mul_one, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
          ring
  · have hs1 := (R.mem_iff s).2 hs
    have hsub : Ioc R.q (R.T * s) ⊆ Ioo R.q R.h := fun r hr => ⟨hr.1, hr.2.trans_lt hs1.2⟩
    have h1 : ∫ r in R.q..(R.T * s), flux F f R.b r (R.w r) φ
        = (∫ r in R.q..(R.T * s), linF F f R.b r (R.w r) φ) + ∫ r in R.q..(R.T * s), restF F f R.b r (R.w r) φ := by
      rw [intervalIntegral.integral_of_le hs1.1.le, intervalIntegral.integral_of_le hs1.1.le,
        intervalIntegral.integral_of_le hs1.1.le, ← integral_add (hli.mono_set hsub) (hri.mono_set hsub)]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
        lb_flux_split F hρ' hf R.hb (lb_Ioo_sub R.q_pos R.h_le_one (hsub hr)) _ hφ
    rw [R.z_in hs, lb_pair_smul, lb_pair_smul, he _ hs1, h1, R.lin_eq hn hs]
    ring

end Raw

/-- Rescaling of one path. -/
theorem lb_resc_of_raw (ha : 0 < a) (ha1 : 2 * a ≤ 1) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hK₀ : 0 ≤ K₀) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ x ∈ Ioc (0 : ℝ) 1, Raw F f a N c K₀ x →
      Nonempty (Resc F f a N c K (x ^ (2 * a))) := by
  choose κ hκ0 hκ using lb_rest_le F hρ' hf
  refine ⟨fun n => 4 * κ n ^ 2 * (1 + K₀) + 8 * (K₀ / wgt n), fun n => ?_, fun x hx R => ⟨?_⟩⟩
  · have := wgt_pos n
    positivity
  have hT := R.T_pos
  have hxa : x ≤ x ^ (2 * a) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 ha1
  refine
    { b := R.b, T := R.T, σ := R.q / R.T, h := R.h / R.T, z := R.z, z0 := R.k • R.w R.q
      hb := R.hb, T_pos := R.T_pos, T_le := R.T_le, T_small := R.T_x.trans hxa
      σ_ge := by rw [le_div_iff₀ hT, mul_comm]; exact R.q_ge
      σ_le := by have := R.q_lt.le; gcongr
      h_le := (div_le_one hT).2 R.h_le
      z_meas := R.z_meas
      z_off := fun s hs => R.z_out hs
      z_sq := R.z_sq ha
      z_grad := R.z_grad ha
      z0_sq := R.z0_sq
      z0_far := fun h => by
        rw [lt_div_iff₀ hT, mul_comm] at h
        rw [R.w0_far h, smul_zero]
      low := R.low'
      lin_int := fun n hn => R.lin_int ha hρ' hf hn
      eqn := fun n hn => ?_ }
  have hg := wgt_pos n
  have hx0 := hx.1
  have h1 : K₀ * x / wgt n ≤ (4 * κ n ^ 2 * (1 + K₀) + 8 * (K₀ / wgt n)) * x ^ (2 * a) := by
    have h2 : K₀ * x / wgt n = K₀ / wgt n * x := by ring
    have h3 : 0 ≤ K₀ / wgt n := by positivity
    have h4 : 0 ≤ 4 * κ n ^ 2 * (1 + K₀) * x ^ (2 * a) := by positivity
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left hxa h3, mul_nonneg h3 (Real.rpow_nonneg hx0.le (2 * a))]
  rcases R.eqn n hn with he | ⟨he, he0⟩
  · obtain ⟨μ, hμ, hμe⟩ := R.good ha hρ' hf hK₀ hx.1 hn (hκ0 n)
      (fun r hr w => hκ n R.b R.hb r hr R.T hT hn w) he
    refine ⟨μ, hμ.trans (ENNReal.ofReal_le_ofReal ?_), Or.inl hμe⟩
    have h5 : (R.T ^ a + √(K₀ * x)) ^ 2 ≤ 2 * ((1 + K₀) * x ^ (2 * a)) := by
      have h6 : (R.T ^ a) ^ 2 ≤ x ^ (2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
        refine (Real.rpow_le_rpow hT.le R.T_x (by positivity)).trans (le_of_eq ?_)
        congr 1; push_cast; ring
      have h7 : √(K₀ * x) ^ 2 ≤ K₀ * x ^ (2 * a) := by
        rw [Real.sq_sqrt (by positivity)]; gcongr
      nlinarith [sq_nonneg (R.T ^ a - √(K₀ * x))]
    have h8 : K₀ * x / wgt n ≤ K₀ / wgt n * x ^ (2 * a) := by
      have h2 : K₀ * x / wgt n = K₀ / wgt n * x := by ring
      rw [h2]; gcongr
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg (κ n))]
  · refine ⟨fun s => R.k * R.ν n (R.T * s), (R.noise_sq n).trans (ENNReal.ofReal_le_ofReal h1), Or.inr ⟨fun s hs => ?_, ?_⟩⟩
    · rw [R.z_in hs, lb_pair_smul, he _ ((R.mem_iff s).2 hs)]
    · rw [lb_pair_smul, he0]
      exact (R.noise0_sq hn).trans (ENNReal.ofReal_le_ofReal h1)

end NoFeller.Stp
