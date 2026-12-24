-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockResc
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: rescaling of one path
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c K₀ x : ℝ}

theorem lb_dissip_zero : D.dissip 0 = 0 := by
  have h1 : D.IsWeakGrad (0 : D.H).1 fun _ => 0 := by
    intro φ hφ i
    have h2 : ∀ᵐ y ∂D.vol, (0 : D.L2) y = 0 := Lp.coeFn_zero E3 2 D.vol
    rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae, neg_zero]
    · filter_upwards [h2] with y hy
      change inner ℝ ((0 : D.L2) y) _ = (0 : ℝ)
      rw [hy, inner_zero_left]
    · filter_upwards [h2] with y hy
      rw [hy, inner_zero_left, Pi.zero_apply]
  refine le_antisymm ((iInf₂_le _ h1).trans (le_of_eq ?_)) bot_le
  simp

namespace Raw

variable (R : Raw F f a N c K₀ x)

theorem q_pos : 0 < R.q := (mul_pos R.T_pos (Real.exp_pos _)).trans_le R.q_ge

theorem T_le_one : R.T ≤ 1 := R.T_le.trans (by norm_num)

theorem h_le_one : R.h ≤ 1 := R.h_le.trans R.T_le_one

/-- The normalization. -/
noncomputable def P : ℝ := R.T ^ (1 / 2 + 2 * a) * R.A

theorem P_pos : 0 < R.P := mul_pos (Real.rpow_pos_of_pos R.T_pos _) R.A_pos

/-- The normalizing factor. -/
noncomputable def k : ℝ := (√R.P)⁻¹

theorem k_pos : 0 < R.k := inv_pos.2 (Real.sqrt_pos.2 R.P_pos)

theorem k_sq : R.k ^ 2 = R.P⁻¹ := by rw [k, inv_pow, Real.sq_sqrt R.P_pos.le]

theorem k_sq_mul : R.k ^ 2 * R.P = 1 := by rw [R.k_sq, inv_mul_cancel₀ R.P_pos.ne']

theorem rpow_le {r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo R.q R.h) :
    1 ≤ R.T ^ (1 / 2 + 2 * a) * r ^ (-(1 / 2 + 2 * a)) := by
  have hr0 : 0 < r := R.q_pos.trans hr.1
  rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr0 _)]
  exact Real.rpow_le_rpow hr0.le (hr.2.le.trans R.h_le) (by positivity)

theorem dis (ha : 0 < a) : ∫⁻ r in Ioo R.q R.h, D.dissip (R.w r) ≤ ENNReal.ofReal R.P := by
  have hT := Real.rpow_pos_of_pos R.T_pos (1 / 2 + 2 * a)
  calc ∫⁻ r in Ioo R.q R.h, D.dissip (R.w r)
      ≤ ∫⁻ r in Ioo R.q R.h, ENNReal.ofReal (R.T ^ (1 / 2 + 2 * a)) * den a r (R.w r) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        rw [den, ← mul_assoc, ← ENNReal.ofReal_mul hT.le]
        calc D.dissip (R.w r) = 1 * D.dissip (R.w r) := (one_mul _).symm
          _ ≤ _ := mul_le_mul' (ENNReal.one_le_ofReal.2 (R.rpow_le ha hr)) le_self_add
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, P, ENNReal.ofReal_mul hT.le]
        gcongr
        exact R.en

theorem w2 (ha : 0 < a) : ∫⁻ r in Ioo R.q R.h, ‖R.w r‖ₑ ^ 2 ≤ ENNReal.ofReal (R.T * R.P) := by
  have hT := Real.rpow_pos_of_pos R.T_pos (1 / 2 + 2 * a)
  calc ∫⁻ r in Ioo R.q R.h, ‖R.w r‖ₑ ^ 2
      ≤ ∫⁻ r in Ioo R.q R.h, ENNReal.ofReal (R.T * R.T ^ (1 / 2 + 2 * a)) * den a r (R.w r) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        have hr0 : 0 < r := R.q_pos.trans hr.1
        rw [den, ← mul_assoc, ← ENNReal.ofReal_mul (mul_pos R.T_pos hT).le]
        have h1 : 1 ≤ R.T * r⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hr0]; exact hr.2.le.trans R.h_le
        have h2 := R.rpow_le ha hr
        calc ‖R.w r‖ₑ ^ 2 = 1 * ‖R.w r‖ₑ ^ 2 := (one_mul _).symm
          _ ≤ (ENNReal.ofReal (R.T * R.T ^ (1 / 2 + 2 * a) * r ^ (-(1 / 2 + 2 * a))) * ENNReal.ofReal r⁻¹)
              * ‖R.w r‖ₑ ^ 2 := by
              gcongr
              rw [← ENNReal.ofReal_mul (by have := R.T_pos; positivity), ENNReal.one_le_ofReal]
              nlinarith
          _ ≤ _ := by
              rw [mul_assoc]
              gcongr
              exact le_add_self
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, P, ← mul_assoc, ENNReal.ofReal_mul (mul_pos R.T_pos hT).le]
        gcongr
        exact R.en

theorem linF_int (ha : 0 < a) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {φ : E3 → E3} (hφ : D.IsTest φ) :
    IntegrableOn (fun r => linF F f R.b r (R.w r) φ) (Ioo R.q R.h) :=
  lb_linF_int F hρ' hf R.hb R.q_pos R.h_le_one R.w_meas ((R.w2 ha).trans_lt ENNReal.ofReal_lt_top) hφ

/-- The integral of the rest of the flux, after normalization. -/
theorem rest_lint (ha : 0 < a) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hK₀ : 0 ≤ K₀) (hx : 0 < x) {n : ℕ}
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ w : D.H, ‖restF F f R.b r w (D.ext (rtest R.T n))‖ₑ
        ≤ ENNReal.ofReal (K * R.T ^ (-(5 / 4) : ℝ)) * ‖w‖ₑ ^ 2
          + ENNReal.ofReal (K * R.T ^ (-(1 / 2) : ℝ)) * res2 F f R.b r ^ (1 / 2 : ℝ)) :
    ∫⁻ r in Ioo R.q R.h, ‖restF F f R.b r (R.w r) (D.ext (rtest R.T n))‖ₑ
      ≤ ENNReal.ofReal (R.k⁻¹ * (K * (R.T ^ a + √(K₀ * x)))) := by
  have hT := R.T_pos
  have hP := R.P_pos
  refine (lb_restF_lint F hT hK hρ' hf R.hb R.q_pos R.h_le R.T_le_one R.w_meas).trans ?_
  have h1 : (∫⁻ r in Ioo R.q R.h, res2 F f R.b r) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√(K₀ * x) * √R.P) := by
    refine (ENNReal.rpow_le_rpow R.res (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by have := R.P_pos; unfold P at this; positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
    rfl
  have h2 : (ENNReal.ofReal R.T) ^ (1 / 2 : ℝ) = ENNReal.ofReal √R.T := by
    rw [ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num), ← Real.sqrt_eq_rpow]
  have h3 : √R.P ≤ R.T ^ (1 / 4 + a) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hT.le, P]
    refine (mul_le_of_le_one_right (by positivity) R.A_le).trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have h4 : R.T ^ (-(5 / 4) : ℝ) * (R.T * R.P) ≤ √R.P * R.T ^ a := by
    have e1 : R.T ^ (-(5 / 4) : ℝ) * R.T = R.T ^ (-(1 / 4) : ℝ) := by
      nth_rw 2 [← Real.rpow_one R.T]
      rw [← Real.rpow_add hT]; norm_num
    have e2 : R.T ^ (-(1 / 4) : ℝ) * R.T ^ (1 / 4 + a) = R.T ^ a := by
      rw [← Real.rpow_add hT]; congr 1; ring
    calc R.T ^ (-(5 / 4) : ℝ) * (R.T * R.P) = R.T ^ (-(1 / 4) : ℝ) * (√R.P * √R.P) := by
          rw [Real.mul_self_sqrt hP.le, ← mul_assoc, e1]
      _ ≤ R.T ^ (-(1 / 4) : ℝ) * (√R.P * R.T ^ (1 / 4 + a)) := by gcongr
      _ = √R.P * R.T ^ a := by rw [← e2]; ring
  have h5 : R.T ^ (-(1 / 2) : ℝ) * √R.T = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]; norm_num
  calc _ ≤ ENNReal.ofReal (K * R.T ^ (-(5 / 4) : ℝ)) * ENNReal.ofReal (R.T * R.P)
        + ENNReal.ofReal (K * R.T ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal √R.T * ENNReal.ofReal (√(K₀ * x) * √R.P)) := by
        rw [h2]
        gcongr
        exact R.w2 ha
    _ = ENNReal.ofReal (K * R.T ^ (-(5 / 4) : ℝ) * (R.T * R.P)
        + K * R.T ^ (-(1 / 2) : ℝ) * (√R.T * (√(K₀ * x) * √R.P))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := K * R.T ^ (-(5 / 4) : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := K * R.T ^ (-(1 / 2) : ℝ)) (by positivity), ENNReal.ofReal_mul (p := √R.T) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [k, inv_inv]
        have e3 : K * R.T ^ (-(1 / 2) : ℝ) * (√R.T * (√(K₀ * x) * √R.P)) = K * (√(K₀ * x) * √R.P) := by
          calc _ = K * (R.T ^ (-(1 / 2) : ℝ) * √R.T) * (√(K₀ * x) * √R.P) := by ring
            _ = _ := by rw [h5, mul_one]
        rw [e3, mul_assoc]
        nlinarith [mul_le_mul_of_nonneg_left h4 hK0]

/-! ### The rescaled path -/

/-- The rescaled path. -/
noncomputable def z (s : ℝ) : D.H := R.k • (Ioo R.q R.h).indicator R.w (R.T * s)

theorem mem_iff (s : ℝ) : R.T * s ∈ Ioo R.q R.h ↔ s ∈ Ioo (R.q / R.T) (R.h / R.T) := by
  rw [mem_Ioo, mem_Ioo, div_lt_iff₀ R.T_pos, lt_div_iff₀ R.T_pos, mul_comm s R.T]

theorem z_in {s : ℝ} (hs : s ∈ Ioo (R.q / R.T) (R.h / R.T)) : R.z s = R.k • R.w (R.T * s) := by
  rw [z, indicator_of_mem ((R.mem_iff s).2 hs)]

theorem z_out {s : ℝ} (hs : s ∉ Ioo (R.q / R.T) (R.h / R.T)) : R.z s = 0 := by
  rw [z, indicator_of_notMem fun h => hs ((R.mem_iff s).1 h), smul_zero]

theorem sub_unit {s : ℝ} (hs : s ∈ Ioo (R.q / R.T) (R.h / R.T)) : s ∈ Ioc (0 : ℝ) 1 :=
  ⟨(div_pos R.q_pos R.T_pos).trans hs.1, hs.2.le.trans ((div_le_one R.T_pos).2 R.h_le)⟩

theorem z_lint (Φ : D.H → ℝ≥0∞) (h0 : Φ 0 = 0) : ∫⁻ s, Φ ((Ioo R.q R.h).indicator R.w (R.T * s))
    = ENNReal.ofReal R.T⁻¹ * ∫⁻ r in Ioo R.q R.h, Φ (R.w r) := by
  rw [lb_time R.T_pos fun r => Φ ((Ioo R.q R.h).indicator R.w r), ← lintegral_indicator measurableSet_Ioo]
  congr 1
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioo R.q R.h
  · rw [indicator_of_mem hr, indicator_of_mem hr]
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, h0]

theorem z_meas : AEStronglyMeasurable R.z volume := by
  have h1 : AEStronglyMeasurable ((Ioo R.q R.h).indicator R.w) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 R.w_meas
  have h2 : Measure.QuasiMeasurePreserving (fun s : ℝ => R.T * s) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left R.T_pos.ne']
    exact Measure.smul_absolutelyContinuous
  have h3 : AEStronglyMeasurable (fun s => (Ioo R.q R.h).indicator R.w (R.T * s)) volume :=
    h1.comp_quasiMeasurePreserving h2
  exact h3.const_smul R.k

theorem z_sq (ha : 0 < a) : ∫⁻ s, ‖R.z s‖ₑ ^ 2 ≤ 1 := by
  have hT := R.T_pos
  have hP := R.P_pos
  simp only [z, lb_enorm_smul_sq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, R.z_lint (fun w => ‖w‖ₑ ^ 2)
    (by simp only [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]; simp)]
  calc _ ≤ ENNReal.ofReal (R.k ^ 2) * (ENNReal.ofReal R.T⁻¹ * ENNReal.ofReal (R.T * R.P)) := by
        gcongr; exact R.w2 ha
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          inv_mul_cancel_left₀ hT.ne', R.k_sq_mul]

theorem z_grad (ha : 0 < a) : ∫⁻ s, ENNReal.ofReal R.T * D.dissip (R.z s) ≤ 1 := by
  have hT := R.T_pos
  have hP := R.P_pos
  calc ∫⁻ s, ENNReal.ofReal R.T * D.dissip (R.z s)
      ≤ ∫⁻ s, ENNReal.ofReal (R.T * R.k ^ 2) * D.dissip ((Ioo R.q R.h).indicator R.w (R.T * s)) := by
        refine lintegral_mono fun s => ?_
        rw [ENNReal.ofReal_mul hT.le, mul_assoc]
        gcongr
        exact lb_dissip_smul R.k_pos.ne' _
    _ = ENNReal.ofReal (R.T * R.k ^ 2) * (ENNReal.ofReal R.T⁻¹ * ∫⁻ r in Ioo R.q R.h, D.dissip (R.w r)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, R.z_lint D.dissip lb_dissip_zero]
    _ ≤ ENNReal.ofReal (R.T * R.k ^ 2) * (ENNReal.ofReal R.T⁻¹ * ENNReal.ofReal R.P) := by
        gcongr; exact R.dis ha
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        have : R.T * R.k ^ 2 * (R.T⁻¹ * R.P) = R.T * R.T⁻¹ * (R.k ^ 2 * R.P) := by ring
        rw [this, R.k_sq_mul, mul_inv_cancel₀ hT.ne', mul_one]

theorem z0_sq : ‖R.k • R.w R.q‖ ^ 2 ≤ 2 * (R.q / R.T) ^ (1 / 2 + 2 * a) := by
  have hT := R.T_pos
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, R.k_sq, Real.div_rpow R.q_pos.le hT.le]
  have h1 := Real.rpow_pos_of_pos hT (1 / 2 + 2 * a)
  have h2 := R.A_pos
  calc R.P⁻¹ * ‖R.w R.q‖ ^ 2 ≤ R.P⁻¹ * (2 * (R.q ^ (1 / 2 + 2 * a) * R.A)) := by
        have := R.P_pos
        gcongr
        exact R.w0
    _ = _ := by rw [P]; field_simp

theorem low' : ENNReal.ofReal (c / (N + 1)) ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1,
    ENNReal.ofReal (s ^ (-(1 / 2 + 2 * a)))
      * ∫⁻ y, ‖Vr F f R.b R.T s y‖ₑ ^ 2 * ‖zL D R.T_pos (R.z s).1 y‖ₑ ^ 2 := by
  have hT := R.T_pos
  have hTd := Real.rpow_pos_of_pos hT (1 / 2 + 2 * a)
  have hP := R.P_pos
  have hsub : Ioo (max R.q (R.T * Real.exp (-1)) / R.T) (R.h / R.T) ⊆ Ioo (Real.exp (-1)) 1 := by
    intro s hs
    refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2.trans_le ((div_le_one hT).2 R.h_le)⟩
    rw [le_div_iff₀ hT, mul_comm]
    exact le_max_right _ _
  have hsub2 : Ioo (max R.q (R.T * Real.exp (-1)) / R.T) (R.h / R.T) ⊆ Ioo (R.q / R.T) (R.h / R.T) :=
    Ioo_subset_Ioo_left (by gcongr; exact le_max_left _ _)
  have h1 : ∀ s ∈ Ioo (max R.q (R.T * Real.exp (-1)) / R.T) (R.h / R.T),
      ENNReal.ofReal (s ^ (-(1 / 2 + 2 * a)))
        * ∫⁻ y, ‖Vr F f R.b R.T s y‖ₑ ^ 2 * ‖zL D R.T_pos (R.z s).1 y‖ₑ ^ 2
      = ENNReal.ofReal (R.T ^ (1 / 2 + 2 * a) * R.T * R.k ^ 2)
        * (ENNReal.ofReal ((R.T * s) ^ (-(1 / 2 + 2 * a))) * pot F f R.b (R.T * s) (R.w (R.T * s))) := by
    intro s hs
    have hs1 := R.sub_unit (hsub2 hs)
    rw [← pot_zoom F hT hs1, R.z_in (hsub2 hs), lb_pot_smul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs1.1.le _), ← ENNReal.ofReal_mul (by have := hs1.1; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow hT.le hs1.1.le, Real.rpow_neg hT.le]
    field_simp
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lb_time_Ioo hT _ _ fun r => ENNReal.ofReal (r ^ (-(1 / 2 + 2 * a))) * pot F f R.b r (R.w r), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right R.low _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 := R.k_sq_mul
  rw [P] at h2
  calc c / (N + 1) = c / (N + 1) * (R.k ^ 2 * (R.T ^ (1 / 2 + 2 * a) * R.A)) := by rw [h2, mul_one]
    _ = _ := by field_simp

end Raw

end NoFeller.Stp
