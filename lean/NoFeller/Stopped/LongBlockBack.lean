-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockFlux
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the background in enlarged variables, and the rest of the flux
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

open Classical in
/-- The background in enlarged variables. -/
noncomputable def Vr (F : CutFamily Q D ρ) (f : E3 → E3) (b T s : ℝ) (y : E3) : E3 :=
  if s ∈ Ioc (0 : ℝ) 1 then √T • (F.V b (T * s) (√T • y) + f (√T • y)) else 0

theorem lb_mul_mem_Ioc {T s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hs : s ∈ Ioc (0 : ℝ) 1) : T * s ∈ Ioc (0 : ℝ) 1 :=
  ⟨mul_pos hT hs.1, by nlinarith [hs.1, hs.2]⟩

theorem Vr_meas (hf : NiceRep D g f C₀) {b T : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hT : 0 < T) (hT1 : T ≤ 1) :
    Measurable (Function.uncurry (Vr F f b T)) := by
  classical
  have hS : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hc : ContinuousOn (fun p : ℝ × E3 => √T • (F.V b (T * p.1) (√T • p.2) + f (√T • p.2)))
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)) := by
    have h1 : ContinuousOn (fun p : ℝ × E3 => F.V b (T * p.1) (√T • p.2)) (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)) :=
      (F.smooth b hb).continuousOn.comp (f := fun p : ℝ × E3 => (T * p.1, √T • p.2)) (by fun_prop)
        fun p hp => ⟨lb_mul_mem_Ioc hT hT1 hp.1, mem_univ _⟩
    have h2 : Continuous fun p : ℝ × E3 => f (√T • p.2) :=
      hf.per.smooth.continuous.comp (by fun_prop)
    exact ContinuousOn.const_smul (h1.add h2.continuousOn) (√T)
  have h : Measurable ((Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).piecewise
      (fun p : ℝ × E3 => √T • (F.V b (T * p.1) (√T • p.2) + f (√T • p.2))) fun _ => (0 : E3)) :=
    hc.measurable_piecewise continuousOn_const hS
  convert h using 1
  ext1 p
  by_cases hp : p.1 ∈ Ioc (0 : ℝ) 1
  · rw [piecewise_eq_of_mem _ _ _ (show p ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3) from ⟨hp, mem_univ _⟩)]
    simp only [Function.uncurry, Vr, if_pos hp]
  · rw [piecewise_eq_of_notMem _ _ _ (show p ∉ Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3) from fun h => hp h.1)]
    simp only [Function.uncurry, Vr, if_neg hp]

theorem lb_sqrt_exp_neg (N : ℝ) : √(Real.exp (-N)) = Real.exp (-(N / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  ring_nf

theorem lb_inv_sqrt_le {N s : ℝ} (hs : Real.exp (-N) ≤ s) : (√s)⁻¹ ≤ Real.exp (N / 2) := by
  have h1 := Real.sqrt_le_sqrt hs
  rw [lb_sqrt_exp_neg] at h1
  calc (√s)⁻¹ ≤ (Real.exp (-(N / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
    _ = _ := by rw [← Real.exp_neg, neg_neg]

theorem Vr_tail (hf : NiceRep D g f C₀) {b T N : ℝ} (hN : 0 ≤ N) (hb : b ∈ Icc (0 : ℝ) 1) (hT : 0 < T)
    (hT1 : T ≤ 1) {s : ℝ} (hs : s ∈ Icc (Real.exp (-N)) 1) (y : E3) :
    ‖Vr F f b T s y‖ ≤ F.C * Real.exp (N / 2) / (1 + ‖y‖) + √T * C₀ := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs.1
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs.2⟩
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  rw [Vr, if_pos hs', norm_smul, Real.norm_of_nonneg hr.le]
  have h1 := F.size b hb _ (lb_mul_mem_Ioc hT hT1 hs') (√T • y)
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.sqrt_mul hT.le] at h1
  have h2 : √T * (F.C / (√T * √s + √T * ‖y‖)) = F.C / (√s + ‖y‖) := by
    rw [← mul_add, mul_div_assoc', mul_div_mul_left _ _ hr.ne']
  have h3 : F.C / (√s + ‖y‖) ≤ F.C * Real.exp (N / 2) / (1 + ‖y‖) := by
    have hsqpos : 0 < √s + ‖y‖ := by positivity
    rw [div_le_div_iff₀ hsqpos (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (C_nonneg F)
    have h4 := lb_inv_sqrt_le hs.1
    rw [inv_le_iff_one_le_mul₀ hsq] at h4
    have h5 : 1 ≤ Real.exp (N / 2) := Real.one_le_exp (by linarith)
    nlinarith [norm_nonneg y]
  calc √T * ‖F.V b (T * s) (√T • y) + f (√T • y)‖
      ≤ √T * (F.C / (√T * √s + √T * ‖y‖) + C₀) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 (hf.bound _))
    _ ≤ _ := by rw [mul_add, h2]; gcongr

theorem Vr_conv (h0 : 0 < lam) (hf : NiceRep D g f C₀) {CB : ℝ} (hCB : ∀ τ y, ‖Q.B τ y‖ ≤ CB)
    {b T N : ℝ} (hN : 0 ≤ N) (hb : b ∈ Icc (0 : ℝ) 1) (hT : 0 < T) (hT1 : T ≤ 1) {R : ℝ} (hR : √T * R < ρ / 4)
    {s : ℝ} (hs : s ∈ Icc (Real.exp (-N)) 1) {y : E3} (hy : ‖y‖ ≤ R) :
    ‖Vr F f b T s y - ust Q.U (Real.log T) s y‖ ≤ T ^ lam * (Real.exp (N / 2) * CB) + √T * C₀ := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs.1
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs.2⟩
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  have hmem : √T • y ∈ Metric.ball (0 : E3) (ρ / 4) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hy hr.le).trans_lt hR
  have harg : (√(T * s))⁻¹ • √T • y = (√s)⁻¹ • y := by
    rw [smul_smul, Real.sqrt_mul hT.le]
    congr 1
    field_simp
  have h1 : √T • Q.uStar (T * s) (√T • y) = ust Q.U (Real.log T) s y := by
    rw [Profile.uStar, harg, Real.log_mul hT.ne' hs0.ne', smul_smul, ust]
    congr 1
    rw [Real.sqrt_mul hT.le]
    field_simp
  have h2 : √T • (b • Q.X (T * s) (√T • y))
      = (T ^ lam * s ^ (lam - 1 / 2) * b) • Q.B (Real.log (T * s)) ((√s)⁻¹ • y) := by
    rw [Profile.X, harg, smul_smul, smul_smul]
    congr 1
    have h3 : √T * T ^ (lam - 1 / 2) = T ^ lam := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]; congr 1; ring
    rw [Real.mul_rpow hT.le hs0.le, ← h3]
    ring
  have h4 : s ^ (lam - 1 / 2) ≤ Real.exp (N / 2) := by
    refine le_trans ?_ (lb_inv_sqrt_le hs.1)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hs0 hs.2 (by linarith)
  have h5 : 0 ≤ CB := (norm_nonneg _).trans (hCB 0 0)
  rw [Vr, if_pos hs', F.core b hb _ (lb_mul_mem_Ioc hT hT1 hs') _ hmem, smul_add, smul_add, h1, h2]
  have h6 : ∀ u v w : E3, u + v + w - u = v + w := fun u v w => by abel
  rw [h6]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by have := hb.1; positivity)]
    have h7 : T ^ lam * s ^ (lam - 1 / 2) * b ≤ T ^ lam * Real.exp (N / 2) := by
      calc T ^ lam * s ^ (lam - 1 / 2) * b ≤ T ^ lam * s ^ (lam - 1 / 2) * 1 := by
            gcongr; exact hb.2
        _ ≤ _ := by rw [mul_one]; gcongr
    calc _ ≤ T ^ lam * Real.exp (N / 2) * CB := by
          gcongr
          exact hCB _ _
      _ = _ := by ring
  · rw [norm_smul, Real.norm_of_nonneg hr.le]
    gcongr
    exact hf.bound _

theorem Vr_cell {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {b T : ℝ} {y : E3} (hy : √T • y ∈ cell D) :
    Vr F f b T s y = √T • vt F f b (T * s) (√T • y) := by
  rw [Vr, if_pos hs, vt, vb, ext_apply_cell D _ hy]

/-- The linear part of the flux in enlarged variables. -/
theorem linF_zoom {b T s : ℝ} (hT : 0 < T) (hs : s ∈ Ioc (0 : ℝ) 1) (w : D.H) {n : ℕ}
    (hn : tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2)) :
    T * linF F f b (T * s) w (D.ext (rtest T n)) = linD (zL D hT w.1) (Vr F f b T s) (testSeq n) := by
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  have hφ := (testSeq_sol n).1.1
  rw [linF, lb_integral_zoom hT, ← integral_const_mul, linD_eq]
  refine integral_congr_ae ?_
  filter_upwards [zL_ae hT w.1] with y hy
  rw [hy, zf]
  by_cases h : √T • y ∈ cell D
  · rw [indicator_of_mem h, indicator_of_mem h]
    have h1 := ext_eventuallyEq D hn h
    have h2 : linK (vt F f b (T * s)) (D.ext (rtest T n)) (√T • y)
        = (T ^ (-(3 / 4) : ℝ) * T⁻¹) • linK (Vr F f b T s) (testSeq n) y := by
      have e1 : (√T)⁻¹ * (√T)⁻¹ = T⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hT.le]
      have e2 : (√T)⁻¹ = T⁻¹ * √T := by
        rw [← e1, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
      rw [linK, linK, lap3_congr h1, h1.fderiv_eq, rtest_eq, csc_lap3 hφ, csc_fderiv hφ,
        lb_inv_smul_smul' hT, Vr_cell F hs h, mul_assoc, e1, map_smulₛₗ, smul_apply, smul_apply, map_smul, map_smul,
        smul_add, smul_add, smul_smul, smul_smul]
      simp only [conj_trivial]
      rw [show T ^ (-(3 / 4) : ℝ) * (√T)⁻¹ = T ^ (-(3 / 4) : ℝ) * T⁻¹ * √T by rw [e2]; ring]
    rw [h2, inner_smul_left, inner_smul_right, ← lb_quarter_mul hT]
    simp only [conj_trivial]
    field_simp
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero, inner_zero_left, mul_zero]

/-- The potential term in enlarged variables. -/
theorem pot_zoom {b T s : ℝ} (hT : 0 < T) (hs : s ∈ Ioc (0 : ℝ) 1) (w : D.H) :
    ENNReal.ofReal T * pot F f b (T * s) w
      = ∫⁻ y, ‖Vr F f b T s y‖ₑ ^ 2 * ‖zL D hT w.1 y‖ₑ ^ 2 := by
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  rw [pot, lb_lintegral_cell hr, ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [zL_ae hT w.1] with y hy
  rw [hy, zf]
  by_cases h : √T • y ∈ cell D
  · rw [indicator_of_mem h, indicator_of_mem h, Vr_cell F hs h, enorm_smul, enorm_smul,
      Real.enorm_of_nonneg hr.le, Real.enorm_of_nonneg (by positivity), lb_sqrt_cube hT, mul_pow, mul_pow,
      ENNReal.ofReal_mul (by positivity)]
    have : ENNReal.ofReal √T ^ 2 = ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_pow hr.le, Real.sq_sqrt hT.le]
    rw [this]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
    simp

end NoFeller.Stp
