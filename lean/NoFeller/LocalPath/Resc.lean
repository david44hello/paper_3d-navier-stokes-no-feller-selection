-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.FluxFour
public import NoFeller.LocalPath.LimitZero
public import NoFeller.Stopped.LongBlockResc
public import NavierStokesPrevalence.Analysis.Recovery.Scaling
import Mathlib

@[expose] public section

/-!
# The rescaled path
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem mss_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r) (R c : ℝ) (f : E3 → F) :
    mss R (fun y => c • f (r • y)) = ENNReal.ofReal (c ^ 2 * (r ^ 3)⁻¹) * mss (r * R) f := by
  have h1 := lb_lintegral_scale hr ((Metric.ball (0 : E3) (r * R)).indicator fun x => ‖f x‖ₑ ^ 2)
  rw [lintegral_indicator measurableSet_ball] at h1
  have h2 : ∀ y : E3, (Metric.ball (0 : E3) (r * R)).indicator (fun x => ‖f x‖ₑ ^ 2) (r • y)
      = (Metric.ball (0 : E3) R).indicator (fun y => ‖f (r • y)‖ₑ ^ 2) y := fun y => by
    have h3 : r • y ∈ Metric.ball (0 : E3) (r * R) ↔ y ∈ Metric.ball (0 : E3) R := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_iff_right₀ hr
    by_cases hy : y ∈ Metric.ball (0 : E3) R
    · rw [indicator_of_mem hy, indicator_of_mem (h3.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (h3.1 h)]
  simp only [h2] at h1
  rw [lintegral_indicator measurableSet_ball] at h1
  have h4 : mss R (fun y => c • f (r • y)) = ENNReal.ofReal (c ^ 2) * ∫⁻ y in Metric.ball (0 : E3) R, ‖f (r • y)‖ₑ ^ 2 := by
    rw [mss, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [enorm_smul, mul_pow, ← ofReal_norm c, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hr3 : ENNReal.ofReal (r ^ 3)⁻¹ * ENNReal.ofReal (r ^ 3) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [h4, mss, ← h1, ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (c ^ 2) * ∫⁻ y in Metric.ball (0 : E3) R, ‖f (r • y)‖ₑ ^ 2
      = ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (r ^ 3)⁻¹ * ENNReal.ofReal (r ^ 3))
          * ∫⁻ y in Metric.ball (0 : E3) R, ‖f (r • y)‖ₑ ^ 2 := by rw [hr3, mul_one]
    _ = _ := by ring

/-- A lower integral in rescaled time. -/
theorem time_scale {c : ℝ} (hc : 0 < c) (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (a / c) (b / c), f (c * s) = ENNReal.ofReal c⁻¹ * ∫⁻ t in Ioo a b, f t :=
  lb_time_Ioo hc a b f

/-- Statements for almost every time, in rescaled time. -/
theorem ae_time_scale {c : ℝ} (hc : 0 < c) {a b : ℝ} {p : ℝ → Prop} (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), p t) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (a / c) (b / c))), p (c * s) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h ⊢
  have h1 : QuasiMeasurePreserving (fun s : ℝ => c * s) volume volume := by
    refine ⟨measurable_const_mul c, ?_⟩
    have := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
    simp only [smul_eq_mul] at this
    rw [this]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [h1.ae h] with s hs hsI
  refine hs ⟨?_, ?_⟩
  · have := hsI.1; rwa [div_lt_iff₀' hc] at this
  · have := hsI.2; rwa [lt_div_iff₀' hc] at this

namespace CPath

variable {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T)

/-- The localized deviation. -/
noncomputable def W (s : ℝ) (x : E3) : E3 := cutR (1 / 8) x • P.w s x

/-- The gradient of the localized deviation. -/
noncomputable def GW (s : ℝ) (i : Fin 3) (x : E3) : E3 :=
  cutR (1 / 8) x • P.g s i x + fderiv ℝ (cutR (1 / 8)) x (ej i) • P.w s x

/-- The rescaled path `r^{3/2 - d} w(r² s, r y)`. -/
noncomputable def zR (r s : ℝ) (y : E3) : E3 := r ^ (3 / 2 - d) • P.W (r ^ 2 * s) (r • y)

/-- The rescaled gradient. -/
noncomputable def gR (r s : ℝ) (y : E3) (i : Fin 3) : E3 := r ^ (5 / 2 - d) • P.GW (r ^ 2 * s) i (r • y)

theorem W_meas : Measurable (Function.uncurry P.W) := by
  have h : Measurable fun p : ℝ × E3 => cutR (1 / 8) p.2 := (contDiff_cutR _).continuous.measurable.comp measurable_snd
  exact h.smul P.w_meas

theorem GW_meas (i : Fin 3) : Measurable fun p : ℝ × E3 => P.GW p.1 i p.2 := by
  have h : Measurable fun p : ℝ × E3 => cutR (1 / 8) p.2 := (contDiff_cutR _).continuous.measurable.comp measurable_snd
  have h' : Measurable fun p : ℝ × E3 => fderiv ℝ (cutR (1 / 8)) p.2 (ej i) :=
    (contDiff_pd (contDiff_cutR _) _).continuous.measurable.comp measurable_snd
  exact (h.smul (P.g_meas i)).add (h'.smul P.w_meas)

theorem scale_meas (r : ℝ) : Measurable fun p : ℝ × E3 => (r ^ 2 * p.1, r • p.2) :=
  (measurable_fst.const_mul _).prodMk (measurable_snd.const_smul r)

theorem zR_meas (r : ℝ) : Measurable fun p : ℝ × E3 => P.zR r p.1 p.2 := by
  have h := P.W_meas.comp (scale_meas r)
  simp only [Function.comp_def, Function.uncurry] at h
  have hc : Measurable fun _ : ℝ × E3 => r ^ (3 / 2 - d) := measurable_const
  simp only [zR]
  exact hc.smul h

theorem gR_meas (r : ℝ) (i : Fin 3) : Measurable fun p : ℝ × E3 => P.gR r p.1 p.2 i := by
  have h := (P.GW_meas i).comp (scale_meas r)
  simp only [Function.comp_def] at h
  have hc : Measurable fun _ : ℝ × E3 => r ^ (5 / 2 - d) := measurable_const
  simp only [gR]
  exact hc.smul h

theorem dil_mem {f : E3 → E3} (hf : MemLp f 2 (volume : Measure E3)) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    MemLp (fun y => c • f (r • y)) 2 (volume : Measure E3) := by
  have h : MemLp (fun y => f (r • y)) 2 (volume : Measure E3) := Recovery.memLp_dilate hf hr
  exact h.const_smul c

theorem W_mem {s : ℝ} (hs : s ∈ Icc ε T) : MemLp (P.W s) 2 (volume : Measure E3) :=
  smul_memLp (P.w_mem s hs) (contDiff_cutR _).continuous (c := 1) fun x => by
    rw [Real.norm_of_nonneg (cutR_nonneg _ _)]
    exact cutR_le_one _ _

theorem W_le (R s : ℝ) : mss R (P.W s) ≤ mss R (P.w s) := by
  refine lintegral_mono fun x => pow_le_pow_left₀ zero_le ?_ 2
  rw [W, enorm_smul]
  refine mul_le_of_le_one_left' ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (cutR_nonneg _ _)]
  exact ENNReal.ofReal_le_one.2 (cutR_le_one _ _)

/-- The mass on every ball. -/
theorem w_mass {s : ℝ} (hs : s ∈ Icc ε T) (hd : 0 ≤ d) (R : ℝ) : mss R (P.w s) ≤ ENNReal.ofReal (C₁ * max R (√s) ^ (2 * d)) := by
  have hC := P.C₁_pos
  have hs4 : √s ≤ 1 / 4 := (P.sqrt_time hs.2).trans (P.T_le.trans (by norm_num))
  set R' : ℝ := min (max R (√s)) (1 / 4) with hR'
  have h1 : mss R (P.w s) ≤ mss R' (P.w s) := by
    rw [mss, mss, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : E3) R
    · rw [indicator_of_mem hx]
      by_cases hx4 : ‖x‖ < 1 / 4
      · rw [indicator_of_mem (mem_ball_zero_iff.2 (lt_min (lt_max_of_lt_left (mem_ball_zero_iff.1 hx)) hx4))]
      · rw [P.w_zero s x (not_lt.1 hx4)]
        simp
    · rw [indicator_of_notMem hx]
      exact zero_le
  have h0 : 0 ≤ R' := le_min (le_max_of_le_right (Real.sqrt_nonneg _)) (by norm_num)
  refine h1.trans ((P.mass s hs R' (le_min (le_max_right _ _) hs4) (min_le_right _ _)).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 (min_le_left _ _) (by positivity)) hC.le

theorem mem_scale {ε T r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc (ε / r ^ 2) (T / r ^ 2)) : r ^ 2 * s ∈ Icc ε T := by
  have h2 : 0 < r ^ 2 := by positivity
  exact ⟨by have := hs.1; rwa [div_le_iff₀' h2] at this, by have := hs.2; rwa [le_div_iff₀' h2] at this⟩

/-- The scaling of the mass. -/
theorem zR_mss {r : ℝ} (hr : 0 < r) (R s : ℝ) : mss R (P.zR r s) = ENNReal.ofReal (r ^ (-(2 * d))) * mss (r * R) (P.W (r ^ 2 * s)) := by
  have h1 := mss_scale hr R (r ^ (3 / 2 - d)) (P.W (r ^ 2 * s))
  rw [show P.zR r s = fun y => r ^ (3 / 2 - d) • P.W (r ^ 2 * s) (r • y) from rfl, h1]
  congr 2
  rw [← Real.rpow_natCast (r ^ (3 / 2 - d)), ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

theorem zR_mass {r : ℝ} (hr : 0 < r) (hd : 0 ≤ d) {s : ℝ} (hs : s ∈ Icc (ε / r ^ 2) (T / r ^ 2)) {R : ℝ} (hR : 0 ≤ R) :
    mss R (P.zR r s) ≤ ENNReal.ofReal (C₁ * max R (√s) ^ (2 * d)) := by
  have hC := P.C₁_pos
  have hsI := mem_scale hr hs
  have hs0 : 0 ≤ s := le_trans (div_nonneg P.ε_pos.le (by positivity)) hs.1
  rw [P.zR_mss hr]
  refine (mul_le_mul_right ((P.W_le _ _).trans (P.w_mass hsI hd _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : √(r ^ 2 * s) = r * √s := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have e2 : max (r * R) (r * √s) = r * max R (√s) := (mul_max_of_nonneg _ _ hr.le).symm
  rw [e1, e2, Real.mul_rpow hr.le (le_max_of_le_left hR), Real.rpow_neg hr.le]
  have : 0 < r ^ (2 * d) := Real.rpow_pos_of_pos hr _
  field_simp

theorem zR_mem {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc (ε / r ^ 2) (T / r ^ 2)) : MemLp (P.zR r s) 2 (volume : Measure E3) :=
  dil_mem (P.W_mem (mem_scale hr hs)) hr _

/-- A bound for the derivative of the fixed cutoff. -/
theorem exists_cut8 : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, ‖fderiv ℝ (cutR (1 / 8)) x (ej i)‖ ≤ K := by
  obtain ⟨K, hK1, hK⟩ := exists_cutR_bound
  refine ⟨K / (1 / 8), by positivity, fun i x => ?_⟩
  refine ((hK (1 / 8) (by norm_num) x).1 (ej i)).trans (le_of_eq ?_)
  simp

theorem GW_mem {s : ℝ} (hw : MemLp (P.w s) 2 (volume : Measure E3)) (hg : ∀ i, MemLp (P.g s i) 2 (volume : Measure E3)) (i : Fin 3) :
    MemLp (P.GW s i) 2 (volume : Measure E3) := by
  obtain ⟨K, _, hK⟩ := exists_cut8
  exact (smul_memLp (hg i) (contDiff_cutR _).continuous (c := 1) fun x => by
    rw [Real.norm_of_nonneg (cutR_nonneg _ _)]
    exact cutR_le_one _ _).add (smul_memLp hw (contDiff_pd (contDiff_cutR _) _).continuous (hK i))

/-- The rescaled path has the rescaled gradient, for all tests. -/
theorem zR_grad {r : ℝ} (hr : 0 < r) : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (ε / r ^ 2) (T / r ^ 2))),
    (∀ i, MemLp (fun y => P.gR r s y i) 2 (volume : Measure E3)) ∧
    ∀ i : Fin 3, ∀ η : E3 → E3, IsSmoothCompactVec η →
      ∫ y, inner ℝ (P.gR r s y i) (η y) = -∫ y, inner ℝ (P.zR r s y) (partialDerivVec i η y) := by
  have h1 := ae_time_scale (c := r ^ 2) (by positivity) P.slice
  filter_upwards [h1] with s hs
  obtain ⟨hs1, hs2, hs3⟩ := hs
  refine ⟨fun i => dil_mem (P.GW_mem hs1.w_mem hs2 i) hr _, fun i η hη => ?_⟩
  -- the test in the original variables
  set φ : E3 → E3 := fun x => η (r⁻¹ • x) with hφ
  have hφs : ContDiff ℝ ∞ φ := hη.1.comp (contDiff_const_smul _)
  have hφc : HasCompactSupport φ := hη.2.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hsupp : tsupport (cutR (1 / 8)) ⊆ Metric.ball 0 (1 / 4) :=
    (tsupport_cutR (by norm_num)).trans (Metric.closedBall_subset_ball (by norm_num))
  have h2 := hs3.cut hs1.w_mem hs2 (contDiff_cutR (1 / 8)) hsupp i φ ⟨hφs, hφc⟩
  have h3 : ∀ x, fderiv ℝ φ x (ej i) = r⁻¹ • fderiv ℝ η (r⁻¹ • x) (ej i) := fun x => by
    have := ((hη.1.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r⁻¹)).fderiv
    have h4 : fderiv ℝ φ x = _ := this
    rw [h4]
    simp
  have h5 : ∀ y : E3, r⁻¹ • r • y = y := fun y => inv_smul_smul₀ hr.ne' y
  have e1 : ∫ y, inner ℝ (P.gR r s y i) (η y) = r ^ (5 / 2 - d) * ((r ^ 3)⁻¹ * ∫ x, inner ℝ (P.GW (r ^ 2 * s) i x) (φ x)) := by
    have h6 := Recovery.integral_dilate (fun x => (inner ℝ (P.GW (r ^ 2 * s) i x) (φ x) : ℝ)) hr
    rw [smul_eq_mul] at h6
    rw [← h6, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [gR, hφ, h5, real_inner_smul_left]
  have e2 : ∫ y, inner ℝ (P.zR r s y) (partialDerivVec i η y)
      = r ^ (3 / 2 - d) * ((r ^ 3)⁻¹ * (r * ∫ x, inner ℝ (P.W (r ^ 2 * s) x) (fderiv ℝ φ x (ej i)))) := by
    have h6 := Recovery.integral_dilate (fun x => (inner ℝ (P.W (r ^ 2 * s) x) (fderiv ℝ φ x (ej i)) : ℝ)) hr
    rw [smul_eq_mul] at h6
    calc _ = r ^ (3 / 2 - d) * (r * ∫ y, inner ℝ (P.W (r ^ 2 * s) (r • y)) (fderiv ℝ φ (r • y) (ej i))) := by
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [zR, h3, h5, real_inner_smul_left, real_inner_smul_right]
          rw [mul_inv_cancel_left₀ hr.ne']
          rfl
      _ = _ := by rw [h6]; ring
  have e3 : r ^ (5 / 2 - d) = r ^ (3 / 2 - d) * r := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    ring
  change ∫ x, inner ℝ (P.GW (r ^ 2 * s) i x) (φ x) = -∫ x, inner ℝ (P.W (r ^ 2 * s) x) (fderiv ℝ φ x (ej i)) at h2
  rw [e1, e2, h2, e3]
  ring

/-- The rescaled gradient on balls. -/
theorem gR_bound (hd : 0 < d) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (r : ℝ),
    0 < r → √T ≤ r → ∀ R : ℝ, 0 ≤ R → ∫⁻ s in Ioo (ε / r ^ 2) (T / r ^ 2), ∑ i, mss R (fun y => P.gR r s y i)
      ≤ ENNReal.ofReal (C₂ * max R 1 ^ (2 * d)) := by
  obtain ⟨K, hK0, hK⟩ := exists_cut8
  refine ⟨2 * |C₁| + 6 * K ^ 2 * |C₁| + 1, by positivity, fun V ε T P r hr hTr R hR => ?_⟩
  have hC := P.C₁_pos
  rw [abs_of_pos hC]
  have hT0 := P.T_pos
  have hT1 := P.T_le_one
  set ρ : ℝ := max (r * R) (√T) with hρ
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (Real.sqrt_nonneg _)
  set ρ' : ℝ := min ρ (1 / 4) with hρ'
  have hT4 : √T ≤ 1 / 4 := P.T_le.trans (by norm_num)
  have hTρ' : √T ≤ ρ' := le_min (le_max_right _ _) hT4
  have hρ'0 : 0 ≤ ρ' := (Real.sqrt_nonneg _).trans hTρ'
  -- one time
  have h1 : ∀ s i, mss (r * R) (P.GW s i) ≤ 2 * mss ρ' (P.g s i) + 2 * (ENNReal.ofReal K ^ 2 * mss ρ' (P.w s)) := by
    intro s i
    have h2 : mss (r * R) (P.GW s i) ≤ ∫⁻ x in Metric.ball (0 : E3) ρ', (2 * ‖P.g s i x‖ₑ ^ 2 + 2 * (ENNReal.ofReal K ^ 2 * ‖P.w s x‖ₑ ^ 2)) := by
      rw [mss, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : E3) (r * R)
      · rw [indicator_of_mem hx]
        by_cases hx4 : ‖x‖ < 1 / 4
        · rw [indicator_of_mem (mem_ball_zero_iff.2 (lt_min (lt_max_of_lt_left (mem_ball_zero_iff.1 hx)) hx4))]
          refine (enorm_add_sq_le' _ _).trans (add_le_add ?_ ?_)
          · refine mul_le_mul_right (pow_le_pow_left₀ zero_le ?_ 2) _
            rw [enorm_smul]
            refine mul_le_of_le_one_left' ?_
            rw [← ofReal_norm, Real.norm_of_nonneg (cutR_nonneg _ _)]
            exact ENNReal.ofReal_le_one.2 (cutR_le_one _ _)
          · rw [enorm_smul, mul_pow]
            refine mul_le_mul_right (mul_le_mul_left (pow_le_pow_left₀ zero_le ?_ 2) _) _
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hK i x)
        · have h3 : 1 / 8 < ‖x‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 hx4)
          rw [GW, cutR_zero (by norm_num) h3.le, fderiv_cutR_zero (by norm_num) h3]
          simp
      · rw [indicator_of_notMem hx]
        exact zero_le
    refine h2.trans (le_of_eq ?_)
    have hm : Measurable fun x => 2 * (ENNReal.ofReal K ^ 2 * ‖P.w s x‖ₑ ^ 2) :=
      (((P.w_meas.comp measurable_prodMk_left).enorm.pow_const 2).const_mul _).const_mul _
    rw [lintegral_add_right _ hm, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by finiteness)]
    rfl
  -- the scaling
  have h2 : ∀ s i, mss R (fun y => P.gR r s y i) = ENNReal.ofReal (r ^ (2 - 2 * d)) * mss (r * R) (P.GW (r ^ 2 * s) i) := fun s i => by
    have h3 := mss_scale hr R (r ^ (5 / 2 - d)) (P.GW (r ^ 2 * s) i)
    rw [show (fun y => P.gR r s y i) = fun y => r ^ (5 / 2 - d) • P.GW (r ^ 2 * s) i (r • y) from rfl, h3]
    congr 2
    rw [← Real.rpow_natCast (r ^ (5 / 2 - d)), ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  simp only [h2, ← Finset.mul_sum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time_scale (by positivity) ε T (fun t => ∑ i, mss (r * R) (P.GW t i))]
  have hρd : 0 ≤ ρ ^ (2 * d) := Real.rpow_nonneg hρ0 _
  have h3 : ∫⁻ t in Ioo ε T, ∑ i, mss (r * R) (P.GW t i) ≤ ENNReal.ofReal ((2 * C₁ + 6 * K ^ 2 * C₁) * ρ ^ (2 * d)) := by
    calc _ ≤ ∫⁻ t in Ioo ε T, (2 * (∑ i, mss ρ' (P.g t i)) + 6 * (ENNReal.ofReal K ^ 2 * mss ρ' (P.w t))) := by
          refine lintegral_mono fun t => ((Finset.sum_le_sum fun i _ => h1 t i).trans (le_of_eq ?_))
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ = 2 * (∫⁻ t in Ioo ε T, ∑ i, mss ρ' (P.g t i)) + 6 * (ENNReal.ofReal K ^ 2 * ∫⁻ t in Ioo ε T, mss ρ' (P.w t)) := by
          rw [lintegral_add_right _ (((P.meas_mss_w ρ').const_mul _).const_mul _), lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by finiteness)]
      _ ≤ 2 * ENNReal.ofReal (C₁ * ρ ^ (2 * d)) + 6 * (ENNReal.ofReal K ^ 2 * ENNReal.ofReal (C₁ * ρ ^ (2 * d))) := by
          have g1 : ENNReal.ofReal (C₁ * ρ' ^ (2 * d)) ≤ ENNReal.ofReal (C₁ * ρ ^ (2 * d)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ'0 (min_le_left _ _) (by positivity)) hC.le)
          refine add_le_add (mul_le_mul_right ((P.dis ρ' hTρ' (min_le_right _ _)).trans g1) _)
            (mul_le_mul_right (mul_le_mul_right ?_ _) _)
          calc ∫⁻ t in Ioo ε T, mss ρ' (P.w t) ≤ ∫⁻ _t in Ioo ε T, ENNReal.ofReal (C₁ * ρ ^ (2 * d)) :=
                setLIntegral_mono' measurableSet_Ioo fun t ht =>
                  (P.mass t (Ioo_subset_Icc_self ht) ρ' ((P.sqrt_time ht.2.le).trans hTρ') (min_le_right _ _)).trans g1
            _ = ENNReal.ofReal (C₁ * ρ ^ (2 * d)) * ENNReal.ofReal (T - ε) := by rw [setLIntegral_const, Real.volume_Ioo]
            _ ≤ ENNReal.ofReal (C₁ * ρ ^ (2 * d)) * 1 := by
                refine mul_le_mul_right (ENNReal.ofReal_le_one.2 ?_) _
                linarith [P.ε_pos]
            _ = _ := mul_one _
      _ = _ := by
          have h4 : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          have h6 : ∀ x : ℝ, (6 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (6 * x) := fun x => by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          rw [h4, ← ENNReal.ofReal_pow hK0, ← ENNReal.ofReal_mul (by positivity), h6, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  refine (mul_le_mul_right (mul_le_mul_right h3 _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : ρ ≤ r * max R 1 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_one]
    exact max_le_max le_rfl hTr
  have h6 : ρ ^ (2 * d) ≤ r ^ (2 * d) * max R 1 ^ (2 * d) := by
    rw [← Real.mul_rpow hr.le (le_max_of_le_left hR)]
    exact Real.rpow_le_rpow hρ0 h5 (by positivity)
  have h7 : r ^ (2 - 2 * d) * ((r ^ 2)⁻¹ * r ^ (2 * d)) = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
    have : 2 - 2 * d + (-2 + 2 * d) = 0 := by ring
    rw [this, Real.rpow_zero]
  have h8 : 0 ≤ max R 1 ^ (2 * d) := Real.rpow_nonneg (le_max_of_le_left hR) _
  calc r ^ (2 - 2 * d) * ((r ^ 2)⁻¹ * ((2 * C₁ + 6 * K ^ 2 * C₁) * ρ ^ (2 * d)))
      ≤ r ^ (2 - 2 * d) * ((r ^ 2)⁻¹ * ((2 * C₁ + 6 * K ^ 2 * C₁) * (r ^ (2 * d) * max R 1 ^ (2 * d)))) := by gcongr
    _ = (r ^ (2 - 2 * d) * ((r ^ 2)⁻¹ * r ^ (2 * d))) * ((2 * C₁ + 6 * K ^ 2 * C₁) * max R 1 ^ (2 * d)) := by ring
    _ = (2 * C₁ + 6 * K ^ 2 * C₁) * max R 1 ^ (2 * d) := by rw [h7, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h8

end CPath

end NoFeller.Pth
