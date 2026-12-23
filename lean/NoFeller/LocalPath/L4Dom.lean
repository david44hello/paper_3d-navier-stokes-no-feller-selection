-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.L4
public import NoFeller.LocalPath.PressUniq
import Mathlib

@[expose] public section

/-!
# The interpolation inequality in `L⁴` on every domain, and fields of the domain near the center
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-! ### Fields of the domain on a ball -/

/-- The part of a function on the domain in the ball of radius `R`, as a function on `ℝ³`. -/
noncomputable def onB {F : Type*} [NormedAddCommGroup F] (R : ℝ) (f : E3 → F) : E3 → F := (Metric.ball (0 : E3) R).indicator f

theorem ball_sub_cell {R : ℝ} (hR : R ≤ 1 / 2) : Metric.ball (0 : E3) R ⊆ Stp.cell D :=
  (Metric.ball_subset_ball hR).trans (ball_subset_cell D)

theorem vol_restrict_ball {R : ℝ} (hR : R ≤ 1 / 2) :
    D.vol.restrict (Metric.ball (0 : E3) R) = (volume : Measure E3).restrict (Metric.ball 0 R) := by
  rw [vol_eq, Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (ball_sub_cell hR)]

theorem onB_memLp {F : Type*} [NormedAddCommGroup F] {R : ℝ} (hR : R ≤ 1 / 2) {f : E3 → F} {p : ℝ≥0∞} (hf : MemLp f p D.vol) :
    MemLp (onB R f) p (volume : Measure E3) := by
  rw [onB, memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet, ← vol_restrict_ball (D := D) hR]
  exact hf.restrict _

/-- An integral over the domain of a function that vanishes outside the ball. -/
theorem integral_ball_dom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} (hR : R ≤ 1 / 2) {f : E3 → F}
    (h : ∀ x ∈ Stp.cell D, x ∉ Metric.ball (0 : E3) R → f x = 0) :
    ∫ x, f x ∂D.vol = ∫ x in Metric.ball (0 : E3) R, f x := by
  rw [← vol_restrict_ball (D := D) hR]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [ae_mem_cell D] with x hx hxB using h x hx hxB

theorem lintegral_ball_dom {R : ℝ} (hR : R ≤ 1 / 2) (f : E3 → ℝ≥0∞) :
    ∫⁻ x in Metric.ball (0 : E3) R, f x ∂D.vol = ∫⁻ x in Metric.ball (0 : E3) R, f x := by
  rw [vol_restrict_ball hR]

/-- The value of an extended test on the cell. -/
theorem ext_cell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) {x : E3} (hx : x ∈ Stp.cell D) : D.ext f x = f x := ext_apply_cell D f hx

theorem tsupp_half {F : Type*} [NormedAddCommGroup F] {f : E3 → F} {R : ℝ} (hR : R ≤ 1 / 2)
    (h : tsupport f ⊆ Metric.ball 0 R) : tsupport f ⊆ Metric.ball 0 (1 / 2) := h.trans (Metric.ball_subset_ball hR)

theorem zero_of_supp {F : Type*} [NormedAddCommGroup F] {f : E3 → F} {R : ℝ}
    (h : tsupport f ⊆ Metric.ball 0 R) {x : E3} (hx : x ∉ Metric.ball (0 : E3) R) : f x = 0 := by
  by_contra h0
  exact hx (h (subset_tsupport f h0))

theorem fderiv_zero_of_supp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F} {R : ℝ}
    (h : tsupport f ⊆ Metric.ball 0 R) {x : E3} (hx : x ∉ Metric.ball (0 : E3) R) : fderiv ℝ f x = 0 := by
  by_contra h0
  exact hx (h (support_fderiv_subset ℝ h0))

theorem fderiv_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F}
    (h : tsupport f ⊆ Metric.ball 0 (1 / 2)) {x : E3} (hx : x ∈ Stp.cell D) : fderiv ℝ (D.ext f) x = fderiv ℝ f x :=
  (ext_eventuallyEq D h hx).fderiv_eq

/-- A pairing on the domain with a test near the center. -/
theorem pair_onB {R : ℝ} (hR : R ≤ 1 / 2) (v : E3 → E3) {η : E3 → E3} (hη : ∀ x, x ∉ Metric.ball (0 : E3) R → η x = 0)
    {η' : E3 → E3} (h' : ∀ x ∈ Stp.cell D, η' x = η x) :
    ∫ x, inner ℝ (v x) (η' x) ∂D.vol = ∫ x, inner ℝ (onB R v x) (η x) := by
  rw [integral_ball_dom hR fun x hx hxB => by rw [h' x hx, hη x hxB, inner_zero_right]]
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hxB : x ∈ Metric.ball (0 : E3) R
  · simp only [indicator_of_mem hxB, onB, h' x (ball_sub_cell hR hxB)]
  · simp only [indicator_of_notMem hxB, hη x hxB, inner_zero_right]

/-- The weak gradient near the center. -/
theorem WG_of_dom {R : ℝ} (hR : R ≤ 1 / 2) {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) :
    WG R (onB R u) fun i => onB R (g i) := by
  intro i η hη hs
  have hs' := tsupp_half hR hs
  have h1 := h _ (isTest_ext D hη.1 hs') i
  rw [pair_onB hR (g i) (fun x hx => zero_of_supp hs hx) (fun x hx => ext_cell η hx),
    pair_onB hR u (η := fun x => fderiv ℝ η x (ej i)) (fun x hx => by rw [fderiv_zero_of_supp hs hx]; rfl)
      (fun x hx => by rw [fderiv_ext hs' hx])] at h1
  exact h1

theorem mss_onB {F : Type*} [NormedAddCommGroup F] {R R₀ : ℝ} (hR : R ≤ R₀) (f : E3 → F) : mss R (onB R₀ f) = mss R f := by
  refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
  simp only [onB]
  rw [indicator_of_mem (Metric.ball_subset_ball hR hx)]

theorem mss_le_dom {F : Type*} [NormedAddCommGroup F] {R : ℝ} (hR : R ≤ 1 / 2) (f : E3 → F) :
    mss R f ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂D.vol := by
  rw [mss, ← lintegral_ball_dom (D := D) hR]
  exact setLIntegral_le_lintegral _ _

/-! ### The global inequality -/

theorem shift_close {x y : E3} (hx : x ∈ Stp.cell D) (h : D.shift y x ∈ Metric.ball y (1 / 8)) :
    x ∈ Metric.ball (0 : E3) (1 / 8) := by
  rw [mem_ball_iff_norm] at h
  rw [mem_ball_zero_iff]
  have tor : x ∈ cube → ‖wrap3 (x + y) - y‖ < 1 / 8 → ‖x‖ < 1 / 8 := fun hx h => by
    obtain ⟨k, hk⟩ := NoFeller.wrap3_eq (x + y)
    rw [hk, show x + y + latt k - y = x + latt k by abel] at h
    have h1 := wrap3_of_close (x := x) (k := k) (by linarith)
    rw [wrap3_of_mem hx] at h1
    rwa [← h1] at h
  cases D
  · have h1 : x + y - y = x := by abel
    change ‖x + y - y‖ < 1 / 8 at h
    rwa [h1] at h
  · exact tor hx h
  · exact tor hx h

theorem half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The statement of `l4_ball` for a constant. -/
def L4B (C : ℝ≥0) : Prop := ∀ (R R₀ : ℝ) (u : E3 → E3) (g : Fin 3 → E3 → E3), 0 < R → R < R₀ → WG R₀ u g →
    MemLp u 2 (volume : Measure E3) → (∀ i, MemLp (g i) 2 (volume : Measure E3)) →
    ∫⁻ x in Metric.ball (0 : E3) (R / 2), ‖u x‖ₑ ^ 4 ≤ C * mss R u ^ (1 / 2 : ℝ)
      * ((∑ i, mss R (g i)) + ENNReal.ofReal R⁻¹ ^ 2 * mss R u) ^ (3 / 2 : ℝ)

theorem mss_tr_le (y : E3) (v : D.L2) : mss (1 / 4) (onB (3 / 8) (D.tr y v)) ≤ ‖v‖ₑ ^ 2 := by
  rw [mss_onB (by norm_num)]
  refine (mss_le_dom (D := D) (by norm_num) _).trans (le_of_eq ?_)
  rw [← enorm_sq_L2, LinearIsometry.enorm_map]

theorem lint_preimage (y : E3) {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in Metric.ball y (1 / 8), G x ∂D.vol ≤ ∫⁻ x in Metric.ball (0 : E3) (1 / 8), G (D.shift y x) ∂D.vol := by
  have hm := D.measurePreserving_shift y
  have e2 : ∫⁻ x in Metric.ball y (1 / 8), G x ∂D.vol
      = ∫⁻ x, (Metric.ball y (1 / 8)).indicator G (D.shift y x) ∂D.vol := by
    rw [hm.lintegral_comp (hG.indicator measurableSet_ball), lintegral_indicator measurableSet_ball]
  rw [e2, ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_cell D] with x hx
  by_cases hxB : D.shift y x ∈ Metric.ball y (1 / 8)
  · rw [indicator_of_mem hxB, indicator_of_mem (shift_close hx hxB)]
  · rw [indicator_of_notMem hxB]
    exact zero_le

/-- The integral over a small ball of the torus as an integral over the ball at the center. -/
theorem four_ball_le (y : E3) (u : D.L2) : ∫⁻ x in Metric.ball y (1 / 8), ‖u x‖ₑ ^ 4 ∂D.vol
    ≤ ∫⁻ x in Metric.ball (0 : E3) (1 / 4 / 2), ‖onB (3 / 8) (D.tr y u) x‖ₑ ^ 4 := by
  have e0 : (1 / 4 / 2 : ℝ) = 1 / 8 := by norm_num
  rw [e0]
  refine (lint_preimage y (((Lp.stronglyMeasurable u).measurable.enorm).pow_const 4)).trans ?_
  rw [← lintegral_ball_dom (D := D) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) (fun x => ‖onB (3 / 8) (D.tr y u) x‖ₑ ^ 4)]
  refine le_of_eq (setLIntegral_congr_fun_ae measurableSet_ball ?_)
  filter_upwards [D.tr_shift y u] with x hx hxB
  have h1 : onB (3 / 8) (D.tr y u) x = D.tr y u x := indicator_of_mem (Metric.ball_subset_ball (by norm_num) hxB) _
  rw [h1, hx]

theorem l4_piece {C : ℝ≥0} (hC : L4B C) {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (y : E3) :
    ∫⁻ x in Metric.ball y (1 / 8), ‖u x‖ₑ ^ 4 ∂D.vol
      ≤ C * ‖u‖ₑ * (16 * ((∑ i, ‖g i‖ₑ ^ 2) + ‖u‖ₑ ^ 2)) ^ (3 / 2 : ℝ) := by
  have hr : (3 / 8 : ℝ) ≤ 1 / 2 := by norm_num
  have h3 := hC (1 / 4) (3 / 8) (onB (3 / 8) (D.tr y u)) (fun i => onB (3 / 8) (D.tr y (g i))) (by norm_num) (by norm_num)
    (WG_of_dom hr (Dom.IsWeakGrad.tr h y)) (onB_memLp hr (Lp.memLp _)) (fun i => onB_memLp hr (Lp.memLp _))
  refine (four_ball_le y u).trans (h3.trans ?_)
  have h6 : (∑ i, mss (1 / 4) (onB (3 / 8) (D.tr y (g i))))
      + ENNReal.ofReal (1 / 4 : ℝ)⁻¹ ^ 2 * mss (1 / 4) (onB (3 / 8) (D.tr y u)) ≤ 16 * ((∑ i, ‖g i‖ₑ ^ 2) + ‖u‖ₑ ^ 2) := by
    have e3 : ENNReal.ofReal (1 / 4 : ℝ)⁻¹ ^ 2 = 16 := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, ENNReal.ofReal_ofNat]
      norm_num
    rw [e3, mul_add]
    refine add_le_add ?_ (mul_le_mul_right (mss_tr_le y u) _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (mss_tr_le y (g i)).trans ?_
    exact le_mul_of_one_le_left' (by norm_num)
  have h7 := ENNReal.rpow_le_rpow h6 (z := 3 / 2) (by norm_num)
  have h8 : mss (1 / 4) (onB (3 / 8) (D.tr y u)) ^ (1 / 2 : ℝ) ≤ ‖u‖ₑ := by
    have := ENNReal.rpow_le_rpow (mss_tr_le y u) (z := 1 / 2) (by norm_num)
    rwa [half_sq] at this
  exact mul_le_mul' (mul_le_mul_right h8 _) h7

/-- **The interpolation inequality on the domain.** -/
theorem l4_dom (D : Dom) : ∃ C : ℝ≥0, ∀ (u : D.L2) (g : Fin 3 → D.L2), D.IsWeakGrad u g →
    ∫⁻ x, ‖u x‖ₑ ^ 4 ∂D.vol ≤ C * ‖u‖ₑ * ((∑ i, ‖g i‖ₑ ^ 2) + ‖u‖ₑ ^ 2) ^ (3 / 2 : ℝ) := by
  by_cases hD : D = .space
  · subst hD
    obtain ⟨C, hC⟩ := l4_space
    refine ⟨C, fun u g h => ?_⟩
    have h1 := hC u (fun i => g i) (Lp.memLp u) (fun i => Lp.memLp (g i)) fun i η hη => h η (isTest_space_vec.2 hη) i
    refine h1.trans ?_
    have e1 : ∫⁻ x, ‖u x‖ₑ ^ 2 = ‖u‖ₑ ^ 2 := (enorm_sq_L2 (D := Dom.space) u).symm
    have e2 : ∀ i, ∫⁻ x, ‖g i x‖ₑ ^ 2 = ‖g i‖ₑ ^ 2 := fun i => (enorm_sq_L2 (D := Dom.space) (g i)).symm
    simp only [e1, e2, half_sq]
    refine mul_le_mul_right (ENNReal.rpow_le_rpow le_self_add (by norm_num)) _
  · obtain ⟨C, hC⟩ := l4_ball
    -- finitely many small balls cover the cube
    obtain ⟨t, _, ht⟩ := (isCompact_closedBall (0 : E3) 1).elim_nhds_subcover
      (fun y => Metric.ball y (1 / 8)) (fun y _ => Metric.ball_mem_nhds y (by norm_num))
    refine ⟨t.card * (C * 16 ^ (3 / 2 : ℝ)), fun u g h => ?_⟩
    have hcov : ∀ x ∈ Stp.cell D, ∃ y ∈ t, x ∈ Metric.ball y (1 / 8) := fun x hx => by
      have h1 : x ∈ Metric.closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff]
        cases D
        · exact absurd rfl hD
        all_goals exact cube_norm_le hx
      simpa using ht h1
    have hu : Measurable fun x => ‖u x‖ₑ ^ 4 := ((Lp.stronglyMeasurable u).measurable.enorm).pow_const 4
    calc ∫⁻ x, ‖u x‖ₑ ^ 4 ∂D.vol
        ≤ ∫⁻ x, ∑ y ∈ t, (Metric.ball y (1 / 8)).indicator (fun x => ‖u x‖ₑ ^ 4) x ∂D.vol := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_cell D] with x hx
          obtain ⟨y, hy, hxy⟩ := hcov x hx
          refine le_trans ?_ (Finset.single_le_sum (f := fun y => (Metric.ball y (1 / 8)).indicator (fun x => ‖u x‖ₑ ^ 4) x)
            (fun _ _ => zero_le) hy)
          rw [indicator_of_mem hxy]
      _ = ∑ y ∈ t, ∫⁻ x in Metric.ball y (1 / 8), ‖u x‖ₑ ^ 4 ∂D.vol := by
          rw [lintegral_finsetSum _ fun y _ => hu.indicator measurableSet_ball]
          exact Finset.sum_congr rfl fun y _ => lintegral_indicator measurableSet_ball _
      _ ≤ ∑ _y ∈ t, C * ‖u‖ₑ * (16 * ((∑ i, ‖g i‖ₑ ^ 2) + ‖u‖ₑ ^ 2)) ^ (3 / 2 : ℝ) :=
          Finset.sum_le_sum fun y _ => l4_piece hC h y
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          push_cast
          rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 3 / 2), ENNReal.coe_ofNat]
          ring

end NoFeller.Pth
