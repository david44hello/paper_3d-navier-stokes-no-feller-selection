-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.FluxFour
public import NoFeller.LocalPath.LimitZero
import Mathlib

@[expose] public section

/-!
# The right side of the equation, tested with a field near the center
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The square root of the volume of the unit ball. -/
noncomputable def v0 : ℝ≥0∞ := (volume (Metric.ball (0 : E3) 1)) ^ (1 / 2 : ℝ)

theorem v0_ne_top : v0 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne

theorem vol_half {r : ℝ} (hr : 0 < r) : (volume (Metric.ball (0 : E3) r)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (r * √r) * v0 := by
  rw [Measure.addHaar_ball _ _ hr.le, sqrt_mul, v0]
  congr 1
  have e1 : (r ^ Module.finrank ℝ E3 : ℝ) = (r * √r) ^ 2 := by
    have : Module.finrank ℝ E3 = 3 := by simp
    rw [this, mul_pow, Real.sq_sqrt hr.le]
    ring
  rw [e1, ENNReal.ofReal_pow (by positivity), sqrt_sq']

/-- A test at a scale: support in the ball of radius `ρ` and bounds for the derivatives. -/
structure ScTest (φ : E3 → E3) (ρ A B : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  supp : ∀ x, ρ < ‖x‖ → φ =ᶠ[𝓝 x] fun _ => 0
  grad : ∀ x v, ‖fderiv ℝ φ x v‖ ≤ A * ‖v‖
  lap : ∀ x, ‖lap3 φ x‖ ≤ B

theorem ScTest.zero {φ : E3 → E3} {ρ A B : ℝ} (h : ScTest φ ρ A B) {x : E3} (hx : ρ < ‖x‖) :
    lap3 φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  have h1 := h.supp x hx
  refine ⟨?_, by rw [h1.fderiv_eq]; simp⟩
  rw [lap3_congr h1]
  simp [lap3]

theorem ej_norm (j : Fin 3) : ‖(ej j : E3)‖ = 1 := by simp

theorem ScTest.div {φ : E3 → E3} {ρ A B : ℝ} (h : ScTest φ ρ A B) (x : E3) : |div3 φ x| ≤ 3 * A := by
  rw [div3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin 3, |fderiv ℝ φ x (ej i) i| ≤ ∑ _i : Fin 3, A := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (PiLp.norm_apply_le (fderiv ℝ φ x (ej i)) i).trans (h.grad x (ej i))
        rwa [ej_norm, mul_one] at h1
    _ = 3 * A := by simp

variable {V w : E3 → E3} {Df : Fin 3 → E3 → E3} {q : E3 → ℝ}

/-- The integrand of the right side of the equation. -/
theorem fluxT_point {φ : E3 → E3} {ρ A B : ℝ} (h : ScTest φ ρ A B) (V w : E3 → E3) (Df : Fin 3 → E3 → E3) (q : E3 → ℝ) (x : E3) :
    ‖inner ℝ (w x) (lap3 φ x) + inner ℝ (V x) (fderiv ℝ φ x (w x)) + inner ℝ (w x) (fderiv ℝ φ x (V x))
      + inner ℝ (w x) (fderiv ℝ φ x (w x)) + ∑ j, inner ℝ (Df j x) (fderiv ℝ φ x (ej j)) + q x * div3 φ x‖ₑ
      ≤ ENNReal.ofReal B * ‖w x‖ₑ + ENNReal.ofReal A * (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖w x‖ₑ ^ 2 + (∑ j, ‖Df j x‖ₑ) + 3 * ‖q x‖ₑ) := by
  have hg : ∀ v, ‖fderiv ℝ φ x v‖ₑ ≤ ENNReal.ofReal A * ‖v‖ₑ := fun v => by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul h.A_nonneg]
    exact ENNReal.ofReal_le_ofReal (h.grad x v)
  have hl : ‖lap3 φ x‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.lap x)
  have hd : ‖div3 φ x‖ₑ ≤ 3 * ENNReal.ofReal A := by
    have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal A = ENNReal.ofReal (3 * A) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [← ofReal_norm, h3]
    exact ENNReal.ofReal_le_ofReal (h.div x)
  have hin : ∀ a b c : E3, ‖b‖ₑ ≤ ENNReal.ofReal A * ‖c‖ₑ → ‖(inner ℝ a b : ℝ)‖ₑ ≤ ENNReal.ofReal A * (‖a‖ₑ * ‖c‖ₑ) := fun a b c hb => by
    refine (enorm_inner_le_enorm _ _).trans ((mul_le_mul_right hb _).trans (le_of_eq ?_))
    ring
  have t1 : ‖(inner ℝ (w x) (lap3 φ x) : ℝ)‖ₑ ≤ ENNReal.ofReal B * ‖w x‖ₑ := by
    refine (enorm_inner_le_enorm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_left hl _
  have t2 := hin (V x) _ _ (hg (w x))
  have t3 := hin (w x) _ _ (hg (V x))
  have t4 := hin (w x) _ _ (hg (w x))
  have t5 : ‖∑ j, (inner ℝ (Df j x) (fderiv ℝ φ x (ej j)) : ℝ)‖ₑ ≤ ENNReal.ofReal A * ∑ j, ‖Df j x‖ₑ := by
    refine (enorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (hin (Df j x) _ _ (hg (ej j))).trans (le_of_eq ?_)
    have : ‖(ej j : E3)‖ₑ = 1 := by
      rw [← ofReal_norm, ej_norm, ENNReal.ofReal_one]
    rw [this, mul_one]
  have t6 : ‖q x * div3 φ x‖ₑ ≤ ENNReal.ofReal A * (3 * ‖q x‖ₑ) := by
    rw [enorm_mul]
    refine (mul_le_mul_right hd _).trans (le_of_eq ?_)
    ring
  refine (enorm_add_le _ _).trans ((add_le_add ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
    (add_le_add ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5)) t6).trans (le_of_eq ?_))
  ring

/-- **The right side of the equation at one time.** -/
theorem Slice.test_le : ∃ C : ℝ≥0, ∀ (V w : E3 → E3) (Df : Fin 3 → E3 → E3) (q : E3 → ℝ) (φ : E3 → E3) (ρ A B : ℝ), 0 < ρ → ρ ≤ 1 / 8 →
    Slice V w Df q → ScTest φ ρ A B →
    ‖fluxT V w Df q φ‖ₑ ≤ C * (ENNReal.ofReal B * (ENNReal.ofReal (ρ * √ρ) * mss ρ w ^ (1 / 2 : ℝ))
      + ENNReal.ofReal A * (ENNReal.ofReal (ρ * √ρ) * (yS V w Df + fourS ρ w)
        + ENNReal.ofReal (ρ * √ρ) ^ 2 * (farS ρ w + yS V w Df + topS w q) + mss ρ w)) := by
  obtain ⟨C, hC⟩ := Slice.press
  set v : ℝ≥0 := v0.toNNReal with hv
  have hvv : (v : ℝ≥0∞) = v0 := ENNReal.coe_toNNReal v0_ne_top
  refine ⟨v + 5 * v + 3 * C * v + 3 * C * v ^ 2 + 1, fun V w Df q φ ρ A B hρ hρ' S h => ?_⟩
  obtain ⟨q₁, Q, hq₁, hn₁, hQ, hqb⟩ := hC V w Df q ρ hρ hρ' S
  set Bs : Set E3 := Metric.ball 0 ρ with hBs
  set μ : Measure E3 := (volume : Measure E3).restrict Bs with hμ
  have hB4 : Bs ⊆ Metric.ball 0 (1 / 4) := Metric.ball_subset_ball (by linarith)
  have aw : AEMeasurable (fun x => ‖w x‖ₑ) μ := S.w_mem.aestronglyMeasurable.restrict.enorm
  have aV : AEMeasurable (fun x => ‖V x‖ₑ) μ := (S.V_meas.mono_set hB4).enorm
  have aD : ∀ j, AEMeasurable (fun x => ‖Df j x‖ₑ) μ := fun j => (S.D_mem j).aestronglyMeasurable.restrict.enorm
  have aq : AEMeasurable (fun x => ‖q₁ x‖ₑ) μ := hq₁.restrict.enorm
  have hvol : (∫⁻ _x, 1 ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ENNReal.ofReal (ρ * √ρ) * v0 := by
    have h0 : ∫⁻ _x, (1 : ℝ≥0∞) ^ 2 ∂μ = volume Bs := by
      rw [one_pow, lintegral_one, hμ, Measure.restrict_apply_univ]
    rw [h0, ← vol_half hρ]
  -- reduction to the ball
  have h1 : ‖fluxT V w Df q φ‖ₑ ≤ ∫⁻ x, (ENNReal.ofReal B * ‖w x‖ₑ + ENNReal.ofReal A * (2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖w x‖ₑ ^ 2
      + (∑ j, ‖Df j x‖ₑ) + 3 * (‖q₁ x‖ₑ + Q))) ∂μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [hμ, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hqb, ae_ne_sphere hρ] with x h2 h3
    by_cases hx : x ∈ Bs
    · rw [indicator_of_mem hx]
      refine (fluxT_point h V w Df q x).trans ?_
      gcongr
      exact h2 hx
    · have h4 : ρ < ‖x‖ := lt_of_le_of_ne (by simpa [hBs] using hx) (Ne.symm h3)
      obtain ⟨z1, z2⟩ := h.zero h4
      have z3 : div3 φ x = 0 := by rw [div3, z2]; simp
      rw [z1, z2, z3]
      simp
  refine h1.trans ?_
  have a2 : AEMeasurable (fun x => 2 * (‖V x‖ₑ * ‖w x‖ₑ)) μ := (aV.mul aw).const_mul _
  have a3 : AEMeasurable (fun x => ‖w x‖ₑ ^ 2) μ := aw.pow_const 2
  have a4 : AEMeasurable (fun x => ∑ j, ‖Df j x‖ₑ) μ := Finset.aemeasurable_fun_sum _ fun j _ => aD j
  have a1 : AEMeasurable (fun x => ENNReal.ofReal B * ‖w x‖ₑ) μ := aw.const_mul _
  have a23 : AEMeasurable (fun x => 2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖w x‖ₑ ^ 2) μ := a2.add a3
  have a234 : AEMeasurable (fun x => 2 * (‖V x‖ₑ * ‖w x‖ₑ) + ‖w x‖ₑ ^ 2 + ∑ j, ‖Df j x‖ₑ) μ := a23.add a4
  rw [lintegral_add_left' a1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' a234, lintegral_add_left' a23, lintegral_add_left' a2, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum' _ fun j _ => aD j]
  set X : ℝ≥0∞ := ENNReal.ofReal (ρ * √ρ) with hX
  have one_mem : AEMeasurable (fun _ : E3 => (1 : ℝ≥0∞)) μ := aemeasurable_const
  have t1 : ∫⁻ x, ‖w x‖ₑ ∂μ ≤ mss ρ w ^ (1 / 2 : ℝ) * (X * v0) := by
    have := hold2' aw one_mem (a := mss ρ w ^ (1 / 2 : ℝ)) (b := X * v0) le_rfl hvol.le
    simpa only [mul_one] using this
  have hY1 : (∫⁻ x, (‖V x‖ₑ * ‖w x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ yS V w Df := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_self_add
    simp only [mul_pow]
    exact lintegral_mono_set hB4
  have t2 : ∫⁻ x, ‖V x‖ₑ * ‖w x‖ₑ ∂μ ≤ yS V w Df * (X * v0) := by
    have := hold2' (aV.mul aw) one_mem (a := yS V w Df) (b := X * v0) hY1 hvol.le
    simpa only [mul_one, Pi.mul_apply] using this
  have t4 : ∀ j, ∫⁻ x, ‖Df j x‖ₑ ∂μ ≤ yS V w Df * (X * v0) := fun j => by
    have h5 : (∫⁻ x, ‖Df j x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ yS V w Df := by
      refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_add_self
      exact (setLIntegral_le_lintegral _ _).trans
        (Finset.single_le_sum (f := fun j => ∫⁻ x, ‖Df j x‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j))
    have := hold2' (aD j) one_mem (a := yS V w Df) (b := X * v0) h5 hvol.le
    simpa only [mul_one] using this
  have t5 : ∫⁻ x, (‖q₁ x‖ₑ + Q) ∂μ ≤ C * (yS V w Df + fourS ρ w) * (X * v0) + Q * (X * v0) ^ 2 := by
    rw [lintegral_add_right _ measurable_const, lintegral_const]
    refine add_le_add ?_ (le_of_eq ?_)
    · have h5 : (∫⁻ x, ‖q₁ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ C * (yS V w Df + fourS ρ w) :=
        (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)).trans hn₁
      have := hold2' aq one_mem (b := X * v0) h5 hvol.le
      simpa only [mul_one] using this
    · congr 1
      rw [← hvol]
      simp only [one_pow, lintegral_one]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  set m : ℝ≥0∞ := mss ρ w with hm
  set y : ℝ≥0∞ := yS V w Df with hy
  set F : ℝ≥0∞ := fourS ρ w with hF
  set Z : ℝ≥0∞ := farS ρ w + y + topS w q with hZ
  calc ENNReal.ofReal B * ∫⁻ x, ‖w x‖ₑ ∂μ + ENNReal.ofReal A * (2 * ∫⁻ x, ‖V x‖ₑ * ‖w x‖ₑ ∂μ + ∫⁻ x, ‖w x‖ₑ ^ 2 ∂μ
        + ∑ j, ∫⁻ x, ‖Df j x‖ₑ ∂μ + 3 * ∫⁻ x, (‖q₁ x‖ₑ + Q) ∂μ)
      ≤ ENNReal.ofReal B * (m ^ (1 / 2 : ℝ) * (X * v0)) + ENNReal.ofReal A * (2 * (y * (X * v0)) + m
        + ∑ _j : Fin 3, y * (X * v0) + 3 * (C * (y + F) * (X * v0) + (C * Z) * (X * v0) ^ 2)) := by
          gcongr with j
          · exact le_rfl
          · exact t4 j
          · refine t5.trans ?_
            gcongr
    _ = v0 * (ENNReal.ofReal B * (X * m ^ (1 / 2 : ℝ))) + (5 * v0) * (ENNReal.ofReal A * (X * y)) + (3 * C * v0) * (ENNReal.ofReal A * (X * (y + F)))
        + (3 * C * v0 ^ 2) * (ENNReal.ofReal A * (X ^ 2 * Z)) + 1 * (ENNReal.ofReal A * m) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
    _ ≤ (v0 + 5 * v0 + 3 * C * v0 + 3 * C * v0 ^ 2 + 1) * (ENNReal.ofReal B * (X * m ^ (1 / 2 : ℝ)))
        + (v0 + 5 * v0 + 3 * C * v0 + 3 * C * v0 ^ 2 + 1) * (ENNReal.ofReal A * (X * (y + F)))
        + (v0 + 5 * v0 + 3 * C * v0 + 3 * C * v0 ^ 2 + 1) * (ENNReal.ofReal A * (X ^ 2 * Z))
        + (v0 + 5 * v0 + 3 * C * v0 + 3 * C * v0 ^ 2 + 1) * (ENNReal.ofReal A * m) := by
          have g1 : (5 * v0) * (ENNReal.ofReal A * (X * y)) + (3 * C * v0) * (ENNReal.ofReal A * (X * (y + F)))
              ≤ (5 * v0 + 3 * C * v0) * (ENNReal.ofReal A * (X * (y + F))) := by
            rw [add_mul]
            gcongr
            exact le_self_add
          have g2 : ∀ a b c e f : ℝ≥0∞, a ≤ a + b + c + e + f := fun a b c e f => by
            rw [add_assoc, add_assoc, add_assoc]; exact le_self_add
          have g3 : ∀ a b c e f : ℝ≥0∞, b + c ≤ a + b + c + e + f := fun a b c e f => by
            calc b + c ≤ a + (b + c) := le_add_self
              _ = a + b + c := by ring
              _ ≤ a + b + c + e := le_self_add
              _ ≤ _ := le_self_add
          have g4 : ∀ a b c e f : ℝ≥0∞, e ≤ a + b + c + e + f := fun a b c e f => le_add_self.trans le_self_add
          have g5 : ∀ a b c e f : ℝ≥0∞, f ≤ a + b + c + e + f := fun a b c e f => le_add_self
          rw [add_assoc (v0 * _) ((5 * v0) * _) _]
          refine add_le_add (add_le_add (add_le_add ?_ (g1.trans ?_)) ?_) ?_
          · exact mul_le_mul_left (g2 _ _ _ _ _) _
          · exact mul_le_mul_left (g3 _ _ _ _ _) _
          · exact mul_le_mul_left (g4 _ _ _ _ _) _
          · exact mul_le_mul_left (g5 _ _ _ _ _) _
    _ = _ := by
          push_cast
          rw [hvv]
          ring

/-- Integrability of a function that vanishes outside a ball. -/
theorem int_ball {f : E3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ x, ρ < ‖x‖ → f x = 0)
    (hm : AEStronglyMeasurable f ((volume : Measure E3).restrict (Metric.ball 0 ρ))) {g : E3 → ℝ≥0∞}
    (hb : ∀ x, ‖f x‖ₑ ≤ g x) (hg : ∫⁻ x in Metric.ball (0 : E3) ρ, g x < ⊤) :
    Integrable f ∧ ‖∫ x, f x‖ₑ ≤ ∫⁻ x in Metric.ball (0 : E3) ρ, g x := by
  have h1 : f =ᵐ[volume] (Metric.ball (0 : E3) ρ).indicator f := by
    filter_upwards [ae_ne_sphere hρ] with x hx
    by_cases hxB : x ∈ Metric.ball (0 : E3) ρ
    · rw [indicator_of_mem hxB]
    · rw [indicator_of_notMem hxB]
      exact h0 x (lt_of_le_of_ne (by simpa using hxB) (Ne.symm hx))
  have h2 : ∫⁻ x in Metric.ball (0 : E3) ρ, ‖f x‖ₑ ≤ ∫⁻ x in Metric.ball (0 : E3) ρ, g x := lintegral_mono hb
  have h3 : IntegrableOn f (Metric.ball 0 ρ) := ⟨hm, h2.trans_lt hg⟩
  refine ⟨((integrable_indicator_iff measurableSet_ball).2 h3).congr h1.symm, ?_⟩
  rw [integral_congr_ae h1, integral_indicator measurableSet_ball]
  exact (enorm_integral_le_lintegral_enorm _).trans h2

/-- **The nonlinear term and the tensor, for solenoidal tests.** -/
theorem Slice.test_rest (S : Slice V w Df q) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hdiv : ∀ x, div3 φ x = 0) {ρ A B : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8) (h : ScTest φ ρ A B) :
    ‖fluxT V w Df q φ - linD w V φ‖ₑ ≤ ENNReal.ofReal A * (mss ρ w + 3 * (ENNReal.ofReal (ρ * √ρ) * v0
      * (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ))) := by
  set Bs : Set E3 := Metric.ball 0 ρ with hBs
  set μ : Measure E3 := (volume : Measure E3).restrict Bs with hμ
  have hB4 : Bs ⊆ Metric.ball 0 (1 / 4) := Metric.ball_subset_ball (by linarith)
  have mw : AEStronglyMeasurable w μ := S.w_mem.aestronglyMeasurable.restrict
  have mV : AEStronglyMeasurable V μ := S.V_meas.mono_set hB4
  have aw : AEMeasurable (fun x => ‖w x‖ₑ) μ := mw.enorm
  have aV : AEMeasurable (fun x => ‖V x‖ₑ) μ := mV.enorm
  have aD : ∀ j, AEMeasurable (fun x => ‖Df j x‖ₑ) μ := fun j => (S.D_mem j).aestronglyMeasurable.restrict.enorm
  have one_mem : AEMeasurable (fun _ : E3 => (1 : ℝ≥0∞)) μ := aemeasurable_const
  have hvol : (∫⁻ _x, 1 ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ENNReal.ofReal (ρ * √ρ) * v0 := by
    have h0 : ∫⁻ _x, (1 : ℝ≥0∞) ^ 2 ∂μ = volume Bs := by
      rw [one_pow, lintegral_one, hμ, Measure.restrict_apply_univ]
    rw [h0, ← vol_half hρ]
  have hfin : ENNReal.ofReal (ρ * √ρ) * v0 < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top v0_ne_top.lt_top
  have hDc : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hg : ∀ x v, ‖fderiv ℝ φ x v‖ₑ ≤ ENNReal.ofReal A * ‖v‖ₑ := fun x v => by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul h.A_nonneg]
    exact ENNReal.ofReal_le_ofReal (h.grad x v)
  have hin : ∀ (x : E3) (a c : E3), ‖(inner ℝ a (fderiv ℝ φ x c) : ℝ)‖ₑ ≤ ENNReal.ofReal A * (‖a‖ₑ * ‖c‖ₑ) := fun x a c => by
    refine (enorm_inner_le_enorm _ _).trans ((mul_le_mul_right (hg x c) _).trans (le_of_eq ?_))
    ring
  have hz : ∀ x, ρ < ‖x‖ → fderiv ℝ φ x = 0 := fun x hx => (h.zero hx).2
  have mapp : ∀ {f : E3 → E3}, AEStronglyMeasurable f μ → AEStronglyMeasurable (fun x => fderiv ℝ φ x (f x)) μ := fun hf => by
    have h1 : AEStronglyMeasurable (fun x => (fderiv ℝ φ x, _)) μ := hDc.aestronglyMeasurable.prodMk hf
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable h1
  -- the products of `V` and `w`
  have hVw : ∫⁻ x, ENNReal.ofReal A * (‖V x‖ₑ * ‖w x‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hY1 : (∫⁻ x, (‖V x‖ₑ * ‖w x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ (∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖V x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simp only [mul_pow]
      exact lintegral_mono_set hB4
    have h1 := hold2' (aV.mul aw) one_mem hY1 hvol.le
    simp only [mul_one, Pi.mul_apply] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) S.V_fin.ne) hfin)
  have i1 : Integrable fun x => (inner ℝ (w x) (lap3 φ x) : ℝ) :=
    integrable_inner_test' S.w_mem (contDiff_lapG hφ.1).continuous
      (compact_of_zero_far fun x hx => (h.zero hx).1)
  have i2 : Integrable fun x => (inner ℝ (V x) (fderiv ℝ φ x (w x)) : ℝ) :=
    (int_ball hρ (fun x hx => by rw [hz x hx]; simp) (mV.inner (mapp mw)) (fun x => hin x _ _) hVw).1
  have i3 : Integrable fun x => (inner ℝ (w x) (fderiv ℝ φ x (V x)) : ℝ) :=
    (int_ball hρ (fun x hx => by rw [hz x hx]; simp) (mw.inner (mapp mV)) (fun x => (hin x _ _).trans (le_of_eq (by ring))) hVw).1
  -- the rest
  set f : E3 → ℝ := fun x => inner ℝ (w x) (fderiv ℝ φ x (w x)) + ∑ j, inner ℝ (Df j x) (fderiv ℝ φ x (ej j)) with hf
  have hej : ∀ j : Fin 3, ‖(ej j : E3)‖ₑ = 1 := fun j => by rw [← ofReal_norm, ej_norm, ENNReal.ofReal_one]
  have hfb : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal A * (‖w x‖ₑ ^ 2 + ∑ j, ‖Df j x‖ₑ) := fun x => by
    refine (enorm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ((hin x _ _).trans (le_of_eq (by ring))) ?_
    refine (enorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (hin x _ _).trans (le_of_eq ?_)
    rw [hej, mul_one]
  have hfm : AEStronglyMeasurable f μ := by
    refine (mw.inner (mapp mw)).add ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    exact (S.D_mem j).aestronglyMeasurable.restrict.inner (mapp aestronglyMeasurable_const)
  have hbd : ∫⁻ x, ENNReal.ofReal A * (‖w x‖ₑ ^ 2 + ∑ j, ‖Df j x‖ₑ) ∂μ ≤ ENNReal.ofReal A * (mss ρ w
      + 3 * (ENNReal.ofReal (ρ * √ρ) * v0 * (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ))) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (aw.pow_const 2), lintegral_finsetSum' _ fun j _ => aD j]
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    calc ∑ j, ∫⁻ x, ‖Df j x‖ₑ ∂μ ≤ ∑ _j : Fin 3, (ENNReal.ofReal (ρ * √ρ) * v0 * (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h5 : (∫⁻ x, ‖Df j x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            exact (setLIntegral_le_lintegral _ _).trans
              (Finset.single_le_sum (f := fun j => ∫⁻ x, ‖Df j x‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j))
          have h6 := hold2' (aD j) one_mem h5 hvol.le
          simp only [mul_one] at h6
          exact h6.trans (le_of_eq (mul_comm _ _))
      _ = _ := by simp
  have hmfin : mss ρ w < ⊤ := by
    have h1 := lint_sq S.w_mem.aestronglyMeasurable
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rw [← h1]
    exact ENNReal.pow_lt_top S.w_mem
  have hDfin : ∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2 < ⊤ := ENNReal.sum_lt_top.2 fun j _ => by
    rw [← lint_sq (S.D_mem j).aestronglyMeasurable]
    exact ENNReal.pow_lt_top (S.D_mem j)
  have hbf : ENNReal.ofReal A * (mss ρ w + 3 * (ENNReal.ofReal (ρ * √ρ) * v0 * (∑ j, ∫⁻ x, ‖Df j x‖ₑ ^ 2) ^ (1 / 2 : ℝ))) < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hmfin, ENNReal.mul_lt_top (by norm_num)
      (ENNReal.mul_lt_top hfin (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hDfin.ne))⟩)
  obtain ⟨i4, i5⟩ := int_ball hρ (f := f) (fun x hx => by simp [hf, hz x hx]) hfm hfb (hbd.trans_lt hbf)
  have e1 : fluxT V w Df q φ - linD w V φ = ∫ x, f x := by
    have h7 : fluxT V w Df q φ = ∫ x, ((inner ℝ (w x) (lap3 φ x) + inner ℝ (V x) (fderiv ℝ φ x (w x)) + inner ℝ (w x) (fderiv ℝ φ x (V x)))
        + f x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf]
      rw [hdiv x]
      ring
    have h8 : Integrable fun x => (inner ℝ (w x) (lap3 φ x) + inner ℝ (V x) (fderiv ℝ φ x (w x)) + inner ℝ (w x) (fderiv ℝ φ x (V x)) : ℝ) :=
      (i1.add i2).add i3
    rw [h7, integral_add h8 i4, linD]
    ring
  rw [e1]
  exact i5.trans hbd

end NoFeller.Pth
