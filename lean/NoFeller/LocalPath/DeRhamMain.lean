-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DeRham
import Mathlib

@[expose] public section

/-!
# Functionals on tests that vanish on solenoidal tests and on gradients: the theorem
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- The norm in `L²` of a function that is bounded and vanishes outside a set. -/
theorem norm2_le {f : E3 → E3} (hf : Continuous f) {S : Set E3} (hS : MeasurableSet S) (hSf : D.vol S < ⊤)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ x ∈ Stp.cell D, x ∈ S → ‖f x‖ ≤ K) (h0 : ∀ x ∈ Stp.cell D, x ∉ S → f x = 0) :
    (eLpNorm f 2 D.vol).toReal ≤ K * √(D.vol S).toReal := by
  have h1 : eLpNorm f 2 D.vol ≤ eLpNorm (S.indicator fun _ => K) 2 D.vol := by
    refine eLpNorm_mono_ae_real hf.aestronglyMeasurable ?_
    filter_upwards [ae_mem_cell D] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      exact h x hx hxS
    · rw [indicator_of_notMem hxS, h0 x hx hxS, norm_zero]
  rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by norm_num)] at h1
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hK, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

/-- The size of a large average of a compactly supported test on `ℝ³`. -/
theorem testN_avg_space {φ : E3 → E3} (h : Dom.space.IsTest φ) :
    ∃ A, ∀ n : ℕ, 1 ≤ n → testN Dom.space (avgK ((n : ℝ) ^ 2) φ) ≤ A / (n : ℝ) ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := avgK_int_bound (G := E3)
  obtain ⟨R, hR0, hR⟩ := zero_far_of_compact (h.support rfl)
  set V : ℝ := √((R + 1) ^ 3 * (volume (Metric.closedBall (0 : E3) 1)).toReal) with hV
  -- one component
  have key : ∀ ζ : E3 → E3, ContDiff ℝ ∞ ζ → (∀ y, R < ‖y‖ → ζ y = 0) → ∀ n : ℕ, 1 ≤ n →
      (eLpNorm (avgK ((n : ℝ) ^ 2) ζ) 2 Dom.space.vol).toReal ≤ (C * (∫ y, ‖ζ y‖) * V) / (n : ℝ) ^ 3 := by
    intro ζ hζ hζ0 n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hi : Integrable ζ := hζ.continuous.integrable_of_hasCompactSupport (compact_of_zero_far hζ0)
    have hint : 0 ≤ ∫ y, ‖ζ y‖ := integral_nonneg fun _ => norm_nonneg _
    have h1 := norm2_le (D := Dom.space) (contDiff_avgK ((n : ℝ) ^ 2) hζ).continuous
      (measurableSet_closedBall (x := (0 : E3)) (ε := R + (n : ℝ) ^ 2)) (vol_closedBall_lt Dom.space _)
      (K := C * (∫ y, ‖ζ y‖) / ((n : ℝ) ^ 2) ^ 3) (by positivity)
      (fun x _ _ => hC ζ _ x hi hb) (fun x _ hx => by
        rw [mem_closedBall_zero_iff, not_le] at hx
        exact avgK_far hζ0 _ (by rwa [abs_of_pos hb]))
    refine h1.trans ?_
    have h2 : √(Dom.space.vol (Metric.closedBall (0 : E3) (R + (n : ℝ) ^ 2))).toReal ≤ (n : ℝ) ^ 3 * V := by
      have h3 : (Dom.space.vol (Metric.closedBall (0 : E3) (R + (n : ℝ) ^ 2))).toReal
          = (R + (n : ℝ) ^ 2) ^ 3 * (volume (Metric.closedBall (0 : E3) 1)).toReal := by
        change (volume (Metric.closedBall (0 : E3) (R + (n : ℝ) ^ 2))).toReal = _
        rw [Measure.addHaar_closedBall' _ _ (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp
      have h4 : (R + (n : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ 3) ^ 2 * (R + 1) ^ 3 := by
        have h5 : R + (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (R + 1) := by nlinarith [one_le_pow₀ hn1 (n := 2)]
        calc (R + (n : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ 2 * (R + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
          _ = _ := by ring
      rw [h3]
      calc √((R + (n : ℝ) ^ 2) ^ 3 * (volume (Metric.closedBall (0 : E3) 1)).toReal)
          ≤ √(((n : ℝ) ^ 3) ^ 2 * ((R + 1) ^ 3 * (volume (Metric.closedBall (0 : E3) 1)).toReal)) := by
            refine Real.sqrt_le_sqrt ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h4 ENNReal.toReal_nonneg
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc C * (∫ y, ‖ζ y‖) / ((n : ℝ) ^ 2) ^ 3 * √(Dom.space.vol (Metric.closedBall (0 : E3) (R + (n : ℝ) ^ 2))).toReal
        ≤ C * (∫ y, ‖ζ y‖) / ((n : ℝ) ^ 2) ^ 3 * ((n : ℝ) ^ 3 * V) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  have hf : ∀ i : Fin 3, ∀ y, R < ‖y‖ → fderiv ℝ φ y (ej i) = 0 := fun i y hy => by
    have : φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz using hR z hz
    rw [this.fderiv_eq]
    simp
  have hl : ∀ y, R < ‖y‖ → lap3 φ y = 0 := fun y hy => by
    have : ∀ i : Fin 3, (fun z => fderiv ℝ φ z (ej i)) =ᶠ[𝓝 y] fun _ => 0 := fun i => by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz using hf i z hz
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(this i).fderiv_eq]
    simp
  refine ⟨C * (∫ y, ‖φ y‖) * V + (∑ i, C * (∫ y, ‖fderiv ℝ φ y (ej i)‖) * V) + C * (∫ y, ‖lap3 φ y‖) * V,
    fun n hn => ?_⟩
  have e1 : ∀ i, (fun x => fderiv ℝ (avgK ((n : ℝ) ^ 2) φ) x (ej i)) = avgK ((n : ℝ) ^ 2) fun y => fderiv ℝ φ y (ej i) :=
    fun i => funext fun x => fderiv_avgK _ h.smooth x _
  have e2 : lap3 (avgK ((n : ℝ) ^ 2) φ) = avgK ((n : ℝ) ^ 2) (lap3 φ) := funext fun x => lapG_avgK _ h.smooth x
  rw [testN, e2, add_div, add_div, Finset.sum_div]
  refine add_le_add (add_le_add (key φ h.smooth hR n hn) (Finset.sum_le_sum fun i _ => ?_))
    (key _ (contDiff_lapG h.smooth) hl n hn)
  rw [e1]
  exact key _ (contDiff_pd h.smooth _) (hf i) n hn

/-- The size of a large average of a periodic test, after subtraction of a constant. -/
theorem testN_avg_torus (hD : D ≠ .space) {φ : E3 → E3} (h : D.IsTest φ) :
    ∃ A, ∀ b : ℝ, 0 < b → testN D (fun x => avgK b φ x - avgK b φ 0) ≤ A / b := by
  obtain ⟨C, hC0, hC⟩ := avgK_deriv_bound (G := E3)
  obtain ⟨M, hM0, hM⟩ := h.bdd
  have hM' : ∀ i : Fin 3, ∃ M, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ φ x (ej i)‖ ≤ M := fun i => (isTest_fderiv h (ej i)).bdd
  choose M' hM'0 hM' using hM'
  have hfin : D.vol univ < ⊤ := by
    have := isFiniteMeasure_vol hD
    exact measure_lt_top _ _
  set V : ℝ := √(D.vol univ).toReal with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨(3 * (C * M)) * V + (∑ _i : Fin 3, C * M * V) + (∑ i, C * M' i) * V, fun b hb => ?_⟩
  have h1 : ∀ i x, ‖fderiv ℝ (avgK b φ) x (ej i)‖ ≤ C * M / b := fun i x => by
    rw [fderiv_avgK _ h.smooth]
    exact hC φ M b i x h.smooth hb hM
  have h2 : ∀ x, ‖fderiv ℝ (avgK b φ) x‖ ≤ 3 * (C * M / b) := fun x => by
    refine (Interp.opNorm_le_sum_basis3 _).trans ((Finset.sum_le_sum fun i _ => h1 i x).trans (le_of_eq ?_))
    simp
  have hs := contDiff_avgK b h.smooth
  have h3 : ∀ x ∈ Stp.cell D, ‖avgK b φ x - avgK b φ 0‖ ≤ 3 * (C * M) / b := fun x hx => by
    have h4 := (convex_univ (𝕜 := ℝ) (E := E3)).norm_image_sub_le_of_norm_fderiv_le (f := avgK b φ)
      (fun y _ => hs.differentiable (by simp) y) (fun y _ => h2 y) (mem_univ 0) (mem_univ x)
    have h5 : ‖x‖ ≤ 1 := by
      cases D
      · exact absurd rfl hD
      all_goals exact cube_norm_le hx
    rw [sub_zero] at h4
    refine h4.trans ((mul_le_of_le_one_right (by positivity) h5).trans (le_of_eq ?_))
    ring
  have e1 : ∀ i, (fun x => fderiv ℝ (fun x => avgK b φ x - avgK b φ 0) x (ej i)) = fun x => fderiv ℝ (avgK b φ) x (ej i) :=
    fun i => funext fun x => by rw [fderiv_sub_const]
  have e2 : lap3 (fun x => avgK b φ x - avgK b φ 0) = lap3 (avgK b φ) := funext fun x => by
    simp only [lap3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1]
  have h6 : ∀ x, ‖lap3 (avgK b φ) x‖ ≤ (∑ i, C * M' i) / b := fun x => by
    rw [lap3, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e3 : (fun z => fderiv ℝ (avgK b φ) z (ej i)) = avgK b fun y => fderiv ℝ φ y (ej i) :=
      funext fun z => fderiv_avgK _ h.smooth z _
    rw [e3, fderiv_avgK _ (contDiff_pd h.smooth _)]
    exact hC _ (M' i) b i x (contDiff_pd h.smooth _) hb (hM' i)
  have hS0 : 0 ≤ ∑ i, C * M' i := Finset.sum_nonneg fun i _ => mul_nonneg hC0 (hM'0 i)
  rw [testN, e2, add_div, add_div, Finset.sum_div]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)) ?_
  · refine (norm2_le (hs.continuous.sub continuous_const) MeasurableSet.univ hfin (K := 3 * (C * M) / b)
      (by positivity) (fun x hx _ => h3 x hx) (fun x _ hx => absurd (mem_univ x) hx)).trans (le_of_eq ?_)
    ring
  · rw [e1]
    refine (norm2_le (contDiff_pd hs _).continuous MeasurableSet.univ hfin (K := C * M / b)
      (by positivity) (fun x _ _ => h1 i x) (fun x _ hx => absurd (mem_univ x) hx)).trans (le_of_eq ?_)
    ring
  · refine (norm2_le (contDiff_lapG hs).continuous MeasurableSet.univ hfin (K := (∑ i, C * M' i) / b)
      (by positivity) (fun x _ _ => h6 x) (fun x _ hx => absurd (mem_univ x) hx)).trans (le_of_eq ?_)
    ring

/-- **A functional on tests that vanishes on solenoidal tests and on gradients is zero.** -/
theorem deRham (D : Dom) {L : (E3 → E3) → ℝ} {C : ℝ}
    (hadd : ∀ φ ψ, D.IsTest φ → D.IsTest ψ → L (fun x => φ x + ψ x) = L φ + L ψ)
    (hbd : ∀ φ, D.IsTest φ → |L φ| ≤ C * testN D φ)
    (hsol : ∀ φ, D.IsSolTest φ → L φ = 0) (hgrad : ∀ g : E3 → ℝ, D.IsTest g → L (gradient g) = 0) :
    ∀ φ, D.IsTest φ → L φ = 0 := by
  intro φ h
  -- the Laplacians
  have h1 : ∀ ψ, D.IsTest ψ → L (lap3 ψ) = 0 := fun ψ hψ => by
    have h2 := hadd _ _ (lap3_decomp hψ).1 (isTest_gradient (isTest_div3 hψ))
    simp only [sub_add_cancel] at h2
    have h3 : (fun x => lap3 ψ x) = lap3 ψ := rfl
    rw [h3] at h2
    rw [h2, hsol _ (lap3_decomp hψ), hgrad _ (isTest_div3 hψ), add_zero]
  -- the averages
  have h2 : ∀ b : ℝ, 0 ≤ b → L (avgK b φ) = L φ := fun b hb => by
    have h3 := hadd _ _ h (isTest_lap3 (isTest_potP h hb))
    have h4 : (fun x => φ x + lap3 (potP b φ) x) = avgK b φ := funext fun x => by
      have := avgK_sub hb h.smooth x
      rw [← lapG_eq_lap3, ← this]
      abel
    rw [h4] at h3
    rw [h3, h1 _ (isTest_potP h hb), add_zero]
  have hC : ∀ x : ℝ, C * x ≤ |C| * |x| := fun x => by
    rw [← abs_mul]
    exact le_abs_self _
  have hN0 : ∀ ψ, 0 ≤ testN D ψ := fun ψ => by
    unfold testN
    positivity
  by_cases hD : D = .space
  · subst hD
    obtain ⟨A, hA⟩ := testN_avg_space h
    have h5 : ∀ n : ℕ, 1 ≤ n → |L φ| ≤ |C| * (|A| / (n : ℝ)) := fun n hn => by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [← h2 ((n : ℝ) ^ 2) (by positivity)]
      refine (hbd _ (isTest_avgK h _)).trans ((hC _).trans ?_)
      rw [abs_of_nonneg (hN0 _)]
      refine mul_le_mul_of_nonneg_left ((hA n hn).trans ?_) (abs_nonneg _)
      calc A / (n : ℝ) ^ 3 ≤ |A| / (n : ℝ) ^ 3 := by gcongr; exact le_abs_self _
        _ ≤ |A| / (n : ℝ) := by
          refine div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) ?_
          exact le_self_pow₀ hn1 (by norm_num)
    have h6 : Tendsto (fun n : ℕ => |C| * (|A| / (n : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat |A|).const_mul |C|
      rwa [mul_zero] at this
    have h7 : |L φ| ≤ 0 := ge_of_tendsto h6 (by filter_upwards [eventually_ge_atTop 1] with n hn using h5 n hn)
    exact abs_nonpos_iff.1 h7
  · obtain ⟨A, hA⟩ := testN_avg_torus hD h
    have hc : ∀ c : E3, D.IsSolTest fun _ => c := fun c =>
      ⟨isTest_const hD c, fun x => by simp [div3]⟩
    have h5 : ∀ n : ℕ, 1 ≤ n → |L φ| ≤ |C| * (|A| / (n : ℝ)) := fun n hn => by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hT := isTest_sub (isTest_avgK h (n : ℝ)) (hc (avgK (n : ℝ) φ 0)).1
      have h6 := hadd _ _ hT (hc (avgK (n : ℝ) φ 0)).1
      simp only [sub_add_cancel] at h6
      have h7 : (fun x => avgK (n : ℝ) φ x) = avgK (n : ℝ) φ := rfl
      rw [h7, h2 _ hn0.le, hsol _ (hc _), add_zero] at h6
      rw [h6]
      refine (hbd _ hT).trans ((hC _).trans ?_)
      rw [abs_of_nonneg (hN0 _)]
      refine mul_le_mul_of_nonneg_left ((hA _ hn0).trans ?_) (abs_nonneg _)
      gcongr
      exact le_abs_self _
    have h6 : Tendsto (fun n : ℕ => |C| * (|A| / (n : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat |A|).const_mul |C|
      rwa [mul_zero] at this
    have h7 : |L φ| ≤ 0 := ge_of_tendsto h6 (by filter_upwards [eventually_ge_atTop 1] with n hn using h5 n hn)
    exact abs_nonpos_iff.1 h7

end NoFeller.Pth
