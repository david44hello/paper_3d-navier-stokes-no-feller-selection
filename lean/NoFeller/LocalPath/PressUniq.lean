-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PressD
import Mathlib

@[expose] public section

/-!
# The pressure of a field is the pressure operator applied to its tensor square
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- The fundamental lemma for real tests. -/
theorem ae_zero_real (D : Dom) {v : E3 → ℝ} (hv : LocallyIntegrable v D.vol)
    (h : ∀ φ : E3 → ℝ, D.IsTest φ → ∫ x, v x * φ x ∂D.vol = 0) : ∀ᵐ x ∂D.vol, v x = 0 := by
  have h1 : LocallyIntegrable (fun x => v x • ej 0) D.vol := by
    intro x
    obtain ⟨U, hU, hi⟩ := hv x
    exact ⟨U, hU, hi.smul_const _⟩
  have h2 := ae_eq_zero_of_tests D h1 fun φ hφ => by
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (h _ (isTest_coord hφ 0))
    simp only [real_inner_smul_left]
    rw [EuclideanSpace.inner_single_left]
    simp
  filter_upwards [h2] with x hx
  rcases smul_eq_zero.1 hx with h3 | h3
  · exact h3
  · have := congrArg (fun z : E3 => z 0) h3
    simp at this

/-- The pairing of a function in `L^r` with large averages tends to zero. -/
theorem avg_pair_tendsto {f φ : E3 → ℝ} {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hf : MemLp f (ENNReal.ofReal r) (volume : Measure E3))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n : ℕ => ∫ x, f x * avgK ((n : ℝ) ^ 2) φ x) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := avgK_int_bound (G := ℝ)
  obtain ⟨R, hR0, hR⟩ := zero_far_of_compact hc
  have hr0 : 0 < r := by linarith
  set V : ℝ := (volume (Metric.closedBall (0 : E3) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set N : ℝ := (eLpNorm f (ENNReal.ofReal r) volume).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set I : ℝ := ∫ y, ‖φ y‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have key : ∀ n : ℕ, 1 ≤ n → ‖∫ x, f x * avgK ((n : ℝ) ^ 2) φ x‖ ≤ C * I * (N * √(1 + (R + 1) ^ 3 * V)) / (n : ℝ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    set S : Set E3 := Metric.closedBall 0 (R + (n : ℝ) ^ 2) with hS
    have hSf : volume S < ⊤ := measure_closedBall_lt_top
    haveI : IsFiniteMeasure ((volume : Measure E3).restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hSf⟩
    have hfS : MemLp f (ENNReal.ofReal r) ((volume : Measure E3).restrict S) := hf.restrict S
    have hfi : IntegrableOn f S := hfS.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1)
    have h1 : ∫ x, f x * avgK ((n : ℝ) ^ 2) φ x = ∫ x in S, f x * avgK ((n : ℝ) ^ 2) φ x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [hS, mem_closedBall_zero_iff, not_le] at hx
      rw [avgK_far hR _ (by rwa [abs_of_pos hb]), mul_zero]
    have h2 : ‖∫ x in S, f x * avgK ((n : ℝ) ^ 2) φ x‖ ≤ (∫ x in S, ‖f x‖) * (C * I / ((n : ℝ) ^ 2) ^ 3) := by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hfi.norm.mul_const _) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC φ _ x hφi hb) (norm_nonneg _)
    -- the integral over the ball
    have h3 : ∫ x in S, ‖f x‖ ≤ N * √(1 + (volume S).toReal) := by
      have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal r)
        (μ := (volume : Measure E3).restrict S) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1)
        hfS.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hr0.le] at h4
      have h5 : eLpNorm f (ENNReal.ofReal r) ((volume : Measure E3).restrict S) ≤ eLpNorm f (ENNReal.ofReal r) volume :=
        eLpNorm_restrict_le _ _ _ _
      have hθ : 0 ≤ 1 / 1 - 1 / r := by
        rw [div_one, sub_nonneg, div_le_one hr0]
        exact hr1
      have hθ2 : 1 / 1 - 1 / r ≤ 1 / 2 := by
        have : 1 / 2 ≤ 1 / r := one_div_le_one_div_of_le hr0 hr2
        linarith
      have h6 : (eLpNorm f 1 ((volume : Measure E3).restrict S)).toReal ≤ N * (volume S).toReal ^ (1 / 1 - 1 / r) := by
        rw [ENNReal.toReal_rpow, hN, ← ENNReal.toReal_mul]
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne (ENNReal.rpow_ne_top_of_nonneg hθ hSf.ne)) (h4.trans ?_)
        gcongr
      have h7 : ∫ x in S, ‖f x‖ = (eLpNorm f 1 ((volume : Measure E3).restrict S)).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable, integral_norm_eq_lintegral_enorm hfi.aestronglyMeasurable]
      rw [h7]
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hN0)
      have h8 : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
      calc (volume S).toReal ^ (1 / 1 - 1 / r) ≤ (1 + (volume S).toReal) ^ (1 / 1 - 1 / r) :=
            Real.rpow_le_rpow h8 (by linarith) hθ
        _ ≤ (1 + (volume S).toReal) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2
        _ = _ := (Real.sqrt_eq_rpow _).symm
    have h9 : √(1 + (volume S).toReal) ≤ (n : ℝ) ^ 3 * √(1 + (R + 1) ^ 3 * V) := by
      have h10 : (volume S).toReal = (R + (n : ℝ) ^ 2) ^ 3 * V := by
        rw [hS, Measure.addHaar_closedBall' _ _ (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp [hV]
      have h11 : (R + (n : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ 3) ^ 2 * (R + 1) ^ 3 := by
        have h5 : R + (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (R + 1) := by nlinarith [one_le_pow₀ hn1 (n := 2)]
        calc (R + (n : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ 2 * (R + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
          _ = _ := by ring
      have h12 : (1 : ℝ) ≤ ((n : ℝ) ^ 3) ^ 2 := one_le_pow₀ (one_le_pow₀ hn1)
      calc √(1 + (volume S).toReal) ≤ √(((n : ℝ) ^ 3) ^ 2 * (1 + (R + 1) ^ 3 * V)) := by
            refine Real.sqrt_le_sqrt ?_
            rw [h10]
            nlinarith [mul_le_mul_of_nonneg_right h11 hV0]
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h1]
    refine h2.trans ?_
    calc (∫ x in S, ‖f x‖) * (C * I / ((n : ℝ) ^ 2) ^ 3)
        ≤ (N * ((n : ℝ) ^ 3 * √(1 + (R + 1) ^ 3 * V))) * (C * I / ((n : ℝ) ^ 2) ^ 3) := by
          refine mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left h9 hN0)) (by positivity)
      _ = C * I * (N * √(1 + (R + 1) ^ 3 * V)) / (n : ℝ) ^ 3 := by
          field_simp
      _ ≤ _ := by
          refine div_le_div_of_nonneg_left (by positivity) hn0 ?_
          exact le_self_pow₀ hn1 (by norm_num)
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C * I * (N * √(1 + (R + 1) ^ 3 * V))))
  filter_upwards [eventually_ge_atTop 1] with n hn using key n hn

theorem lapS_wave (k : Fin 3 → ℤ) (b : ℝ) (x : E3) :
    lapS (wave (freq k) b) x = -‖freq k‖ ^ 2 * wave (freq k) b x := by
  have h1 := congrArg (fun z : E3 => z 0) (lap3_wave_smul (freq k) b (ej 0) x)
  have h2 : ContDiff ℝ ∞ fun y => wave (freq k) b y • (ej 0 : E3) := (contDiff_wave _ _).smul contDiff_const
  rw [lap3_coord h2] at h1
  simpa using h1

/-- **Uniqueness of the pressure.** -/
theorem press_unique {p π : E3 → ℝ} (hp : MemLp p 2 D.vol) (hπ : MemLp π 2 D.vol)
    (heq : ∀ φ : E3 → ℝ, D.IsTest φ → ∫ x, p x * lapS φ x ∂D.vol = ∫ x, π x * lapS φ x ∂D.vol)
    (hm : D ≠ .space → ∫ x, p x ∂D.vol = ∫ x, π x ∂D.vol) : p =ᵐ[D.vol] π := by
  have h22 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have hpl : LocallyIntegrable p D.vol := hp.locallyIntegrable (by norm_num)
  have hπl : LocallyIntegrable π D.vol := hπ.locallyIntegrable (by norm_num)
  -- integrability of the products with tests
  have hmul : ∀ {f : E3 → ℝ}, LocallyIntegrable f D.vol → ∀ {φ : E3 → ℝ}, D.IsTest φ →
      Integrable (fun x => f x * φ x) D.vol := by
    intro f hf φ hφ
    obtain ⟨R, hR0, hR⟩ := hφ.zero_far
    obtain ⟨M, hM0, hM⟩ := hφ.bdd
    have h1 : Integrable (fun x => (Metric.closedBall (0 : E3) R).indicator f x * φ x) D.vol := by
      refine Integrable.mul_bdd (c := M) ?_ hφ.smooth.continuous.aestronglyMeasurable (Eventually.of_forall hM)
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact hf.integrableOn_isCompact (isCompact_closedBall _ _)
    refine h1.congr ?_
    filter_upwards [ae_mem_cell D] with x hx
    by_cases hxR : x ∈ Metric.closedBall (0 : E3) R
    · rw [indicator_of_mem hxR]
    · rw [mem_closedBall_zero_iff, not_le] at hxR
      have := hR x 0 hx (by simpa using hxR)
      rw [add_zero] at this
      rw [this, mul_zero, mul_zero]
  have key : ∀ φ : E3 → ℝ, D.IsTest φ → ∫ x, (p x - π x) * φ x ∂D.vol = 0 := by
    intro φ hφ
    by_cases hD : D = .space
    · subst hD
      have hc := hφ.support rfl
      have h1 : ∀ n : ℕ, ∫ x, (p x - π x) * φ x ∂Dom.space.vol
          = (∫ x, p x * avgK ((n : ℝ) ^ 2) φ x) - ∫ x, π x * avgK ((n : ℝ) ^ 2) φ x := fun n => by
        have hb : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
        have hψ := isTest_potP hφ hb
        have hA := isTest_avgK hφ ((n : ℝ) ^ 2)
        have e1 := heq _ hψ
        have e2 : ∀ x, lapS (potP ((n : ℝ) ^ 2) φ) x = avgK ((n : ℝ) ^ 2) φ x - φ x := fun x => by
          rw [← lapG_eq_lapS, avgK_sub hb hφ.smooth]
        simp only [e2, mul_sub] at e1
        rw [integral_sub (hmul hpl hA) (hmul hpl hφ), integral_sub (hmul hπl hA) (hmul hπl hφ)] at e1
        simp only [sub_mul]
        rw [integral_sub (hmul hpl hφ) (hmul hπl hφ)]
        change _ = (∫ x, p x * avgK ((n : ℝ) ^ 2) φ x ∂Dom.space.vol) - ∫ x, π x * avgK ((n : ℝ) ^ 2) φ x ∂Dom.space.vol
        linarith
      have h2 : Tendsto (fun n : ℕ => (∫ x, p x * avgK ((n : ℝ) ^ 2) φ x) - ∫ x, π x * avgK ((n : ℝ) ^ 2) φ x)
          atTop (𝓝 (0 - 0)) := by
        refine (avg_pair_tendsto (r := 2) (by norm_num) le_rfl (by rw [← h22]; exact hp) hφ.smooth hc).sub
          (avg_pair_tendsto (r := 2) (by norm_num) le_rfl (by rw [← h22]; exact hπ) hφ.smooth hc)
      rw [sub_zero] at h2
      exact tendsto_nhds_unique (tendsto_const_nhds.congr h1) h2
    · have hfin := isFiniteMeasure_vol hD
      have hpi : Integrable p D.vol := hp.integrable (by norm_num)
      have hπi : Integrable π D.vol := hπ.integrable (by norm_num)
      refine integral_mul_periodic (hpi.sub hπi) (fun k b => ?_) hφ.smooth.continuous (hφ.periodic hD)
      have hw := isTest_wave (D := D) hD k b
      by_cases hk : freq k = 0
      · have e1 : ∀ x, wave (freq k) b x = Real.cos b := fun x => by rw [wave, hk, inner_zero_left, zero_add]
        simp only [e1, Pi.sub_apply]
        rw [integral_mul_const, integral_sub hpi hπi, hm hD, sub_self, zero_mul]
      · have e1 := heq _ hw
        simp only [lapS_wave] at e1
        have e2 : ∀ (f : E3 → ℝ), ∫ x, f x * (-‖freq k‖ ^ 2 * wave (freq k) b x) ∂D.vol
            = -‖freq k‖ ^ 2 * ∫ x, f x * wave (freq k) b x ∂D.vol := fun f => by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          ring
        rw [e2, e2] at e1
        have h3 : -‖freq k‖ ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hk))
        have h4 := mul_left_cancel₀ h3 e1
        simp only [Pi.sub_apply, sub_mul]
        rw [integral_sub (hmul hpl hw) (hmul hπl hw), h4, sub_self]
  have h2 := ae_zero_real D (hpl.sub hπl) key
  filter_upwards [h2] with x hx
  exact sub_eq_zero.1 hx

/-- The given pressure of a field whose tensor square is in `L²`. -/
theorem isPressure_eq {u : D.H} {p : E3 → ℝ} (hp : D.IsPressure u p) {T : T2 D}
    (hT : ∀ i k, T (i, k) =ᵐ[D.vol] fun x => u.1 x i * u.1 x k) : p =ᵐ[D.vol] pressD D T := by
  refine press_unique hp.mem (Lp.memLp _) (fun φ hφ => ?_) fun hD => by rw [hp.mean hD, pressD_mean hD]
  rw [hp.equation φ hφ, pressD_eq T hφ]
  have hi : ∀ i k, Integrable (fun x => T (i, k) x * pd2 φ i k x) D.vol := fun i k =>
    MemLp.integrable_mul (p := 2) (q := 2) (Lp.memLp _) ((isTest_pd2 hφ i k).memLp 2)
  have hall : ∀ᵐ x ∂D.vol, ∀ i k, T (i, k) x = u.1 x i * u.1 x k :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => hT i k
  have h1 : ∫ x, ∑ i, ∑ j, u.1 x i * u.1 x j * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) ∂D.vol = ∫ x, ∑ i, ∑ k, T (i, k) x * pd2 φ i k x ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hx i k, pd2_comm hφ.smooth i k]
    rfl
  rw [h1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hi i k

theorem norm_pressD_le (T : T2 D) : ‖pressD D T‖ ≤ 3 * ‖T‖ := by
  change ‖-(trT D ((hessS D).starProjection T))‖ ≤ _
  rw [norm_neg, trT_apply]
  have h1 : ‖(hessS D).starProjection T‖ ≤ ‖T‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _)
  calc ‖∑ i : Fin 3, ((hessS D).starProjection T) (i, i)‖ ≤ ∑ _i : Fin 3, ‖T‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (PiLp.norm_apply_le _ (i, i)).trans h1)
    _ = _ := by simp

end NoFeller.Pth
