-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyMove
public import NoFeller.Stopped.Sampling

@[expose] public section

/-!
# Section 6: moments of a stopped-energy solution
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

/-! ### The bracket density -/

theorem test_sq_eq {φ : E3 → E3} (hφ : D.IsTest φ) : (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) = ‖tL hφ‖ₑ ^ 2 := by
  rw [enorm_sq_L2]
  refine lintegral_congr_ae ?_
  filter_upwards [tL_ae hφ] with x hx
  rw [hx]

theorem test_sq_lt {φ : E3 → E3} (hφ : D.IsTest φ) : (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) < ⊤ := by
  rw [test_sq_eq hφ]
  exact ENNReal.pow_lt_top enorm_lt_top

/-- `∑ₖ ⟨G(u)ₖ, φ⟩²`. -/
noncomputable def brk (Φ : Diffusion D ι) (φ : E3 → E3) (v : D.H) : ℝ := ∑' k, D.pair (Φ.G v k) φ ^ 2

theorem brk_nonneg (Φ : Diffusion D ι) (φ : E3 → E3) (v : D.H) : 0 ≤ brk Φ φ v :=
  tsum_nonneg fun _ => sq_nonneg _

theorem continuous_G (Φ : Diffusion D ι) : Continuous Φ.G := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  exact hL.continuous

theorem measurable_normG (Φ : Diffusion D ι) : Measurable fun v : D.H => ‖Φ.G v‖ₑ ^ 2 :=
  ((continuous_G Φ).enorm.measurable).pow_const 2

theorem measurable_brk [Countable ι] (Φ : Diffusion D ι) {φ : E3 → E3} (hφ : D.IsTest φ) :
    Measurable (brk Φ φ) := by
  have h1 : brk Φ φ = fun v => (∑' k, ENNReal.ofReal (D.pair (Φ.G v k) φ ^ 2)).toReal := by
    funext v
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun k => (ENNReal.toReal_ofReal (sq_nonneg _)).symm
  rw [h1]
  refine (Measurable.ennreal_tsum fun k => ?_).ennreal_toReal
  have h2 : Continuous fun v => Φ.G v k :=
    (lp.lipschitzWith_one_eval (E := fun _ : ι => D.H) 2 k).continuous.comp (continuous_G Φ)
  exact (((continuous_pair hφ).comp h2).measurable.pow_const 2).ennreal_ofReal

theorem brk_le (Φ : Diffusion D ι) {φ : E3 → E3} (hφ : D.IsTest φ) (v : D.H) :
    ENNReal.ofReal (brk Φ φ v) ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ‖Φ.G v‖ₑ ^ 2 := by
  have h0 : (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) = ENNReal.ofReal (‖tL hφ‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, test_sq_eq hφ]
  have hs : HasSum (fun k => ‖Φ.G v k‖ ^ 2) (‖Φ.G v‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) (Φ.G v)
    simpa using this
  have h1 : ∀ k, D.pair (Φ.G v k) φ ^ 2 ≤ ‖tL hφ‖ ^ 2 * ‖Φ.G v k‖ ^ 2 := fun k => by
    rw [← sq_abs, ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (pair_abs_le hφ _) 2
  have hs2 := hs.mul_left (‖tL hφ‖ ^ 2)
  have h2 : brk Φ φ v ≤ ‖tL hφ‖ ^ 2 * ‖Φ.G v‖ ^ 2 := by
    rw [← hs2.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h1 hs2.summable).tsum_le_tsum h1 hs2.summable
  rw [h0]
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg (Φ.G v)), ofReal_norm]

/-- Linear growth of the noise coefficient. -/
theorem normG_le (Φ : Diffusion D ι) : ∃ L : ℝ≥0, ∀ v : D.H,
    ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2 := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  refine ⟨L, fun v => ?_⟩
  have h1 : ‖Φ.G v‖₊ ≤ ‖Φ.G 0‖₊ + L * ‖v‖₊ := by
    have h2 : ‖Φ.G v - Φ.G 0‖ ≤ L * ‖v - 0‖ := hL.norm_sub_le v 0
    rw [sub_zero] at h2
    have h3 : ‖Φ.G v‖ ≤ ‖Φ.G 0‖ + ‖Φ.G v - Φ.G 0‖ := by
      simpa using norm_add_le (Φ.G 0) (Φ.G v - Φ.G 0)
    have h4 : ‖Φ.G v‖ ≤ ‖Φ.G 0‖ + L * ‖v‖ := h3.trans (by gcongr)
    exact_mod_cast h4
  have h2 : ‖Φ.G v‖₊ ^ 2 ≤ 2 * ‖Φ.G 0‖₊ ^ 2 + 2 * L ^ 2 * ‖v‖₊ ^ 2 := by
    refine (pow_le_pow_left' h1 2).trans ?_
    refine add_sq_le.trans (le_of_eq ?_)
    ring
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h2

/-! ### The tested noise of a solution -/

section sol

variable {Φ : Diffusion D ι} {h : D.H} {Ω : Type} (X : WeakSol Φ h Ω)

theorem sol_measurable :
    letI := X.mΩ
    Measurable (Function.uncurry X.u) :=
  letI := X.mΩ
  prog_measurable X.progressive

theorem stopped_G_lt (hX : X.IsStopped) (T : ℝ≥0) :
    letI := X.mΩ
    ∫⁻ ω, timeLInt T (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P < ⊤ :=
  letI := X.mΩ
  (hX (fun _ => T) (isStoppingTime_const X.ℱ T) ⟨T, fun _ => le_rfl⟩).2

theorem bracket_lt (hX : X.IsStopped) {φ : E3 → E3} (hφ : D.IsTest φ) (T : ℝ≥0) :
    letI := X.mΩ
    ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (brk Φ φ (X.u r ω))) ∂X.P
      ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ∫⁻ ω, timeLInt T (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P := by
  letI := X.mΩ
  have hc := (test_sq_lt hφ).ne
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  simp only [timeLInt]
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun r => brk_le Φ hφ _

/-- The martingale of the equation is the tested noise. -/
theorem exists_mart {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    letI := X.mΩ
    ∃ N : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂X.P, N 0 ω = 0) ∧ IsContLocalMart X.ℱ X.P N ∧
      IsContLocalMart X.ℱ X.P (fun t ω => N t ω ^ 2 - timeInt t fun r => brk Φ φ (X.u r ω)) ∧
      ∀ᵐ ω ∂X.P, ∀ t, noise h (fun r => X.u r ω) φ t = N t ω := by
  letI := X.mΩ
  obtain ⟨N, h0, hN, hB, he⟩ := X.equation φ hφ
  refine ⟨N, h0, hN, hB, ?_⟩
  filter_upwards [he] with ω hω t
  rw [noise, hω t]
  ring

theorem noise_sq_aux [Countable ι] (hX : X.IsStopped) {φ : E3 → E3} (hφ : D.IsSolTest φ) (t : ℝ≥0) :
    letI := X.mΩ
    ∫⁻ ω, ‖noise h (fun r => X.u r ω) φ t‖ₑ ^ 2 ∂X.P
      ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ∫⁻ ω, timeLInt t (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P := by
  letI := X.mΩ
  haveI := X.prob
  obtain ⟨N, h0, hN, hB, he⟩ := exists_mart X hφ
  have hc : ∀ T : ℝ≥0, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (brk Φ φ (X.u r ω))) ∂X.P < ⊤ :=
    fun T => (bracket_lt X hX hφ.1 T).trans_lt
      (ENNReal.mul_lt_top (test_sq_lt hφ.1) (stopped_G_lt X hX T))
  have h1 := second_moment_le (f := fun r ω => brk Φ φ (X.u r ω)) h0 hN hB (fun r ω => brk_nonneg Φ φ _)
    ((measurable_brk Φ hφ.1).comp (sol_measurable X)) hc t
  refine le_trans (le_of_eq ?_) (h1.trans (bracket_lt X hX hφ.1 t))
  refine lintegral_congr_ae ?_
  filter_upwards [he] with ω hω
  rw [hω t]

/-- A stopped-energy solution has the properties in `Sto` on every bounded time interval. -/
theorem sto_of_stopped [Countable ι] (hX : X.IsStopped) (T : ℝ≥0) :
    letI := X.mΩ
    Sto X.P X.ℱ X.u h T (‖h‖ₑ ^ 2 + ∫⁻ ω, timeLInt T (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P) := by
  letI := X.mΩ
  haveI := X.prob
  refine ⟨X.prob, sol_measurable X, ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top enorm_lt_top,
    stopped_G_lt X hX T⟩, fun σ hσ hT => ?_, fun φ hφ σ hσ hT => ?_⟩
  · refine (lintegral_mono fun ω => le_self_add).trans ((hX σ hσ ⟨T, hT⟩).1.trans ?_)
    refine add_le_add le_rfl (lintegral_mono fun ω => lintegral_mono_set ?_)
    exact Icc_subset_Icc_right (by exact_mod_cast hT ω)
  · obtain ⟨N, h0, hN, hB, he⟩ := exists_mart X hφ
    have hc : ∀ T : ℝ≥0, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (brk Φ φ (X.u r ω))) ∂X.P < ⊤ :=
      fun T => (bracket_lt X hX hφ.1 T).trans_lt
        (ENNReal.mul_lt_top (test_sq_lt hφ.1) (stopped_G_lt X hX T))
    have h1 := mean_zero_at_stop (f := fun r ω => brk Φ φ (X.u r ω)) h0 hN hB
      (fun r ω => brk_nonneg Φ φ _) ((measurable_brk Φ hφ.1).comp (sol_measurable X)) hc hσ hT
    have h2 : (fun ω => noise h (fun r => X.u r ω) φ (σ ω)) =ᵐ[X.P] fun ω => N (σ ω) ω := by
      filter_upwards [he] with ω hω
      exact hω _
    exact ⟨h1.1.congr h2.symm, (integral_congr_ae h2).trans h1.2⟩

/-! ### Uniform second moments on a short time interval -/

theorem moment_bound (hX : X.IsStopped) {L : ℝ≥0}
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2) {T : ℝ≥0}
    (hT1 : T ≤ 1 / 2) (hT : 2 * L ^ 2 * T ≤ 1 / 2) {r : ℝ≥0} (hr : r ≤ T) :
    letI := X.mΩ
    ∫⁻ ω, ‖X.u r ω‖ₑ ^ 2 ∂X.P ≤ 2 * ‖h‖ₑ ^ 2 + 2 * ‖Φ.G 0‖ₑ ^ 2 := by
  letI := X.mΩ
  haveI := X.prob
  have hum := sol_measurable X
  set y : ℝ≥0 → ℝ≥0∞ := fun s => ∫⁻ ω, ‖X.u s ω‖ₑ ^ 2 ∂X.P with hy
  set g : ℝ≥0∞ := ‖Φ.G 0‖ₑ ^ 2 with hg
  set S : ℝ≥0∞ := ⨆ (s : ℝ≥0) (_ : s ≤ T), y s with hS
  have hyS : ∀ s ≤ T, y s ≤ S := fun s hs => le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ T) => y s) s hs
  have hstep : ∀ s ≤ T, y s ≤ ‖h‖ₑ ^ 2 + ∫⁻ ω, timeLInt T (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P := by
    intro s hs
    refine (lintegral_mono fun ω => le_self_add).trans
      ((hX (fun _ => s) (isStoppingTime_const X.ℱ s) ⟨s, fun _ => le_rfl⟩).1.trans ?_)
    refine add_le_add le_rfl (lintegral_mono fun ω => lintegral_mono_set ?_)
    exact Icc_subset_Icc_right (by exact_mod_cast hs)
  have hSt : S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iSup₂_le hstep)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top enorm_ne_top, (stopped_G_lt X hX T).ne⟩
  have hint : ∫⁻ ω, timeLInt T (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P ≤ T * (2 * g + 2 * (L : ℝ≥0∞) ^ 2 * S) := by
    have hm : Measurable fun p : Ω × ℝ => ‖Φ.G (X.u p.2.toNNReal p.1)‖ₑ ^ 2 :=
      (measurable_normG Φ).comp (meas_u hum (measurable_real_toNNReal.comp measurable_snd) measurable_fst)
    simp only [timeLInt]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h1 : ∀ r ∈ Icc (0 : ℝ) T, ∫⁻ ω, ‖Φ.G (X.u r.toNNReal ω)‖ₑ ^ 2 ∂X.P
        ≤ 2 * g + 2 * (L : ℝ≥0∞) ^ 2 * S := by
      intro r hr
      refine (lintegral_mono fun ω => hL _).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ (by finiteness)]
      gcongr
      exact hyS _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
    refine (setLIntegral_mono measurable_const h1).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
  have hSS : S ≤ ‖h‖ₑ ^ 2 + T * (2 * g + 2 * (L : ℝ≥0∞) ^ 2 * S) :=
    (iSup₂_le hstep).trans (add_le_add le_rfl hint)
  have h1 : (T : ℝ≥0∞) * (2 * g) ≤ g := by
    have : (T : ℝ≥0∞) * 2 ≤ 1 := by
      have h2 : T * 2 ≤ 1 := by
        calc T * 2 ≤ 1 / 2 * 2 := by gcongr
          _ = 1 := by norm_num
      exact_mod_cast h2
    calc (T : ℝ≥0∞) * (2 * g) = T * 2 * g := by ring
      _ ≤ 1 * g := by gcongr
      _ = g := one_mul g
  have h2 : (T : ℝ≥0∞) * (2 * (L : ℝ≥0∞) ^ 2 * S) ≤ S / 2 := by
    have h3 : 2 * (L : ℝ≥0∞) ^ 2 * T ≤ 1 / 2 := by
      have : ((2 * L ^ 2 * T : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hT
      simpa using this
    calc (T : ℝ≥0∞) * (2 * (L : ℝ≥0∞) ^ 2 * S) = 2 * (L : ℝ≥0∞) ^ 2 * T * S := by ring
      _ ≤ 1 / 2 * S := by gcongr
      _ = S / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
  have h3 : S ≤ ‖h‖ₑ ^ 2 + g + S / 2 := by
    refine hSS.trans ?_
    rw [mul_add, add_assoc]
    gcongr
  have h4 : S / 2 ≤ ‖h‖ₑ ^ 2 + g := by
    have h5 : S / 2 + S / 2 ≤ ‖h‖ₑ ^ 2 + g + S / 2 := by rw [ENNReal.add_halves]; exact h3
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hSt (by simp))).1 h5
  calc y r ≤ S := hyS r hr
    _ = 2 * (S / 2) := by rw [two_mul, ENNReal.add_halves]
    _ ≤ 2 * (‖h‖ₑ ^ 2 + g) := by gcongr
    _ = 2 * ‖h‖ₑ ^ 2 + 2 * g := mul_add _ _ _

/-- The expected dissipation is finite. -/
theorem stopped_dissip_lt (hX : X.IsStopped) {τ : Ω → ℝ≥0}
    (hτ : letI := X.mΩ; IsStoppingTime X.ℱ (fun ω => (τ ω : WithTop ℝ≥0))) {T : ℝ≥0}
    (hT : ∀ ω, τ ω ≤ T) :
    letI := X.mΩ
    ∫⁻ ω, timeLInt (τ ω) (fun r => D.dissip (X.u r ω)) ∂X.P < ⊤ := by
  letI := X.mΩ
  obtain ⟨h1, h2⟩ := hX τ hτ ⟨T, hT⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (h1.trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top enorm_lt_top, h2⟩))
  refine le_trans ?_ le_add_self
  rw [two_mul]
  exact le_self_add

end sol

end NoFeller.Stp
