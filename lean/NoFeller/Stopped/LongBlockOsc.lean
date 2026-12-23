-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockPath
public import NavierStokesPrevalence.Analysis.ForcedHeat.Curry
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: an oscillating factor makes the drift small and keeps half of the potential
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c : ℝ} {K : ℕ → ℝ} {η : ℝ}

/-- The two oscillating factors. -/
noncomputable def osc (b : Bool) (w r : ℝ) : ℝ := if b then Real.cos (2 * Real.pi * (r * w)) else Real.sin (2 * Real.pi * (r * w))

theorem osc_meas (b : Bool) (w : ℝ) : Measurable (osc b w) := by
  cases b
  · change Measurable fun r => Real.sin (2 * Real.pi * (r * w)); fun_prop
  · change Measurable fun r => Real.cos (2 * Real.pi * (r * w)); fun_prop

theorem osc_le (b : Bool) (w r : ℝ) : |osc b w r| ≤ 1 := by
  cases b
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- The Riemann--Lebesgue lemma for the two factors. -/
theorem lb_RL_line {G : ℝ → ℝ} (hG : Integrable G) (b : Bool) :
    Tendsto (fun w => ∫ r, osc b w r * G r) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_integral_exp_smul_cocompact fun r => (G r : ℂ)).mono_left atTop_le_cocompact
  have hi : ∀ (b : Bool) w, Integrable fun r => osc b w r * G r := fun b w =>
    hG.bdd_mul (c := 1) (osc_meas b w).aestronglyMeasurable (Eventually.of_forall (osc_le b w))
  have h2 : ∀ w : ℝ, ∫ v : ℝ, Real.fourierChar (-(v * w)) • (G v : ℂ)
      = ((∫ r, osc true w r * G r : ℝ) : ℂ) - ((∫ r, osc false w r * G r : ℝ) : ℂ) * Complex.I := by
    intro w
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      change (Real.fourierChar (-(v * w)) : ℂ) * (G v : ℂ) = _
      rw [Real.fourierChar_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show 2 * Real.pi * -(v * w) = -(2 * Real.pi * (v * w)) by ring, Real.cos_neg, Real.sin_neg]
      change _ = ((Real.cos (2 * Real.pi * (v * w)) * G v : ℝ) : ℂ)
        - ((Real.sin (2 * Real.pi * (v * w)) * G v : ℝ) : ℂ) * Complex.I
      push_cast
      ring
    · exact (hi true w).ofReal
    · exact (hi false w).ofReal.mul_const _
  simp only [h2] at h1
  cases b
  · have h3 := (Complex.continuous_im.tendsto 0).comp h1
    have h4 := h3.neg
    simpa [Function.comp_def] using h4
  · have h3 := (Complex.continuous_re.tendsto 0).comp h1
    simpa [Function.comp_def] using h3

theorem lb_RL {σ h : ℝ} (hσ : σ ≤ h) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioo σ h)) (b : Bool) :
    Tendsto (fun w => ∫⁻ s in Ioo σ h, ‖∫ r in σ..s, osc b w r * G r‖ₑ ^ 2) atTop (𝓝 0) := by
  have hz : (0 : ℝ≥0∞) = ∫⁻ _ in Ioo σ h, 0 := by simp
  rw [hz]
  refine tendsto_of_seq_tendsto fun ws hws => ?_
  have hi : ∀ w, IntegrableOn (fun r => osc b w r * G r) (Ioo σ h) := fun w =>
    hG.bdd_mul (c := 1) (osc_meas b w).aestronglyMeasurable (Eventually.of_forall (osc_le b w))
  refine tendsto_lintegral_of_dominated_convergence'
    (fun _ => (∫⁻ r in Ioo σ h, ‖G r‖ₑ) ^ 2) ?_ ?_ ?_ ?_
  · intro j
    have h1 : IntegrableOn (fun r => osc b (ws j) r * G r) (uIcc σ h) := by
      rw [uIcc_of_le hσ, integrableOn_Icc_iff_integrableOn_Ioo]; exact hi (ws j)
    have hsub : Ioo σ h ⊆ uIcc σ h := by rw [uIcc_of_le hσ]; exact Ioo_subset_Icc_self
    exact (((intervalIntegral.continuousOn_primitive_interval h1).mono hsub).aemeasurable
      measurableSet_Ioo).enorm.pow_const 2
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    gcongr
    rw [intervalIntegral.integral_of_le hs.1.le]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun r => ?_).trans
      (lintegral_mono_set fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩))
    rw [enorm_mul]
    refine mul_le_of_le_one_left bot_le ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (osc_le b (ws j) r)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hG.2.ne) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1 : IntegrableOn G (Ioc σ s) := hG.mono_set fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
    have h2 := (lb_RL_line (h1.integrable_indicator measurableSet_Ioc) b).comp hws
    have h3 : ∀ w, ∫ r in σ..s, osc b w r * G r = ∫ r, osc b w r * (Ioc σ s).indicator G r := by
      intro w
      rw [intervalIntegral.integral_of_le hs.1.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hr : r ∈ Ioc σ s
      · simp only [indicator_of_mem hr]
      · simp only [indicator_of_notMem hr, mul_zero]
    simp only [h3]
    have h4 := ((ENNReal.continuous_pow 2).tendsto _).comp h2.enorm
    simpa [Function.comp_def] using h4

namespace Resc

variable (X : Resc F f a N c K η)

/-- The density of the potential term. -/
noncomputable def Pt (z : ℝ → L2Field) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (-(1 / 2 + 2 * a))) * ∫⁻ y, ‖Vr F f X.b X.T s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2

theorem Pt_meas (hf : NiceRep D g f C₀) : AEMeasurable (X.Pt X.Z) volume := by
  have := secondCountable_L2Field
  obtain ⟨W, hW, hWe⟩ := ForcedHeat.exists_uncurry (ν := (volume : Measure E3)) X.Z_meas.stronglyMeasurable_mk
  have hT1 : X.T ≤ 1 := X.T_le.trans (by norm_num)
  have h1 : Measurable fun p : ℝ × E3 => ‖Vr F f X.b X.T p.1 p.2‖ₑ ^ 2 * ‖W p‖ₑ ^ 2 :=
    ((Vr_meas F hf X.hb X.T_pos hT1).enorm.pow_const 2).mul (hW.measurable.enorm.pow_const 2)
  have h2 := h1.lintegral_prod_right' (ν := (volume : Measure E3))
  refine AEMeasurable.mul (measurable_id.pow_const _).ennreal_ofReal.aemeasurable (h2.aemeasurable.congr ?_)
  filter_upwards [X.Z_meas.ae_eq_mk] with s hs
  refine lintegral_congr_ae ?_
  filter_upwards [hWe s] with y hy
  simp only [hy, hs]

theorem Pt_smul (m : ℝ → ℝ) (s : ℝ) :
    X.Pt (fun s => m s • X.Z s) s = ENNReal.ofReal (m s ^ 2) * X.Pt X.Z s := by
  rw [Pt, Pt, mul_left_comm]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (m s) (X.Z s)] with y hy
  rw [hy, Pi.smul_apply, enorm_smul, mul_pow, ← ofReal_norm (m s), ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]
  ring

/-- One of the two factors, with a high frequency, makes finitely many drifts small and keeps half of the
potential term. -/
theorem exists_osc (hf : NiceRep D g f C₀) (hc : 0 < c) (J : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ m : ℝ → ℝ, Measurable m ∧ (∀ s, |m s| ≤ 1) ∧
      (∀ n < J, tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2) →
        ∫⁻ s in Ioo X.σ X.h, ‖∫ r in X.σ..s, m r * linD (X.Z r) (Vr F f X.b X.T r) (testSeq n)‖ₑ ^ 2
          ≤ ENNReal.ofReal e) ∧
      ENNReal.ofReal (c / 2 / (N + 1)) ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1, X.Pt (fun s => m s • X.Z s) s := by
  have h1 : ∀ᶠ w : ℝ in atTop, ∀ n ∈ Finset.range J, ∀ b : Bool, tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2) →
      ∫⁻ s in Ioo X.σ X.h, ‖∫ r in X.σ..s, osc b w r * linD (X.Z r) (Vr F f X.b X.T r) (testSeq n)‖ₑ ^ 2
        ≤ ENNReal.ofReal e := by
    rw [Filter.eventually_all_finset]
    intro n _
    rw [Filter.eventually_all]
    intro b
    by_cases hn : tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2)
    · filter_upwards [(ENNReal.tendsto_nhds_zero.1 (lb_RL X.σ_le (X.lin_int n hn) b)) _ (ENNReal.ofReal_pos.2 he)] with w hw _
      exact hw
    · exact Eventually.of_forall fun w h => absurd h hn
  obtain ⟨w, hw⟩ := h1.exists
  have h2 : ∃ b : Bool, ENNReal.ofReal (c / 2 / (N + 1))
      ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1, X.Pt (fun s => osc b w s • X.Z s) s := by
    by_contra! hcon
    have h3 : ∫⁻ s in Ioo (Real.exp (-1)) 1, X.Pt X.Z s
        = (∫⁻ s in Ioo (Real.exp (-1)) 1, X.Pt (fun s => osc true w s • X.Z s) s)
          + ∫⁻ s in Ioo (Real.exp (-1)) 1, X.Pt (fun s => osc false w s • X.Z s) s := by
      simp only [Pt_smul]
      have hm : AEMeasurable (fun s => ENNReal.ofReal (osc true w s ^ 2) * X.Pt X.Z s)
          (volume.restrict (Ioo (Real.exp (-1)) 1)) :=
        ((osc_meas true w).pow_const 2).ennreal_ofReal.aemeasurable.mul (X.Pt_meas hf).restrict
      rw [← lintegral_add_left' hm]
      refine lintegral_congr fun s => ?_
      rw [← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      have : osc true w s ^ 2 + osc false w s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      rw [this, ENNReal.ofReal_one, one_mul]
    have h4 : ENNReal.ofReal (c / (N + 1)) ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1, X.Pt X.Z s := X.low
    rw [h3] at h4
    refine absurd h4 (not_le.2 ((ENNReal.add_lt_add (hcon true) (hcon false)).trans_le (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  obtain ⟨b, hb⟩ := h2
  exact ⟨osc b w, osc_meas b w, osc_le b w, fun n hn => hw n (Finset.mem_range.2 hn) b, hb⟩

end Resc

end NoFeller.Stp
