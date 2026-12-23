-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyVb
public import NoFeller.Stopped.StopEnergyMom

@[expose] public section

/-!
# Section 6: the energy inequality in the mean, before the pointwise bound of the integrand
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ} {g : D.H}
  {f : E3 → E3} {C₀ : ℝ} {ι : Type}

/-! ### Finiteness of the right side -/

theorem sq_time_lt {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → Ω → D.H} {h : D.H} {T : ℝ≥0} {K : ℝ≥0∞} (X : Sto P ℱ u h T K) :
    ∫⁻ ω, timeLInt T (fun s => ‖u s ω‖ₑ ^ 2) ∂P < ⊤ := by
  haveI := X.prob
  have h1 := (X.nu_full (τ := fun _ => T) fun _ => le_rfl).2
  rw [HasFiniteIntegral] at h1
  simp only [enorm_sq_norm] at h1
  rwa [lintegral_nu measurable_const (f := fun s ω => ‖u s ω‖ₑ ^ 2) (X.meas.enorm.pow_const 2)] at h1

theorem dev_norm_le (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (v : D.H) :
    ‖dev F g b q v‖ ≤ ‖v‖ + (‖F.ψ‖ + F.C + ‖g‖) := by
  have h1 := VH_norm_le F hb hq
  calc ‖v - F.VH b q - g‖ ≤ ‖v - F.VH b q‖ + ‖g‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + ‖F.VH b q‖ + ‖g‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

theorem enorm_dev_sq_le (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (v : D.H) :
    ‖dev F g b q v‖ₑ ^ 2 ≤ 2 * ‖v‖ₑ ^ 2 + 2 * ENNReal.ofReal (‖F.ψ‖ + F.C + ‖g‖) ^ 2 := by
  have hC := C_nonneg F
  set B : ℝ := ‖F.ψ‖ + F.C + ‖g‖ with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖dev F g b q v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * B ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (dev_norm_le F hb hq v) 2).trans ?_
    nlinarith [sq_nonneg (‖v‖ - B)]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow hB0]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by simp),
    ENNReal.ofReal_mul (by simp)]
  simp

theorem rhs_lt_top [Countable ι] (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) {ε : ℝ≥0}
    (hε : 0 < ε) {r : ℝ≥0} (hr : (r : ℝ) + ε ≤ 1) {Φ : Diffusion D ι} {h : D.H} {Ω : Type}
    (X : WeakSol Φ h Ω) (hX : X.IsStopped) :
    letI := X.mΩ
    ∫⁻ ω, timeLInt r (fun s => ‖Φ.G (X.u s ω)‖ₑ ^ 2
      + 2 * pot F f b (s + ε) (dev F g b (s + ε) (X.u s ω)) + 2 * res2 F f b (s + ε)) ∂X.P < ⊤ := by
  letI := X.mΩ
  haveI := X.prob
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨R, hR, hres⟩ := res2_le F hf hb hε'
  set A : ℝ≥0∞ := ENNReal.ofReal (F.C / √ε + C₀) ^ 2 with hA
  have hAt : A ≠ ⊤ := by finiteness
  set B : ℝ≥0∞ := 2 * ENNReal.ofReal (‖F.ψ‖ + F.C + ‖g‖) ^ 2 with hB
  have hBt : B ≠ ⊤ := by finiteness
  set c : ℝ≥0∞ := 2 * (A * B) + 2 * R with hc
  have hct : c ≠ ⊤ := by finiteness
  set d : ℝ≥0 → ℝ≥0∞ := fun s => ∑ j, ‖F.defect b (s + ε) j‖ₑ ^ 2 with hd
  have hum := sol_measurable X
  have hpt : ∀ ω, ∀ s ∈ Icc (0 : ℝ) r, ‖Φ.G (X.u s.toNNReal ω)‖ₑ ^ 2
      + 2 * pot F f b (s.toNNReal + ε) (dev F g b (s.toNNReal + ε) (X.u s.toNNReal ω))
      + 2 * res2 F f b (s.toNNReal + ε)
      ≤ (‖Φ.G (X.u s.toNNReal ω)‖ₑ ^ 2 + (4 * A * ‖X.u s.toNNReal ω‖ₑ ^ 2 + c))
        + 8 * d s.toNNReal := by
    intro ω s hs
    have hq : (s.toNNReal : ℝ) + ε ∈ Icc (ε : ℝ) 1 := by
      rw [Real.coe_toNNReal s hs.1]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := pot_le F hf hb hε' hq (dev F g b (s.toNNReal + ε) (X.u s.toNNReal ω))
    have h2 := enorm_dev_sq_le F (g := g) hb ⟨hε'.trans_le hq.1, hq.2⟩ (X.u s.toNNReal ω)
    have h3 := hres _ hq
    calc _ ≤ ‖Φ.G (X.u s.toNNReal ω)‖ₑ ^ 2 + 2 * (A * (2 * ‖X.u s.toNNReal ω‖ₑ ^ 2 + B))
          + 2 * (4 * d s.toNNReal + R) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by rw [hc]; ring
  have hG : Measurable fun p : ℝ≥0 × Ω => ‖Φ.G (X.u p.1 p.2)‖ₑ ^ 2 := (measurable_normG Φ).comp hum
  have hU : Measurable fun p : ℝ≥0 × Ω => ‖X.u p.1 p.2‖ₑ ^ 2 := hum.enorm.pow_const 2
  have hsec : ∀ {k : ℝ≥0 × Ω → ℝ≥0∞}, Measurable k → ∀ ω, Measurable fun s : ℝ => k (s.toNNReal, ω) :=
    fun hk ω => hk.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hle : ∀ ω, timeLInt r (fun s => ‖Φ.G (X.u s ω)‖ₑ ^ 2
      + 2 * pot F f b (s + ε) (dev F g b (s + ε) (X.u s ω)) + 2 * res2 F f b (s + ε))
      ≤ timeLInt r (fun s => ‖Φ.G (X.u s ω)‖ₑ ^ 2) + (4 * A * timeLInt r (fun s => ‖X.u s ω‖ₑ ^ 2)
        + (c * r + 8 * timeLInt r d)) := by
    intro ω
    refine (setLIntegral_mono' measurableSet_Icc (hpt ω)).trans (le_of_eq ?_)
    have m1 : Measurable fun s : ℝ => ‖Φ.G (X.u s.toNNReal ω)‖ₑ ^ 2 := hsec hG ω
    have m2 : Measurable fun s : ℝ => 4 * A * ‖X.u s.toNNReal ω‖ₑ ^ 2 := (hsec hU ω).const_mul _
    have m3 : Measurable fun s : ℝ => 4 * A * ‖X.u s.toNNReal ω‖ₑ ^ 2 + c := m2.add measurable_const
    have m4 : Measurable fun s : ℝ =>
        ‖Φ.G (X.u s.toNNReal ω)‖ₑ ^ 2 + (4 * A * ‖X.u s.toNNReal ω‖ₑ ^ 2 + c) := m1.add m3
    rw [lintegral_add_left m4, lintegral_add_left m1, lintegral_add_left m2,
      lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
      setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]
    simp only [timeLInt]
    ring
  have hmt : ∀ {k : ℝ≥0 × Ω → ℝ≥0∞}, Measurable k → Measurable fun ω => timeLInt r fun s => k (s, ω) := by
    intro k hk
    unfold timeLInt
    exact Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => k (p.2.toNNReal, p.1))
      (hk.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_add_left (hmt hG), lintegral_add_left ((hmt hU).const_mul _),
    lintegral_const_mul' _ _ (by finiteness), lintegral_const, measure_univ, mul_one]
  have e1 := stopped_G_lt X hX r
  have e2 := sq_time_lt (sto_of_stopped X hX r)
  have e3 := defect_shift F hb hε hr
  have e4 : 8 * timeLInt r d < ⊤ := ENNReal.mul_lt_top (by simp) e3
  have e5 : c * r < ⊤ := ENNReal.mul_lt_top hct.lt_top ENNReal.coe_lt_top
  have e6 : 4 * A < ⊤ := by finiteness
  exact ENNReal.add_lt_top.2 ⟨e1, ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top e6 e2,
    ENNReal.add_lt_top.2 ⟨e5, e4⟩⟩⟩

/-! ### The energy inequality with a smooth test in place of `g` -/

theorem test_close {ψ : E3 → E3} (hψ : D.IsTest ψ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : eLpNorm (fun x => g.1 x - ψ x) 2 D.vol ≤ ENNReal.ofReal δ) (v : D.H) :
    |inner ℝ v g - D.pair v ψ| ≤ δ * ‖v‖ := by
  have h1 : ‖g.1 - tL hψ‖ ≤ δ := by
    have h2 : ‖g.1 - tL hψ‖ₑ ≤ ENNReal.ofReal δ := by
      rw [Lp.enorm_def]
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h
      filter_upwards [Lp.coeFn_sub g.1 (tL hψ), tL_ae hψ] with x h3 h4
      rw [h3, Pi.sub_apply, h4]
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hδ).1 h2
  have h2 : inner ℝ v g - D.pair v ψ = inner ℝ v.1 (g.1 - tL hψ) := by
    rw [pair_eq_inner hψ, inner_sub_right]; rfl
  rw [h2, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

theorem dev_expand (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (v : D.H) :
    ‖dev F g b q v‖ ^ 2 = ‖v‖ ^ 2 - 2 * D.pair v (F.V b q) - 2 * inner ℝ v g
      + ‖F.VH b q + g‖ ^ 2 := by
  have h1 : dev F g b q v = v - (F.VH b q + g) := by rw [dev, sub_sub]
  rw [h1, norm_sub_sq_real, inner_add_right, inner_VH F hb hq]
  ring

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → Ω → D.H} {T ε : ℝ≥0} {K : ℝ≥0∞}

/-- The pairing of `V_b + g` with the time derivative of `V_b` is integrable below `τ`. -/
theorem integrable_en (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1)
    {h : D.H} (X : Sto P ℱ u h T K) {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hT : ∀ ω, τ ω ≤ T) :
    Integrable (fun p : Ω × ℝ => D.pair (F.VH b (p.2.toNNReal + ε) + g)
      (dtW (F.V b) (p.2.toNNReal + ε))) (nu P τ) := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hac : (ε : ℝ) ≤ T + ε := by linarith [T.coe_nonneg]
  obtain ⟨M, hM0, hM⟩ := (V_fam F hb).dtW.bound (D := D) hε' hTε
  set B : ℝ := ‖F.ψ‖ + F.C + ‖g‖ with hB
  have hreg : ∀ᵐ p ∂nu P τ, (p.2.toNNReal : ℝ) + ε ∈ Icc (ε : ℝ) (T + ε) := by
    filter_upwards [ae_nu (P := P) hτ] with p hp
    have h1 : p.2.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hp.2).trans (hT p.1)
    have h2 : (p.2.toNNReal : ℝ) ≤ T := by exact_mod_cast h1
    exact ⟨by linarith [p.2.toNNReal.coe_nonneg], by linarith⟩
  have hc : Continuous fun q : ℝ => D.pair (F.VH b (clp ε (T + ε) q) + g)
      (dtW (F.V b) (clp ε (T + ε) q)) := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (f := clp ε (T + ε))
      (continuousAt_energy' F hρ' hb (Icc_subset_Ioo hε' hTε (clp_mem hac q)))
      (continuous_clp _ _).continuousAt
  haveI := X.nu_finite hT
  refine Integrable.mono' (integrable_const (M * (1 + B ^ 2))) ?_ ?_
  · have h1 : Measurable fun p : Ω × ℝ => (p.2.toNNReal : ℝ) + ε :=
      (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_snd)).add_const _
    refine (hc.measurable.comp h1).aestronglyMeasurable.congr ?_
    filter_upwards [hreg] with p hp
    simp only [Function.comp, clp_eq hp]
  · filter_upwards [hreg] with p hp
    refine (hM _ hp _).1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hM0)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_add_le _ _).trans (add_le_add (VH_norm_le F hb
      ⟨hε'.trans_le hp.1, hp.2.trans hTε.le⟩) le_rfl)

/-- The mean of `‖w(τ)‖²`: all identities put together. -/
theorem core_energy (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1)
    (X : Sto P ℱ u (F.VH b ε + g) T K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T)
    {gs du : Ω × ℝ → ℝ} (igs : Integrable gs (nu P τ)) (idu : Integrable du (nu P τ))
    (hE : (∫ ω, ‖u (τ ω) ω‖ ^ 2 ∂P) + 2 * ∫ p, du p ∂nu P τ
      ≤ ‖F.VH b ε + g‖ ^ 2 + ∫ p, gs p ∂nu P τ)
    {ψ : E3 → E3} (hψ : D.IsSolTest ψ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgψ : eLpNorm (fun x => g.1 x - ψ x) 2 D.vol ≤ ENNReal.ofReal δ) :
    Integrable (fun p : Ω × ℝ => gs p - 2 * du p
      - 2 * (D.drift (u p.2.toNNReal p.1) (F.V b (p.2.toNNReal + ε))
        + D.pair (u p.2.toNNReal p.1) (dtW (F.V b) (p.2.toNNReal + ε))
        + D.drift (u p.2.toNNReal p.1) ψ
        - D.pair (F.VH b (p.2.toNNReal + ε) + g) (dtW (F.V b) (p.2.toNNReal + ε)))) (nu P τ) ∧
    Integrable (fun ω => ‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ ^ 2) P ∧
    ∫ ω, ‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ ^ 2 ∂P
      ≤ (∫ p, (gs p - 2 * du p
      - 2 * (D.drift (u p.2.toNNReal p.1) (F.V b (p.2.toNNReal + ε))
        + D.pair (u p.2.toNNReal p.1) (dtW (F.V b) (p.2.toNNReal + ε))
        + D.drift (u p.2.toNNReal p.1) ψ
        - D.pair (F.VH b (p.2.toNNReal + ε) + g) (dtW (F.V b) (p.2.toNNReal + ε)))) ∂nu P τ)
        + δ * (2 * ‖F.VH b ε + g‖ + 2 * ∫ ω, (1 + ‖u (τ ω) ω‖ ^ 2) ∂P) := by
  haveI := X.prob
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hτm := stopping_measurable hτ
  have hρ2 : ρ < 1 / 2 := by linarith
  set h : D.H := F.VH b ε + g with hh
  have hq : ∀ ω, (τ ω : ℝ) + ε ∈ Ioo (0 : ℝ) 1 := fun ω => by
    have h1 : (τ ω : ℝ) ≤ T := by exact_mod_cast hT ω
    exact ⟨by linarith [(τ ω).coe_nonneg], by linarith⟩
  have hqε : (ε : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hε', by linarith [T.coe_nonneg]⟩
  obtain ⟨m1, m2, m3⟩ := X.moving_test (V_fam F hb) hρ2
    (fun q hq => vb_solTest F hρ' hb (Ioo_subset_Ioc_self hq)) (fun q hq => dvb_solTest F hρ' hb hq)
    hτ hT hε' hTε
  obtain ⟨s1, s2, s3⟩ := X.frozen_test hψ hτ hT
  have ien := integrable_en F (g := g) hρ' hb hε hTε X hτm hT
  obtain ⟨t1, t2⟩ := integral_nu hτm (f := fun s _ => D.pair (F.VH b (s + ε) + g)
    (dtW (F.V b) (s + ε))) ien
  have isq := X.integrable_sq hτ hT
  have isq1 : Integrable (fun ω => 1 + ‖u (τ ω) ω‖ ^ 2) P := (integrable_const _).add isq
  -- the integrand, split into its parts
  set mv : Ω × ℝ → ℝ := fun p => D.drift (u p.2.toNNReal p.1) (F.V b (p.2.toNNReal + ε))
    + D.pair (u p.2.toNNReal p.1) (dtW (F.V b) (p.2.toNNReal + ε)) with hmv
  set ds : Ω × ℝ → ℝ := fun p => D.drift (u p.2.toNNReal p.1) ψ with hds
  set en : Ω × ℝ → ℝ := fun p => D.pair (F.VH b (p.2.toNNReal + ε) + g)
    (dtW (F.V b) (p.2.toNNReal + ε)) with hen
  have j1 : Integrable (fun p => gs p - 2 * du p) (nu P τ) := igs.sub (idu.const_mul 2)
  have j2 : Integrable (fun p => mv p + ds p) (nu P τ) := m2.add s2
  have j3 : Integrable (fun p => mv p + ds p - en p) (nu P τ) := j2.sub ien
  have j4 : Integrable (fun p => 2 * (mv p + ds p - en p)) (nu P τ) := j3.const_mul 2
  have j5 : Integrable (fun p => gs p - 2 * du p - 2 * (mv p + ds p - en p)) (nu P τ) := j1.sub j4
  have J : ∫ p, (gs p - 2 * du p - 2 * (mv p + ds p - en p)) ∂nu P τ = (∫ p, gs p ∂nu P τ)
      - 2 * (∫ p, du p ∂nu P τ) - 2 * ((∫ p, mv p ∂nu P τ) + (∫ p, ds p ∂nu P τ) - ∫ p, en p ∂nu P τ) := by
    rw [integral_sub j1 j4, integral_sub igs (idu.const_mul 2), integral_const_mul, integral_const_mul,
      integral_sub j2 ien, integral_add m2 s2]
  -- the bound at one event
  set w2 : Ω → ℝ := fun ω => ‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ ^ 2 with hw2
  set S : Ω → ℝ := fun ω => timeInt (τ ω) fun s => D.pair (F.VH b (s + ε) + g)
    (dtW (F.V b) (s + ε)) with hS
  have hpt : ∀ ω, w2 ω ≤ ‖u (τ ω) ω‖ ^ 2 - 2 * D.pair (u (τ ω) ω) (F.V b (τ ω + ε))
      - 2 * D.pair (u (τ ω) ω) ψ + 2 * δ * (1 + ‖u (τ ω) ω‖ ^ 2) + (‖h‖ ^ 2 + 2 * S ω) := by
    intro ω
    have h1 := dev_expand F (g := g) hb (hq ω) (u (τ ω) ω)
    have h2 := energy_path F (g := g) hρ' hb hε' (hq ω).2
    have h3 := (abs_le.1 (test_close hψ.1 hδ hgψ (u (τ ω) ω))).1
    have h4 : δ * ‖u (τ ω) ω‖ ≤ δ * (1 + ‖u (τ ω) ω‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u (τ ω) ω‖ - 1)]) hδ
    simp only [hw2]
    rw [h1, h2]
    linarith
  have k1 : Integrable (fun ω => ‖u (τ ω) ω‖ ^ 2 - 2 * D.pair (u (τ ω) ω) (F.V b (τ ω + ε))) P :=
    isq.sub (m1.const_mul 2)
  have k2 : Integrable (fun ω => ‖u (τ ω) ω‖ ^ 2 - 2 * D.pair (u (τ ω) ω) (F.V b (τ ω + ε))
      - 2 * D.pair (u (τ ω) ω) ψ) P := k1.sub (s1.const_mul 2)
  have k3 : Integrable (fun ω => ‖u (τ ω) ω‖ ^ 2 - 2 * D.pair (u (τ ω) ω) (F.V b (τ ω + ε))
      - 2 * D.pair (u (τ ω) ω) ψ + 2 * δ * (1 + ‖u (τ ω) ω‖ ^ 2)) P := k2.add (isq1.const_mul _)
  have k4 : Integrable (fun ω => ‖h‖ ^ 2 + 2 * S ω) P := (integrable_const _).add (t1.const_mul 2)
  have k5 : Integrable (fun ω => ‖u (τ ω) ω‖ ^ 2 - 2 * D.pair (u (τ ω) ω) (F.V b (τ ω + ε))
      - 2 * D.pair (u (τ ω) ω) ψ + 2 * δ * (1 + ‖u (τ ω) ω‖ ^ 2) + (‖h‖ ^ 2 + 2 * S ω)) P := k3.add k4
  have hw2m : Measurable w2 := by
    have hac : (ε : ℝ) ≤ T + ε := by linarith [T.coe_nonneg]
    have h1 := measurable_dev F (g := g) hb hε' hac hTε.le
      ((measurable_coe_nnreal_real.comp hτm).add_const (ε : ℝ)) (X.measurable_at hτm)
    have h3 : w2 = fun ω => ‖dev F g b (clp ε (T + ε) ((NNReal.toReal ∘ τ) ω + ε)) (u (τ ω) ω)‖ ^ 2 := by
      funext ω
      have h2 : (τ ω : ℝ) ≤ T := by exact_mod_cast hT ω
      simp only [hw2, Function.comp]
      rw [clp_eq ⟨by linarith [(τ ω).coe_nonneg], by linarith⟩]
    rw [h3]
    exact h1.norm.pow_const 2
  have iw : Integrable w2 P := k5.mono' hw2m.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by simp only [hw2]; positivity)]; exact hpt ω)
  refine ⟨j5, iw, ?_⟩
  have I1 := integral_mono iw k5 hpt
  have I2 : ∫ ω, (‖u (τ ω) ω‖ ^ 2 - 2 * D.pair (u (τ ω) ω) (F.V b (τ ω + ε))
      - 2 * D.pair (u (τ ω) ω) ψ + 2 * δ * (1 + ‖u (τ ω) ω‖ ^ 2) + (‖h‖ ^ 2 + 2 * S ω)) ∂P
      = (∫ ω, ‖u (τ ω) ω‖ ^ 2 ∂P) - 2 * (∫ ω, D.pair (u (τ ω) ω) (F.V b (τ ω + ε)) ∂P)
        - 2 * (∫ ω, D.pair (u (τ ω) ω) ψ ∂P) + 2 * δ * (∫ ω, (1 + ‖u (τ ω) ω‖ ^ 2) ∂P)
        + (‖h‖ ^ 2 + 2 * ∫ ω, S ω ∂P) := by
    rw [integral_add k3 k4, integral_add k2 (isq1.const_mul _), integral_sub k1 (s1.const_mul 2),
      integral_sub isq (m1.const_mul 2), integral_add (integrable_const _) (t1.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    simp
  -- the constants cancel
  have c1 : inner ℝ h (F.VH b ε) = D.pair h (F.V b ε) := inner_VH F hb hqε h
  have c2 : (inner ℝ h (F.VH b ε) : ℝ) + inner ℝ h g = ‖h‖ ^ 2 := by
    rw [← inner_add_right, ← hh, real_inner_self_eq_norm_sq]
  have c3 := (abs_le.1 (test_close hψ.1 hδ hgψ h)).2
  rw [I2] at I1
  rw [J]
  have t2' : ∫ ω, S ω ∂P = ∫ p, en p ∂nu P τ := t2
  rw [m3, s3, t2'] at I1
  linarith

end NoFeller.Stp
