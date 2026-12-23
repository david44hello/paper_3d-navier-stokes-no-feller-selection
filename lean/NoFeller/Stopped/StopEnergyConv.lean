-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyFin
public import NoFeller.Stopped.KeyBound

@[expose] public section

/-!
# Section 6: the energy inequality of the deviation for one solution
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

/-- From an inequality of means to lower integrals. Nothing is asked about the measurability of
`S`. -/
theorem to_lower {α : Type*} {mα : MeasurableSpace α} {ν : Measure α} {Dw J M : α → ℝ} {S : α → ℝ≥0∞}
    (hDw : AEStronglyMeasurable Dw ν) (hDw0 : ∀ p, 0 ≤ Dw p) (hJ : Integrable J ν) (hM : Integrable M ν)
    (hM0 : ∀ p, 0 ≤ M p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ᵐ p ∂ν, ENNReal.ofReal (Dw p + J p) ≤ S p + ENNReal.ofReal (δ * M p)) {e c : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (h : e ≤ ∫ p, J p ∂ν + c) :
    ENNReal.ofReal e + ∫⁻ p, ENNReal.ofReal (Dw p) ∂ν
      ≤ ∫⁻ p, S p ∂ν + ENNReal.ofReal (δ * ∫ p, M p ∂ν + c) := by
  have hMi : 0 ≤ δ * ∫ p, M p ∂ν := mul_nonneg hδ (integral_nonneg hM0)
  have h1 : ∫⁻ p, ENNReal.ofReal (δ * M p) ∂ν = ENNReal.ofReal (δ * ∫ p, M p ∂ν) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hM.const_mul δ)
      (Eventually.of_forall fun p => mul_nonneg hδ (hM0 p))).symm
  have h2 : ∫⁻ p, ENNReal.ofReal (Dw p + J p) ∂ν
      ≤ ∫⁻ p, S p ∂ν + ENNReal.ofReal (δ * ∫ p, M p ∂ν) := by
    refine (lintegral_mono_ae hS).trans (le_of_eq ?_)
    rw [lintegral_add_right' _ (hM.const_mul δ).aemeasurable.ennreal_ofReal, h1]
  rcases eq_or_ne (∫⁻ p, S p ∂ν) ⊤ with ht | ht
  · rw [ht, top_add]; exact le_top
  have h3 : ∫⁻ p, ENNReal.ofReal (Dw p + J p) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ht, ENNReal.ofReal_ne_top⟩) h2
  have iD : Integrable Dw ν := by
    refine ⟨hDw, ?_⟩
    have h4 : ∀ p, ‖Dw p‖ₑ ≤ ENNReal.ofReal (Dw p + J p) + ‖J p‖ₑ := by
      intro p
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (hDw0 p)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      linarith [neg_abs_le (J p), Real.norm_eq_abs (J p)]
    refine (lintegral_mono h4).trans_lt ?_
    rw [lintegral_add_right' _ hJ.1.enorm]
    exact ENNReal.add_lt_top.2 ⟨h3.lt_top, hJ.2⟩
  have h5 : ∫ p, (Dw p + J p) ∂ν ≤ (∫⁻ p, ENNReal.ofReal (Dw p + J p) ∂ν).toReal := by
    have h6 : Integrable (fun p => Dw p + J p) ν := iD.add hJ
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h6]
    exact sub_le_self _ ENNReal.toReal_nonneg
  rw [integral_add iD hJ] at h5
  have hDi : 0 ≤ ∫ p, Dw p ∂ν := integral_nonneg hDw0
  rw [← ofReal_integral_eq_lintegral_ofReal iD (Eventually.of_forall hDw0), ← ENNReal.ofReal_add he hDi,
    ENNReal.ofReal_add hMi hc, ← add_assoc]
  calc ENNReal.ofReal (e + ∫ p, Dw p ∂ν)
      ≤ ENNReal.ofReal ((∫⁻ p, ENNReal.ofReal (Dw p + J p) ∂ν).toReal + c) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ p, ENNReal.ofReal (Dw p + J p) ∂ν + ENNReal.ofReal c := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc, ENNReal.ofReal_toReal h3]
    _ ≤ _ := by gcongr

theorem ofReal_int_sq {α : Type*} {mα : MeasurableSpace α} {ν : Measure α} {E : Type*}
    [SeminormedAddCommGroup E] {v : α → E} (h : Integrable (fun p => ‖v p‖ ^ 2) ν) :
    ENNReal.ofReal (∫ p, ‖v p‖ ^ 2 ∂ν) = ∫⁻ p, ‖v p‖ₑ ^ 2 ∂ν := by
  rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun p => sq_nonneg _)]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ} {g : D.H}
  {f : E3 → E3} {C₀ : ℝ} {ι : Type}

/-- The pointwise bound of the integrand, from `key_bound`. -/
theorem integrand_le (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    {ψ : E3 → E3} {δ : ℝ} (hδ : 0 ≤ δ) (v : D.H) (Gn : ℝ) (hr : res2 F f b q < ⊤)
    (hk : pot F f b q (dev F g b q v) < ⊤ ∧
        (D.dissip (dev F g b q v)).toReal ≤ 2 * (D.dissip v).toReal
          + 2 * (D.drift v (vb F b q) + D.drift v ψ + D.pair (dev F g b q v) (dvb F b q))
          + 2 * (pot F f b q (dev F g b q v)).toReal + 2 * (res2 F f b q).toReal
          + δ * (1 + ‖v‖ ^ 2 + (D.dissip v).toReal)) :
    ENNReal.ofReal ((D.dissip (dev F g b q v)).toReal + (Gn ^ 2 - 2 * (D.dissip v).toReal
      - 2 * (D.drift v (F.V b q) + D.pair v (dtW (F.V b) q) + D.drift v ψ
        - D.pair (F.VH b q + g) (dtW (F.V b) q))))
      ≤ (ENNReal.ofReal (Gn ^ 2) + 2 * pot F f b q (dev F g b q v) + 2 * res2 F f b q)
        + ENNReal.ofReal (δ * (1 + ‖v‖ ^ 2 + (D.dissip v).toReal)) := by
  obtain ⟨h1, h2⟩ := hk
  have h3 : D.pair (dev F g b q v) (dvb F b q)
      = D.pair v (dtW (F.V b) q) - D.pair (F.VH b q + g) (dtW (F.V b) q) := by
    have h4 : dev F g b q v = v - (F.VH b q + g) := by rw [dev, sub_sub]
    rw [h4, pair_sub (dvb_solTest F hρ' hb hq).1, pair_dvb F hρ' hb hq, pair_dvb F hρ' hb hq]
  rw [h3, drift_vb F hρ' hb hq] at h2
  have h5 : (D.dissip (dev F g b q v)).toReal + (Gn ^ 2 - 2 * (D.dissip v).toReal
      - 2 * (D.drift v (F.V b q) + D.pair v (dtW (F.V b) q) + D.drift v ψ
        - D.pair (F.VH b q + g) (dtW (F.V b) q)))
      ≤ (Gn ^ 2 + 2 * (pot F f b q (dev F g b q v)).toReal + 2 * (res2 F f b q).toReal)
        + δ * (1 + ‖v‖ ^ 2 + (D.dissip v).toReal) := by linarith
  refine (ENNReal.ofReal_le_ofReal h5).trans (le_of_eq ?_)
  have p1 : (0 : ℝ) ≤ (pot F f b q (dev F g b q v)).toReal := ENNReal.toReal_nonneg
  have p2 : (0 : ℝ) ≤ (res2 F f b q).toReal := ENNReal.toReal_nonneg
  have p3 : (0 : ℝ) ≤ (D.dissip v).toReal := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by simp),
    ENNReal.ofReal_mul (by simp), ENNReal.ofReal_toReal h1.ne, ENNReal.ofReal_toReal hr.ne]
  simp

section meas

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {u : ℝ≥0 → Ω → D.H} {T ε : ℝ≥0}
  {τ : Ω → ℝ≥0}

theorem meas_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℝ≥0 → Ω → β}
    (hk : Measurable (Function.uncurry k)) {s : α → ℝ≥0} {e : α → Ω} (hs : Measurable s)
    (he : Measurable e) : Measurable fun x => k (s x) (e x) := hk.comp (hs.prodMk he)

theorem ae_nu_shift (hτ : Measurable τ) (hT : ∀ ω, τ ω ≤ T) :
    ∀ᵐ p ∂nu P τ, (p.2.toNNReal : ℝ) + ε ∈ Icc (ε : ℝ) (T + ε) := by
  filter_upwards [ae_nu (P := P) hτ] with p hp
  have h1 : p.2.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hp.2).trans (hT p.1)
  have h2 : (p.2.toNNReal : ℝ) ≤ T := by exact_mod_cast h1
  exact ⟨by linarith [p.2.toNNReal.coe_nonneg], by linarith⟩

theorem measurable_dev_stop (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1)
    (hu : Measurable (Function.uncurry u)) (hτ : Measurable τ) (hT : ∀ ω, τ ω ≤ T) :
    Measurable fun ω => ‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ₑ ^ 2 := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hac : (ε : ℝ) ≤ T + ε := by linarith [T.coe_nonneg]
  have hr : Measurable fun ω => (τ ω : ℝ) + ε := (measurable_coe_nnreal_real.comp hτ).add_const _
  have h1 : Measurable fun ω => dev F g b (clp ε (T + ε) ((τ ω : ℝ) + ε)) (u (τ ω) ω) :=
    measurable_dev F hb hε' hac hTε.le hr (meas_u hu hτ measurable_id)
  have h2 : (fun ω => ‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ₑ ^ 2)
      = fun ω => ‖dev F g b (clp ε (T + ε) ((τ ω : ℝ) + ε)) (u (τ ω) ω)‖ₑ ^ 2 := by
    funext ω
    have h3 : (τ ω : ℝ) ≤ T := by exact_mod_cast hT ω
    rw [clp_eq ⟨by linarith [(τ ω).coe_nonneg], by linarith⟩]
  rw [h2]
  exact h1.enorm.pow_const 2

theorem measurable_dissip_dev (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1)
    (hu : Measurable (Function.uncurry u)) : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) =>
      D.dissip (dev F g b (clp ε (T + ε) ((s : ℝ) + ε)) (u s ω))) := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hac : (ε : ℝ) ≤ T + ε := by linarith [T.coe_nonneg]
  have hr : Measurable fun x : ℝ≥0 × Ω => (x.1 : ℝ) + ε :=
    (measurable_coe_nnreal_real.comp measurable_fst).add_const _
  have h1 : Measurable fun x : ℝ≥0 × Ω => dev F g b (clp ε (T + ε) ((x.1 : ℝ) + ε)) (u x.1 x.2) :=
    measurable_dev F hb hε' hac hTε.le hr hu
  have h2 := (measurable_dissip D).comp h1
  simpa only [Function.comp_def, Function.uncurry_def] using h2

theorem dissip_dev_nu (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1)
    (hu : Measurable (Function.uncurry u)) (hτ : Measurable τ) (hT : ∀ ω, τ ω ≤ T) :
    AEMeasurable (fun p : Ω × ℝ => D.dissip (dev F g b (p.2.toNNReal + ε) (u p.2.toNNReal p.1)))
      (nu P τ) ∧
    ∫⁻ ω, timeLInt (τ ω) (fun s => D.dissip (dev F g b (s + ε) (u s ω))) ∂P
      = ∫⁻ p, D.dissip (dev F g b (p.2.toNNReal + ε) (u p.2.toNNReal p.1)) ∂nu P τ := by
  have hm := measurable_dissip_dev F (g := g) hb hε hTε hu
  have h0 : (fun p : Ω × ℝ => D.dissip (dev F g b (p.2.toNNReal + ε) (u p.2.toNNReal p.1)))
      =ᵐ[nu P τ] fun p => D.dissip (dev F g b (clp ε (T + ε) ((p.2.toNNReal : ℝ) + ε))
        (u p.2.toNNReal p.1)) := by
    filter_upwards [ae_nu_shift (P := P) (ε := ε) hτ hT] with p hp
    rw [clp_eq hp]
  refine ⟨⟨_, meas_two (k := fun s ω => D.dissip (dev F g b (clp ε (T + ε) ((s : ℝ) + ε)) (u s ω)))
    hm (measurable_real_toNNReal.comp measurable_snd) measurable_fst, h0⟩, ?_⟩
  rw [lintegral_congr_ae h0, lintegral_nu (P := P) hτ
    (f := fun s ω => D.dissip (dev F g b (clp ε (T + ε) ((s : ℝ) + ε)) (u s ω))) hm]
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have h3 : (τ ω : ℝ) ≤ T := by exact_mod_cast hT ω
  simp only [Real.coe_toNNReal s hs.1]
  rw [clp_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩]

end meas

/-- The assumption `IsStopped` in real numbers. -/
theorem stopped_real [Countable ι] {Φ : Diffusion D ι} {h : D.H} {Ω : Type} (X : WeakSol Φ h Ω)
    (hX : X.IsStopped) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : letI := X.mΩ; IsStoppingTime X.ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T) :
    letI := X.mΩ
    (∀ᵐ p ∂nu X.P τ, D.dissip (X.u p.2.toNNReal p.1) < ⊤) ∧
    Integrable (fun p : Ω × ℝ => (D.dissip (X.u p.2.toNNReal p.1)).toReal) (nu X.P τ) ∧
    Integrable (fun p : Ω × ℝ => ‖Φ.G (X.u p.2.toNNReal p.1)‖ ^ 2) (nu X.P τ) ∧
    (∫ ω, ‖X.u (τ ω) ω‖ ^ 2 ∂X.P) + 2 * ∫ p, (D.dissip (X.u p.2.toNNReal p.1)).toReal ∂nu X.P τ
      ≤ ‖h‖ ^ 2 + ∫ p, ‖Φ.G (X.u p.2.toNNReal p.1)‖ ^ 2 ∂nu X.P τ := by
  letI := X.mΩ
  haveI := X.prob
  have St := sto_of_stopped X hX T
  have hτm := stopping_measurable hτ
  have hum := sol_measurable X
  obtain ⟨hE0, hG0⟩ := hX τ hτ ⟨T, hT⟩
  have hdu : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) => D.dissip (X.u s ω)) :=
    (measurable_dissip D).comp hum
  have hGu : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) => ‖Φ.G (X.u s ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp hum
  have hdm : Measurable fun p : Ω × ℝ => D.dissip (X.u p.2.toNNReal p.1) :=
    meas_two (k := fun s ω => D.dissip (X.u s ω)) hdu
      (measurable_real_toNNReal.comp measurable_snd) measurable_fst
  have hUm : Measurable fun p : Ω × ℝ => X.u p.2.toNNReal p.1 :=
    meas_u hum (measurable_real_toNNReal.comp measurable_snd) measurable_fst
  have e1 := lintegral_nu (P := X.P) hτm hdu
  have e2 := lintegral_nu (P := X.P) hτm hGu
  have hd1 : ∫⁻ p, D.dissip (X.u p.2.toNNReal p.1) ∂nu X.P τ ≠ ⊤ := by
    rw [e1]; exact (stopped_dissip_lt X hX hτ hT).ne
  have hdae := ae_lt_top hdm hd1
  have idu := integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hd1
  have igs : Integrable (fun p : Ω × ℝ => ‖Φ.G (X.u p.2.toNNReal p.1)‖ ^ 2) (nu X.P τ) := by
    have hc : Continuous fun v : D.H => ‖Φ.G v‖ ^ 2 := (continuous_G Φ).norm.pow 2
    refine ⟨(hc.measurable.comp hUm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp only [enorm_sq_norm]
    rw [e2]; exact hG0
  have isq := St.integrable_sq hτ hT
  refine ⟨hdae, idu, igs, ?_⟩
  have a1 := ofReal_int_sq isq
  have a2 := ofReal_int_sq igs
  have a3 : ENNReal.ofReal (∫ p, (D.dissip (X.u p.2.toNNReal p.1)).toReal ∂nu X.P τ)
      = ∫⁻ p, D.dissip (X.u p.2.toNNReal p.1) ∂nu X.P τ := by
    rw [integral_toReal hdm.aemeasurable hdae, ENNReal.ofReal_toReal hd1]
  have n1 : 0 ≤ ∫ ω, ‖X.u (τ ω) ω‖ ^ 2 ∂X.P := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ ∫ p, ‖Φ.G (X.u p.2.toNNReal p.1)‖ ^ 2 ∂nu X.P τ := integral_nonneg fun _ => sq_nonneg _
  have n3 : 0 ≤ ∫ p, (D.dissip (X.u p.2.toNNReal p.1)).toReal ∂nu X.P τ :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ENNReal.ofReal_add n1 (by positivity), ENNReal.ofReal_mul (by simp),
    ENNReal.ofReal_add (by positivity) n2, a1, a2, a3, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    e2, e1]
  refine le_trans (le_of_eq ?_) hE0
  rw [lintegral_add_left ((St.measurable_at hτm).enorm.pow_const 2),
    lintegral_const_mul' _ _ (by simp)]
  simp

/-- The energy inequality of the deviation, with an error `δ`. -/
theorem stop_ineq_delta [Countable ι] (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀)
    (hb : b ∈ Icc (0 : ℝ) 1) {ε T : ℝ≥0} (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1) {Φ : Diffusion D ι}
    {Ω : Type} (X : WeakSol Φ (F.VH b ε + g) Ω) (hX : X.IsStopped) {τ : Ω → ℝ≥0}
    (hτ : letI := X.mΩ; IsStoppingTime X.ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T)
    {δ : ℝ} (hδ : 0 < δ) :
    letI := X.mΩ
    ∫⁻ ω, (‖dev F g b (τ ω + ε) (X.u (τ ω) ω)‖ₑ ^ 2
        + timeLInt (τ ω) fun s => D.dissip (dev F g b (s + ε) (X.u s ω))) ∂X.P
      ≤ ∫⁻ p, (‖Φ.G (X.u p.2.toNNReal p.1)‖ₑ ^ 2
          + 2 * pot F f b (p.2.toNNReal + ε) (dev F g b (p.2.toNNReal + ε) (X.u p.2.toNNReal p.1))
          + 2 * res2 F f b (p.2.toNNReal + ε)) ∂nu X.P τ
        + ENNReal.ofReal (δ * (∫ p, (1 + ‖X.u p.2.toNNReal p.1‖ ^ 2
            + (D.dissip (X.u p.2.toNNReal p.1)).toReal) ∂nu X.P τ)
          + δ * (2 * ‖F.VH b ε + g‖ + 2 * ∫ ω, (1 + ‖X.u (τ ω) ω‖ ^ 2) ∂X.P)) := by
  letI := X.mΩ
  haveI := X.prob
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have St := sto_of_stopped X hX T
  have hτm := stopping_measurable hτ
  have hum := sol_measurable X
  haveI := St.nu_finite hT
  have hreg := ae_nu_shift (P := X.P) (ε := ε) hτm hT
  obtain ⟨hdae, idu, igs, hE⟩ := stopped_real X hX hτ hT
  obtain ⟨hDw, e3⟩ := dissip_dev_nu (P := X.P) F (g := g) hb hε hTε hum hτm hT
  obtain ⟨ψ, hψ, hgψ, hk⟩ := key_bound F hρ hρ' hf hδ
  obtain ⟨j1, j2, j3⟩ := core_energy F hρ' hb hε hTε St hτ hT igs idu hE hψ hδ.le hgψ
  have iM : Integrable (fun p : Ω × ℝ => 1 + ‖X.u p.2.toNNReal p.1‖ ^ 2
      + (D.dissip (X.u p.2.toNNReal p.1)).toReal) (nu X.P τ) :=
    ((integrable_const _).add (St.nu_full hT)).add idu
  have hM0 : ∀ p : Ω × ℝ, 0 ≤ 1 + ‖X.u p.2.toNNReal p.1‖ ^ 2
      + (D.dissip (X.u p.2.toNNReal p.1)).toReal := fun p => by
    have := ENNReal.toReal_nonneg (a := D.dissip (X.u p.2.toNNReal p.1))
    positivity
  have hc1 : 0 ≤ 2 * ‖F.VH b ε + g‖ + 2 * ∫ ω, (1 + ‖X.u (τ ω) ω‖ ^ 2) ∂X.P := by
    have : 0 ≤ ∫ ω, (1 + ‖X.u (τ ω) ω‖ ^ 2) ∂X.P := integral_nonneg fun _ => by positivity
    positivity
  have hfin := to_lower (ν := nu X.P τ)
    (Dw := fun p => (D.dissip (dev F g b (p.2.toNNReal + ε) (X.u p.2.toNNReal p.1))).toReal)
    (S := fun p => ‖Φ.G (X.u p.2.toNNReal p.1)‖ₑ ^ 2
      + 2 * pot F f b (p.2.toNNReal + ε) (dev F g b (p.2.toNNReal + ε) (X.u p.2.toNNReal p.1))
      + 2 * res2 F f b (p.2.toNNReal + ε))
    hDw.ennreal_toReal.aestronglyMeasurable (fun p => ENNReal.toReal_nonneg) j1 iM hM0 hδ.le ?_
    (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hδ.le hc1) j3
  · refine le_trans (le_of_eq ?_) hfin
    rw [lintegral_add_left (measurable_dev_stop F hb hε hTε hum hτm hT), e3, ofReal_int_sq j2]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hreg, hdae] with p hp hd
    have hq := Icc_subset_Ioo hε' hTε hp
    have h1 := hk b hb _ hq _ hd (res2_lt_top F hf hb (Ioo_subset_Ioc_self hq))
    exact (ENNReal.ofReal_toReal h1.1.ne).symm
  · filter_upwards [hreg, hdae] with p hp hd
    have hq := Icc_subset_Ioo hε' hTε hp
    have hr := res2_lt_top F hf hb (Ioo_subset_Ioc_self hq)
    have h1 := integrand_le F (f := f) (g := g) hρ' hb hq (ψ := ψ) hδ.le (X.u p.2.toNNReal p.1)
      ‖Φ.G (X.u p.2.toNNReal p.1)‖ hr (hk b hb _ hq _ hd hr).2
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h1
    exact h1

/-- The energy inequality of `w = u - V_b - g` for one solution on a short time interval. -/
theorem stop_ineq [Countable ι] (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀)
    (hb : b ∈ Icc (0 : ℝ) 1) {ε T : ℝ≥0} (hε : 0 < ε) (hTε : (T : ℝ) + ε < 1) {Φ : Diffusion D ι}
    {Ω : Type} (X : WeakSol Φ (F.VH b ε + g) Ω) (hX : X.IsStopped) {τ : Ω → ℝ≥0}
    (hτ : letI := X.mΩ; IsStoppingTime X.ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hT : ∀ ω, τ ω ≤ T) :
    letI := X.mΩ
    ∫⁻ ω, (‖dev F g b (τ ω + ε) (X.u (τ ω) ω)‖ₑ ^ 2
        + timeLInt (τ ω) fun s => D.dissip (dev F g b (s + ε) (X.u s ω))) ∂X.P
      ≤ ∫⁻ ω, timeLInt (τ ω) (fun s => ‖Φ.G (X.u s ω)‖ₑ ^ 2
        + 2 * pot F f b (s + ε) (dev F g b (s + ε) (X.u s ω)) + 2 * res2 F f b (s + ε)) ∂X.P := by
  letI := X.mΩ
  have hτm := stopping_measurable hτ
  refine le_trans ?_ (lintegral_nu_le (P := X.P) hτm fun s ω => ‖Φ.G (X.u s ω)‖ₑ ^ 2
    + 2 * pot F f b (s + ε) (dev F g b (s + ε) (X.u s ω)) + 2 * res2 F f b (s + ε))
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set c1 : ℝ := ∫ p, (1 + ‖X.u p.2.toNNReal p.1‖ ^ 2
    + (D.dissip (X.u p.2.toNNReal p.1)).toReal) ∂nu X.P τ with hc1
  set c2 : ℝ := 2 * ‖F.VH b ε + g‖ + 2 * ∫ ω, (1 + ‖X.u (τ ω) ω‖ ^ 2) ∂X.P with hc2
  have h1 : 0 ≤ c1 := integral_nonneg fun p => by
    have := ENNReal.toReal_nonneg (a := D.dissip (X.u p.2.toNNReal p.1))
    simp only [Pi.zero_apply]; positivity
  have h2 : 0 ≤ c2 := by
    have : 0 ≤ ∫ ω, (1 + ‖X.u (τ ω) ω‖ ^ 2) ∂X.P := integral_nonneg fun _ => by positivity
    positivity
  have hc : 0 < c1 + c2 + 1 := by positivity
  refine (stop_ineq_delta F hρ hρ' hf hb hε hTε X hX hτ hT
    (δ := η / (c1 + c2 + 1)) (div_pos (by exact_mod_cast hη) hc)).trans ?_
  refine add_le_add le_rfl ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (by linarith) η.coe_nonneg

end NoFeller.Stp
