-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.FinalMeas

@[expose] public section

/-!
# Section 6: the weighted energy inequality up to the optional time

`τ` is the first time at which the weighted energy of the deviation reaches one. The path is an
abstract progressive process here.
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {b : ℝ}

theorem den_le {a q ε : ℝ} (ha : 0 ≤ 1 / 2 + 2 * a) (hε : 0 < ε) (hq : ε ≤ q) (w : D.H) :
    den a q w ≤ ENNReal.ofReal (ε ^ (-(1 / 2 + 2 * a)))
      * (D.dissip w + ENNReal.ofReal ε⁻¹ * ‖w‖ₑ ^ 2) := by
  unfold den
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hε hq (by linarith)))
    (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ hε hq)) le_rfl))

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → Ω → D.H} {ε S : ℝ≥0}

/-- The deviation along a path in the unshifted time, with the measurable curve `V_b`. -/
noncomputable def wmp (g : D.H) (b : ℝ) (ε : ℝ≥0) (u : ℝ≥0 → Ω → D.H) (s : ℝ≥0) (ω : Ω) : D.H :=
  devm F g b (s + ε) (u s ω)

/-- The deviation along a path in the shifted time. -/
noncomputable def wpath (g : D.H) (b : ℝ) (ε : ℝ≥0) (u : ℝ≥0 → Ω → D.H) (ω : Ω) (q : ℝ) : D.H :=
  dev F g b q (u (q - ε).toNNReal ω)

theorem time_mem (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {s : ℝ≥0} (hs : s ≤ S) :
    (s : ℝ) + ε ∈ Ioc (0 : ℝ) 1 := by
  have h1 : (s : ℝ) ≤ S := by exact_mod_cast hs
  have h2 : (0 : ℝ) ≤ s := s.2
  have h3 : (0 : ℝ) < ε := by exact_mod_cast hε
  exact ⟨by linarith, by linarith⟩

theorem wmp_eq (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {s : ℝ≥0} (hs : s ≤ S) (ω : Ω) :
    wmp F g b ε u s ω = dev F g b (s + ε) (u s ω) := devm_eq F (time_mem hε hS hs) _

theorem measurable_wmp (hb : b ∈ Icc (0 : ℝ) 1) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (wmp F g b ε u)) := by
  have h1 : Measurable fun p : ℝ≥0 × Ω => (p.1 : ℝ) + ε :=
    (measurable_coe_nnreal_real.comp measurable_fst).add_const _
  have h2 : Measurable fun p : ℝ≥0 × Ω => VHm F b ((p.1 : ℝ) + ε) := (measurable_VHm F hb).comp h1
  exact (hu.sub h2).sub_const g

theorem measurable_wmp_nn (hb : b ∈ Icc (0 : ℝ) 1) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry fun s ω => ‖wmp F g b ε u s ω‖ₑ ^ 2) :=
  (measurable_wmp F hb hu).enorm.pow_const 2

theorem measurable_wmp_di (hb : b ∈ Icc (0 : ℝ) 1) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry fun s ω => D.dissip (wmp F g b ε u s ω)) :=
  Measurable.comp (g := D.dissip) (f := Function.uncurry (wmp F g b ε u)) (measurable_dissip D)
    (measurable_wmp F hb hu)

/-- The shifted time and back. -/
theorem shift_time {t : ℝ≥0} (ht : t ≤ S) {q : ℝ} (hq : q ∈ Ioo (ε : ℝ) (ε + t)) :
    (((q - ε).toNNReal : ℝ≥0) : ℝ) + ε = q ∧ (q - ε).toNNReal ≤ S := by
  have h0 : (t : ℝ) ≤ S := by exact_mod_cast ht
  refine ⟨?_, Real.toNNReal_le_iff_le_coe.2 (by linarith [hq.2])⟩
  rw [Real.coe_toNNReal _ (by linarith [hq.1])]; ring

theorem wmp_shift (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {t : ℝ≥0} (ht : t ≤ S) {q : ℝ}
    (hq : q ∈ Ioo (ε : ℝ) (ε + t)) (ω : Ω) :
    wmp F g b ε u (q - ε).toNNReal ω = wpath F g b ε u ω q := by
  obtain ⟨h1, h2⟩ := shift_time (ε := ε) ht hq
  rw [wmp_eq F hε hS h2, h1, wpath]

theorem shift_subset (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {t : ℝ≥0} (ht : t ≤ S) :
    Ioo (ε : ℝ) (ε + t) ⊆ Ioc 0 1 := fun q hq => by
  have h0 : (t : ℝ) ≤ S := by exact_mod_cast ht
  have h3 : (0 : ℝ) < ε := by exact_mod_cast hε
  exact ⟨h3.trans hq.1, by linarith [hq.2]⟩

/-- The right side of the energy inequality, with measurable representatives. -/
noncomputable def rrm (f : E3 → E3) (g : D.H) (b : ℝ) (ε : ℝ≥0) (G : D.H → ℝ≥0∞) (r2 : ℝ → ℝ≥0∞)
    (u : ℝ≥0 → Ω → D.H) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  G (u s ω) + 2 * potm F f b (s + ε) (wmp F g b ε u s ω) + 2 * r2 (s + ε)

/-- The right side of the energy inequality. -/
noncomputable def rrp (f : E3 → E3) (g : D.H) (b : ℝ) (ε : ℝ≥0) (G : D.H → ℝ≥0∞)
    (u : ℝ≥0 → Ω → D.H) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  G (u s ω) + 2 * pot F f b (s + ε) (dev F g b (s + ε) (u s ω)) + 2 * res2 F f b (s + ε)

theorem measurable_rrm (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1)
    (hu : Measurable (Function.uncurry u)) {G : D.H → ℝ≥0∞} (hG : Measurable G) {r2 : ℝ → ℝ≥0∞}
    (hr2 : Measurable r2) : Measurable (Function.uncurry (rrm F f g b ε G r2 u)) := by
  have h1 : Measurable fun p : ℝ≥0 × Ω => ((p.1 : ℝ) + ε) :=
    (measurable_coe_nnreal_real.comp measurable_fst).add_const _
  exact ((hG.comp hu).add (((measurable_potm F hρ' hf hb).comp
    (h1.prodMk (measurable_wmp F hb hu))).const_mul 2)).add ((hr2.comp h1).const_mul 2)

theorem rr_shift (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {G : D.H → ℝ≥0∞} {r2 : ℝ → ℝ≥0∞}
    (hr2 : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), res2 F f b q = r2 q) {t : ℝ≥0} (ht : t ≤ S)
    (ω : Ω) : ∀ᵐ q : ℝ ∂(volume.restrict (Ioo (ε : ℝ) (ε + t))),
      rrm F f g b ε G r2 u (q - ε).toNNReal ω
        = G (u (q - ε).toNNReal ω) + 2 * pot F f b q (wpath F g b ε u ω q) + 2 * res2 F f b q := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (shift_subset hε hS ht) hr2,
    ae_restrict_mem measurableSet_Ioo] with q hq hqI
  rw [rrm, wmp_shift F hε hS ht hqI, (shift_time ht hqI).1, potm_eq F (shift_subset hε hS ht hqI), hq]

theorem rrm_time (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {G : D.H → ℝ≥0∞} {r2 : ℝ → ℝ≥0∞}
    (hr2 : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), res2 F f b q = r2 q) {t : ℝ≥0} (ht : t ≤ S)
    (ω : Ω) : timeLInt t (fun r => rrm F f g b ε G r2 u r ω) = timeLInt t fun r => rrp F f g b ε G u r ω := by
  rw [timeLInt_shift ε, timeLInt_shift ε]
  refine lintegral_congr_ae ?_
  filter_upwards [rr_shift F (g := g) (G := G) (u := u) hε hS hr2 ht ω, ae_restrict_mem measurableSet_Ioo]
    with q hq hqI
  rw [hq, rrp, (shift_time ht hqI).1, wpath]

theorem wmp_lsc (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {ω : Ω}
    (hω : ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ)) :
    LowerSemicontinuousOn (fun s => ‖wmp F g b ε u s ω‖ₑ ^ 2) (Iic S) := by
  refine lsc_of_weak fun v => ?_
  have h2 : ContinuousOn (fun s : ℝ≥0 => F.VH b (s + ε)) (Iic S) :=
    (continuousOn_VH F hb).comp (by fun_prop) fun s hs => time_mem hε hS hs
  have h1 : ContinuousOn (fun s : ℝ≥0 => (inner ℝ (F.VH b (s + ε)) v : ℝ)) (Iic S) :=
    h2.inner continuousOn_const
  have h3 : ContinuousOn (fun s : ℝ≥0 => (inner ℝ (u s ω) v : ℝ) - inner ℝ (F.VH b (s + ε)) v
      - inner ℝ g v) (Iic S) := ((hω v).continuousOn.sub h1).sub continuousOn_const
  refine h3.congr fun s hs => ?_
  rw [wmp_eq F hε hS hs, dev, inner_sub_left, inner_sub_left]

/-- The weighted density. -/
noncomputable def alp (g : D.H) (a b : ℝ) (ε : ℝ≥0) (u : ℝ≥0 → Ω → D.H) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  den a (s + ε) (wmp F g b ε u s ω)

theorem alp_adapted (hb : b ∈ Icc (0 : ℝ) 1) (hu : IsProgressive ℱ u) (a : ℝ) (s : ℝ≥0) :
    Measurable[ℱ s] fun ω => timeLInt s fun r => alp F g a b ε u r ω := by
  have h1 : Measurable fun p : ℝ≥0 × D.H => ((p.1 : ℝ) + ε) :=
    (measurable_coe_nnreal_real.comp measurable_fst).add_const _
  have hH : Measurable (Function.uncurry fun (r : ℝ≥0) (v : D.H) =>
      den a ((r : ℝ) + ε) (devm F g b (r + ε) v)) :=
    (measurable_den a).comp (h1.prodMk ((measurable_devm F hb).comp (h1.prodMk measurable_snd)))
  exact adapted_timeLInt hu hH s

theorem alp_shift (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) (a : ℝ) {t : ℝ≥0} (ht : t ≤ S) (ω : Ω) :
    timeLInt t (fun r => alp F g a b ε u r ω)
      = ∫⁻ q in Ioo (ε : ℝ) (ε + t), den a q (wpath F g b ε u ω q) := by
  rw [timeLInt_shift ε]
  refine setLIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
  change den a _ _ = _
  rw [wmp_shift F hε hS ht hq, (shift_time ht hq).1]

/-- A density pair that is bounded in expectation at every fixed time is integrable in time. -/
theorem finite_of_stop [SFinite P] {nn di : ℝ≥0 → Ω → ℝ≥0∞} (hnn : Measurable (Function.uncurry nn))
    (hdi : Measurable (Function.uncurry di)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hc : ∀ s ≤ S, ∫⁻ ω, (nn s ω + timeLInt s fun r => di r ω) ∂P ≤ M) :
    ∀ᵐ ω ∂P, timeLInt S (fun r => di r ω) < ⊤ ∧ timeLInt S (fun r => nn r ω) < ⊤ := by
  have h1 : ∫⁻ ω, timeLInt S (fun r => di r ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hM ((lintegral_mono fun ω => le_add_self).trans (hc S le_rfl))
  have h2 : ∫⁻ ω, timeLInt S (fun r => nn r ω) ∂P ≠ ⊤ := by
    have h3 : ∫⁻ ω, timeLInt S (fun r => nn r ω) ∂P
        = ∫⁻ r in Icc (0 : ℝ) S, ∫⁻ ω, nn r.toNNReal ω ∂P := by
      refine lintegral_lintegral_swap (f := fun ω (r : ℝ) => nn r.toNNReal ω) ?_
      exact (hnn.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        measurable_fst)).aemeasurable
    rw [h3]
    refine ne_top_of_le_ne_top (b := M * ENNReal.ofReal S) (ENNReal.mul_ne_top hM (by simp)) ?_
    have h4 : ∫⁻ r in Icc (0 : ℝ) S, ∫⁻ ω, nn r.toNNReal ω ∂P ≤ ∫⁻ _r in Icc (0 : ℝ) S, M := by
      refine setLIntegral_mono measurable_const fun r hr => ?_
      exact (lintegral_mono fun ω => le_self_add).trans (hc _ (Real.toNNReal_le_iff_le_coe.2 hr.2))
    refine h4.trans ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hm : ∀ {k : ℝ≥0 → Ω → ℝ≥0∞}, Measurable (Function.uncurry k) →
      Measurable fun ω => timeLInt S fun r => k r ω := fun hk =>
    (measurable_timeLInt_joint hk).comp (measurable_const.prodMk measurable_id)
  filter_upwards [ae_lt_top (hm hdi) h1, ae_lt_top (hm hnn) h2] with ω h5 h6
  exact ⟨h5, h6⟩

theorem alp_finite {a : ℝ} (ha : 0 ≤ 1 / 2 + 2 * a) (hε : 0 < ε) (hb : b ∈ Icc (0 : ℝ) 1)
    (hu : Measurable (Function.uncurry u)) {ω : Ω}
    (h5 : timeLInt S (fun r => D.dissip (wmp F g b ε u r ω)) < ⊤)
    (h6 : timeLInt S (fun r => ‖wmp F g b ε u r ω‖ₑ ^ 2) < ⊤) :
    timeLInt S (fun r => alp F g a b ε u r ω) ≠ ⊤ := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hw : Measurable fun r : ℝ => wmp F g b ε u r.toNNReal ω :=
    Measurable.comp (g := Function.uncurry (wmp F g b ε u)) (f := fun r : ℝ => (r.toNNReal, ω))
      (measurable_wmp F hb hu) (measurable_real_toNNReal.prodMk measurable_const)
  have hk1 : Measurable fun r : ℝ => D.dissip (wmp F g b ε u r.toNNReal ω) :=
    Measurable.comp (g := D.dissip) (f := fun r : ℝ => wmp F g b ε u r.toNNReal ω)
      (measurable_dissip D) hw
  have hk2 : Measurable fun r : ℝ => ‖wmp F g b ε u r.toNNReal ω‖ₑ ^ 2 := hw.enorm.pow_const 2
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((ε : ℝ) ^ (-(1 / 2 + 2 * a)))
    * (timeLInt S (fun r => D.dissip (wmp F g b ε u r ω))
      + ENNReal.ofReal (ε : ℝ)⁻¹ * timeLInt S (fun r => ‖wmp F g b ε u r ω‖ₑ ^ 2)))
    (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨h5.ne, ENNReal.mul_ne_top (by simp) h6.ne⟩)) ?_
  unfold timeLInt
  rw [← lintegral_const_mul _ hk2, ← lintegral_add_left hk1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun r => ?_
  exact den_le ha hε0 (by linarith [(r.toNNReal).2]) _

/-- The weighted energy inequality of the deviation up to the time `τ`. -/
theorem weighted_dev [IsProbabilityMeasure P] (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀)
    (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {a : ℝ}
    (ha : 0 < 1 / 2 + 2 * a) (hprog : IsProgressive ℱ u)
    (hweak : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ))
    {G : D.H → ℝ≥0∞} (hG : Measurable G)
    (hfin : ∫⁻ ω, timeLInt S (fun s => rrp F f g b ε G u s ω) ∂P < ⊤)
    (hstop : ∀ τ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ S) →
      ∫⁻ ω, (‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ₑ ^ 2
          + timeLInt (τ ω) fun s => D.dissip (dev F g b (s + ε) (u s ω))) ∂P
        ≤ ∫⁻ ω, timeLInt (τ ω) (fun s => rrp F f g b ε G u s ω) ∂P) :
    ∃ τ : Ω → ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≤ S) ∧
      (∀ ω, ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q) ≤ 1) ∧
      (∀ᵐ ω ∂P, τ ω < S → 1 ≤ ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q)) ∧
      ENNReal.ofReal (((ε : ℝ) + S) ^ (-(1 / 2 + 2 * a)))
          * (∫⁻ ω, ‖wpath F g b ε u ω (ε + τ ω)‖ₑ ^ 2 ∂P)
        + ∫⁻ ω, ((∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal ((1 / 2 + 2 * a)
              * q ^ (-(1 / 2 + 2 * a) - 1)) * ‖wpath F g b ε u ω q‖ₑ ^ 2)
          + ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a)))
              * D.dissip (wpath F g b ε u ω q)) ∂P
        ≤ ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a)))
            * (G (u (q - ε).toNNReal ω) + 2 * pot F f b q (wpath F g b ε u ω q)
              + 2 * res2 F f b q)) ∂P := by
  have hum : Measurable (Function.uncurry u) := prog_measurable hprog
  obtain ⟨r2, hr2m, hr2⟩ : ∃ r2 : ℝ → ℝ≥0∞, Measurable r2 ∧
      ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), res2 F f b q = r2 q :=
    ⟨_, (aemeasurable_res2 F hρ' hf hb).measurable_mk, (aemeasurable_res2 F hρ' hf hb).ae_eq_mk⟩
  have hnnm := measurable_wmp_nn F (g := g) (ε := ε) hb hum
  have hdim := measurable_wmp_di F (g := g) (ε := ε) hb hum
  have hrrm := measurable_rrm F (g := g) (ε := ε) hρ' hf hb hum hG hr2m
  have hfin' : ∫⁻ ω, timeLInt S (fun r => rrm F f g b ε G r2 u r ω) ∂P ≠ ⊤ := by
    rw [lintegral_congr fun ω => rrm_time F hε hS hr2 le_rfl ω]
    exact hfin.ne
  have hstop' : ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ S) →
      ∫⁻ ω, (‖wmp F g b ε u (σ ω) ω‖ₑ ^ 2 + timeLInt (σ ω) fun r => D.dissip (wmp F g b ε u r ω)) ∂P
        ≤ ∫⁻ ω, timeLInt (σ ω) (fun r => rrm F f g b ε G r2 u r ω) ∂P := by
    intro σ hσ hσS
    rw [lintegral_congr fun ω => rrm_time F hε hS hr2 (hσS ω) ω]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hstop σ hσ hσS)
    rw [wmp_eq F hε hS (hσS ω)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have h1 : r.toNNReal ≤ S := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans (hσS ω)
    change D.dissip (wmp F g b ε u r.toNNReal ω) = _
    rw [wmp_eq F hε hS h1]
  have hlsc : ∀ᵐ ω ∂P, LowerSemicontinuousOn (fun s => ‖wmp F g b ε u s ω‖ₑ ^ 2) (Iic S) :=
    hweak.mono fun ω hω => wmp_lsc F hb hε hS hω
  obtain ⟨τ, hτ⟩ : ∃ τ : Ω → ℝ≥0, τ = fun ω => hit (fun r => alp F g a b ε u r ω) S := ⟨_, rfl⟩
  have hτlt : ∀ s, MeasurableSet[ℱ s] {ω | τ ω < s} := by
    rw [hτ]; exact measurableSet_hit_lt (alp_adapted F hb hprog a) S
  have hτm : Measurable τ := measurable_of_lt hτlt
  have hτS : ∀ ω, τ ω ≤ S := fun ω => by rw [hτ]; exact hit_le _ _
  have hE := fun s hs => optional_energy (nn := fun s ω => ‖wmp F g b ε u s ω‖ₑ ^ 2)
    (di := fun s ω => D.dissip (wmp F g b ε u s ω)) hnnm hdim hrrm hlsc hfin' hstop' hτlt (s := s) hs
  have hfinal : ∀ᵐ ω ∂P, timeLInt S (fun r => alp F g a b ε u r ω) ≠ ⊤ := by
    have h1 := finite_of_stop (P := P) hnnm hdim hfin' fun s hs =>
      (hstop' (fun _ => s) (isStoppingTime_const _ s) fun _ => hs).trans
        (lintegral_mono fun ω => timeLInt_mono_time hs)
    filter_upwards [h1] with ω hω
    exact alp_finite F ha.le hε hb hum hω.1 hω.2
  refine ⟨τ, hτm, hτS, fun ω => ?_, ?_, ?_⟩
  · rw [← alp_shift F hε hS a (hτS ω), hτ]; exact timeLInt_hit_le _ _
  · filter_upwards [hfinal] with ω hω hlt
    rw [← alp_shift F hε hS a (hτS ω)]
    rw [hτ] at hlt ⊢
    exact one_le_timeLInt_hit hω hlt
  · have key := weighted_energy hnnm hdim hrrm hτm hτS ha hε hE
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · congr 1
      · congr 1
        refine lintegral_congr fun ω => ?_
        change _ = ‖wmp F g b ε u (τ ω) ω‖ₑ ^ 2
        rw [wmp_eq F hε hS (hτS ω), wpath, add_sub_cancel_left, Real.toNNReal_coe, add_comm (ε : ℝ)]
      · refine lintegral_congr fun ω => ?_
        congr 1
        · refine setLIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
          change _ = _ * ‖wmp F g b ε u (q - ε).toNNReal ω‖ₑ ^ 2
          rw [wmp_shift F hε hS (hτS ω) hq]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
          change _ = _ * D.dissip (wmp F g b ε u (q - ε).toNNReal ω)
          rw [wmp_shift F hε hS (hτS ω) hq]
    · refine lintegral_congr fun ω => lintegral_congr_ae ?_
      filter_upwards [rr_shift F (g := g) (G := G) (u := u) hε hS hr2 (hτS ω) ω] with q hq
      rw [hq]

end NoFeller.Stp
