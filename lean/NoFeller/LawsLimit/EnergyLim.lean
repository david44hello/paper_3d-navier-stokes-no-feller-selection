-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.PathConv
public import NoFeller.LawsLimit.Joint

@[expose] public section

/-!
# The energy inequality of the limit of a sequence of paths
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {ι : Type}

/-- From convergence of integrals to convergence almost everywhere along a subsequence. -/
theorem exists_subseq_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ n, AEMeasurable (g n) μ) (h : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun n => g (φ n) x) atTop (𝓝 0) := by
  have h1 : ∀ j : ℕ, ∀ᶠ n in atTop, ∫⁻ x, g n x ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j =>
    (ENNReal.tendsto_nhds_zero.1 h) _ (ENNReal.pow_pos (by simp) j)
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually h1
  refine ⟨φ, hφ, ?_⟩
  have h2 : ∫⁻ x, ∑' j, g (φ j) x ∂μ < ⊤ := by
    rw [lintegral_tsum fun j => hg (φ j)]
    refine (ENNReal.tsum_le_tsum hφ').trans_lt ?_
    rw [ENNReal.tsum_geometric]; norm_num
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum fun j => hg (φ j)) h2.ne] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

theorem PConv.comp {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H} {l l' : Filter ℕ} (h : PConv l un vn bn u)
    {φ : ℕ → ℕ} (hφ : Tendsto φ l' l) :
    PConv l' (fun n => un (φ n)) (fun n => vn (φ n)) (fun n => bn (φ n)) u where
  mun n := h.mun _
  mvn n := h.mvn _
  mbn n := h.mbn _
  mu := h.mu
  bdd T := (h.bdd T).imp fun _ hM => hφ.eventually hM
  b_le := hφ.eventually h.b_le
  ubdd := h.ubdd
  cu T := (h.cu T).comp hφ
  cv T := (h.cv T).comp hφ
  cb T := (h.cb T).comp hφ

variable [Countable ι]

theorem measurable_gsum (Φ : Diffusion D ι) (F : Set ι) {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c) :
    Measurable fun v : D.H => gsum F χ (Φ.G v) := by
  have h : (fun v : D.H => gsum F χ (Φ.G v))
      = fun v => (∑' k, ENNReal.ofReal (F.indicator (fun k => D.energyOn χ (Φ.G v k)) k)).toReal := by
    funext v
    rw [ENNReal.tsum_toReal_eq fun k => ENNReal.ofReal_ne_top]
    exact tsum_congr fun k => (ENNReal.toReal_ofReal (indicator_nonneg (fun k _ =>
      energyOn_nonneg hχ.nonneg _) k)).symm
  rw [h]
  refine (Measurable.ennreal_tsum fun k => Measurable.ennreal_ofReal ?_).ennreal_toReal
  by_cases hk : k ∈ F
  · simp only [indicator_of_mem hk]
    exact hχ.continuous_energyOn.measurable.comp (continuous_Gk Φ k).measurable
  · simp only [indicator_of_notMem hk]; exact measurable_const

theorem setLInt_le_time {s t : ℝ≥0} (a : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ r in Ioc (s : ℝ) t, a r.toNNReal ≤ timeLInt t a :=
  lintegral_mono_set fun r hr => ⟨s.coe_nonneg.trans hr.1.le, hr.2⟩

/-- The integral of the weighted dissipation over an interval. -/
theorem dissip_int {w : ℝ≥0 → D.H} (hw : Measurable w) {s t M : ℝ≥0} {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c)
    (hM : timeLInt t (fun r => D.dissip (w r)) ≤ M) :
    ENNReal.ofReal (timeIntFrom s t fun r => D.dissipOn χ (w r)) = ∫⁻ r in Ioc (s : ℝ) t, eD D χ (w r.toNNReal) := by
  have h1 : ∫⁻ r in Ioc (s : ℝ) t, D.dissip (w r.toNNReal) ≤ M := (setLInt_le_time _).trans hM
  have hfin : ∀ᵐ r ∂(volume.restrict (Ioc (s : ℝ) t)), D.dissip (w r.toNNReal) < ⊤ :=
    ae_lt_top ((measurable_dissip D).comp (hw.comp measurable_real_toNNReal)) (h1.trans_lt ENNReal.coe_lt_top).ne
  have he : ∀ᵐ r ∂(volume.restrict (Ioc (s : ℝ) t)),
      ENNReal.ofReal (D.dissipOn χ (w r.toNNReal)) = eD D χ (w r.toNNReal) :=
    hfin.mono fun r hr => by rw [eD, ite_eq_left hr]
  rw [timeIntFrom, ofReal_integral_eq_lintegral_ofReal, lintegral_congr_ae he]
  · refine ⟨(hχ.measurable_dissipOn.comp (hw.comp measurable_real_toNNReal)).aestronglyMeasurable, ?_⟩
    have h2 : ∀ᵐ r ∂(volume.restrict (Ioc (s : ℝ) t)),
        ‖D.dissipOn χ (w r.toNNReal)‖ₑ ≤ ENNReal.ofReal c * D.dissip (w r.toNNReal) := by
      filter_upwards [hfin, he] with r h3 h4
      rw [← ofReal_norm, Real.norm_of_nonneg (Wt.dissipOn_nonneg hχ.nonneg _), h4]
      exact hχ.eD_le _ h3
    refine (lintegral_mono_ae h2).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h1.trans_lt ENNReal.coe_lt_top)
  · exact Eventually.of_forall fun r => Wt.dissipOn_nonneg hχ.nonneg _

variable {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H} {F : ℕ → Set ι} {χ : E3 → ℝ} {c : ℝ≥0}
  {pn : ℕ → ℝ≥0 → E3 → ℝ} {p : ℝ≥0 → E3 → ℝ}

/-- Convergence of integrals over an interval of time. -/
theorem int_tendsto {fn : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (hfn : ∀ n, Measurable (fn n)) (hf : Measurable f)
    {s t : ℝ≥0} (hfi : timeLInt t (fun r => ‖f r‖ₑ) < ⊤)
    (h : Tendsto (fun n => timeLInt t fun r => ‖fn n r - f r‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n => timeIntFrom s t (fn n)) atTop (𝓝 (timeIntFrom s t f)) := by
  have i1 : Integrable (fun r : ℝ => f r.toNNReal) (volume.restrict (Ioc (s : ℝ) t)) :=
    ⟨(hf.comp measurable_real_toNNReal).aestronglyMeasurable,
      (setLInt_le_time (fun r => ‖f r‖ₑ)).trans_lt hfi⟩
  refine tendsto_of_ofReal_abs ?_ h
  filter_upwards [(tendsto_order.1 h).2 ⊤ (by simp)] with n hn
  have i2 : Integrable (fun r : ℝ => fn n r.toNNReal - f r.toNNReal) (volume.restrict (Ioc (s : ℝ) t)) :=
    ⟨(((hfn n).sub hf).comp measurable_real_toNNReal).aestronglyMeasurable,
      (setLInt_le_time (fun r => ‖fn n r - f r‖ₑ)).trans_lt hn⟩
  have i3 : Integrable (fun r : ℝ => fn n r.toNNReal) (volume.restrict (Ioc (s : ℝ) t)) :=
    (i2.add i1).congr (Eventually.of_forall fun r => by simp)
  rw [timeIntFrom, timeIntFrom, ← integral_sub i3 i1, ← Real.norm_eq_abs, ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans (setLInt_le_time (fun r => ‖fn n r - f r‖ₑ))

/-- **The energy inequality of the limit between two times**, when the velocities converge strongly at the
first time. -/
theorem energy_step (h : PConv atTop un vn bn u) (Φ : Diffusion D ι) (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n)
    (hχ : Wt χ c) (hχ' : WD χ c) (hpnm : ∀ n, Measurable fun z : ℝ≥0 × E3 => pn n z.1 z.2)
    (hpm : Measurable fun z : ℝ≥0 × E3 => p z.1 z.2)
    (hpn : ∀ᶠ n in atTop, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      D.IsPressure₂ (un n r.toNNReal) (bn n r.toNNReal) (pn n r.toNNReal))
    (hp : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal))
    (weak : ∀ t, ∀ w : D.H, Tendsto (fun n => (inner ℝ (un n t) w : ℝ)) atTop (𝓝 (inner ℝ (u t) w)))
    {Nn : ℕ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ} (hN : ∀ t, Tendsto (fun n => Nn n t) atTop (𝓝 (N t)))
    {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0)) {s t : ℝ≥0}
    (hs : Tendsto (fun n => un n s) atTop (𝓝 (u s)))
    (hE : ∀ᶠ n in atTop, EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n) s t) :
    EnergyIneq Φ χ u p N s t := by
  obtain ⟨M, ⟨hu1, hu2⟩, hn⟩ := h.bound t
  -- the right side
  set fn : ℕ → ℝ≥0 → ℝ := fun n r => D.fluxOn₂ χ (un n r) (bn n r) (pn n r) + gsum (F n) χ (Φ.G (vn n r)) with hfn
  set f : ℝ≥0 → ℝ := fun r => D.fluxOn χ (u r) (p r) + gsum univ χ (Φ.G (u r)) with hf
  have mf1 : ∀ n, Measurable fun r => D.fluxOn₂ χ (un n r) (bn n r) (pn n r) := fun n =>
    measurable_flux hχ' (h.mun n) (h.mbn n) (hpnm n)
  have mg1 : ∀ n, Measurable fun r => gsum (F n) χ (Φ.G (vn n r)) := fun n =>
    (measurable_gsum Φ (F n) hχ).comp (h.mvn n)
  have hfe : ∀ r, D.fluxOn χ (u r) (p r) = D.fluxOn₂ χ (u r) (u r) (p r) := fun r => by
    rw [fluxOn_eq, fluxOn₂_eq]
  have mf : Measurable fun r => D.fluxOn χ (u r) (p r) := by
    simp only [hfe]; exact measurable_flux hχ' h.mu h.mu hpm
  have mg : Measurable fun r => gsum univ χ (Φ.G (u r)) := (measurable_gsum Φ univ hχ).comp h.mu
  have mfn : ∀ n, Measurable (fn n) := fun n => (mf1 n).add (mg1 n)
  have mff : Measurable f := mf.add mg
  have hR : Tendsto (fun n => timeIntFrom s t (fn n)) atTop (𝓝 (timeIntFrom s t f)) := by
    refine int_tendsto mfn mff ?_ ?_
    · -- integrability of the limit
      obtain ⟨C, hC⟩ := fluxOn₂_le D
      obtain ⟨B, hB⟩ := G_sq_le Φ
      have hb : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) t)), ‖f r.toNNReal‖ₑ
          ≤ c * (C * ((M : ℝ≥0∞) ^ 2 + M * (q1 D (u r.toNNReal) + (M : ℝ≥0∞) ^ 2)))
            + c * (B * (1 + (M : ℝ≥0∞) ^ 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_fin h.mu hu2,
          ae_Icc_of_ae (p := fun r => D.IsPressure (u r) (p r)) hp] with r r1 r2 r3
        have hr := hu1 _ (toNN_le r1)
        refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [hfe]
          refine (hC hχ' le_rfl le_rfl r2 (isPressure_iff.1 r3)).trans ?_
          gcongr
        · refine (gsum_le hχ _ _).trans ?_
          gcongr
          refine (hB _).trans ?_
          gcongr
      refine (lintegral_mono_ae hb).trans_lt ?_
      have mq : Measurable fun r : ℝ => q1 D (u r.toNNReal) :=
        (measurable_q1 D).comp (h.mu.comp measurable_real_toNNReal)
      have hq := int_q1_le hu1 hu2 h.mu
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
        lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left mq]
      have hq' : ∫⁻ r in Icc (0 : ℝ) t, q1 D (u r.toNNReal) < ⊤ := hq.trans_lt (by finiteness)
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      finiteness
    · refine tendsto_zero_of_le (tendsto_add_zero (h.flux hχ' hpn hp t) (h.corr le_rfl Φ hF hχ t))
        (Eventually.of_forall fun n => ?_)
      have md : Measurable fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r) - D.fluxOn χ (u r) (p r)‖ₑ :=
        ((mf1 n).sub mf).enorm
      rw [← timeLInt_add_fun md]
      refine timeLInt_mono_fun fun r _ => ?_
      have : fn n r - f r = (D.fluxOn₂ χ (un n r) (bn n r) (pn n r) - D.fluxOn χ (u r) (p r))
          + (gsum (F n) χ (Φ.G (vn n r)) - gsum univ χ (Φ.G (u r))) := by simp only [hfn, hf]; ring
      rw [this]; exact enorm_add_le _ _
  have hE0 : Tendsto (fun n => D.energyOn χ (un n s)) atTop (𝓝 (D.energyOn χ (u s))) :=
    (hχ.continuous_energyOn.tendsto _).comp hs
  -- a lower bound for the energy at the final time
  have hA : Tendsto (fun n => (2 * inner ℝ (un n t).1 (hχ.mul (u t).1) - wsq D χ (u t).1) / 2) atTop
      (𝓝 (D.energyOn χ (u t))) := by
    have h1 : ∀ v : D.H, (inner ℝ v.1 (hχ.mul (u t).1) : ℝ) = inner ℝ v (wK hχ (u t)) := fun v => by
      rw [inner_wK, hχ.inner_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_comm])
    have h2 : (inner ℝ (u t).1 (hχ.mul (u t).1) : ℝ) = wsq D χ (u t).1 := by
      rw [hχ.inner_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_self_eq_norm_sq])
    have h3 := (((weak t (wK hχ (u t))).const_mul 2).sub_const (wsq D χ (u t).1)).div_const 2
    rw [← h1, h2] at h3
    simp only [← h1] at h3
    rw [energyOn_eq]
    convert h3 using 2; ring
  -- the bound for the dissipation
  set q : ℕ → ℝ := fun n => D.energyOn χ (un n s) + timeIntFrom s t (fn n) + (Nn n t - Nn n s) + (e n).toReal
    - (2 * inner ℝ (un n t).1 (hχ.mul (u t).1) - wsq D χ (u t).1) / 2 with hq
  set q₀ : ℝ := D.energyOn χ (u s) + timeIntFrom s t f + (N t - N s) - D.energyOn χ (u t) with hq₀
  have hqt : Tendsto q atTop (𝓝 q₀) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    have h2 := (((hE0.add hR).add ((hN t).sub (hN s))).add h1).sub hA
    simpa using h2
  have hDn : ∀ᶠ n in atTop, timeIntFrom s t (fun r => D.dissipOn χ (un n r)) ≤ q n := by
    filter_upwards [hE, (tendsto_order.1 he).2 ⊤ (by simp)] with n h1 h2
    have h3 := (ENNReal.ofReal_le_iff_le_toReal h2.ne).1 h1
    have h4 : timeIntFrom s t (fun r => D.fluxOn₂ χ (un n r) (bn n r) (pn n r)
        + ∑' k, (F n).indicator (fun k => D.energyOn χ (Φ.G (vn n r) k)) k) = timeIntFrom s t (fn n) := rfl
    rw [h4] at h3
    have h5 : (2 * inner ℝ (un n t).1 (hχ.mul (u t).1) - wsq D χ (u t).1) / 2 ≤ D.energyOn χ (un n t) := by
      rw [energyOn_eq]; linarith [hχ.lower (un n t).1 (u t).1]
    simp only [hq]
    linarith
  have hD0 : ∀ w : ℝ≥0 → D.H, 0 ≤ timeIntFrom s t (fun r => D.dissipOn χ (w r)) := fun w =>
    integral_nonneg fun r => Wt.dissipOn_nonneg hχ.nonneg _
  have hq0 : 0 ≤ q₀ := ge_of_tendsto hqt (hDn.mono fun n hn => (hD0 _).trans hn)
  -- lower semicontinuity with the weight `χ + δ`
  have key : ∀ δ : ℝ≥0, 0 < δ → ∫⁻ r in Ioc (s : ℝ) t, eD D χ (u r.toNNReal) ≤ ENNReal.ofReal q₀ + δ * M := by
    intro δ hδ
    have hw : Wt (fun x => χ x + (δ : ℝ)) (c + δ : ℝ) :=
      ⟨hχ.cont.add continuous_const, fun x => add_nonneg (hχ.nonneg x) δ.coe_nonneg, fun x => by linarith [hχ.le x]⟩
    have hadd : ∀ w : D.H, eD D (fun x => χ x + (δ : ℝ)) w = eD D χ w + δ * D.dissip w := fun w => by
      rw [hχ.eD_add δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    calc ∫⁻ r in Ioc (s : ℝ) t, eD D χ (u r.toNNReal)
        ≤ ∫⁻ r in Ioc (s : ℝ) t, liminf (fun n => eD D (fun x => χ x + (δ : ℝ)) (un n r.toNNReal)) atTop := by
          refine lintegral_mono fun r => ?_
          refine le_trans ?_ (hw.eD_lsc (NNReal.coe_pos.2 hδ) (fun x => le_add_of_nonneg_left (hχ.nonneg x))
            (weak r.toNNReal))
          rw [hadd]; exact le_self_add
      _ ≤ liminf (fun n => ∫⁻ r in Ioc (s : ℝ) t, eD D (fun x => χ x + (δ : ℝ)) (un n r.toNNReal)) atTop :=
          lintegral_liminf_le fun n => hw.measurable_eD.comp ((h.mun n).comp measurable_real_toNNReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (q n) + δ * M) atTop := by
          refine liminf_le_liminf ?_
          filter_upwards [hDn, hn] with n h1 h2
          have m1 : Measurable fun r : ℝ => eD D χ (un n r.toNNReal) :=
            hχ.measurable_eD.comp ((h.mun n).comp measurable_real_toNNReal)
          simp only [hadd]
          rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← dissip_int (h.mun n) hχ h2.2]
          refine add_le_add (ENNReal.ofReal_le_ofReal h1) (mul_le_mul_right ?_ _)
          exact (setLInt_le_time _).trans h2.2
      _ = ENNReal.ofReal q₀ + δ * M := ((ENNReal.tendsto_ofReal hqt).add_const _).liminf_eq
  have hfinal : ENNReal.ofReal (timeIntFrom s t fun r => D.dissipOn χ (u r)) ≤ ENNReal.ofReal q₀ := by
    rw [dissip_int h.mu hχ hu2]
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal q₀ + ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * M) atTop
        (𝓝 (ENNReal.ofReal q₀ + 0 * M)) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.coe_ne_top))
      have := ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      rwa [ENNReal.coe_zero] at this
    rw [zero_mul, add_zero] at h1
    exact ge_of_tendsto' h1 fun m => key _ (by positivity)
  have h9 := (ENNReal.ofReal_le_ofReal_iff hq0).1 hfinal
  have h10 : timeIntFrom s t (fun r => D.fluxOn χ (u r) (p r) + ∑' k, D.energyOn χ (Φ.G (u r) k))
      = timeIntFrom s t f := by
    simp only [hf, gsum, indicator_univ]
  rw [EnergyIneq, h10]
  simp only [hq₀] at h9
  linarith

/-- **The energy inequality of the limit.** -/
theorem energy_limit (h : PConv atTop un vn bn u) (Φ : Diffusion D ι) (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n)
    (hχ : Wt χ c) (hχ' : WD χ c) (hpnm : ∀ n, Measurable fun z : ℝ≥0 × E3 => pn n z.1 z.2)
    (hpm : Measurable fun z : ℝ≥0 × E3 => p z.1 z.2)
    (hpn : ∀ᶠ n in atTop, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      D.IsPressure₂ (un n r.toNNReal) (bn n r.toNNReal) (pn n r.toNNReal))
    (hp : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal))
    (weak : ∀ t, ∀ w : D.H, Tendsto (fun n => (inner ℝ (un n t) w : ℝ)) atTop (𝓝 (inner ℝ (u t) w)))
    (hzero : Tendsto (fun n => un n 0) atTop (𝓝 (u 0)))
    {Nn : ℕ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ} (hN : ∀ t, Tendsto (fun n => Nn n t) atTop (𝓝 (N t)))
    {e : ℕ → ℝ≥0 → ℝ≥0∞} (he : ∀ T : ℕ, Tendsto (fun n => e n T) atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, ∀ T : ℕ, (∀ t ≤ (T : ℝ≥0),
        EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) 0 t) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t, s.toNNReal ≤ t → t ≤ (T : ℝ≥0) →
        EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) s.toNNReal t) :
    (∀ t, EnergyIneq Φ χ u p N 0 t) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ≥ s.toNNReal, EnergyIneq Φ χ u p N s.toNNReal t := by
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_nat_ge t
    exact energy_step h Φ hF hχ hχ' hpnm hpm hpn hp weak hN (he T) hzero (hE.mono fun n hn => (hn T).1 t hT)
  · -- strong convergence at almost every time along a subsequence
    have h1 : ∀ T : ℕ, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) ((T : ℝ≥0) : ℝ))), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => un (φ n) s.toNNReal) atTop (𝓝 (u s.toNNReal)) := fun T => by
      obtain ⟨φ, hφ, hφ'⟩ := exists_subseq_ae (μ := volume.restrict (Icc (0 : ℝ) ((T : ℝ≥0) : ℝ)))
        (g := fun n r => ‖un n r.toNNReal - u r.toNNReal‖ₑ ^ 2)
        (fun n => ((((h.mun n).sub h.mu).comp measurable_real_toNNReal).enorm.pow_const 2).aemeasurable) (h.cu T)
      filter_upwards [hφ'] with s hs
      refine ⟨φ, hφ, ?_⟩
      have h2 : Tendsto (fun n => ‖un (φ n) s.toNNReal - u s.toNNReal‖ₑ) atTop (𝓝 0) := by
        refine (tendsto_sqrt_zero hs).congr fun n => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      exact tendsto_iff_enorm_sub_tendsto_zero.2 h2
    have h2 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᶠ n in atTop, ∀ T : ℕ, ∀ t, s.toNNReal ≤ t → t ≤ (T : ℝ≥0) →
        EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) s.toNNReal t := by
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hE
      have h3 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ n, n₀ ≤ n → ∀ T : ℕ, ∀ t, s.toNNReal ≤ t →
          t ≤ (T : ℝ≥0) → EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) s.toNNReal t := by
        refine ae_all_iff.2 fun n => ?_
        by_cases hn : n₀ ≤ n
        · filter_upwards [ae_all_iff.2 fun T : ℕ => (hn₀ n hn T).2] with s hs _ T t h4 h5 using hs T t h4 h5
        · exact Eventually.of_forall fun s h4 => absurd h4 hn
      filter_upwards [h3] with s hs
      exact eventually_atTop.2 ⟨n₀, hs⟩
    have h3 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => un (φ n) s.toNNReal) atTop (𝓝 (u s.toNNReal)) := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have h4 := ae_all_iff.2 fun T : ℕ => (ae_restrict_iff' measurableSet_Icc).1 (h1 T)
      filter_upwards [h4] with s hs hs0
      obtain ⟨T, hT⟩ := exists_nat_ge s
      exact hs T ⟨le_of_lt hs0, by simpa using hT⟩
    filter_upwards [h2, h3] with s h4 ⟨φ, hφ, hφ'⟩ t ht
    obtain ⟨T, hT⟩ := exists_nat_ge t
    have hφt := hφ.tendsto_atTop
    exact energy_step (h.comp hφt) Φ (fun k => hφt.eventually (hF k)) hχ hχ' (fun n => hpnm _) hpm
      (hφt.eventually hpn) hp (fun t w => (weak t w).comp hφt) (fun t => (hN t).comp hφt) ((he T).comp hφt) hφ'
      ((hφt.eventually h4).mono fun n hn => hn T t ht hT)

end NoFeller.Lim
