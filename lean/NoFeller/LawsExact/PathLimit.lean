-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Space
public import NoFeller.LawsExact.PathMeas
public import NoFeller.LawsExact.Cutoff

@[expose] public section

/-!
# The local energy inequality for a bounded weight, on one path

All terms of the inequality for the weights `χⱼ` converge by dominated convergence.
-/

namespace NoFeller.Exa

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology ContDiff

variable {ι : Type} {χ : E3 → ℝ} {χs : ℕ → E3 → ℝ} {C : ℝ}

theorem CutSeq.pos (h : CutSeq χ χs C) : 0 ≤ C := (abs_nonneg _).trans (h.val 0)

theorem CutSeq.val_lim (h : CutSeq χ χs C) (x : E3) : Tendsto (fun j => χs j x) atTop (𝓝 (χ x)) :=
  tendsto_const_nhds.congr' ((h.limits x).mono fun _ hj => hj.1.symm)

/-! ### Convergence at one time -/

theorem energyOn_lim (h : CutSeq χ χs C) (v : Dom.space.H) :
    Tendsto (fun j => Dom.space.energyOn (χs j) v) atTop (𝓝 (Dom.space.energyOn χ v)) := by
  have hi : Integrable (fun x => ‖v.1 x‖ ^ 2 / 2) Dom.space.vol := (integrable_norm_sq v.1).div_const 2
  refine tendsto_integral_of_dominated_convergence (fun x => C * (‖v.1 x‖ ^ 2 / 2))
    (fun j => (h.smooths j).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) (hi.const_mul C)
    (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (h.val_lim x).mul_const _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖v.1 x‖ ^ 2 / 2 by positivity)]
  exact mul_le_mul_of_nonneg_right (h.vals j x) (by positivity)

theorem wgrad_int (v : Dom.space.H) : Integrable (fun x => ∑ i, ‖Dom.space.wgrad v.1 i x‖ ^ 2) Dom.space.vol :=
  integrable_finsetSum _ fun i _ => integrable_norm_sq _

theorem dissipOn_lim (h : CutSeq χ χs C) (v : Dom.space.H) :
    Tendsto (fun j => Dom.space.dissipOn (χs j) v) atTop (𝓝 (Dom.space.dissipOn χ v)) := by
  have hi := wgrad_int v
  refine tendsto_integral_of_dominated_convergence (fun x => C * ∑ i, ‖Dom.space.wgrad v.1 i x‖ ^ 2)
    (fun j => (h.smooths j).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) (hi.const_mul C)
    (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (h.val_lim x).mul_const _)
  have h0 : 0 ≤ ∑ i, ‖Dom.space.wgrad v.1 i x‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (h.vals j x) h0

theorem dissipOn_abs_le {χ' : E3 → ℝ} (hC : ∀ x, |χ' x| ≤ C) {v : Dom.space.H} (hv : Dom.space.dissip v < ⊤) :
    ‖Dom.space.dissipOn χ' v‖ ≤ C * (Dom.space.dissip v).toReal := by
  have hi := wgrad_int v
  have h1 : ∫ x, C * ∑ i, ‖Dom.space.wgrad v.1 i x‖ ^ 2 ∂Dom.space.vol = C * (Dom.space.dissip v).toReal := by
    rw [integral_const_mul, ← dissipOn_one hv]
    simp [Dom.dissipOn]
  rw [← h1]
  refine norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ ∑ i, ‖Dom.space.wgrad v.1 i x‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hC x) h0

/-- The integrand of the flux. -/
theorem flux_point {χ' : E3 → ℝ} (h1 : ∀ x, ‖fderiv ℝ χ' x‖ ≤ C) (h2 : ∀ x, |lapS χ' x| ≤ C) (v : Dom.space.H)
    (p : E3 → ℝ) (x : E3) :
    ‖‖v.1 x‖ ^ 2 / 2 * lapS χ' x + (‖v.1 x‖ ^ 2 / 2 + p x) * fderiv ℝ χ' x (v.1 x)‖ ≤ C * fluxM v p x := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h1 0)
  have h3 : |fderiv ℝ χ' x (v.1 x)| ≤ C * ‖v.1 x‖ := (fderiv ℝ χ' x).le_of_opNorm_le (h1 x) _
  have h4 : |‖v.1 x‖ ^ 2 / 2 + p x| ≤ ‖v.1 x‖ ^ 2 / 2 + |p x| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ ‖v.1 x‖ ^ 2 / 2 by positivity)]
  have hn : 0 ≤ ‖v.1 x‖ := norm_nonneg _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ‖v.1 x‖ ^ 2 / 2 by positivity)]
  calc ‖v.1 x‖ ^ 2 / 2 * |lapS χ' x| + |‖v.1 x‖ ^ 2 / 2 + p x| * |fderiv ℝ χ' x (v.1 x)|
      ≤ ‖v.1 x‖ ^ 2 / 2 * C + (‖v.1 x‖ ^ 2 / 2 + |p x|) * (C * ‖v.1 x‖) := by
        gcongr; exact h2 x
    _ ≤ C * fluxM v p x := by
        unfold fluxM
        have h5 : 0 ≤ C * ‖v.1 x‖ ^ 2 := by positivity
        have h6 : 0 ≤ C * (‖v.1 x‖ ^ 2 * ‖v.1 x‖) := by positivity
        nlinarith

theorem flux_meas {χ' : E3 → ℝ} (hs : ContDiff ℝ ∞ χ') (v : Dom.space.H) {p : E3 → ℝ}
    (hp : AEStronglyMeasurable p Dom.space.vol) : AEStronglyMeasurable
      (fun x => ‖v.1 x‖ ^ 2 / 2 * lapS χ' x + (‖v.1 x‖ ^ 2 / 2 + p x) * fderiv ℝ χ' x (v.1 x)) Dom.space.vol := by
  have hv : AEStronglyMeasurable v.1 Dom.space.vol := Lp.aestronglyMeasurable v.1
  have h1 : AEStronglyMeasurable (fun x => ‖v.1 x‖ ^ 2 / 2) Dom.space.vol :=
    ((hv.norm.aemeasurable.pow_const 2).div_const 2).aestronglyMeasurable
  have h2 : Continuous (lapS χ') := by
    unfold lapS
    refine continuous_finsetSum _ fun i _ => ?_
    have h3 : ContDiff ℝ ∞ fun z => fderiv ℝ χ' z (EuclideanSpace.single i 1) :=
      (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (h3.continuous_fderiv (by simp)).clm_apply continuous_const
  have h4 : AEStronglyMeasurable (fun x => fderiv ℝ χ' x (v.1 x)) Dom.space.vol :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := ℝ)).continuous.comp_aestronglyMeasurable
      ((hs.continuous_fderiv (by simp)).aestronglyMeasurable.prodMk hv)
  exact (h1.mul h2.aestronglyMeasurable).add ((h1.add hp).mul h4)

theorem fluxOn_lim (h : CutSeq χ χs C) {v : Dom.space.H} {p : E3 → ℝ} (hp : AEStronglyMeasurable p Dom.space.vol)
    (hi : Integrable (fluxM v p) Dom.space.vol) :
    Tendsto (fun j => Dom.space.fluxOn (χs j) v p) atTop (𝓝 (Dom.space.fluxOn χ v p)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => C * fluxM v p x) (fun j => flux_meas (h.smooths j) v hp)
    (hi.const_mul C) (fun j => ae_of_all _ fun x => flux_point (h.ders j) (h.laps j) v p x) (ae_of_all _ fun x => ?_)
  refine tendsto_const_nhds.congr' ((h.limits x).mono fun j hj => ?_)
  simp only [hj.2.1, hj.2.2]

theorem fluxOn_abs_le {χ' : E3 → ℝ} (h1 : ∀ x, ‖fderiv ℝ χ' x‖ ≤ C) (h2 : ∀ x, |lapS χ' x| ≤ C) {v : Dom.space.H}
    {p : E3 → ℝ} (hi : Integrable (fluxM v p) Dom.space.vol) :
    ‖Dom.space.fluxOn χ' v p‖ ≤ C * ∫ x, fluxM v p x ∂Dom.space.vol := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun x => flux_point h1 h2 v p x)

theorem sumE_lim (Φ : Diffusion .space ι) (h : CutSeq χ χs C) (v : Dom.space.H) :
    Tendsto (fun j => ∑' k, Dom.space.energyOn (χs j) (Φ.G v k)) atTop (𝓝 (∑' k, Dom.space.energyOn χ (Φ.G v k))) := by
  refine tendsto_tsum_of_dominated_convergence ((normG_hasSum Φ v).mul_left C).summable (fun k => energyOn_lim h _)
    (Eventually.of_forall fun j k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (energyOn_nonneg (h.nonnegs j) _)]
  exact energyOn_le (h.nonnegs j) (h.vals j) _

theorem sumE_abs_le (Φ : Diffusion .space ι) {χ' : E3 → ℝ} (h0 : ∀ x, 0 ≤ χ' x) (hC : ∀ x, |χ' x| ≤ C)
    (v : Dom.space.H) : ‖∑' k, Dom.space.energyOn χ' (Φ.G v k)‖ ≤ C * ‖Φ.G v‖ ^ 2 := by
  have hs := (normG_hasSum Φ v).mul_left C
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k => energyOn_nonneg h0 _), ← hs.tsum_eq]
  exact (hs.summable.of_nonneg_of_le (fun k => energyOn_nonneg h0 _) fun k => energyOn_le h0 hC _).tsum_le_tsum
    (fun k => energyOn_le h0 hC _) hs.summable

/-! ### Convergence of the inequality -/

/-- **The energy inequality passes to the limit of the weights.** -/
theorem energyIneq_lim [Countable ι] (Φ : Diffusion .space ι) {u : ℝ≥0 → Dom.space.H}
    (hw : ∀ v, Continuous fun t => (inner ℝ (u t) v : ℝ)) (hg : ∀ T, timeLInt T (fun r => Dom.space.dissip (u r)) < ⊤)
    {p : ℝ≥0 → E3 → ℝ} (hpm : Measurable fun z : ℝ≥0 × E3 => p z.1 z.2)
    (hp : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), Dom.space.IsPressure (u r.toNNReal) (p r.toNNReal))
    (hc : CutSeq χ χs C) {Nj : ℕ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ} (hN : ∀ t, Tendsto (fun j => Nj j t) atTop (𝓝 (N t)))
    {s t : ℝ≥0} (h : ∀ j, EnergyIneq Φ (χs j) u p (Nj j) s t) : EnergyIneq Φ χ u p N s t := by
  haveI := completeSpace_H Dom.space
  obtain ⟨K, hK⟩ := fluxM_le
  have hC0 := hc.pos
  have hum := measurable_path hw
  obtain ⟨M, hM0, hM⟩ := weakCurve_bounded hw (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))
  set μ : Measure ℝ := volume.restrict (Ioc (s : ℝ) t) with hμ
  have hsub : Ioc (s : ℝ) t ⊆ Icc 0 (t : ℝ) := fun r hr => ⟨s.coe_nonneg.trans hr.1.le, hr.2⟩
  have hsub' : Ioc (s : ℝ) t ⊆ Ioi (0 : ℝ) := fun r hr => s.coe_nonneg.trans_lt hr.1
  have hdm : Measurable fun r : ℝ => Dom.space.dissip (u r.toNNReal) := (measurable_dissip _).comp hum
  have hdt : ∫⁻ r, Dom.space.dissip (u r.toNNReal) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (hg t).ne (lintegral_mono_set hsub)
  have hdi : Integrable (fun r : ℝ => (Dom.space.dissip (u r.toNNReal)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hdt
  have hdf : ∀ᵐ r ∂μ, Dom.space.dissip (u r.toNNReal) < ⊤ := ae_lt_top hdm hdt
  have hpr : ∀ᵐ r ∂μ, Dom.space.IsPressure (u r.toNNReal) (p r.toNNReal) :=
    ae_restrict_of_ae_restrict_of_subset hsub' hp
  have hMr : ∀ᵐ r ∂μ, ‖u r.toNNReal‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hM _ ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  have hGm : Measurable fun r : ℝ => ‖Φ.G (u r.toNNReal)‖ₑ ^ 2 := (measurable_normG Φ).comp hum
  have hGi : Integrable (fun r : ℝ => ‖Φ.G (u r.toNNReal)‖ ^ 2) μ := by
    have h1 := integrable_toReal_of_lintegral_ne_top (μ := μ) hGm.aemeasurable
      (ne_top_of_le_ne_top ((normG_path Φ hw).1 t).ne (lintegral_mono_set hsub))
    refine h1.congr (ae_of_all _ fun r => ?_)
    simp [ENNReal.toReal_pow]
  -- the dissipation
  have l1 : Tendsto (fun j => timeIntFrom s t fun r => Dom.space.dissipOn (χs j) (u r)) atTop
      (𝓝 (timeIntFrom s t fun r => Dom.space.dissipOn χ (u r))) := by
    refine tendsto_integral_of_dominated_convergence (fun r => C * (Dom.space.dissip (u r.toNNReal)).toReal)
      (fun j => ((measurable_dissipOn (hc.smooths j).continuous (hc.vals j)).comp hum).aestronglyMeasurable)
      (hdi.const_mul C) (fun j => ?_) (ae_of_all _ fun r => dissipOn_lim hc _)
    filter_upwards [hdf] with r hr using dissipOn_abs_le (hc.vals j) hr
  -- the flux and the noise energy
  have l2 : Tendsto (fun j => timeIntFrom s t fun r => Dom.space.fluxOn (χs j) (u r) (p r)
        + ∑' k, Dom.space.energyOn (χs j) (Φ.G (u r) k)) atTop
      (𝓝 (timeIntFrom s t fun r => Dom.space.fluxOn χ (u r) (p r) + ∑' k, Dom.space.energyOn χ (Φ.G (u r) k))) := by
    have hbi : Integrable (fun r : ℝ => C * (K * (1 + M) ^ 2 * (1 + (Dom.space.dissip (u r.toNNReal)).toReal))
        + C * ‖Φ.G (u r.toNNReal)‖ ^ 2) μ :=
      ((((integrable_const 1).add hdi).const_mul _).const_mul C).add (hGi.const_mul C)
    refine tendsto_integral_of_dominated_convergence _ (fun j => ?_) hbi (fun j => ?_) ?_
    · exact ((measurable_fluxOn hw hpm (hc.smooths j)).add
        ((measurable_sumEnergy Φ (hc.smooths j).continuous (hc.nonnegs j) (hc.vals j)).comp hum)).aestronglyMeasurable
    · filter_upwards [hdf, hpr, hMr] with r h1 h2 h3
      obtain ⟨h4, h5⟩ := hK _ _ h2 h1
      refine (norm_add_le _ _).trans (add_le_add ?_ (sumE_abs_le Φ (hc.nonnegs j) (hc.vals j) _))
      refine (fluxOn_abs_le (hc.ders j) (hc.laps j) h4).trans ?_
      refine mul_le_mul_of_nonneg_left (h5.trans ?_) hC0
      have h6 : 0 ≤ (Dom.space.dissip (u r.toNNReal)).toReal := ENNReal.toReal_nonneg
      gcongr
    · filter_upwards [hdf, hpr] with r h1 h2
      exact (fluxOn_lim hc h2.mem.aestronglyMeasurable (hK _ _ h2 h1).1).add (sumE_lim Φ hc _)
  unfold EnergyIneq at h ⊢
  exact le_of_tendsto_of_tendsto' ((energyOn_lim hc _).add l1)
    (((energyOn_lim hc _).add l2).add ((hN t).sub (hN s))) h

end NoFeller.Exa
