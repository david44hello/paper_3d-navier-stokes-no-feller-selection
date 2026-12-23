-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyMove

@[expose] public section

/-!
# Section 6: the background as a moving test, and the size of the potential and of the residual
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {ρ : ℝ} {W W' : ℝ → E3 → E3} {D : Dom}

/-! ### The square of a family -/

theorem Fam.continuousAt_inner (hW : Fam ρ W) (hW' : Fam ρ W') {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun r => ∫ x, (inner ℝ (W r x) (W' r x) : ℝ) ∂D.vol) q := by
  obtain ⟨a, c, ha, hc, hI⟩ := exists_Icc_nhds hq
  have hs : ∀ r ∈ Icc a c, r ∈ Ioo (0 : ℝ) 1 := fun r hr => Icc_subset_Ioo ha hc hr
  obtain ⟨M1, h10, h1⟩ := hW.bdd ha hc
  obtain ⟨M2, h20, h2⟩ := hW'.bdd ha hc
  refine continuousAt_of_dominated
    (bound := (Metric.closedBall (0 : E3) ρ).indicator fun _ => M1 * M2) ?_ ?_ ?_ ?_
  · filter_upwards [hI] with r hr
    exact ((hW.contDiff (hs r hr)).continuous.inner (hW'.contDiff (hs r hr)).continuous).aestronglyMeasurable
  · filter_upwards [hI] with r hr
    refine Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans ?_
    have h3 := h1 r hr x
    have h4 := h2 r hr x
    by_cases hx : x ∈ Metric.closedBall (0 : E3) ρ
    · rw [indicator_of_mem hx] at h3 h4 ⊢
      exact mul_le_mul h3 h4 (norm_nonneg _) h10
    · rw [indicator_of_notMem hx] at h3 h4 ⊢
      rw [le_antisymm h3 (norm_nonneg _), zero_mul]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (vol_closedBall_lt D ρ).ne)
  · refine Eventually.of_forall fun x => ?_
    exact (hW.hasDerivAt_time hq x).continuousAt.inner (𝕜 := ℝ) (hW'.hasDerivAt_time hq x).continuousAt

theorem Fam.hasDerivAt_sq (hW : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => ∫ x, ‖W r x‖ ^ 2 ∂D.vol)
      (2 * ∫ x, (inner ℝ (W q x) (Stp.dtW W q x) : ℝ) ∂D.vol) q := by
  obtain ⟨a, c, ha, hc, hI⟩ := exists_Icc_nhds hq
  have hs : ∀ r ∈ Icc a c, r ∈ Ioo (0 : ℝ) 1 := fun r hr => Icc_subset_Ioo ha hc hr
  obtain ⟨M1, h10, h1⟩ := hW.bdd ha hc
  obtain ⟨M2, h20, h2⟩ := hW.dtW.bdd ha hc
  have hi : ∀ m : ℝ, Integrable ((Metric.closedBall (0 : E3) ρ).indicator fun _ => m) D.vol := fun m =>
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (vol_closedBall_lt D ρ).ne)
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.vol) (s := Icc a c)
    (F := fun r x => ‖W r x‖ ^ 2) (F' := fun r x => 2 * (inner ℝ (W r x) (Stp.dtW W r x) : ℝ))
    (bound := (Metric.closedBall (0 : E3) ρ).indicator fun _ => 2 * (M1 * M2)) hI ?_ ?_ ?_ ?_ (hi _) ?_).2
  · filter_upwards [hI] with r hr
    exact ((hW.contDiff (hs r hr)).continuous.norm.pow 2).aestronglyMeasurable
  · refine (hi (M1 ^ 2)).mono' ((hW.contDiff hq).continuous.norm.pow 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have h3 := h1 q (mem_of_mem_nhds hI) x
    rw [norm_pow, norm_norm]
    by_cases hx : x ∈ Metric.closedBall (0 : E3) ρ
    · rw [indicator_of_mem hx] at h3 ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    · rw [indicator_of_notMem hx] at h3 ⊢
      rw [le_antisymm h3 (norm_nonneg _)]; simp
  · exact (((hW.contDiff hq).continuous.inner (𝕜 := ℝ)
      (hW.dtW.contDiff hq).continuous).const_mul 2).aestronglyMeasurable
  · refine Eventually.of_forall fun x r hr => ?_
    have h3 := h1 r hr x
    have h4 := h2 r hr x
    rw [norm_mul, Real.norm_ofNat]
    have h5 : ‖(inner ℝ (W r x) (Stp.dtW W r x) : ℝ)‖ ≤ ‖W r x‖ * ‖Stp.dtW W r x‖ := norm_inner_le_norm _ _
    by_cases hx : x ∈ Metric.closedBall (0 : E3) ρ
    · rw [indicator_of_mem hx] at h3 h4 ⊢
      have := mul_le_mul h3 h4 (norm_nonneg _) h10
      linarith
    · rw [indicator_of_notMem hx] at h3 h4 ⊢
      rw [le_antisymm h3 (norm_nonneg _), zero_mul] at h5
      linarith
  · exact Eventually.of_forall fun x r hr => (hW.hasDerivAt_time (hs r hr) x).norm_sq

/-! ### The background -/

variable {lam : ℝ} {Q : Profile lam} (F : CutFamily Q D ρ) {b : ℝ} {g : D.H} {f : E3 → E3} {C₀ : ℝ}

theorem V_fam (hb : b ∈ Icc (0 : ℝ) 1) : Fam ρ (F.V b) where
  smooth := (F.smooth b hb).mono (prod_mono Ioo_subset_Ioc_self (subset_univ _))
  zero := fun _ hq _ hx => V_zero F hb (Ioo_subset_Ioc_self hq) hx.le

theorem vb_eq_ext (q : ℝ) : vb F b q = D.ext (F.V b q) := rfl

theorem dvb_eq_ext (q : ℝ) : dvb F b q = D.ext (dtW (F.V b) q) := rfl

theorem pair_vb (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (v : D.H) :
    D.pair v (vb F b q) = D.pair v (F.V b q) :=
  pair_ext ((V_fam F hb).tsupport_subset (by linarith) hq) v

theorem drift_vb (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (v : D.H) :
    D.drift v (vb F b q) = D.drift v (F.V b q) :=
  drift_ext ((V_fam F hb).tsupport_subset (by linarith) hq) v

theorem pair_dvb (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (v : D.H) :
    D.pair v (dvb F b q) = D.pair v (dtW (F.V b) q) :=
  pair_ext ((V_fam F hb).dtW.tsupport_subset (by linarith) hq) v

theorem inner_VH (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (v : D.H) :
    inner ℝ v (F.VH b q) = D.pair v (F.V b q) := by
  change inner ℝ v.1 (F.VH b q).1 = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [F.VH_eq b hb q (Ioo_subset_Ioc_self hq)] with x hx
  rw [hx]

theorem norm_VH_sq (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ‖F.VH b q‖ ^ 2 = ∫ x, ‖F.V b q x‖ ^ 2 ∂D.vol := by
  have h1 : ‖F.VH b q‖ = ‖(F.VH b q).1‖ := rfl
  rw [h1, ← integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [F.VH_eq b hb q (Ioo_subset_Ioc_self hq)] with x hx
  rw [hx]

theorem pair_add_left (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (v w : D.H) : D.pair (v + w) (dtW (F.V b) q)
      = D.pair v (dtW (F.V b) q) + D.pair w (dtW (F.V b) q) := by
  have h := (dvb_solTest F hρ' hb hq).1
  simp only [← pair_dvb F hρ' hb hq]
  rw [pair_eq_inner h, pair_eq_inner h, pair_eq_inner h, ← inner_add_left]
  rfl

theorem pair_VH_dt (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    D.pair (F.VH b q) (dtW (F.V b) q) = ∫ x, (inner ℝ (F.V b q x) (dtW (F.V b) q x) : ℝ) ∂D.vol := by
  refine integral_congr_ae ?_
  filter_upwards [F.VH_eq b hb q (Ioo_subset_Ioc_self hq)] with x hx
  rw [hx]

/-- The energy of the smooth field `V_b(q) + g` along the background. -/
theorem hasDerivAt_energy (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => ‖F.VH b r + g‖ ^ 2) (2 * D.pair (F.VH b q + g) (dtW (F.V b) q)) q := by
  have hW := V_fam F hb
  have h1 : HasDerivAt (fun r => (∫ x, ‖F.V b r x‖ ^ 2 ∂D.vol) + 2 * D.pair g (F.V b r) + ‖g‖ ^ 2)
      (2 * (∫ x, (inner ℝ (F.V b q x) (dtW (F.V b) q x) : ℝ) ∂D.vol)
        + 2 * D.pair g (dtW (F.V b) q)) q :=
    ((hW.hasDerivAt_sq hq).add ((hW.hasDerivAt_pair g hq).const_mul 2)).add_const _
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
    rw [norm_add_sq_real, norm_VH_sq F hb hr, real_inner_comm, inner_VH F hb hr]
  · rw [pair_add_left F hρ' hb hq, pair_VH_dt F hb hq]
    ring

theorem continuousAt_energy' (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun r => D.pair (F.VH b r + g) (dtW (F.V b) r)) q := by
  have hW := V_fam F hb
  have h1 : ContinuousAt (fun r => (∫ x, (inner ℝ (F.V b r x) (dtW (F.V b) r x) : ℝ) ∂D.vol)
      + D.pair g (dtW (F.V b) r)) q :=
    (hW.continuousAt_inner hW.dtW hq).add (hW.dtW.hasDerivAt_pair g hq).continuousAt
  refine h1.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
  rw [pair_add_left F hρ' hb hr, pair_VH_dt F hb hr]

theorem energy_path (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) {t : ℝ≥0}
    (ht : t + a < 1) :
    ‖F.VH b (t + a) + g‖ ^ 2 = ‖F.VH b a + g‖ ^ 2
      + 2 * timeInt t fun s => D.pair (F.VH b (s + a) + g) (dtW (F.V b) (s + a)) := by
  have hq : ∀ s ∈ Icc (0 : ℝ) t, s + a ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := setInt_deriv (a := 0) (c := (t : ℝ)) t.coe_nonneg
    (f := fun s => ‖F.VH b (s + a) + g‖ ^ 2)
    (f' := fun s => 2 * D.pair (F.VH b (s + a) + g) (dtW (F.V b) (s + a)))
    (fun s hs => (hasDerivAt_energy F hρ' hb (hq s hs)).comp_add_const _ _)
    (fun s hs => (((ContinuousAt.comp (f := fun s => s + a) (continuousAt_energy' F hρ' hb (hq s hs))
      (continuous_add_const a).continuousAt)).const_mul 2).continuousWithinAt)
  rw [integral_const_mul] at h1
  have h2 : (∫ s in Icc (0 : ℝ) t, D.pair (F.VH b (s + a) + g) (dtW (F.V b) (s + a)))
      = timeInt t fun s => D.pair (F.VH b (s + a) + g) (dtW (F.V b) (s + a)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [Real.coe_toNNReal s hs.1]
  rw [h2] at h1
  simp only [zero_add] at h1
  linarith

theorem VH_norm_le (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ‖F.VH b q‖ ≤ ‖F.ψ‖ + F.C := by
  have h1 := F.trace b hb q hq
  have h2 : q ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hq.1.le hq.2 (by norm_num)
  have h3 : F.C * q ^ (1 / 4 : ℝ) ≤ F.C := mul_le_of_le_one_right (C_nonneg F) h2
  calc ‖F.VH b q‖ = ‖F.ψ + (F.VH b q - F.ψ)‖ := by rw [add_sub_cancel]
    _ ≤ ‖F.ψ‖ + ‖F.VH b q - F.ψ‖ := norm_add_le _ _
    _ ≤ ‖F.ψ‖ + F.C := by linarith

/-- The deviation at clamped times is measurable in time and velocity. -/
theorem measurable_dev (hb : b ∈ Icc (0 : ℝ) 1) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ 1)
    {α : Type*} [MeasurableSpace α] {r : α → ℝ} {v : α → D.H} (hr : Measurable r) (hv : Measurable v) :
    Measurable fun x => dev F g b (clp a c (r x)) (v x) := by
  have h1 : Continuous fun q => F.VH b (clp a c q) :=
    (continuousOn_VH F hb).comp_continuous (continuous_clp a c)
      fun q => ⟨ha.trans_le (clp_mem hac q).1, (clp_mem hac q).2.trans hc⟩
  unfold dev
  exact (hv.sub (h1.measurable.comp hr)).sub measurable_const

/-! ### The potential and the residual at positive times -/

theorem vt_le (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) {a q : ℝ} (ha : 0 < a)
    (hq : q ∈ Icc a 1) (x : E3) : ‖vb F b q x‖ ≤ F.C / √a ∧ ‖vt F f b q x‖ ≤ F.C / √a + C₀ := by
  have h1 : ‖vb F b q x‖ ≤ F.C / √a :=
    (vb_le F hb ⟨ha.trans_le hq.1, hq.2⟩ x).trans
      (div_le_div_of_nonneg_left (C_nonneg F) (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hq.1))
  exact ⟨h1, (norm_add_le _ _).trans (add_le_add h1 (hf.bound x))⟩

theorem C₀_nonneg (hf : NiceRep D g f C₀) : 0 ≤ C₀ := (norm_nonneg _).trans (hf.bound 0)

theorem pot_le (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) {a q : ℝ} (ha : 0 < a)
    (hq : q ∈ Icc a 1) (w : D.H) :
    pot F f b q w ≤ ENNReal.ofReal (F.C / √a + C₀) ^ 2 * ‖w‖ₑ ^ 2 := by
  have h1 : ‖w‖ₑ ^ 2 = ∫⁻ x, ‖w.1 x‖ₑ ^ 2 ∂D.vol := enorm_sq_L2 w.1
  rw [pot, h1, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun x => ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (vt_le F hf hb ha hq x).2

theorem enorm_four (a b c d : E3) :
    ‖a - b + c + d‖ₑ ^ 2 ≤ 4 * ‖a‖ₑ ^ 2 + 4 * ‖b‖ₑ ^ 2 + 4 * ‖c‖ₑ ^ 2 + 4 * ‖d‖ₑ ^ 2 := by
  have h1 : ‖a - b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
      le_rfl)
  have h2 : ‖a - b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
      sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
  have h3 : ‖a - b + c + d‖₊ ^ 2 ≤ 4 * ‖a‖₊ ^ 2 + 4 * ‖b‖₊ ^ 2 + 4 * ‖c‖₊ ^ 2 + 4 * ‖d‖₊ ^ 2 := by
    exact_mod_cast h2
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h3

/-- The residual at positive times, up to the tensor `D_b`. -/
theorem res2_le (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ q ∈ Icc a 1,
      res2 F f b q ≤ 4 * (∑ j, ‖F.defect b q j‖ₑ ^ 2) + R := by
  set A : ℝ≥0∞ := ENNReal.ofReal (F.C / √a + C₀) with hA
  have hAt : A < ⊤ := ENNReal.ofReal_lt_top
  set G : ℝ≥0∞ := ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂D.vol with hG
  have hGt : G < ⊤ := by
    have h1 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by simp) (by simp)
      hf.grad.eLpNorm_lt_top
    simpa using h1
  have hfg : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂D.vol = ‖g‖ₑ ^ 2 := by
    have h1 : ‖g‖ₑ ^ 2 = ∫⁻ x, ‖g.1 x‖ₑ ^ 2 ∂D.vol := enorm_sq_L2 g.1
    rw [h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.ae] with x hx
    rw [hx]
  have hfc : Measurable fun x => ‖f x‖ₑ ^ 2 := hf.per.smooth.continuous.enorm.measurable.pow_const 2
  have hfd : Measurable fun x => ‖fderiv ℝ f x‖ₑ ^ 2 :=
    (hf.per.smooth.continuous_fderiv (by simp)).enorm.measurable.pow_const 2
  refine ⟨∑ _j : Fin 3, (4 * G + 8 * A ^ 2 * ‖g‖ₑ ^ 2), ?_, fun q hq => ?_⟩
  · exact ENNReal.sum_lt_top.2 fun _ _ => by finiteness
  rw [res2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hx : ∀ x, ‖resid F f b q j x‖ₑ ^ 2 ≤ 4 * ‖F.defect b q j x‖ₑ ^ 2
      + (4 * ‖fderiv ℝ f x‖ₑ ^ 2 + 8 * A ^ 2 * ‖f x‖ₑ ^ 2) := by
    intro x
    have h1 := vt_le F hf hb ha hq x
    have h2 : ‖fderiv ℝ f x (ej j)‖ₑ ≤ ‖fderiv ℝ f x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using (fderiv ℝ f x).le_opNorm (ej j)
    have h3 : ‖vt F f b q x j • f x‖ₑ ≤ A * ‖f x‖ₑ := by
      rw [enorm_smul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((abs_coord_le _ j).trans h1.2)
    have h4 : ‖f x j • vb F b q x‖ₑ ≤ A * ‖f x‖ₑ := by
      rw [enorm_smul, mul_comm]
      refine mul_le_mul' ?_ ?_
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (h1.1.trans (by linarith [C₀_nonneg hf]))
      · rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (abs_coord_le _ j)
    calc ‖resid F f b q j x‖ₑ ^ 2 ≤ 4 * ‖F.defect b q j x‖ₑ ^ 2 + 4 * ‖fderiv ℝ f x (ej j)‖ₑ ^ 2
          + 4 * ‖vt F f b q x j • f x‖ₑ ^ 2 + 4 * ‖f x j • vb F b q x‖ₑ ^ 2 := enorm_four _ _ _ _
      _ ≤ 4 * ‖F.defect b q j x‖ₑ ^ 2 + 4 * ‖fderiv ℝ f x‖ₑ ^ 2 + 4 * (A * ‖f x‖ₑ) ^ 2
          + 4 * (A * ‖f x‖ₑ) ^ 2 := by gcongr
      _ = _ := by ring
  refine (lintegral_mono hx).trans (le_of_eq ?_)
  have hm : Measurable fun x => 4 * ‖fderiv ℝ f x‖ₑ ^ 2 + 8 * A ^ 2 * ‖f x‖ₑ ^ 2 :=
    (hfd.const_mul 4).add (hfc.const_mul _)
  rw [lintegral_add_right _ hm, lintegral_add_left (hfd.const_mul 4), lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by finiteness), hfg, enorm_sq_L2]

theorem res2_lt_top (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    res2 F f b q < ⊤ := by
  obtain ⟨R, hR, h1⟩ := res2_le F hf hb hq.1
  refine (h1 q ⟨le_rfl, hq.2⟩).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ?_, hR⟩)
  exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.pow_lt_top enorm_lt_top

/-- The time integral of the tensor `D_b`, from a positive time on. -/
theorem defect_shift (hb : b ∈ Icc (0 : ℝ) 1) {ε : ℝ≥0} (hε : 0 < ε) {r : ℝ≥0} (hr : (r : ℝ) + ε ≤ 1) :
    timeLInt r (fun s => ∑ j, ‖F.defect b (s + ε) j‖ₑ ^ 2) < ⊤ := by
  have h1 : timeLInt r (fun s => ∑ j, ‖F.defect b (s + ε) j‖ₑ ^ 2)
      = ∫⁻ s in Icc (0 : ℝ) r, (fun q => ∑ j, ‖F.defect b q j‖ₑ ^ 2) (s + ε) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [Real.coe_toNNReal s hs.1]
  have h2 : (fun s : ℝ => s + (ε : ℝ)) ⁻¹' Icc (ε : ℝ) (r + ε) = Icc (0 : ℝ) r := by
    ext s; simp
  rw [h1, ← h2, (measurePreserving_add_right volume (ε : ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (ε : ℝ)) (fun q => ∑ j, ‖F.defect b q j‖ₑ ^ 2)]
  have h3 : Icc (ε : ℝ) (r + ε) ⊆ Ioc 0 1 := fun q hq =>
    ⟨lt_of_lt_of_le (by exact_mod_cast hε) hq.1, hq.2.trans hr⟩
  exact (lintegral_mono_set h3).trans_lt
    ((F.defect_bound b hb 1 ⟨one_pos, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top)

end NoFeller.Stp
