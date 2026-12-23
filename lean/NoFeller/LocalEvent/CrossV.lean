-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.CrossPath
public import NoFeller.LocalEvent.Drive
public import NoFeller.Local.Interface
public import NoFeller.Stopped.StopEnergyVb

@[expose] public section

/-!
# The curve `χ_k V_b(ε + s)` in `H`
-/

namespace NoFeller.Evt

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

theorem enorm_sq'' {G : Type*} [SeminormedAddCommGroup G] (x : G) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### The cutoff -/

theorem rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

theorem rad_le (k : ℕ) : rad k ≤ 1 / 16 := by
  unfold rad
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- The cutoff at radius `rad k` on `ℝ³`. -/
noncomputable def chi (k : ℕ) (x : E3) : ℝ := unitCut ((rad k)⁻¹ • x)

theorem chi_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chi k) :=
  unitCut.contDiff.comp (contDiff_const_smul _)

theorem chi_nonneg (k : ℕ) (x : E3) : 0 ≤ chi k x := unitCut.nonneg

theorem chi_le_one (k : ℕ) (x : E3) : chi k x ≤ 1 := unitCut.le_one

theorem chi_zero {k : ℕ} {x : E3} (hx : rad k ≤ ‖x‖) : chi k x = 0 := by
  refine unitCut.zero_of_le_dist ?_
  change 1 ≤ _
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (rad_pos k), ← div_eq_inv_mul,
    le_div_iff₀ (rad_pos k), one_mul]
  exact hx

theorem cutAt_cell (D : Dom) (k : ℕ) {x : E3} (hx : x ∈ Stp.cell D) : D.cutAt k x = chi k x :=
  ext_apply_cell D _ hx

/-! ### Functions as elements of `H` -/

open Classical in
/-- The solenoidal part of a square integrable function, zero for other functions. -/
noncomputable def toH (D : Dom) (φ : E3 → E3) : D.H :=
  if h : MemLp φ 2 D.vol then D.sol.orthogonalProjectionOnto (h.toLp φ) else 0

theorem pair_toH {φ : E3 → E3} (h : MemLp φ 2 D.vol) (w : D.H) : D.pair w φ = inner ℝ w (toH D φ) := by
  rw [toH, dite_eq_left h]
  refine Eq.trans ?_ (D.sol.inner_orthogonalProjectionOnto_eq_of_mem_left w (h.toLp φ)).symm
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]

theorem toH_congr {φ φ' : E3 → E3} (h : φ =ᵐ[D.vol] φ') : toH D φ = toH D φ' := by
  by_cases h1 : MemLp φ 2 D.vol
  · have h2 : MemLp φ' 2 D.vol := h1.ae_eq h
    rw [toH, toH, dite_eq_left h1, dite_eq_left h2, MemLp.toLp_congr h1 h2 h]
  · have h2 : ¬ MemLp φ' 2 D.vol := fun h3 => h1 (h3.ae_eq h.symm)
    rw [toH, toH, dite_eq_right h1, dite_eq_right h2]

theorem toH_sq_le (φ : E3 → E3) : ‖toH D φ‖ₑ ^ 2 ≤ ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol := by
  by_cases h1 : MemLp φ 2 D.vol
  · rw [toH, dite_eq_left h1]
    have h2 : ‖D.sol.orthogonalProjectionOnto (h1.toLp φ)‖ ≤ ‖h1.toLp φ‖ :=
      D.sol.norm_orthogonalProjectionOnto_apply_le _
    calc _ ≤ ‖h1.toLp φ‖ₑ ^ 2 := by
          refine pow_le_pow_left' ?_ 2
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal h2
      _ = _ := by
          rw [enorm_sq_L2]
          refine lintegral_congr_ae ?_
          filter_upwards [h1.coeFn_toLp] with x hx
          rw [hx]
  · rw [toH, dite_eq_right h1]
    have h4 : ‖(0 : D.H)‖ = 0 := norm_zero
    have h3 : ‖(0 : D.H)‖ₑ ^ 2 = 0 := by rw [enorm_sq'', h4]; simp
    rw [h3]; exact zero_le

/-! ### The integral of `1 / |x|²` over a ball -/

theorem int_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball (0 : E3) r, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)
      ≤ ENNReal.ofReal (3 * (volume : Measure E3).real (Metric.ball 0 1) * r) := by
  set f : ℝ → ℝ := (Iio r).indicator fun y => (y ^ 2)⁻¹ with hf
  have h0 : Module.finrank ℝ E3 = 3 := by simp
  have h1 : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • f y) ((Iio r).indicator fun _ => 1) (Ioi 0) := by
    intro y hy
    have hy' : y ≠ 0 := (mem_Ioi.1 hy).ne'
    by_cases h2 : y ∈ Iio r
    · simp only [hf, indicator_of_mem h2, h0, smul_eq_mul]
      norm_num
      field_simp
    · simp only [hf, indicator_of_notMem h2, smul_zero]
  have hint : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ h1.symm measurableSet_Ioi
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet]
    refine integrableOn_const ?_
    have : Iio r ∩ Ioi 0 = Ioo 0 r := by ext; simp [and_comm]
    rw [this]; simp
  have hI : Integrable (fun x : E3 => f ‖x‖) := (integrable_fun_norm_addHaar volume).2 hint
  have h3 : ∫ x : E3, f ‖x‖ = 3 * (volume : Measure E3).real (Metric.ball 0 1) * r := by
    rw [integral_fun_norm_addHaar, setIntegral_congr_fun measurableSet_Ioi h1, h0,
      setIntegral_indicator measurableSet_Iio]
    have : Ioi 0 ∩ Iio r = Ioo 0 r := by ext; simp
    rw [this]
    simp [hr.le, mul_assoc]
  have hf0 : ∀ y, 0 ≤ f y := fun y => indicator_nonneg (fun _ _ => by positivity) y
  rw [← h3, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => hf0 _),
    ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases h4 : x ∈ Metric.ball (0 : E3) r
  · rw [indicator_of_mem h4, hf, indicator_of_mem (show ‖x‖ ∈ Iio r by simpa using h4)]
  · rw [indicator_of_notMem h4]; exact zero_le

/-! ### The curve -/

variable (F : CutFamily Q D ρ) {b : ℝ}

/-- `χ_k V_b(q)`. -/
noncomputable def cW (b : ℝ) (k : ℕ) (q : ℝ) (x : E3) : E3 := chi k x • F.V b q x

theorem cW_fam (hb : b ∈ Icc (0 : ℝ) 1) (k : ℕ) : Fam ρ (cW F b k) where
  smooth := ((chi_contDiff k).comp contDiff_snd).contDiffOn.smul (V_fam F hb).smooth
  zero := fun q hq x hx => by rw [cW, (V_fam F hb).zero q hq x hx, smul_zero]

theorem cW_deriv (b : ℝ) (k : ℕ) (q : ℝ) (x : E3) :
    deriv (fun r => cW F b k r x) q = chi k x • deriv (fun r => F.V b r x) q :=
  deriv_const_smul_field (chi k x) fun r => F.V b r x

theorem memLp_of_ball {φ : E3 → E3} (hφ : Continuous φ) {M : ℝ}
    (h : ∀ x, ‖φ x‖ ≤ (Metric.closedBall (0 : E3) ρ).indicator (fun _ => M) x) : MemLp φ 2 D.vol := by
  have h1 : MemLp ((Metric.closedBall (0 : E3) ρ).indicator fun _ => M) 2 D.vol :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet M (Or.inr (vol_closedBall_lt D ρ).ne)
  exact h1.mono hφ.aestronglyMeasurable (ae_of_all _ fun x => (h x).trans (le_abs_self _))

theorem cW_memLp (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (k : ℕ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    MemLp (cW F b k q) 2 D.vol := by
  have h1 : MemLp (F.V b q) 2 D.vol := by
    refine (vb_solTest F hρ' hb hq).1.memLp 2 |>.ae_eq ?_
    filter_upwards [ae_mem_cell D] with x hx
    rw [vb, ext_apply_cell D _ hx]
  refine h1.mono (((chi_contDiff k).continuous.smul (V_contDiff F hb hq).continuous).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [cW, norm_smul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg k x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi_le_one k x)

/-- The size of the curve. -/
theorem cW_sq_le (hb : b ∈ Icc (0 : ℝ) 1) (k : ℕ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ‖toH D (cW F b k q)‖ₑ ^ 2
      ≤ ENNReal.ofReal (F.C ^ 2 * (3 * (volume : Measure E3).real (Metric.ball 0 1)) * rad k) := by
  refine (toH_sq_le _).trans ?_
  have h1 : ∀ x, ‖cW F b k q x‖ₑ ^ 2 ≤ (Metric.ball (0 : E3) (rad k)).indicator
      (fun x => ENNReal.ofReal (F.C ^ 2) * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) x ∨ x = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inr rfl
    refine Or.inl ?_
    by_cases hx : x ∈ Metric.ball (0 : E3) (rad k)
    · rw [indicator_of_mem hx, enorm_sq'', ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have h2 : ‖cW F b k q x‖ ≤ F.C / ‖x‖ := by
        rw [cW, norm_smul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg k x)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (chi_le_one k x)).trans ((F.size b hb q hq x).trans ?_)
        exact div_le_div_of_nonneg_left (C_nonneg F) hx' (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      calc ‖cW F b k q x‖ ^ 2 ≤ (F.C / ‖x‖) ^ 2 := by gcongr
        _ = F.C ^ 2 * (‖x‖ ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    · rw [indicator_of_notMem hx, cW, chi_zero (by simpa using hx)]
      simp
  calc ∫⁻ x, ‖cW F b k q x‖ₑ ^ 2 ∂D.vol ≤ ∫⁻ x, ‖cW F b k q x‖ₑ ^ 2 := lintegral_mono' (vol_le D) le_rfl
    _ ≤ ∫⁻ x, (Metric.ball (0 : E3) (rad k)).indicator
          (fun x => ENNReal.ofReal (F.C ^ 2) * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) x := by
        refine lintegral_mono_ae ?_
        have h3 : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]
        filter_upwards [h3] with x hx using (h1 x).resolve_right hx
    _ ≤ _ := by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
        gcongr
        exact int_inv_sq (rad_pos k)

/-- The time derivative is bounded up to time one. -/
theorem cW_dt_bound (hb : b ∈ Icc (0 : ℝ) 1) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M, 0 ≤ M ∧
    ∀ q, ε ≤ q → q < 1 → ∀ x, ‖deriv (fun r => cW F b k r x) q‖
      ≤ (Metric.closedBall (0 : E3) ρ).indicator (fun _ => M) x := by
  set S : Set (ℝ × E3) := Ioc 0 1 ×ˢ univ with hS
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Ioc 0 1).prod uniqueDiffOn_univ
  have h1 : ContinuousOn (fderivWithin ℝ (Function.uncurry (F.V b)) S) S :=
    (F.smooth b hb).continuousOn_fderivWithin hU (by simp)
  have h2 : Icc ε 1 ×ˢ Metric.closedBall (0 : E3) ρ ⊆ S :=
    prod_mono (fun q hq => ⟨hε.trans_le hq.1, hq.2⟩) (subset_univ _)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3) ρ)).exists_bound_of_continuousOn
    (h1.mono h2)
  refine ⟨max M 0, le_max_right _ _, fun q hq hq1 x => ?_⟩
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hε.trans_le hq, hq1⟩
  rw [cW_deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg k x)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (chi_le_one k x)).trans ?_
  by_cases hx : x ∈ Metric.closedBall (0 : E3) ρ
  · rw [indicator_of_mem hx, (dV_eq F hb hq' x).deriv]
    have h3 := hM (q, x) ⟨⟨hq, hq1.le⟩, hx⟩
    rw [fderivWithin_of_mem_nhds (prod_mem_nhds (Ioc_mem_nhds hq'.1 hq'.2) univ_mem)] at h3
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans ?_
    simp [Prod.norm_def]
  · rw [indicator_of_notMem hx]
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [dV_zero F hb hq' hx.le, norm_zero]

/-- **`s ↦ χ_k V_b(ε + s)` is a curve in `H` with bounded derivative.** -/
theorem exists_curve (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (k : ℕ) {ε : ℝ≥0} (hε : 0 < ε) {t₁ : ℝ≥0}
    (h1 : (ε + t₁ : ℝ) ≤ 1) : ∃ K, Curve t₁ (fun s => toH D (cW F b k (ε + s)))
      (fun s => toH D fun x => deriv (fun r => cW F b k r x) (ε + s)) K := by
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨M, hM0, hM⟩ := cW_dt_bound F hb k hε'
  have hfam := cW_fam F hb k
  have hmem : ∀ s ∈ Icc (0 : ℝ) t₁, (ε + s : ℝ) ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdm : ∀ s ∈ Ioo (0 : ℝ) t₁, MemLp (fun x => deriv (fun r => cW F b k r x) (ε + s)) 2 D.vol := by
    intro s hs
    have h2 : (ε + s : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact memLp_of_ball (hfam.dt.contDiff h2).continuous (hM _ (by linarith [hs.1]) h2.2)
  refine ⟨√(M ^ 2 * (D.vol (Metric.closedBall 0 ρ)).toReal), ?_, fun w s hs => ?_, fun s hs => ?_⟩
  · -- the curve is the image of `V_b` under a bounded operator
    have hA : MemLp (fun x => chi k x • ContinuousLinearMap.id ℝ E3) ⊤ D.vol := by
      refine memLp_top_of_cont ((chi_contDiff k).continuous.smul continuous_const) (C := 1) fun x => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg k x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (chi_le_one k x)).trans ContinuousLinearMap.norm_id_le
    have h3 : ContinuousOn (fun s : ℝ => D.sol.orthogonalProjectionOnto (mulL2 hA (F.VH b (ε + s)).1))
        (Icc 0 t₁) := by
      refine (D.sol.orthogonalProjectionOnto.continuous.comp ((mulL2 hA).continuous.comp
        continuous_subtype_val)).comp_continuousOn ?_
      exact (continuousOn_VH F hb).comp (by fun_prop) hmem
    refine h3.congr fun s hs => ?_
    have h4 := cW_memLp F hρ' hb k (hmem s hs)
    simp only [toH, dite_eq_left h4]
    congr 1
    refine Lp.ext ?_
    filter_upwards [h4.coeFn_toLp, mulL2_ae hA (F.VH b (ε + s)).1, F.VH_eq b hb _ (hmem s hs)] with x a1 a2 a3
    rw [a1, a2, a3]
    rfl
  · have h2 : (ε + s : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h3 := hfam.hasDerivAt_pair w h2
    have h4 : HasDerivAt (fun r : ℝ => (ε : ℝ) + r) 1 s := (hasDerivAt_id s).const_add _
    have h5 := h3.scomp s h4
    rw [one_smul, pair_toH (hdm s hs)] at h5
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (pair_toH (cW_memLp F hρ' hb k (hmem r ⟨hr.1.le, hr.2.le⟩)) w).symm
  · refine Real.le_sqrt_of_sq_le ?_
    have h3 : ‖toH D fun x => deriv (fun r => cW F b k r x) (ε + s)‖ₑ ^ 2
        ≤ ENNReal.ofReal (M ^ 2 * (D.vol (Metric.closedBall 0 ρ)).toReal) := by
      refine (toH_sq_le _).trans ?_
      calc _ ≤ ∫⁻ x, (Metric.closedBall (0 : E3) ρ).indicator (fun _ => ENNReal.ofReal (M ^ 2)) x ∂D.vol := by
            refine lintegral_mono fun x => ?_
            have h4 := hM (ε + s) (by linarith [hs.1]) (by linarith [hs.2]) x
            by_cases hx : x ∈ Metric.closedBall (0 : E3) ρ
            · simp only [indicator_of_mem hx] at h4 ⊢
              rw [enorm_sq'']
              exact ENNReal.ofReal_le_ofReal (by gcongr)
            · simp only [indicator_of_notMem hx] at h4 ⊢
              rw [norm_le_zero_iff.1 h4]; simp
        _ = _ := by
            rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
              ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (vol_closedBall_lt D ρ).ne]
    rw [enorm_sq''] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- The cross noise as the integral of the curve against the driving path. -/
theorem crossNoise_eq (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (k : ℕ) {ε : ℝ≥0} (hε : 0 < ε)
    (m : ℝ≥0 → D.H) {t : ℝ≥0} (h1 : (ε + t : ℝ) ≤ 1) :
    F.crossNoise b ε m k t = inner ℝ (m t) (toH D (cW F b k (ε + t)))
      - ∫ r in Icc (0 : ℝ) t, inner ℝ (m r.toNNReal) (toH D fun x => deriv (fun r => cW F b k r x) (ε + r)) := by
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨M, hM0, hM⟩ := cW_dt_bound F hb k hε'
  have hcell : ∀ (f : E3 → E3), (fun x => D.cutAt k x • D.ext f x) =ᵐ[D.vol] fun x => chi k x • f x := by
    intro f
    filter_upwards [ae_mem_cell D] with x hx
    rw [cutAt_cell D k hx, ext_apply_cell D _ hx]
  have hpair : ∀ (w : D.H) (f g : E3 → E3), f =ᵐ[D.vol] g → D.pair w f = D.pair w g := by
    intro w f g hfg
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  unfold CutFamily.crossNoise
  congr 1
  · rw [hpair _ _ _ (hcell _)]
    have h2 : (ε + t : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, h1⟩
    exact pair_toH (cW_memLp F hρ' hb k h2) _
  · unfold timeInt
    rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h2 : (ε + r : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h3 : MemLp (fun x => deriv (fun r => cW F b k r x) (ε + r)) 2 D.vol :=
      memLp_of_ball ((cW_fam F hb k).dt.contDiff h2).continuous (hM _ (by linarith [hr.1]) h2.2)
    simp only
    rw [hpair _ _ _ (hcell _), ← pair_toH h3, Real.coe_toNNReal _ hr.1.le]
    simp only [cW_deriv]

end NoFeller.Evt
