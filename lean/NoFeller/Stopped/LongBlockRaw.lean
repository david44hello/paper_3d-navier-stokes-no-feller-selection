-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockResc
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: a good starting time for a path that violates the bound
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem lb_lint_inv {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫⁻ r in Ioo u v, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (v / u)) := by
  have h1 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume u v := by
    refine intervalIntegral.intervalIntegrable_inv (fun r hr => ?_) continuousOn_id
    rw [uIcc_of_le huv] at hr
    exact (hu.trans_le hr.1).ne'
  rw [← integral_inv_of_pos hu (hu.trans_le huv), intervalIntegral.integral_of_le huv,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ofReal_integral_eq_lintegral_ofReal]
  · exact (h1.1.mono_set Ioo_subset_Ioc_self)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (inv_pos.2 (hu.trans hr.1)).le

/-- A time where two functions are at most a multiple of their means. -/
theorem lb_avg {T : ℝ} (hT : 0 < T) (N : ℝ) {u v : ℝ → ℝ≥0∞} {A V : ℝ} (hA : 0 < A) (hV : 0 < V)
    (hu : AEMeasurable u (volume.restrict (Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)))))
    (h1 : ∫⁻ r in Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)), ENNReal.ofReal r⁻¹ * u r ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ r in Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)), v r ≤ ENNReal.ofReal V) :
    ∃ r ∈ Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)), u r ≤ ENNReal.ofReal (2 * A) ∧
      v r ≤ ENNReal.ofReal (4 * Real.exp N * (T⁻¹ * V)) := by
  set S := Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)) with hS
  by_contra! hcon
  have hl : 0 < T * Real.exp (-N) := by positivity
  have hle : T * Real.exp (-N) ≤ T * Real.exp (1 - N) := by
    gcongr; linarith
  have hone : ∫⁻ r in S, ENNReal.ofReal r⁻¹ = 1 := by
    rw [hS, lb_lint_inv hl hle, mul_div_mul_left _ _ hT.ne', ← Real.exp_sub, Real.log_exp]
    norm_num
  have h3 : ∀ r ∈ S, ENNReal.ofReal r⁻¹ ≤ ENNReal.ofReal (2 * A)⁻¹ * (ENNReal.ofReal r⁻¹ * u r)
      + ENNReal.ofReal ((4 * V)⁻¹) * v r := by
    intro r hr
    have hr0 : 0 < r := hl.trans hr.1
    by_cases h4 : u r ≤ ENNReal.ofReal (2 * A)
    · refine le_trans ?_ le_add_self
      have h5 := (hcon r hr h4).le
      calc ENNReal.ofReal r⁻¹ ≤ ENNReal.ofReal ((4 * V)⁻¹ * (4 * Real.exp N * (T⁻¹ * V))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h6 : (4 * V)⁻¹ * (4 * Real.exp N * (T⁻¹ * V)) = (T * Real.exp (-N))⁻¹ := by
              rw [mul_inv T, ← Real.exp_neg, neg_neg]
              field_simp
            rw [h6]
            exact inv_anti₀ hl hr.1.le
        _ ≤ _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            gcongr
    · refine le_trans ?_ le_self_add
      rw [not_le] at h4
      calc ENNReal.ofReal r⁻¹ = ENNReal.ofReal (2 * A)⁻¹ * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal (2 * A)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
        _ ≤ _ := by gcongr
  have h4 := setLIntegral_mono' (μ := volume) measurableSet_Ioo h3
  have hm : AEMeasurable (fun r => ENNReal.ofReal (2 * A)⁻¹ * (ENNReal.ofReal r⁻¹ * u r)) (volume.restrict S) := by
    refine AEMeasurable.const_mul (AEMeasurable.mul ?_ hu) _
    exact (measurable_inv.ennreal_ofReal).aemeasurable
  rw [hone, lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h4
  have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 4) := by
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * A)⁻¹ * ENNReal.ofReal A + ENNReal.ofReal ((4 * V)⁻¹) * ENNReal.ofReal V :=
          h4.trans (by gcongr)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; norm_num
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
  norm_num at h5

theorem lb_w2_gen {a T q h : ℝ} (ha : 0 < a) (hT : 0 < T) (hq : 0 < q) (hh : h ≤ T) (w : ℝ → D.H) :
    ∫⁻ r in Ioo q h, ‖w r‖ₑ ^ 2 ≤ ENNReal.ofReal (T * T ^ (1 / 2 + 2 * a)) * ∫⁻ r in Ioo q h, den a r (w r) := by
  have hTd := Real.rpow_pos_of_pos hT (1 / 2 + 2 * a)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hq.trans hr.1
  rw [den, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h1 : 1 ≤ T * r⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hr0]; exact hr.2.le.trans hh
  have h2 : 1 ≤ T ^ (1 / 2 + 2 * a) * r ^ (-(1 / 2 + 2 * a)) := by
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr0 _)]
    exact Real.rpow_le_rpow hr0.le (hr.2.le.trans hh) (by positivity)
  calc ‖w r‖ₑ ^ 2 = 1 * ‖w r‖ₑ ^ 2 := (one_mul _).symm
    _ ≤ (ENNReal.ofReal (T * T ^ (1 / 2 + 2 * a) * r ^ (-(1 / 2 + 2 * a))) * ENNReal.ofReal r⁻¹)
        * ‖w r‖ₑ ^ 2 := by
        gcongr
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
        nlinarith
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact le_add_self

/-- The flux is integrable in time where the energy is finite. -/
theorem lb_flux_int (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b T q h : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hT : 0 < T)
    (hT1 : T ≤ 1) (hq : 0 < q) (hh : h ≤ T) {w : ℝ → D.H}
    (hw : AEStronglyMeasurable w (volume.restrict (Ioo q h))) (hw2 : ∫⁻ r in Ioo q h, ‖w r‖ₑ ^ 2 < ⊤)
    (hr : ∫⁻ r in Ioo q h, res2 F f b r < ⊤) {n : ℕ} (hn : tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2)) :
    IntegrableOn (fun r => flux F f b r (w r) (D.ext (rtest T n))) (Ioo q h) := by
  have hφ : D.IsTest (D.ext (rtest T n)) := (rtest_solTest hT hn).1
  obtain ⟨K, hK0, hK⟩ := lb_rest_le F hρ' hf n
  have h1 := lb_linF_int F hρ' hf hb hq (hh.trans hT1) hw hw2 hφ
  have h2 : IntegrableOn (fun r => restF F f b r (w r) (D.ext (rtest T n))) (Ioo q h) := by
    refine ⟨(lb_parts F hρ' hf hb hq (hh.trans hT1) hw hφ).2, ?_⟩
    refine (lb_restF_lint F hT (fun r hr w => hK b hb r hr T hT hn w) hρ' hf hb hq hh hT1 hw).trans_lt ?_
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ ?_)⟩
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hr.ne
  refine (h1.add h2).congr_fun (fun r hr => ?_) measurableSet_Ioo
  exact (lb_flux_split F hρ' hf hb (lb_Ioo_sub hq (hh.trans hT1) hr) _ hφ).symm

/-- The potential term is at most the energy. -/
theorem lb_pot_le (hf : NiceRep D g f C₀) {b r a : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) (w : D.H) :
    ENNReal.ofReal (r ^ (-(1 / 2 + 2 * a))) * pot F f b r w
      ≤ ENNReal.ofReal ((F.C + C₀ + 1) ^ 2) * den a r w := by
  have hC := C_nonneg F
  have hC0 := lb_C0_nonneg hf
  have hs : 0 < √r := Real.sqrt_pos.2 hr.1
  have hs1 : √r ≤ 1 := Real.sqrt_le_one.2 hr.2
  have h1 : pot F f b r w ≤ ENNReal.ofReal ((F.C + C₀ + 1) ^ 2) * (ENNReal.ofReal r⁻¹ * ‖w‖ₑ ^ 2) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show ‖w‖ₑ = ‖w.1‖ₑ from rfl, enorm_sq_L2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ‖vt F f b r x‖ ≤ (F.C + C₀ + 1) * (√r)⁻¹ := by
      refine (lb_vt_le F hf hb hr x).trans ?_
      have h3 : 1 ≤ (√r)⁻¹ := (one_le_inv₀ hs).2 hs1
      rw [div_eq_mul_inv]
      nlinarith
    calc ‖vt F f b r x‖ ^ 2 ≤ ((F.C + C₀ + 1) * (√r)⁻¹) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, inv_pow, Real.sq_sqrt hr.1.le]
  calc _ ≤ ENNReal.ofReal (r ^ (-(1 / 2 + 2 * a))) * (ENNReal.ofReal ((F.C + C₀ + 1) ^ 2)
        * (ENNReal.ofReal r⁻¹ * ‖w‖ₑ ^ 2)) := by gcongr
    _ = ENNReal.ofReal ((F.C + C₀ + 1) ^ 2) * (ENNReal.ofReal (r ^ (-(1 / 2 + 2 * a)))
        * (ENNReal.ofReal r⁻¹ * ‖w‖ₑ ^ 2)) := by ring
    _ ≤ _ := by
        rw [den]
        gcongr
        exact le_add_self

/-- A path that violates the bound gives a normalized path with a good starting time. -/
theorem lb_raw_of_fail (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : 0 < c)
    {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx : 0 < x) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {ε T h : ℝ} (hε : 0 < ε)
    (hεh : ε ≤ h) (hhT : h ≤ T) (hT2 : T ≤ 1 / 2) (hTx : T ≤ x) {w : ℝ → D.H} {ν : ℕ → ℝ → ℝ} (hw0 : w ε = 0)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioo ε h)))
    (hν : ∀ n, AEMeasurable (ν n) (volume.restrict (Ioo ε h)))
    (hen : ∫⁻ q in Ioo (max ε (T * Real.exp (-N))) h, den a q (w q) ≤ 1)
    (heq : ∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) → ∀ q ∈ Icc ε h,
      D.pair (w q) (D.ext (rtest T n))
        = (∫ r in ε..q, flux F f b r (w r) (D.ext (rtest T n))) + ν n q)
    (hfail : ENNReal.ofReal (c / (N + 1)) * (∫⁻ q in Ioo (max ε (T * Real.exp (-N))) h, den a q (w q))
        + ENNReal.ofReal (x⁻¹ * T ^ (-(1 / 2 + 2 * a))) * ((∫⁻ q in Ioo ε T, res2 F f b q)
          + ENNReal.ofReal T⁻¹ * ∫⁻ q in Ioo ε h, ∑' n, ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2)
      < ∫⁻ q in Ioo (max ε (T * Real.exp (-1))) h, ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * pot F f b q (w q)) :
    Nonempty (Raw F f a N c (4 * Real.exp N * (F.C + C₀ + 1) ^ 2) x) := by
  have hT : 0 < T := hε.trans_le (hεh.trans hhT)
  have hT1 : T ≤ 1 := hT2.trans (by norm_num)
  have hTd := Real.rpow_pos_of_pos hT (1 / 2 + 2 * a)
  have hC := C_nonneg F
  have hC0 := lb_C0_nonneg hf
  set M : ℝ := (F.C + C₀ + 1) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set l : ℝ := max ε (T * Real.exp (-N)) with hl
  set A' : ℝ≥0∞ := ∫⁻ q in Ioo l h, den a q (w q) with hA'
  set S : ℝ≥0∞ := ∫⁻ q in Ioo ε h, ∑' n, ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2 with hS
  set Rs : ℝ≥0∞ := ∫⁻ q in Ioo ε T, res2 F f b q with hRs
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp : T * Real.exp (1 - N) ≤ T * Real.exp (-1) := by gcongr; linarith
  have hexp' : T * Real.exp (-N) ≤ T * Real.exp (-1) := by gcongr; linarith
  have hBA : ∫⁻ q in Ioo (max ε (T * Real.exp (-1))) h, ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * pot F f b q (w q)
      ≤ ENNReal.ofReal M * A' := by
    rw [hA', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_).trans
      (lintegral_mono_set (Ioo_subset_Ioo_left (max_le_max le_rfl hexp')))
    exact lb_pot_le F hf hb ⟨hε.trans ((le_max_left _ _).trans_lt hr.1), hr.2.le.trans (hhT.trans hT1)⟩ _
  have hA'top : A' ≠ ⊤ := (hen.trans_lt ENNReal.one_lt_top).ne
  have hBpos := bot_le.trans_lt hfail
  have hA'0 : A' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hBA
    exact absurd (hBpos.trans_le hBA) (lt_irrefl _)
  set A : ℝ := A'.toReal with hA
  have hAe : A' = ENNReal.ofReal A := (ENNReal.ofReal_toReal hA'top).symm
  have hApos : 0 < A := ENNReal.toReal_pos hA'0 hA'top
  have hA1 : A ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hen
    simpa using this
  have hh1 : T * Real.exp (-1) < h ∧ ε < h := by
    by_contra h2
    have h3 : Ioo (max ε (T * Real.exp (-1))) h = ∅ := by
      refine Ioo_eq_empty fun h4 => h2 ⟨(le_max_right _ _).trans_lt h4, (le_max_left _ _).trans_lt h4⟩
    rw [h3] at hBpos
    simp at hBpos
  -- the residual and the noise are small
  have hRS : Rs + ENNReal.ofReal T⁻¹ * S ≤ ENNReal.ofReal (M * x * (T ^ (1 / 2 + 2 * a) * A)) := by
    have h1 : ENNReal.ofReal (x⁻¹ * T ^ (-(1 / 2 + 2 * a))) * (Rs + ENNReal.ofReal T⁻¹ * S) ≤ ENNReal.ofReal (M * A) := by
      refine le_add_self.trans (hfail.le.trans (hBA.trans (le_of_eq ?_)))
      rw [hAe, ENNReal.ofReal_mul hM0.le]
    calc Rs + ENNReal.ofReal T⁻¹ * S = ENNReal.ofReal (x * T ^ (1 / 2 + 2 * a))
          * (ENNReal.ofReal (x⁻¹ * T ^ (-(1 / 2 + 2 * a))) * (Rs + ENNReal.ofReal T⁻¹ * S)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hT.le]
          have : x * T ^ (1 / 2 + 2 * a) * (x⁻¹ * (T ^ (1 / 2 + 2 * a))⁻¹) = 1 := by field_simp
          rw [this, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (x * T ^ (1 / 2 + 2 * a)) * ENNReal.ofReal (M * A) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hRs1 : Rs ≤ ENNReal.ofReal (M * x * (T ^ (1 / 2 + 2 * a) * A)) := le_self_add.trans hRS
  have hS1 : S ≤ ENNReal.ofReal (M * x * (T ^ (1 / 2 + 2 * a) * A) * T) := by
    calc S = ENNReal.ofReal T * (ENNReal.ofReal T⁻¹ * S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hT.le, mul_inv_cancel₀ hT.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal T * ENNReal.ofReal (M * x * (T ^ (1 / 2 + 2 * a) * A)) := by
          gcongr; exact le_add_self.trans hRS
      _ = _ := by rw [← ENNReal.ofReal_mul hT.le]; congr 1; ring
  have hKM : M ≤ 4 * Real.exp N * M := by
    have : 1 ≤ Real.exp N := Real.one_le_exp (by positivity)
    nlinarith
  -- everything but the starting time
  have key : ∀ q, l ≤ q → q < h → q ≤ max ε (T * Real.exp (-1)) →
      (∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) →
        ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Real.exp N * M * x * (T ^ (1 / 2 + 2 * a) * A))) →
      ‖w q‖ ^ 2 ≤ 2 * (q ^ (1 / 2 + 2 * a) * A) → (T * Real.exp (1 - N) < q → w q = 0) →
      Nonempty (Raw F f a N c (4 * Real.exp N * M) x) := by
    intro q hlq hqh hqm hn0 hq0 hqf
    have hεq : ε ≤ q := (le_max_left _ _).trans hlq
    have hqpos : 0 < q := hε.trans_le hεq
    have hsub : Ioo q h ⊆ Ioo ε h := Ioo_subset_Ioo_left hεq
    have hwq := hw.mono_measure (Measure.restrict_mono hsub (le_refl volume))
    have hen' : ∫⁻ r in Ioo q h, den a r (w r) ≤ ENNReal.ofReal A := by
      rw [← hAe]; exact lintegral_mono_set (Ioo_subset_Ioo_left hlq)
    have hres : ∫⁻ r in Ioo q h, res2 F f b r ≤ Rs := lintegral_mono_set (Ioo_subset_Ioo hεq hhT)
    refine ⟨{ b := b, T := T, q := q, h := h, A := A, w := w, ν := ν, hb := hb, T_pos := hT, T_le := hT2, T_x := hTx
              q_ge := (le_max_right _ _).trans hlq, q_lt := hqh, h_le := hhT, A_pos := hApos, A_le := hA1
              w_meas := hwq
              ν_meas := fun n => (hν n).mono_measure (Measure.restrict_mono hsub le_rfl)
              en := hen'
              res := hres.trans (hRs1.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
              noi := fun n => ?_
              noi0 := hn0
              w0 := hq0
              w0_far := hqf
              low := ?_
              eqn := fun n hn => ?_ }⟩
    · calc ENNReal.ofReal (wgt n) * ∫⁻ r in Ioo q h, ‖ν n r‖ₑ ^ 2
          = ∫⁻ r in Ioo q h, ENNReal.ofReal (wgt n) * ‖ν n r‖ₑ ^ 2 := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ r in Ioo ε h, ∑' n, ENNReal.ofReal (wgt n) * ‖ν n r‖ₑ ^ 2 :=
            (lintegral_mono fun r => ENNReal.le_tsum (f := fun n => ENNReal.ofReal (wgt n) * ‖ν n r‖ₑ ^ 2) n).trans
              (lintegral_mono_set hsub)
        _ ≤ _ := hS1.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    · rw [ENNReal.ofReal_mul (by positivity), ← hAe]
      refine le_self_add.trans (hfail.le.trans (lintegral_mono_set (Ioo_subset_Ioo_left ?_)))
      exact max_le hqm (le_max_right _ _)
    · have h1 := heq n hn
      have h2 : IntegrableOn (fun r => flux F f b r (w r) (D.ext (rtest T n))) (Ioo q h) := by
        refine lb_flux_int F hρ' hf hb hT hT1 hqpos hhT hwq ?_ (hres.trans_lt (hRs1.trans_lt ENNReal.ofReal_lt_top)) hn
        exact (lb_w2_gen ha hT hqpos hhT w).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hen'.trans_lt ENNReal.ofReal_lt_top))
      by_cases h3 : IntervalIntegrable (fun r => flux F f b r (w r) (D.ext (rtest T n))) volume ε q
      · refine Or.inl fun r hr => ?_
        have h4 : IntervalIntegrable (fun r => flux F f b r (w r) (D.ext (rtest T n))) volume q r :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
            (h2.mono_set fun s hs => ⟨hs.1, hs.2.trans_lt hr.2⟩)
        rw [h1 r ⟨hεq.trans hr.1.le, hr.2.le⟩, h1 q ⟨hεq, hqh.le⟩,
          ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
        ring
      · have h5 : ∀ r ∈ Icc q h, D.pair (w r) (D.ext (rtest T n)) = ν n r := by
          intro r hr
          rw [h1 r ⟨hεq.trans hr.1, hr.2⟩, intervalIntegral.integral_undef, zero_add]
          exact fun h6 => h3 (h6.mono_set (by
            rw [uIcc_of_le hεq, uIcc_of_le (hεq.trans hr.1)]; exact Icc_subset_Icc_right hr.1))
        exact Or.inr ⟨fun r hr => h5 r ⟨hr.1.le, hr.2.le⟩, h5 q ⟨le_rfl, hqh.le⟩⟩
  -- the starting time
  rcases le_or_gt (T * Real.exp (-N)) ε with h1 | h1
  · refine key ε (max_le le_rfl h1) hh1.2 (le_max_left _ _) (fun n hn => ?_) ?_ fun _ => hw0
    · have h2 := heq n hn ε ⟨le_rfl, hεh⟩
      rw [hw0, intervalIntegral.integral_same, zero_add] at h2
      have h3 : D.pair (0 : D.H) (D.ext (rtest T n)) = 0 := by
        have := lb_pair_smul (D := D) 0 0 (D.ext (rtest T n))
        rwa [zero_smul, zero_mul] at this
      rw [← h2, h3]
      simp
    · rw [hw0, norm_zero, zero_pow two_ne_zero]
      have := Real.rpow_nonneg hε.le (1 / 2 + 2 * a)
      positivity
  · have hl1 : l = T * Real.exp (-N) := max_eq_right h1.le
    have hsub : Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)) ⊆ Ioo l h := by
      rw [hl1]; exact Ioo_subset_Ioo_right (hexp.trans hh1.1.le)
    have hsub2 : Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)) ⊆ Ioo ε h :=
      hsub.trans (Ioo_subset_Ioo_left (le_max_left _ _))
    have hm : AEMeasurable (fun r => ENNReal.ofReal (r ^ (-(1 / 2 + 2 * a))) * ‖w r‖ₑ ^ 2)
        (volume.restrict (Ioo (T * Real.exp (-N)) (T * Real.exp (1 - N)))) := by
      refine AEMeasurable.mul ?_ ((hw.mono_measure (Measure.restrict_mono hsub2 le_rfl)).enorm.pow_const 2)
      exact (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    obtain ⟨q, hq, hq1, hq2⟩ := lb_avg hT N hApos (V := M * x * (T ^ (1 / 2 + 2 * a) * A) * T) (by positivity) hm
      (v := fun r => ∑' n, ENNReal.ofReal (wgt n) * ‖ν n r‖ₑ ^ 2)
      (by
        rw [← hAe]
        refine (lintegral_mono fun r => ?_).trans (lintegral_mono_set hsub)
        rw [den, mul_add, mul_left_comm]
        exact le_add_self)
      ((lintegral_mono_set hsub2).trans hS1)
    have hq0 : 0 < q := (mul_pos hT (Real.exp_pos _)).trans hq.1
    have hqd := Real.rpow_pos_of_pos hq0 (1 / 2 + 2 * a)
    refine key q (by rw [hl1]; exact hq.1.le) (hsub hq).2 (hq.2.le.trans (hexp.trans (le_max_right _ _)))
      (fun n _ => ?_) ?_ fun h2 => absurd hq.2 (not_lt.2 h2.le)
    · refine (ENNReal.le_tsum (f := fun n => ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2) n).trans
        (hq2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      field_simp
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_neg hq0.le, inv_mul_le_iff₀ hqd] at hq1
      linarith

end NoFeller.Stp
