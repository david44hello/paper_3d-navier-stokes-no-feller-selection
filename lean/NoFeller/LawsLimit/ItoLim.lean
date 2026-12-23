-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Noise

@[expose] public section

/-!
# The limit of a sequence of Itô integrals
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Loeb
open scoped ENNReal NNReal Topology

section OneSpace

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  [Countable ι] {W : ι → ℝ≥0 → Ω → ℝ} {f : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}

theorem prog_sum_sq (hf : ∀ k, IsProgressive ℱ (f k)) : IsProgressive ℱ fun r ω => ∑' k, f k r ω ^ 2 :=
  fun i => @meas_sum_real ι _ _ (_) (fun k (p : Iic i × Ω) => f k p.1 p.2) fun k => hf k i

theorem sum_sq_fin (hf : ∀ k, IsProgressive ℱ (f k)) (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0,
      ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖f k r ω‖ₑ ^ 2) ^ 2) ∂P ≤ C) (T : ℝ≥0) :
    ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (∑' k, f k r ω ^ 2) ^ 2) ∂P < ⊤ := by
  obtain ⟨C, hC⟩ := hK T
  refine lt_of_le_of_lt (lintegral_mono fun ω => timeLInt_mono_fun fun r _ => ?_) (hC.trans_lt ENNReal.coe_lt_top)
  gcongr
  exact ofReal_tsum_sq_le _

/-- The square integrable version of an Itô integral. -/
theorem exists_sq_ito [IsProbabilityMeasure P] (hI : IsItoIntegral ℱ P W f N) (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0,
      ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖f k r ω‖ₑ ^ 2) ^ 2) ∂P ≤ C) :
    ∃ Y, Sq ℱ P Y (fun r ω => ∑' k, f k r ω ^ 2) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω :=
  exists_sq hI.zero hI.localMart hI.bracket (fun r ω => tsum_nonneg fun k => sq_nonneg _)
    (prog_sum_sq hI.progressive) (sum_sq_fin hI.progressive hK)

theorem enorm_sub_sq_le (a b : ℝ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  rw [enorm_sq_real, enorm_sq_real, enorm_sq_real, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])

theorem enorm_timeInt_sq_le {g : ℝ≥0 → ℝ} (hg : Measurable g) (t : ℝ≥0) :
    ‖timeInt t g‖ₑ ^ 2 ≤ t * timeLInt t fun r => ‖g r‖ₑ ^ 2 := by
  refine le_trans ?_ (timeLInt_sq_le t hg.enorm)
  gcongr
  exact enorm_integral_le_lintegral_enorm _

/-- The second moments for the square bracket. -/
theorem sq_mom [IsProbabilityMeasure P] {Y a : ℝ≥0 → Ω → ℝ} (h : Sq ℱ P Y a) (t : ℝ≥0) :
    ∫⁻ ω, ‖Y t ω ^ 2 - timeInt t (fun r => a r ω)‖ₑ ^ 2 ∂P
      ≤ (2 * 4096 + 2) * (t * ∫⁻ ω, timeLInt t (fun r => ENNReal.ofReal (a r ω) ^ 2) ∂P) := by
  have hm : Measurable fun ω => 2 * ‖Y t ω ^ 2‖ₑ ^ 2 := (((h.measurable t).pow_const 2).enorm.pow_const 2).const_mul _
  refine (lintegral_mono fun ω => enorm_sub_sq_le _ _).trans ?_
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
    add_mul, mul_assoc]
  refine add_le_add ?_ ?_
  · gcongr 2 * ?_
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (h.pt_le t le_rfl)
    rw [enorm_pow, ← pow_mul]
  · gcongr 2 * ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ω => (enorm_timeInt_sq_le (meas_path h.meas ω) t).trans ?_
    simp only [enorm_eq_ofReal (h.nonneg _ ω)]
    exact le_rfl

/-- An adapted version of the integral of a progressive process. -/
noncomputable def posInt (g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  timeInt t (fun r => max (g r ω) 0) - timeInt t fun r => max (-g r ω) 0

theorem adapted_posInt {g : ℝ≥0 → Ω → ℝ} (hg : IsProgressive ℱ g) (t : ℝ≥0) :
    Measurable[ℱ t] (posInt g t) := by
  refine Measurable.sub ?_ ?_
  · exact adapted_timeInt (fun _ _ => le_max_right _ _) (fun i => (hg i).max measurable_const) t
  · exact adapted_timeInt (fun _ _ => le_max_right _ _) (fun i => (hg i).neg.max measurable_const) t

theorem posInt_eq {g : ℝ≥0 → Ω → ℝ} {ω : Ω} (hg : Measurable fun r => g r ω) {t : ℝ≥0}
    (h : timeLInt t (fun r => ‖g r ω‖ₑ) < ⊤) : posInt g t ω = timeInt t fun r => g r ω := by
  have h1 := integrableOn_of_timeLInt hg h
  have h2 : IntegrableOn (fun r : ℝ => max (g r.toNNReal ω) 0) (Icc 0 t) := h1.pos_part
  have h3 : IntegrableOn (fun r : ℝ => max (-g r.toNNReal ω) 0) (Icc 0 t) := h1.neg_part
  rw [posInt, timeInt, timeInt, timeInt, ← integral_sub h2 h3]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  rcases le_total (g r.toNNReal ω) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]

theorem sum_lt_ae [SFinite P] (hfm : ∀ k, Measurable (Function.uncurry (f k)))
    (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∫⁻ ω, timeLInt T (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) ∂P ≤ C) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, timeLInt T (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) < ⊤ := by
  have h1 : Measurable (Function.uncurry fun r ω => ∑' k, ‖f k r ω‖ₑ ^ 2) :=
    Measurable.ennreal_tsum fun k => (hfm k).enorm.pow_const 2
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, timeLInt (n : ℝ≥0) (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) < ⊤ :=
    ae_all_iff.2 fun n => by
      obtain ⟨C, hC⟩ := hK n
      exact ae_lt_top ((measurable_timeLInt_joint h1).comp (measurable_const.prodMk measurable_id))
        (hC.trans_lt ENNReal.coe_lt_top).ne
  filter_upwards [h2] with ω hω T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (timeLInt_mono_time hn).trans_lt (hω n)

/-- From square integrable to integrable densities. -/
theorem first_of_second [IsProbabilityMeasure P] {g : ℝ≥0 → Ω → ℝ≥0∞} {C T : ℝ≥0}
    (h : ∫⁻ ω, timeLInt T (fun r => g r ω ^ 2) ∂P ≤ C) :
    ∫⁻ ω, timeLInt T (fun r => g r ω) ∂P ≤ ((T + C : ℝ≥0) : ℝ≥0∞) := by
  have h1 : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ 2 := fun x => by
    rcases le_total x 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have h2 : ∀ ω, timeLInt T (fun r => g r ω) ≤ T + timeLInt T fun r => g r ω ^ 2 := fun ω => by
    refine (timeLInt_mono_fun fun r _ => h1 (g r ω)).trans (le_of_eq ?_)
    rw [timeLInt, lintegral_add_left measurable_const]
    simp [timeLInt]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_add_left measurable_const, ENNReal.coe_add]
  gcongr
  simp

/-- The product of an Itô integral with a Brownian motion, corrected by the bracket. -/
theorem cross_mart [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (hI : IsItoIntegral ℱ P W f N)
    (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖f k r ω‖ₑ ^ 2) ^ 2) ∂P ≤ C)
    {Y : ℝ≥0 → Ω → ℝ} (hY : Sq ℱ P Y (fun r ω => ∑' k, f k r ω ^ 2)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω)
    (k : ι) : Martingale (fun t ω => Y t ω * W k t ω - posInt (f k) t ω) ℱ P := by
  have hfm : ∀ k, Measurable (Function.uncurry (f k)) := fun k => prog_measurable (hI.progressive k)
  have hB := sq_brownian hW k
  have hWm : ∀ t, Measurable (W k t) := hB.measurable
  have hK1 : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∫⁻ ω, timeLInt T (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) ∂P ≤ C := fun T => by
    obtain ⟨C, hC⟩ := hK T
    exact ⟨T + C, first_of_second hC⟩
  have hlt := sum_lt_ae hfm hK1
  have hmax : ∀ {Y a : ℝ≥0 → Ω → ℝ}, Sq ℱ P Y a → ∀ T, Integrable (fun ω => (runMax Y T ω ^ 2).toReal) P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω ^ 2 ≤ (runMax Y T ω ^ 2).toReal := fun {Y a} h T => by
    have h1 : ∫⁻ ω, runMax Y T ω ^ 2 ∂P < ⊤ := (lintegral_sq_le_of_four (h.max_le T)).trans_lt
      (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (h.fin T))⟩)
    refine ⟨integrable_toReal_of_lintegral_ne_top ((measurable_runMax h.measurable T).pow_const 2).aemeasurable
      h1.ne, ?_⟩
    filter_upwards [h.cont, ae_lt_top ((measurable_runMax h.measurable T).pow_const 2) h1.ne] with ω h2 h3 t ht
    have h4 : ‖Y t ω‖ₑ ^ 2 ≤ runMax Y T ω ^ 2 := by gcongr; exact le_runMax h2 ht
    have h5 := ENNReal.toReal_mono h3.ne h4
    rwa [ENNReal.toReal_pow, toReal_enorm, Real.norm_eq_abs, sq_abs] at h5
  refine loc_mart (hI.bracket_noise k)
    (fun t => ((hY.adapted t).mul (hB.adapted t)).sub (adapted_posInt (hI.progressive k) t)) ?_ fun T => ?_
  · filter_upwards [hYe, hlt] with ω h1 h2 t
    rw [h1 t, posInt_eq (meas_path (hfm k) ω) (term_lt (g := fun k r => f k r ω) (h2 t))]
  · obtain ⟨C, hC⟩ := hK1 T
    have hSm : Measurable fun ω => timeLInt T fun r => ∑' k, ‖f k r ω‖ₑ ^ 2 :=
      (measurable_timeLInt_joint (f := fun r ω => ∑' k, ‖f k r ω‖ₑ ^ 2)
        (Measurable.ennreal_tsum fun k => (hfm k).enorm.pow_const 2)).comp
        (measurable_const.prodMk measurable_id)
    refine ⟨fun ω => (runMax Y T ω ^ 2).toReal + (runMax (W k) T ω ^ 2).toReal
      + ((T : ℝ) + (timeLInt T fun r => ∑' k, ‖f k r ω‖ₑ ^ 2).toReal),
      ((hmax hY T).1.add (hmax hB T).1).add ((integrable_const _).add
        (integrable_toReal_of_lintegral_ne_top hSm.aemeasurable (hC.trans_lt ENNReal.coe_lt_top).ne)), ?_⟩
    filter_upwards [hYe, hlt, (hmax hY T).2, (hmax hB T).2] with ω h1 h2 h3 h4 t ht
    have h5 := h3 t ht
    have h6 := h4 t ht
    rw [h1 t] at h5
    have h7 : |timeInt t fun r => f k r ω| ≤ (T : ℝ) + (timeLInt T fun r => ∑' k, ‖f k r ω‖ₑ ^ 2).toReal := by
      have h8 : ‖timeInt t fun r => f k r ω‖ₑ ≤ T + timeLInt T fun r => ∑' k, ‖f k r ω‖ₑ ^ 2 := by
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        refine (timeLInt_mono_time (f := fun r => ‖f k r ω‖ₑ) ht).trans ?_
        refine (timeLInt_mono_fun fun r _ => (enorm_le_one_add_sq (f k r ω)).trans
          (add_le_add le_rfl (ENNReal.le_tsum (f := fun k => ‖f k r ω‖ₑ ^ 2) k))).trans (le_of_eq ?_)
        rw [timeLInt, lintegral_add_left measurable_const]
        simp [timeLInt]
      have h9 := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, h2 T⟩).ne h8
      rwa [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_add ENNReal.coe_ne_top (h2 T).ne,
        ENNReal.coe_toReal] at h9
    have h8 : |N t ω * W k t ω| ≤ N t ω ^ 2 + W k t ω ^ 2 := by
      rw [abs_mul, ← sq_abs (N t ω), ← sq_abs (W k t ω)]
      nlinarith [sq_nonneg (|N t ω| - |W k t ω|), abs_nonneg (N t ω), abs_nonneg (W k t ω)]
    refine (abs_sub _ _).trans ?_
    linarith

/-- The second moments for the product. -/
theorem cross_mom [IsProbabilityMeasure P] {Y a B g : ℝ≥0 → Ω → ℝ} (h : Sq ℱ P Y a)
    (hB : Sq ℱ P B fun _ _ => 1) (hg : Measurable (Function.uncurry g)) {t C : ℝ≥0}
    (hC : ∫⁻ ω, timeLInt t (fun r => ‖g r ω‖ₑ ^ 2) ∂P ≤ C) :
    ∫⁻ ω, ‖Y t ω * B t ω - posInt g t ω‖ₑ ^ 2 ∂P
      ≤ 2 * (4096 * (t * ∫⁻ ω, timeLInt t (fun r => ENNReal.ofReal (a r ω) ^ 2) ∂P) + 4096 * (t * t))
        + 2 * (t * C) := by
  have hm : Measurable fun ω => ‖Y t ω‖ₑ ^ 4 := (h.measurable t).enorm.pow_const 4
  have hm2 : Measurable fun ω => 2 * (‖Y t ω‖ₑ ^ 4 + ‖B t ω‖ₑ ^ 4) :=
    (hm.add ((hB.measurable t).enorm.pow_const 4)).const_mul _
  have h1 : ∀ᵐ ω ∂P, ‖Y t ω * B t ω - posInt g t ω‖ₑ ^ 2
      ≤ 2 * (‖Y t ω‖ₑ ^ 4 + ‖B t ω‖ₑ ^ 4) + 2 * (t * timeLInt t fun r => ‖g r ω‖ₑ ^ 2) := by
    have h2 : ∀ᵐ ω ∂P, timeLInt t (fun r => ‖g r ω‖ₑ ^ 2) < ⊤ :=
      ae_lt_top ((measurable_timeLInt_joint (f := fun r ω => ‖g r ω‖ₑ ^ 2) (hg.enorm.pow_const 2)).comp
        (measurable_const.prodMk measurable_id)) (hC.trans_lt ENNReal.coe_lt_top).ne
    filter_upwards [h2] with ω h3
    refine (enorm_sub_sq_le _ _).trans (add_le_add ?_ ?_)
    · gcongr
      rw [enorm_mul, mul_pow]
      have h4 : ∀ x y : ℝ≥0∞, x * y ≤ x ^ 2 + y ^ 2 := fun x y => by
        rcases le_total x y with h | h
        · calc x * y ≤ y * y := by gcongr
            _ = y ^ 2 := (sq y).symm
            _ ≤ _ := le_add_self
        · calc x * y ≤ x * x := by gcongr
            _ = x ^ 2 := (sq x).symm
            _ ≤ _ := le_self_add
      refine (h4 _ _).trans (le_of_eq ?_)
      rw [← pow_mul, ← pow_mul]
    · gcongr
      have h5 : timeLInt t (fun r => ‖g r ω‖ₑ) < ⊤ := by
        refine (timeLInt_mono_fun fun r _ => enorm_le_one_add_sq (g r ω)).trans_lt ?_
        rw [timeLInt, lintegral_add_left measurable_const]
        exact ENNReal.add_lt_top.2 ⟨by simp, h3⟩
      rw [posInt_eq (meas_path hg ω) h5]
      exact enorm_timeInt_sq_le (meas_path hg ω) t
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left hm2, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left hm]
  gcongr
  · exact h.pt_le t le_rfl
  · refine (hB.pt_le t le_rfl).trans (le_of_eq ?_)
    simp [timeLInt]

end OneSpace

variable {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}
  {ℱn : ∀ n, Filtration ℝ≥0 (mn n)} {ι : Type} [Countable ι]

/-- Limits of cylindrical Brownian motions exist. -/
theorem exists_brownian (L : IsLoeb U Pn P) {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ}
    (hW : ∀ n, IsCylBrownian (ℱn n) (Pn n) (W n)) : ∃ B : ι → ℝ≥0 → Om Ωn → ℝ,
      IsCylBrownian (L.fil ℱn) P B ∧ ∀ᵐ ω ∂P, ∀ k, (Continuous fun t => B k t ω) ∧
        UnifTo U (fun n t => W n k t (ω n)) fun t => B k t ω := by
  have hPn := L.probn
  have h1 := fun k => exists_unif L (Y := fun n => W n k) (f := fun _ _ _ => 1) (fun n => sq_brownian (hW n) k)
    fun T => ⟨T, fun n => by simp [timeLInt]⟩
  choose B hB using h1
  exact ⟨B, L.brownian hW (fun k t => (hB k).mono fun ω h => h.2.tendsto t) fun k => (hB k).mono fun ω h => h.1,
    ae_all_iff.2 hB⟩

/-- **The limit of Itô integrals.** The integrands converge in `L²` of time along almost every point. -/
theorem ito_limit (L : IsLoeb U Pn P) {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ}
    (hW : ∀ n, IsCylBrownian (ℱn n) (Pn n) (W n)) {B : ι → ℝ≥0 → Om Ωn → ℝ}
    (hB : ∀ᵐ ω ∂P, ∀ k, (Continuous fun t => B k t ω) ∧ UnifTo U (fun n t => W n k t (ω n)) fun t => B k t ω)
    {fn : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {N : ∀ n, ℝ≥0 → Ωn n → ℝ}
    (hI : ∀ n, IsItoIntegral (ℱn n) (Pn n) (W n) (fn n) (N n))
    (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖fn n k r ω‖ₑ ^ 2) ^ 2) ∂Pn n ≤ C)
    {f : ι → ℝ≥0 → Om Ωn → ℝ} (hf : ∀ k, IsProgressive (L.fil ℱn) (f k))
    (hfin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, timeLInt T (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) < ⊤)
    (hconv : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      Tendsto (fun n => timeLInt T fun r => ∑' k, ‖fn n k r (ω n) - f k r ω‖ₑ ^ 2) U (𝓝 0)) :
    ∃ M : ℝ≥0 → Om Ωn → ℝ, IsItoIntegral (L.fil ℱn) P B f M ∧ Martingale M (L.fil ℱn) P ∧
      (∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ≤ T, ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P ≤ C) ∧
      ∀ᵐ ω ∂P, (Continuous fun t => M t ω) ∧ UnifTo U (fun n t => N n t (ω n)) fun t => M t ω := by
  have hPn := L.probn
  have hP := L.prob
  have hK' : ∀ n (T : ℝ≥0), ∃ C : ℝ≥0, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖fn n k r ω‖ₑ ^ 2) ^ 2) ∂Pn n ≤ C :=
    fun n T => by obtain ⟨C, hC⟩ := hK T; exact ⟨C, hC n⟩
  choose Y hY hYe using fun n => exists_sq_ito (hI n) (hK' n)
  have hKa : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (∑' k, fn n k r ω ^ 2) ^ 2) ∂Pn n
      ≤ C := fun T => by
    obtain ⟨C, hC⟩ := hK T
    refine ⟨C, fun n => (lintegral_mono fun ω => timeLInt_mono_fun fun r _ => ?_).trans (hC n)⟩
    gcongr
    exact ofReal_tsum_sq_le _
  choose Ca hCa using hKa
  obtain ⟨M, hM⟩ := exists_unif L hY fun T => ⟨Ca T, hCa T⟩
  have hYeB : ∀ᵐ ω ∂P, ∀ᶠ n in U, ∀ t, Y n t (ω n) = N n t (ω n) := L.ae_box (Eventually.of_forall hYe)
  have hfnm : ∀ n k, Measurable (Function.uncurry (fn n k)) := fun n k => prog_measurable ((hI n).progressive k)
  have hfm : ∀ k, Measurable (Function.uncurry (f k)) := fun k => prog_measurable (hf k)
  have hsqB : ∀ᵐ ω ∂P, ∀ᶠ n in U, ∀ T, timeLInt T (fun r => ∑' k, ‖fn n k r (ω n)‖ₑ ^ 2) < ⊤ :=
    L.ae_box (Eventually.of_forall fun n => (hI n).square_integrable)
  -- second moments
  have hmom : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∀ t ≤ T, ∫⁻ ω, ‖Y n t ω‖ₑ ^ 2 ∂Pn n ≤ C := fun T => by
    refine ⟨1 + 4096 * (T * Ca T), fun n t ht => ?_⟩
    refine (lintegral_sq_le_of_four ((hY n).pt_le T ht)).trans ?_
    push_cast
    gcongr
    exact hCa T n
  have hmart : Martingale M (L.fil ℱn) P := by
    refine L.martingale (fun n => (hY n).mart) (K := fun t => (hmom t).choose)
      (fun t => Eventually.of_forall fun n => (hmom t).choose_spec n t le_rfl) fun t => ?_
    filter_upwards [hM] with ω h using h.2.tendsto t
  refine ⟨M, ⟨hf, hfin, ?_, ⟨hM.mono fun ω h => h.1, Locally.of_prop hmart⟩, fun k => ?_, ?_⟩, hmart, fun T => ?_, ?_⟩
  · -- the value at zero
    filter_upwards [hM, L.ae_box (Q := fun n ω => Y n 0 ω = 0) (Eventually.of_forall fun n => (hY n).zero)] with ω h1 h2
    exact tendsto_nhds_unique (h1.2.tendsto 0) (tendsto_const_nhds.congr' (h2.mono fun n hn => hn.symm))
  · -- the bracket with the Brownian motions
    refine ⟨?_, Locally.of_prop ?_⟩
    · filter_upwards [hM, hB, hfin] with ω h1 h2 h3
      exact (h1.1.mul (h2 k).1).sub (continuous_timeInt (meas_path (hfm k) ω)
        fun T => term_lt (g := fun k r => f k r ω) (h3 T))
    · have hCb : ∀ t : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt t (fun r => ‖fn n k r ω‖ₑ ^ 2) ∂Pn n ≤ C := fun t => by
        obtain ⟨C, hC⟩ := hK t
        refine ⟨t + C, fun n => (lintegral_mono fun ω => ?_).trans (first_of_second (hC n))⟩
        exact term_le (fun k r => fn n k r ω) k t
      choose Cb hCb using hCb
      refine L.martingale (fun n => cross_mart (hW n) (hI n) (hK' n) (hY n) (hYe n) k)
        (K := fun t => 2 * (4096 * (t * Ca t) + 4096 * (t * t)) + 2 * (t * Cb t))
        (fun t => Eventually.of_forall fun n => ?_) fun t => ?_
      · refine (cross_mom (hY n) (sq_brownian (hW n) k) (hfnm n k) (hCb t n)).trans ?_
        push_cast
        gcongr
        exact hCa t n
      · filter_upwards [hM, hB, hfin, hsqB, hconv] with ω h1 h2 h3 h4 h5
        refine ((h1.2.tendsto t).mul ((h2 k).2.tendsto t)).sub ?_
        refine (term_tendsto (gn := fun n k r => fn n k r (ω n)) (g := fun k r => f k r ω)
          (fun n k => meas_path (hfnm n k) _) (fun k => meas_path (hfm k) ω) (h4.mono fun n hn => hn t) (h3 t)
          (h5 t) k).congr' ?_
        filter_upwards [h4] with n hn
        exact (posInt_eq (meas_path (hfnm n k) _) (term_lt (g := fun k r => fn n k r (ω n)) (hn t))).symm
  · -- the bracket
    refine ⟨?_, Locally.of_prop ?_⟩
    · filter_upwards [hM, hfin] with ω h1 h3
      refine (h1.1.pow 2).sub (continuous_timeInt (meas_sum_real fun k => meas_path (hfm k) ω) fun T => ?_)
      refine (timeLInt_mono_fun fun r _ => ?_).trans_lt (h3 T)
      rw [enorm_eq_ofReal (tsum_nonneg fun k => sq_nonneg _)]
      exact ofReal_tsum_sq_le _
    · refine L.martingale (fun n => (hY n).sq) (K := fun t => (2 * 4096 + 2) * (t * Ca t))
        (fun t => Eventually.of_forall fun n => ?_) fun t => ?_
      · refine (sq_mom (hY n) t).trans ?_
        push_cast
        gcongr
        exact hCa t n
      · filter_upwards [hM, hfin, hsqB, hconv] with ω h1 h3 h4 h5
        exact ((h1.2.tendsto t).pow 2).sub (bracket_tendsto (gn := fun n k r => fn n k r (ω n))
          (g := fun k r => f k r ω) (fun n k => meas_path (hfnm n k) _) (fun k => meas_path (hfm k) ω)
          (h4.mono fun n hn => hn t) (h3 t) (h5 t))
  · obtain ⟨C, hC⟩ := hmom T
    refine ⟨C, fun t ht => (L.tendsto_integral (fun n => (hY n).measurable t)
      (Eventually.of_forall fun n => hC n t ht) (Y := M t) ?_).1⟩
    filter_upwards [hM] with ω h using h.2.tendsto t
  · filter_upwards [hM, hYeB] with ω h1 h2 using ⟨h1.1, h1.2.congr h2⟩

end NoFeller.Lim
