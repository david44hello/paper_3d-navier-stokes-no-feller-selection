-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Choice
public import NoFeller.LawsScheme.QuadB
public import NoFeller.LawsScheme.RhoB
public import NoFeller.LawsScheme.MomB
import Mathlib

@[expose] public section

/-!
# The errors tend to zero along the parameters
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ} [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (h : D.H)
  {Q : ℕ → Par ι} (hQ : SeqOk Φ h Q)

/-! ### Null sequences -/

theorem null_mul {x : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hx : Tendsto x atTop (𝓝 0)) (hc : c ≠ ⊤) : Tendsto (fun n => c * x n) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul hx (Or.inr hc) (a := c)
  rwa [mul_zero] at this

theorem null_ofReal {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) : Tendsto (fun n => ENNReal.ofReal (x n)) atTop (𝓝 0) := by
  have := (ENNReal.continuous_ofReal.tendsto 0).comp hx
  rwa [ENNReal.ofReal_zero] at this

theorem null_le {x y : ℕ → ℝ≥0∞} (hy : Tendsto y atTop (𝓝 0)) (hxy : ∀ n, x n ≤ y n) : Tendsto x atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun _ => zero_le) hxy

/-- Small means. -/
theorem small_of_mean_le {X : ℕ → Ω → ℝ≥0∞} {y : ℕ → ℝ≥0∞} (hy : Tendsto y atTop (𝓝 0)) (hm : ∀ n, AEMeasurable (X n) P)
    (hX : ∀ n, ∫⁻ ω, X n ω ∂P ≤ y n) : SmallInProb (fun _ => P) X := small_of_mean hm (null_le hy hX)

omit [Countable ι] in
include hQ in
theorem null_sqrt : Tendsto (fun n => ENNReal.ofReal √(Q n).τ) atTop (𝓝 0) :=
  null_le (hQ.step 0) fun n => by rw [mul_add, mul_one]; exact le_self_add

omit [Countable ι] in
include hQ in
theorem tau_le_sqrt (n : ℕ) : ((Q n).τ : ℝ≥0∞) ≤ ENNReal.ofReal √(Q n).τ := by
  have h1 : ((Q n).τ : ℝ) ≤ 1 := by exact_mod_cast (hQ.good n).le_one
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  nlinarith [(Q n).pos]

omit [Countable ι] in
include hQ in
theorem null_tau : Tendsto (fun n => ((Q n).τ : ℝ≥0∞)) atTop (𝓝 0) := null_le (null_sqrt Φ h hQ) (tau_le_sqrt Φ h hQ)

/-! ### The terms -/

include hW hQ

theorem small_ZZ (T : ℝ≥0) : SmallInProb (fun _ => P) fun n ω => rt (ZZ Φ (Q n) h W T ω) := by
  refine small_of_pow (k := 4) (by norm_num) ?_
  simp only [rt_pow]
  refine small_of_mean_le (null_mul (hQ.step T) (c := (T + 1 : ℝ≥0)) ENNReal.coe_ne_top)
    (fun n => (ZZ_mean hW Φ (hQ.good n) h T).1) fun n => (ZZ_mean hW Φ (hQ.good n) h T).2.trans ?_
  gcongr
  · exact tau_le_sqrt Φ h hQ n
  · exact le_add_self

theorem small_OS {w : D.H → D.H} {B : ℝ} (hw : Lin w B) (T : ℝ≥0) :
    SmallInProb (fun _ => P) fun n ω => rt (OS (aw Φ (Q n) h W w) (Q n) W T ω) := by
  refine small_of_pow (k := 4) (by norm_num) ?_
  simp only [rt_pow]
  have h1 := lt_top_C1 Φ h T
  refine small_of_mean_le (null_mul (null_tau Φ h hQ)
    (c := 2 ^ 16 * ((T + 1 : ℝ≥0) * (ENNReal.ofReal (2 * B ^ 2 * cA Φ) ^ 2 * C1 Φ h T))) (by finiteness))
    (fun n => (osc_bound hW Φ (hQ.good n) h hw T).2.1) fun n => (osc_bound hW Φ (hQ.good n) h hw T).2.2.trans (le_of_eq (by ring))

theorem small_sup {w : ℕ → D.H → D.H} {B : ℕ → ℝ} (hw : ∀ n, Lin (w n) (B n)) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hle : ∀ n z, ‖w n (vel (Q n) z)‖ ^ 2 ≤ ρ n * en2 (Q n) z) (T : ℝ≥0) :
    SmallInProb (fun _ => P) fun n ω => absSup (elN W (aw Φ (Q n) h W (w n)) (Q n).F (Q n).τ) (fun _ => T) ω := by
  refine small_of_pow (k := 4) (by norm_num) ?_
  have h1 := CY_lt Φ h T
  have h2 : Tendsto (fun n => ENNReal.ofReal (ρ n * cA Φ) ^ 2) atTop (𝓝 0) := by
    have h3 := null_ofReal (x := fun n => ρ n * cA Φ) (by simpa using hρ.mul_const (cA Φ))
    have h4 := ENNReal.Tendsto.pow (n := 2) h3
    simpa using h4
  refine small_of_mean_le (null_mul h2 (c := 2 ^ 16 * ((T + 3 : ℝ≥0) ^ 2 * CY Φ h T)) (by finiteness))
    (fun n => (small_noise hW Φ (hQ.good n) h (hw n) (hle n) T).1.pow_const 4)
    fun n => (small_noise hW Φ (hQ.good n) h (hw n) (hle n) T).2.trans (le_of_eq (by ring))

theorem small_VV {c : ℝ} (hc : 0 ≤ c) (T : ℝ≥0) :
    SmallInProb (fun _ => P) fun n ω => ENNReal.ofReal (c * (bump (Q n).n).rOut) * VV Φ (Q n) h W T ω := by
  have h1 := lt_top_C1 Φ h T
  have h2 : Tendsto (fun n => ENNReal.ofReal (c * (bump (Q n).n).rOut)) atTop (𝓝 0) := by
    refine null_ofReal ?_
    simp only [hQ.level]
    simpa using tendsto_bump.const_mul c
  refine small_of_mean_le (null_mul h2 (c := (T + 1 : ℝ≥0) * (1 + C1 Φ h T)) (by finiteness))
    (fun n => (VV_mean hW Φ (hQ.good n) h T).1.const_mul _) fun n => ?_
  rw [lintegral_const_mul' _ _ (by finiteness), mul_comm]
  gcongr
  exact (VV_mean hW Φ (hQ.good n) h T).2

theorem small_XX (T : ℝ≥0) : SmallInProb (fun _ => P) fun n ω => XX Φ (Q n) h W T ω := by
  have h1 := CJ_lt Φ h T
  have h2 := null_mul (hQ.step T) (c := (T + 1 : ℝ≥0) * 5) (by finiteness)
  have h3 := null_mul (null_sqrt Φ h hQ) (c := (T + 1 : ℝ≥0) * (2 * CJ Φ h T)) (by finiteness)
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine small_of_mean_le h4 (fun n => (XX_mean hW Φ (hQ.good n) h T).1) fun n => (XX_mean hW Φ (hQ.good n) h T).2.trans ?_
  calc _ = (T + 1 : ℝ≥0) * 5 * (ENNReal.ofReal √(Q n).τ * KK Φ (Q n) h T)
        + (T + 1 : ℝ≥0) * (2 * CJ Φ h T) * ENNReal.ofReal √(Q n).τ := by ring
    _ ≤ _ := by gcongr; exact le_add_self

theorem small_MQ {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) (T : ℝ≥0) :
    SmallInProb (fun _ => P) fun n ω => MQ hχ Φ (Q n) h W T ω := by
  intro δ hδ
  rcases eq_or_ne δ ⊤ with h0 | h0
  · simp [h0]
  have h1 := CQ_lt hχ Φ h T
  have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' h0
  have h2 : ENNReal.ofReal (δ.toReal ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine null_le (null_mul (null_tau Φ h hQ) (c := (T + 1 : ℝ≥0) * CQ hχ Φ h T * (ENNReal.ofReal (δ.toReal ^ 2))⁻¹)
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.2 h2))) fun n => (MQ_prob hχ hW Φ (hQ.good n) h T hδ h0).trans ?_
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

/-! ### The two errors -/

omit [Countable ι] [IsProbabilityMeasure P] hW in
theorem small_start {c : ℝ} : SmallInProb (fun _ : ℕ => P) fun n _ => ENNReal.ofReal (c * ‖vel (Q n) (mollH D (Q n).n h) - h‖) :=
  small_det (null_ofReal (by simpa using hQ.start.const_mul c))

theorem small_eEq {φ : E3 → E3} (hφ : D.IsSolTest φ) (T : ℝ≥0) :
    SmallInProb (fun _ => P) fun n => eEq Φ (Q n) h W φ T := by
  refine small_mono (Eventually.of_forall fun n => eEq_le hW Φ (hQ.good n) h hφ T) ?_
  refine small_add (small_start Φ h hQ) (small_add ?_ (small_add
    (small_const_mul ENNReal.ofReal_ne_top (small_ZZ hW Φ h hQ T)) (small_OS hW Φ h hQ (lin_const (tf hφ.1)) T)))
  refine small_sup hW Φ h hQ (w := fun n _ => mollH D (Q n).n (tf hφ.1) - tf hφ.1) (fun n => lin_const _)
    (ρ := fun n => ‖mollH D (Q n).n (tf hφ.1) - tf hφ.1‖ ^ 2) ?_ (fun n z => moll_tf_le (Q n) (tf hφ.1) z) T
  simp only [hQ.level]
  simpa using (tendsto_mollH (tf hφ.1)).pow 2

theorem small_eEn {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) (T : ℝ≥0) :
    SmallInProb (fun _ => P) fun n => eEn Φ (Q n) h W χ T := by
  refine small_mono (Eventually.of_forall fun n => eEn_le hχ hW Φ (hQ.good n) h T) ?_
  have two : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  refine small_add (small_start Φ h hQ) (small_add (small_const_mul two ?_) (small_add
    (small_const_mul ENNReal.ofReal_ne_top (small_ZZ hW Φ h hQ T)) (small_add
      (small_const_mul two (small_OS hW Φ h hQ (lin_wX hχ) T)) (small_add (small_const_mul two (small_MQ hW Φ h hQ hχ T))
        (small_add (small_VV hW Φ h hQ (mul_nonneg (cX'_nonneg hχ) (cA_nonneg Φ)) T)
          (small_const_mul ENNReal.ofReal_ne_top (small_XX hW Φ h hQ T)))))))
  refine small_sup hW Φ h hQ (w := fun n u => mollH D (Q n).n (wX hχ u) - wX hχ u) (fun n => lin_moll_wX hχ _)
    (ρ := fun n => (bump (Q n).n).rOut ^ 2 * cW hχ) ?_ (fun n z => moll_wX_le hχ (Q n) z) T
  simp only [hQ.level]
  simpa using (tendsto_bump.pow 2).mul_const (cW hχ)

/-- The advecting velocity is close to the velocity. -/
theorem small_adH (T : ℝ≥0) : SmallInProb (fun _ => P) fun n ω =>
    timeLInt T fun r => ‖adH (Q n) (UU Φ (Q n) h W r ω) - UU Φ (Q n) h W r ω‖ₑ ^ 2 := by
  have h1 := CY_lt Φ h T
  have hm : ∀ n, AEMeasurable (YY Φ (Q n) h W T) P := fun n => (YY_moment hW Φ (hQ.good n) h T).1
  have hY : ∀ n, ∫⁻ ω, YY Φ (Q n) h W T ω ∂P ≤ 1 + CY Φ h T := fun n => by
    simpa using mean_one (p := 1) (by norm_num) (YY_moment hW Φ (hQ.good n) h T).2
  refine small_of_events (fun n => {ω | ENNReal.ofReal ((Q n).m ^ 2) < YY Φ (Q n) h W T ω}) ?_
    (Eventually.of_forall fun n => (close_adH hW Φ (hQ.good n) h T).mono fun ω hω hn => hω (not_lt.1 hn)) ?_
  · -- the cut-off is seldom active
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) ^ 2)) atTop (𝓝 ⊤) := by
      refine ENNReal.tendsto_ofReal_atTop.comp ?_
      exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := ENNReal.Tendsto.const_div h2 (a := 1 + CY Φ h T) (Or.inr (by finiteness))
    rw [ENNReal.div_top] at h3
    refine null_le h3 fun n => ?_
    have h4 : ENNReal.ofReal (((n : ℝ) + 1) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [hQ.cut]
    have h5 : ({ω | ENNReal.ofReal (((n : ℝ) + 1) ^ 2) < YY Φ (Q n) h W T ω} : Set Ω)
        ⊆ {ω | ENNReal.ofReal (((n : ℝ) + 1) ^ 2) ≤ YY Φ (Q n) h W T ω} := setOf_subset_setOf.2 fun ω hω => hω.le
    refine (measure_mono h5).trans ((meas_ge_le_lintegral_div (hm n) h4 ENNReal.ofReal_ne_top).trans ?_)
    exact ENNReal.div_le_div_right (hY n) _
  · have h2 : Tendsto (fun n => ENNReal.ofReal ((bump (Q n).n).rOut ^ 2)) atTop (𝓝 0) := by
      refine null_ofReal ?_
      simp only [hQ.level]
      simpa using tendsto_bump.pow 2
    refine small_of_mean_le (null_mul h2 (c := (T + 3 : ℝ≥0) * (1 + CY Φ h T)) (by finiteness))
      (fun n => ((hm n).const_mul _).const_mul _) fun n => ?_
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness), mul_comm]
    gcongr
    exact hY n

/-! ### The sequence -/

/-- **The scheme is a sequence of approximate solutions.** -/
theorem scheme_isApproxSeq : IsApproxSeq Φ h fun n => scheme hW Φ (Q n) (hQ.good n) h where
  data := tendsto_const_nhds
  directions := fun k => (hQ.dirs k).mono fun n hn => Finset.mem_coe.2 hn
  moment_u := fun T => by
    have hm : ∀ n, AEMeasurable (YY Φ (Q n) h W T) P := fun n => (YY_moment hW Φ (hQ.good n) h T).1
    refine ⟨(CY Φ h T).toNNReal, fun n => (hm n).mk _, fun n => ⟨(hm n).measurable_mk, ?_, ?_⟩⟩
    · change ∀ᵐ ω ∂P, ∀ t ≤ T, ‖UU Φ (Q n) h W t ω‖ₑ ≤ (hm n).mk _ ω
      filter_upwards [UU_le hW Φ (hQ.good n) h T, (hm n).ae_eq_mk] with ω h1 h2 t ht
      rw [← h2]; exact h1 t ht
    · change ∫⁻ ω, (hm n).mk _ ω ^ 4 ∂P ≤ _
      rw [ENNReal.coe_toNNReal (CY_lt Φ h T).ne]
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (YY_moment hW Φ (hQ.good n) h T).2
      filter_upwards [(hm n).ae_eq_mk] with ω h2
      rw [← h2]
  moment_grad := fun T => by
    have h1 := CY_lt Φ h T
    have h2 : ((T + 3 : ℝ≥0) : ℝ≥0∞) ^ 2 * (1 + CY Φ h T) ≠ ⊤ := by finiteness
    refine ⟨(((T + 3 : ℝ≥0) : ℝ≥0∞) ^ 2 * (1 + CY Φ h T)).toNNReal, fun n => ?_⟩
    change ∫⁻ ω, (timeLInt T fun r => D.dissip (UU Φ (Q n) h W r ω)) ^ 2 ∂P ≤ _
    rw [ENNReal.coe_toNNReal h2]
    calc _ ≤ ∫⁻ ω, ((T + 3 : ℝ≥0) : ℝ≥0∞) ^ 2 * YY Φ (Q n) h W T ω ^ 2 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [dissip_le hW Φ (hQ.good n) h T] with ω hω
          rw [← mul_pow]; exact pow_le_pow_left₀ zero_le hω 2
      _ = _ := lintegral_const_mul' _ _ (by finiteness)
      _ ≤ _ := by gcongr; exact mean_one (by norm_num) (YY_moment hW Φ (hQ.good n) h T).2
  moment_v := fun T => by
    have h1 := lt_top_C1 Φ h T
    have h2 : ENNReal.ofReal (1 + ‖h‖ ^ 2) ^ 4 + C1 Φ h T ≠ ⊤ := by finiteness
    refine ⟨(ENNReal.ofReal (1 + ‖h‖ ^ 2) ^ 4 + C1 Φ h T).toNNReal, fun n t ht => ?_⟩
    rw [ENNReal.coe_toNNReal h2]
    exact UU_eight hW Φ (hQ.good n) h ht
  close_v := fun T => by
    change SmallInProb (fun _ => P) fun n ω => timeLInt T fun r => ‖UU Φ (Q n) h W r ω - UU Φ (Q n) h W r ω‖ₑ ^ 2
    have e : ∀ u : D.H, ‖u - u‖ₑ ^ 2 = 0 := fun u => by
      rw [sub_self, ← ofReal_norm_eq_enorm, norm_zero, ENNReal.ofReal_zero]; norm_num
    simp only [e, timeLInt, lintegral_zero]
    exact small_det tendsto_const_nhds
  close_b := fun T => small_adH hW Φ h hQ T
  small_eq := fun φ hφ T => small_eEq hW Φ h hQ hφ T
  small_en := fun χ hχ T => small_eEn hW Φ h hQ hχ T

end NoFeller.Sch
