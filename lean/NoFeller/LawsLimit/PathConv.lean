-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Coef
public import NoFeller.Stopped.BBoundSob

@[expose] public section

/-!
# Convergence of the terms of the equation and of the energy inequality along one path
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {ι : Type}

/-- The convergence of the velocities along one path. -/
structure PConv (l : Filter ℕ) (un vn bn : ℕ → ℝ≥0 → D.H) (u : ℝ≥0 → D.H) : Prop where
  mun : ∀ n, Measurable (un n)
  mvn : ∀ n, Measurable (vn n)
  mbn : ∀ n, Measurable (bn n)
  mu : Measurable u
  bdd : ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ᶠ n in l, (∀ t ≤ T, ‖un n t‖ₑ ≤ M) ∧ timeLInt T (fun r => D.dissip (un n r)) ≤ M
  b_le : ∀ᶠ n in l, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖bn n r.toNNReal‖ₑ ≤ ‖un n r.toNNReal‖ₑ ∧
    D.dissip (bn n r.toNNReal) ≤ D.dissip (un n r.toNNReal)
  ubdd : ∀ T : ℝ≥0, ∃ M : ℝ≥0, (∀ t ≤ T, ‖u t‖ₑ ≤ M) ∧ timeLInt T (fun r => D.dissip (u r)) ≤ M
  cu : ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖un n r - u r‖ₑ ^ 2) l (𝓝 0)
  cv : ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖vn n r - un n r‖ₑ ^ 2) l (𝓝 0)
  cb : ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖bn n r - un n r‖ₑ ^ 2) l (𝓝 0)

variable {l : Filter ℕ} {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H}

/-- From the square to the first power. -/
theorem first_of_sq {T : ℝ≥0} {d : ℕ → ℝ≥0 → ℝ≥0∞} (hd : ∀ n, Measurable (d n))
    (h : Tendsto (fun n => timeLInt T fun r => d n r ^ 2) l (𝓝 0)) :
    Tendsto (fun n => timeLInt T (d n)) l (𝓝 0) :=
  tendsto_zero_of_le (tendsto_sqrt_zero (tendsto_const_mul_zero h (c := T) ENNReal.coe_ne_top))
    (Eventually.of_forall fun n => le_sqrt_of_sq_le (timeLInt_sq_le T (hd n)))

/-- The triangle inequality for squares. -/
theorem sq_triangle {T : ℝ≥0} {an cn : ℕ → ℝ≥0 → D.H} {w : ℝ≥0 → D.H} (ha : ∀ n, Measurable (an n))
    (hc : ∀ n, Measurable (cn n)) (h1 : Tendsto (fun n => timeLInt T fun r => ‖cn n r - an n r‖ₑ ^ 2) l (𝓝 0))
    (h2 : Tendsto (fun n => timeLInt T fun r => ‖an n r - w r‖ₑ ^ 2) l (𝓝 0)) :
    Tendsto (fun n => timeLInt T fun r => ‖cn n r - w r‖ₑ ^ 2) l (𝓝 0) := by
  refine tendsto_zero_of_le (tendsto_add_zero (tendsto_const_mul_zero h1 (c := 2) (by norm_num))
    (tendsto_const_mul_zero h2 (c := 2) (by norm_num))) (Eventually.of_forall fun n => ?_)
  rw [← timeLInt_const_mul (by norm_num), ← timeLInt_const_mul (by norm_num), ← timeLInt_add_fun]
  · refine timeLInt_mono_fun fun r _ => ?_
    have := enorm_add_sq_le (cn n r - an n r) (an n r - w r)
    rwa [sub_add_sub_cancel] at this
  · exact (((hc n).sub (ha n)).enorm.pow_const 2).const_mul _

theorem PConv.cv' (h : PConv l un vn bn u) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖vn n r - u r‖ₑ ^ 2) l (𝓝 0) :=
  sq_triangle h.mun h.mvn (h.cv T) (h.cu T)

theorem PConv.cb' (h : PConv l un vn bn u) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖bn n r - u r‖ₑ ^ 2) l (𝓝 0) :=
  sq_triangle h.mun h.mbn (h.cb T) (h.cu T)

theorem PConv.cu1 (h : PConv l un vn bn u) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖un n r - u r‖ₑ) l (𝓝 0) :=
  first_of_sq (d := fun n r => ‖un n r - u r‖ₑ) (fun n => ((h.mun n).sub h.mu).enorm) (h.cu T)

theorem PConv.cb1 (h : PConv l un vn bn u) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖bn n r - u r‖ₑ) l (𝓝 0) :=
  first_of_sq (d := fun n r => ‖bn n r - u r‖ₑ) (fun n => ((h.mbn n).sub h.mu).enorm) (h.cb' T)

/-- One bound for everything on `[0, T]`. -/
theorem PConv.bound (h : PConv l un vn bn u) (T : ℝ≥0) : ∃ M : ℝ≥0,
    ((∀ t ≤ T, ‖u t‖ₑ ≤ M) ∧ timeLInt T (fun r => D.dissip (u r)) ≤ M) ∧
    ∀ᶠ n in l, (∀ t ≤ T, ‖un n t‖ₑ ≤ M) ∧ timeLInt T (fun r => D.dissip (un n r)) ≤ M := by
  obtain ⟨M₁, h1⟩ := h.bdd T
  obtain ⟨M₂, h2, h3⟩ := h.ubdd T
  refine ⟨max M₁ M₂, ⟨fun t ht => (h2 t ht).trans (by exact_mod_cast le_max_right _ _),
    h3.trans (by exact_mod_cast le_max_right _ _)⟩, h1.mono fun n hn =>
    ⟨fun t ht => (hn.1 t ht).trans (by exact_mod_cast le_max_left _ _),
      hn.2.trans (by exact_mod_cast le_max_left _ _)⟩⟩

theorem int_q1_le {T M : ℝ≥0} {w : ℝ≥0 → D.H} (h1 : ∀ t ≤ T, ‖w t‖ₑ ≤ M)
    (h2 : timeLInt T (fun r => D.dissip (w r)) ≤ M) (hw : Measurable w) :
    timeLInt T (fun r => q1 D (w r)) ≤ (M : ℝ≥0∞) ^ 2 * T + M := by
  unfold q1
  rw [timeLInt_add_fun (hw.enorm.pow_const 2)]
  refine add_le_add ?_ h2
  rw [← timeLInt_const]
  exact timeLInt_mono_fun fun r hr => pow_le_pow_left₀ zero_le' (h1 r hr) 2

theorem ae_fin {T : ℝ≥0} {w : ℝ≥0 → D.H} (hw : Measurable w) {M : ℝ≥0}
    (h : timeLInt T (fun r => D.dissip (w r)) ≤ M) :
    ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) T)), D.dissip (w r.toNNReal) < ⊤ :=
  ae_lt_top ((measurable_dissip D).comp (hw.comp measurable_real_toNNReal)) (h.trans_lt ENNReal.coe_lt_top).ne

/-- **Convergence of the fluxes.** -/
theorem PConv.flux (h : PConv l un vn bn u) {χ : E3 → ℝ} {c : ℝ≥0} (hχ : WD χ c) {pn : ℕ → ℝ≥0 → E3 → ℝ}
    {p : ℝ≥0 → E3 → ℝ} (hpn : ∀ᶠ n in l, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      D.IsPressure₂ (un n r.toNNReal) (bn n r.toNNReal) (pn n r.toNNReal))
    (hp : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal)) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r) - D.fluxOn χ (u r) (p r)‖ₑ)
      l (𝓝 0) := by
  obtain ⟨M, ⟨hu1, hu2⟩, hn⟩ := h.bound T
  obtain ⟨C, hC⟩ := flux_close D M
  set Q : ℝ≥0∞ := (M : ℝ≥0∞) ^ 2 * T + M with hQ
  refine tendsto_zero_of_small (B := c * (C * (T + (Q + Q + Q)))) (by finiteness) fun t ht => ?_
  obtain ⟨K, hK⟩ := hC t ht
  refine ⟨fun n => c * K * ((timeLInt T fun r => ‖un n r - u r‖ₑ) + timeLInt T fun r => ‖bn n r - u r‖ₑ),
    tendsto_const_mul_zero (tendsto_add_zero (h.cu1 T) (h.cb1 T)) (by finiteness), ?_⟩
  filter_upwards [hn, h.b_le, hpn] with n h1 h2 h3
  have m1 := h.mun n
  have m2 := h.mbn n
  have m3 := h.mu
  have mq1 : Measurable fun r => q1 D (un n r) := (measurable_q1 D).comp m1
  have mq2 : Measurable fun r => q1 D (bn n r) := (measurable_q1 D).comp m2
  have mq3 : Measurable fun r => q1 D (u r) := (measurable_q1 D).comp m3
  have mq12 : Measurable fun r => q1 D (un n r) + q1 D (bn n r) := mq1.add mq2
  have ms : Measurable fun r => q1 D (un n r) + q1 D (bn n r) + q1 D (u r) := mq12.add mq3
  have md : Measurable fun r => ‖un n r - u r‖ₑ := (m1.sub m3).enorm
  have mA : Measurable fun r => c * t * C * (1 + (q1 D (un n r) + q1 D (bn n r) + q1 D (u r))) :=
    (measurable_const.add ms).const_mul _
  calc timeLInt T (fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r) - D.fluxOn χ (u r) (p r)‖ₑ)
      ≤ timeLInt T fun r => c * t * C * (1 + (q1 D (un n r) + q1 D (bn n r) + q1 D (u r)))
          + c * K * (‖un n r - u r‖ₑ + ‖bn n r - u r‖ₑ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_fin m1 h1.2, ae_fin m3 hu2, ae_Icc_of_ae (p := fun r =>
          ‖bn n r‖ₑ ≤ ‖un n r‖ₑ ∧ D.dissip (bn n r) ≤ D.dissip (un n r)) h2, ae_Icc_of_ae (p := fun r =>
          D.IsPressure₂ (un n r) (bn n r) (pn n r)) h3, ae_Icc_of_ae (p := fun r => D.IsPressure (u r) (p r)) hp]
          with r r1 r2 r3 r4 r5 r6
        have hr := toNN_le r1
        refine (hK hχ (h1.1 _ hr) (r4.1.trans (h1.1 _ hr)) (hu1 _ hr) r2 (r4.2.trans_lt r2) r3 r5 r6).trans
          (le_of_eq ?_)
        ring
    _ = c * t * C * (T + (timeLInt T (fun r => q1 D (un n r)) + timeLInt T (fun r => q1 D (bn n r))
          + timeLInt T fun r => q1 D (u r)))
          + c * K * ((timeLInt T fun r => ‖un n r - u r‖ₑ) + timeLInt T fun r => ‖bn n r - u r‖ₑ) := by
        rw [timeLInt_add_fun mA, timeLInt_const_mul (by finiteness), timeLInt_const_mul (by finiteness),
          timeLInt_add_fun measurable_const, timeLInt_const, one_mul, timeLInt_add_fun mq12,
          timeLInt_add_fun mq1, timeLInt_add_fun md]
    _ ≤ c * t * C * (T + (Q + Q + Q))
          + c * K * ((timeLInt T fun r => ‖un n r - u r‖ₑ) + timeLInt T fun r => ‖bn n r - u r‖ₑ) := by
        have q1' := int_q1_le h1.1 h1.2 m1
        have q3' := int_q1_le hu1 hu2 m3
        have q2' : timeLInt T (fun r => q1 D (bn n r)) ≤ Q := by
          refine le_trans (timeLInt_mono_ae ?_) q1'
          filter_upwards [h2] with r hr
          unfold q1
          exact add_le_add (pow_le_pow_left₀ zero_le' hr.1 2) hr.2
        gcongr
    _ = _ := by ring

/-- **Convergence of the drifts.** -/
theorem PConv.drift (h : PConv l un vn bn u) {φ : E3 → E3} (hφ : D.IsTest φ) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖D.drift₂ (un n r) (bn n r) φ - D.drift (u r) φ‖ₑ) l (𝓝 0) := by
  obtain ⟨M, ⟨hu1, hu2⟩, hn⟩ := h.bound T
  obtain ⟨C, hC⟩ := drift_bounds hφ
  refine tendsto_zero_of_le (tendsto_const_mul_zero (tendsto_add_zero (h.cu1 T) (h.cb1 T))
    (c := C * (1 + M)) (by finiteness)) ?_
  filter_upwards [hn, h.b_le] with n h1 h2
  have md : Measurable fun r => ‖un n r - u r‖ₑ := ((h.mun n).sub h.mu).enorm
  rw [← timeLInt_add_fun md, ← timeLInt_const_mul (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_Icc_of_ae (p := fun r =>
          ‖bn n r‖ₑ ≤ ‖un n r‖ₑ ∧ D.dissip (bn n r) ≤ D.dissip (un n r)) h2] with r r1 r4
  have hr := toNN_le r1
  refine (hC (un n r.toNNReal) (bn n r.toNNReal) (u r.toNNReal)).2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  calc _ ≤ ‖un n r.toNNReal - u r.toNNReal‖ₑ * (1 + M) + M * ‖bn n r.toNNReal - u r.toNNReal‖ₑ := by
        gcongr
        · exact r4.1.trans (h1.1 _ hr)
        · exact hu1 _ hr
    _ ≤ ‖un n r.toNNReal - u r.toNNReal‖ₑ * (1 + M) + (1 + M) * ‖bn n r.toNNReal - u r.toNNReal‖ₑ := by
        gcongr; exact le_add_self
    _ = _ := by ring

/-! ### The coefficient -/

theorem G_sub_le (Φ : Diffusion D ι) : ∃ L : ℝ≥0, ∀ v w : D.H, ‖Φ.G v - Φ.G w‖ₑ ≤ L * ‖v - w‖ₑ := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  refine ⟨L, fun v w => ?_⟩
  rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub]; exact hL v w

theorem G_sq_le (Φ : Diffusion D ι) : ∃ B : ℝ≥0, ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ B * (1 + ‖v‖ₑ ^ 2) := by
  obtain ⟨L, hL⟩ := G_sub_le Φ
  refine ⟨2 * ‖Φ.G 0‖₊ ^ 2 + 2 * L ^ 2, fun v => ?_⟩
  have h1 := hL v 0
  rw [sub_zero] at h1
  have h2 := enorm_add_sq_le (Φ.G v - Φ.G 0) (Φ.G 0)
  rw [sub_add_cancel] at h2
  refine h2.trans ?_
  push_cast
  calc 2 * ‖Φ.G v - Φ.G 0‖ₑ ^ 2 + 2 * ‖Φ.G 0‖ₑ ^ 2 ≤ 2 * (L * ‖v‖ₑ) ^ 2 + 2 * ‖Φ.G 0‖ₑ ^ 2 := by gcongr
    _ ≤ (2 * (L * ‖v‖ₑ) ^ 2 + 2 * ‖Φ.G 0‖ₑ ^ 2) + (2 * ‖Φ.G 0‖ₑ ^ 2 * ‖v‖ₑ ^ 2 + 2 * L ^ 2) := le_self_add
    _ = (2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * L ^ 2) * (1 + ‖v‖ₑ ^ 2) := by ring

theorem continuous_G (Φ : Diffusion D ι) : Continuous Φ.G := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  exact hL.continuous

theorem continuous_Gk (Φ : Diffusion D ι) (k : ι) : Continuous fun v => Φ.G v k := by
  have h1 : LipschitzWith 1 fun g : lp (fun _ : ι => D.H) 2 => g k := LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm (by norm_num) (f - g) k
  exact h1.continuous.comp (continuous_G Φ)

variable [Countable ι]

theorem measurable_tail (Φ : Diffusion D ι) (F : Set ι) : Measurable fun v : D.H => tailG F (Φ.G v) := by
  refine Measurable.ennreal_tsum fun k => ?_
  by_cases hk : k ∈ Fᶜ
  · simp only [indicator_of_mem hk]; exact (continuous_Gk Φ k).measurable.enorm.pow_const 2
  · simp only [indicator_of_notMem hk]; exact measurable_const

theorem measurable_normG (Φ : Diffusion D ι) : Measurable fun v : D.H => ‖Φ.G v‖ₑ ^ 2 :=
  ((continuous_G Φ).enorm.measurable).pow_const 2

/-- The noise directions outside `F n` do not matter in the limit. -/
theorem tail_path (Φ : Diffusion D ι) (hl : l ≤ atTop) {F : ℕ → Set ι} (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n)
    (hu : Measurable u) {T M : ℝ≥0} (hM : ∀ t ≤ T, ‖u t‖ₑ ≤ M) :
    Tendsto (fun n => timeLInt T fun r => tailG (F n) (Φ.G (u r))) l (𝓝 0) := by
  obtain ⟨B, hB⟩ := G_sq_le Φ
  refine Tendsto.mono_left ?_ hl
  have h2 : ∫⁻ _ in Icc (0 : ℝ) T, (0 : ℝ≥0∞) = 0 := by simp
  rw [← h2]
  unfold timeLInt
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (B * (1 + (M : ℝ≥0∞) ^ 2))) (fun n => ?_)
    (fun n => ?_) ?_ (Eventually.of_forall fun r => tailG_tendsto hF _)
  · exact ((measurable_tail Φ (F n)).comp (hu.comp measurable_real_toNNReal)).aemeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun r hr => (tailG_le _ _).trans ((hB _).trans ?_)
    exact mul_le_mul_right (add_le_add le_rfl (pow_le_pow_left₀ zero_le' (hM _ (toNN_le hr)) 2)) _
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]; finiteness

/-- **Convergence of the Itô corrections.** -/
theorem PConv.corr (h : PConv l un vn bn u) (hl : l ≤ atTop) (Φ : Diffusion D ι) {F : ℕ → Set ι}
    (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n) {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖gsum (F n) χ (Φ.G (vn n r)) - gsum univ χ (Φ.G (u r))‖ₑ) l (𝓝 0) := by
  obtain ⟨M, ⟨hu1, -⟩, -⟩ := h.bound T
  obtain ⟨L, hL⟩ := G_sub_le Φ
  obtain ⟨B, hB⟩ := G_sq_le Φ
  refine tendsto_zero_of_small (B := c * (B * (1 + (M : ℝ≥0∞) ^ 2) * T)) (by finiteness) fun η hη => ?_
  have hη' : (0 : ℝ) < η := hη
  refine ⟨fun n => c * (ENNReal.ofReal (1 + 1 / η) * (L : ℝ≥0∞) ^ 2) * (timeLInt T fun r => ‖vn n r - u r‖ₑ ^ 2)
    + c * timeLInt T fun r => tailG (F n) (Φ.G (u r)), tendsto_add_zero (tendsto_const_mul_zero (h.cv' T)
      (by finiteness)) (tendsto_const_mul_zero (tail_path Φ hl hF h.mu hu1) (by finiteness)),
    Eventually.of_forall fun n => ?_⟩
  have m1 : Measurable fun r => c * (ENNReal.ofReal (1 + 1 / η) * (L : ℝ≥0∞) ^ 2) * ‖vn n r - u r‖ₑ ^ 2 :=
    (((h.mvn n).sub h.mu).enorm.pow_const 2).const_mul _
  calc _ ≤ timeLInt T (fun r => η * (c * (B * (1 + (M : ℝ≥0∞) ^ 2)))
        + (c * (ENNReal.ofReal (1 + 1 / η) * (L : ℝ≥0∞) ^ 2) * ‖vn n r - u r‖ₑ ^ 2 + c * tailG (F n) (Φ.G (u r)))) := by
        refine timeLInt_mono_fun fun r hr => (gsum_sub_le hχ (F n) hη' _ _).trans ?_
        calc _ ≤ c * (ENNReal.ofReal η * (B * (1 + (M : ℝ≥0∞) ^ 2)) + ENNReal.ofReal (1 + 1 / η)
                * (L * ‖vn n r - u r‖ₑ) ^ 2) + c * tailG (F n) (Φ.G (u r)) := by
              gcongr
              · refine (hB _).trans ?_
                gcongr; exact hu1 r hr
              · exact hL _ _
          _ = _ := by rw [ENNReal.ofReal_coe_nnreal]; ring
    _ = _ := by
        rw [timeLInt_add_fun measurable_const, timeLInt_const, timeLInt_add_fun m1, timeLInt_const_mul (by finiteness),
          timeLInt_const_mul (by finiteness)]
        ring

/-- **Convergence of the noise integrands of the equation.** -/
theorem PConv.noise (h : PConv l un vn bn u) (hl : l ≤ atTop) (Φ : Diffusion D ι) {F : ℕ → Set ι}
    (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n) (κ : D.H) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ∑' k, ‖(F n).indicator (fun k => (inner ℝ (Φ.G (vn n r) k) κ : ℝ)) k
      - inner ℝ (Φ.G (u r) k) κ‖ₑ ^ 2) l (𝓝 0) := by
  obtain ⟨M, ⟨hu1, -⟩, -⟩ := h.bound T
  obtain ⟨L, hL⟩ := G_sub_le Φ
  refine tendsto_zero_of_le (tendsto_add_zero (tendsto_const_mul_zero (h.cv' T)
    (c := 2 * (‖κ‖ₑ ^ 2 * (L : ℝ≥0∞) ^ 2)) (by finiteness)) (tendsto_const_mul_zero (tail_path Φ hl hF h.mu hu1)
      (c := ‖κ‖ₑ ^ 2) (by finiteness))) (Eventually.of_forall fun n => ?_)
  have m1 : Measurable fun r => 2 * (‖κ‖ₑ ^ 2 * (L : ℝ≥0∞) ^ 2) * ‖vn n r - u r‖ₑ ^ 2 :=
    (((h.mvn n).sub h.mu).enorm.pow_const 2).const_mul _
  rw [← timeLInt_const_mul (by finiteness), ← timeLInt_const_mul (by finiteness), ← timeLInt_add_fun m1]
  refine timeLInt_mono_fun fun r _ => (fun_sub_le (F n) _ _ κ κ).trans ?_
  calc _ ≤ 2 * (‖κ‖ₑ ^ 2 * (L * ‖vn n r - u r‖ₑ) ^ 2) + ‖κ‖ₑ ^ 2 * tailG (F n) (Φ.G (u r)) := by
        have e0 : ‖(0 : D.H)‖ₑ = 0 := by rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
        rw [sub_self, e0, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero]
        gcongr; exact hL _ _
    _ = _ := by ring

theorem pow_four_le {t : ℝ≥0} (ht : 0 < t) (x : ℝ≥0∞) :
    x ^ 4 ≤ t * x ^ 8 + ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) * x ^ 2 := by
  have ti : (t : ℝ≥0∞) * ((t⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, mul_inv_cancel₀ ht.ne', ENNReal.coe_one]
  rcases le_total (x ^ 2) (((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞)) with h | h
  · refine le_trans ?_ le_add_self
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ le_self_add
    have h1 : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ x ^ 4 := by
      calc ((t⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) := by push_cast; exact le_add_self
        _ = 1 * ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) := (one_mul _).symm
        _ ≤ ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) * ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) := by gcongr; push_cast; exact le_self_add
        _ ≤ x ^ 2 * x ^ 2 := by gcongr
        _ = x ^ 4 := by ring
    calc x ^ 4 = (t * ((t⁻¹ : ℝ≥0) : ℝ≥0∞)) * x ^ 4 := by rw [ti, one_mul]
      _ ≤ (t * x ^ 4) * x ^ 4 := by gcongr
      _ = _ := by ring

theorem pow_eight_add (x y : ℝ≥0∞) : (x + y) ^ 8 ≤ 128 * (x ^ 8 + y ^ 8) := by
  have h : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => sob_sq_add x y
  calc (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((2 * (x ^ 2 + y ^ 2)) ^ 2) ^ 2 := by gcongr; exact h _ _
    _ = 16 * ((x ^ 2 + y ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ 16 * (2 * ((x ^ 2) ^ 2 + (y ^ 2) ^ 2)) ^ 2 := by gcongr; exact h _ _
    _ = 64 * ((x ^ 2) ^ 2 + (y ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ 64 * (2 * (((x ^ 2) ^ 2) ^ 2 + ((y ^ 2) ^ 2) ^ 2)) := by gcongr; exact h _ _
    _ = _ := by ring

/-- Convergence in `L⁴` of time, from a bound in `L⁸`. -/
theorem PConv.cv4 (h : PConv l un vn bn u) {T : ℝ≥0} {N : ℝ≥0}
    (h8 : ∀ᶠ n in l, timeLInt T (fun r => ‖vn n r‖ₑ ^ 8) ≤ N) :
    Tendsto (fun n => timeLInt T fun r => ‖vn n r - u r‖ₑ ^ 4) l (𝓝 0) := by
  obtain ⟨M, ⟨hu1, -⟩, -⟩ := h.bound T
  refine tendsto_zero_of_small (B := 128 * (N + (M : ℝ≥0∞) ^ 8 * T)) (by finiteness) fun t ht => ?_
  refine ⟨_, tendsto_const_mul_zero (h.cv' T) (c := ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞)) (by finiteness), ?_⟩
  filter_upwards [h8] with n hn
  have m1 : Measurable fun r => t * ‖vn n r - u r‖ₑ ^ 8 := (((h.mvn n).sub h.mu).enorm.pow_const 8).const_mul _
  have m2 : Measurable fun r => ‖vn n r‖ₑ ^ 8 := (h.mvn n).enorm.pow_const 8
  calc _ ≤ timeLInt T fun r => t * ‖vn n r - u r‖ₑ ^ 8 + ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖vn n r - u r‖ₑ ^ 2 :=
        timeLInt_mono_fun fun r _ => pow_four_le ht _
    _ = t * (timeLInt T fun r => ‖vn n r - u r‖ₑ ^ 8)
        + ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) * timeLInt T fun r => ‖vn n r - u r‖ₑ ^ 2 := by
        rw [timeLInt_add_fun m1, timeLInt_const_mul (by finiteness), timeLInt_const_mul (by finiteness)]
    _ ≤ _ := by
        gcongr
        calc _ ≤ timeLInt T fun r => 128 * (‖vn n r‖ₑ ^ 8 + (M : ℝ≥0∞) ^ 8) := by
              refine timeLInt_mono_fun fun r hr => ?_
              calc _ ≤ (‖vn n r‖ₑ + ‖u r‖ₑ) ^ 8 := by gcongr; exact enorm_sub_le
                _ ≤ _ := pow_eight_add _ _
                _ ≤ _ := by gcongr; exact hu1 r hr
          _ = 128 * ((timeLInt T fun r => ‖vn n r‖ₑ ^ 8) + (M : ℝ≥0∞) ^ 8 * T) := by
              rw [timeLInt_const_mul (by norm_num), timeLInt_add_fun m2, timeLInt_const]
          _ ≤ _ := by gcongr

/-- **Convergence of the noise integrands of the energy inequality.** -/
theorem PConv.enoise (h : PConv l un vn bn u) (hl : l ≤ atTop) (Φ : Diffusion D ι) {F : ℕ → Set ι}
    (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n) {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c) {T N : ℝ≥0}
    (h8 : ∀ᶠ n in l, timeLInt T (fun r => ‖vn n r‖ₑ ^ 8) ≤ N) :
    Tendsto (fun n => timeLInt T fun r => ∑' k, ‖(F n).indicator (fun k => (inner ℝ (Φ.G (vn n r) k)
      (wK hχ (vn n r)) : ℝ)) k - inner ℝ (Φ.G (u r) k) (wK hχ (u r))‖ₑ ^ 2) l (𝓝 0) := by
  obtain ⟨M, ⟨hu1, -⟩, -⟩ := h.bound T
  obtain ⟨L, hL⟩ := G_sub_le Φ
  obtain ⟨B, hB⟩ := G_sq_le Φ
  set A : ℝ≥0∞ := 4 * (c * L : ℝ≥0∞) ^ 2 * (M : ℝ≥0∞) ^ 2 + 2 * (c : ℝ≥0∞) ^ 2 * (B * (1 + (M : ℝ≥0∞) ^ 2)) with hA
  refine tendsto_zero_of_le (tendsto_add_zero (tendsto_const_mul_zero (h.cv4 h8) (c := 4 * (c * L : ℝ≥0∞) ^ 2)
    (by finiteness)) (tendsto_add_zero (tendsto_const_mul_zero (h.cv' T) (c := A) (by finiteness))
      (tendsto_const_mul_zero (tail_path Φ hl hF h.mu hu1) (c := (c * M : ℝ≥0∞) ^ 2) (by finiteness))))
    (Eventually.of_forall fun n => ?_)
  have m1 : Measurable fun r => 4 * (c * L : ℝ≥0∞) ^ 2 * ‖vn n r - u r‖ₑ ^ 4 :=
    (((h.mvn n).sub h.mu).enorm.pow_const 4).const_mul _
  have m2 : Measurable fun r => A * ‖vn n r - u r‖ₑ ^ 2 := (((h.mvn n).sub h.mu).enorm.pow_const 2).const_mul _
  rw [← timeLInt_const_mul (by finiteness), ← timeLInt_const_mul (by finiteness), ← timeLInt_const_mul (by finiteness),
    ← timeLInt_add_fun m2, ← timeLInt_add_fun m1]
  refine timeLInt_mono_fun fun r hr => (fun_sub_le (F n) _ _ _ _).trans ?_
  set d := ‖vn n r - u r‖ₑ
  have hu := hu1 r hr
  have hv : ‖vn n r‖ₑ ^ 2 ≤ 2 * d ^ 2 + 2 * (M : ℝ≥0∞) ^ 2 := by
    have := enorm_add_sq_le (vn n r - u r) (u r)
    rw [sub_add_cancel] at this
    refine this.trans ?_
    gcongr
  have e1 : ‖wK hχ (vn n r)‖ₑ ^ 2 ≤ (c : ℝ≥0∞) ^ 2 * (2 * d ^ 2 + 2 * (M : ℝ≥0∞) ^ 2) := by
    calc _ ≤ (c * ‖vn n r‖ₑ) ^ 2 := by gcongr; exact wK_le hχ _
      _ = (c : ℝ≥0∞) ^ 2 * ‖vn n r‖ₑ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have e2 : ‖Φ.G (vn n r) - Φ.G (u r)‖ₑ ^ 2 ≤ (L * d) ^ 2 := pow_le_pow_left₀ zero_le' (hL _ _) 2
  have e3 : ‖wK hχ (vn n r) - wK hχ (u r)‖ₑ ^ 2 ≤ (c * d) ^ 2 := pow_le_pow_left₀ zero_le' (wK_sub_le hχ _ _) 2
  have e4 : ‖Φ.G (u r)‖ₑ ^ 2 ≤ B * (1 + (M : ℝ≥0∞) ^ 2) := (hB _).trans (by gcongr)
  have e5 : ‖wK hχ (u r)‖ₑ ^ 2 ≤ (c * M : ℝ≥0∞) ^ 2 :=
    pow_le_pow_left₀ zero_le' ((wK_le hχ _).trans (by gcongr)) 2
  calc _ ≤ 2 * (((c : ℝ≥0∞) ^ 2 * (2 * d ^ 2 + 2 * (M : ℝ≥0∞) ^ 2)) * (L * d) ^ 2)
        + 2 * ((c * d) ^ 2 * (B * (1 + (M : ℝ≥0∞) ^ 2))) + (c * M : ℝ≥0∞) ^ 2 * tailG (F n) (Φ.G (u r)) := by gcongr
    _ = _ := by rw [hA]; ring

end NoFeller.Lim
