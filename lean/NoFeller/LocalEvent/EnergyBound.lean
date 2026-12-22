-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.EnergyPath

@[expose] public section

/-!
# Uniform energy bounds from the global energy inequality

For a process with `|u(t)|²/2 + ∫₀ᵗ|∇u|² ≤ |h|²/2 + ∫₀ᵗ|G(u)|²/2 + N(t)` and a continuous local martingale
`N`: `E |u(t)|² ≤ C` for `t ≤ T`, and `P (the energy exceeds R before T) ≤ C / R`, where `C` depends only
on `|h|`, `T` and the coefficient.
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {D : Dom} {ι : Type} {Φ : Diffusion D ι}

/-- What is used of a solution with the global energy inequality. -/
structure EnergySol (Φ : Diffusion D ι) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (h : D.H)
    (u : ℝ≥0 → Ω → D.H) (N : ℝ≥0 → Ω → ℝ) : Prop where
  prog : IsProgressive ℱ u
  mart : IsContLocalMart ℱ P N
  zero : ∀ᵐ ω ∂P, N 0 ω = 0
  weak : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => inner ℝ (u t ω) v
  energy : ∀ᵐ ω ∂P, ∀ t, ‖u t ω‖ ^ 2 / 2 + (timeLInt t fun r => D.dissip (u r ω)).toReal
    ≤ ‖h‖ ^ 2 / 2 + (timeLInt t fun r => ‖Φ.G (u r ω)‖ₑ ^ 2).toReal / 2 + N t ω

/-- The right side of the energy inequality. -/
noncomputable def ener (Φ : Diffusion D ι) (h : D.H) (u : ℝ≥0 → Ω → D.H) (N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ‖h‖ ^ 2 / 2 + (timeLInt t fun r => ‖Φ.G (u r ω)‖ₑ ^ 2).toReal / 2 + N t ω

variable {h : D.H} {u : ℝ≥0 → Ω → D.H} {N Y : ℝ≥0 → Ω → ℝ} {L : ℝ≥0}

/-- The path properties of the right side. -/
theorem EnergySol.path (S : EnergySol Φ P ℱ h u N) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) :
    ∀ᵐ ω ∂P, (Continuous fun t => ener Φ h u N t ω) ∧ (∀ t, ener Φ h u Y t ω = ener Φ h u N t ω) ∧
      ener Φ h u N 0 ω = ‖h‖ ^ 2 / 2 ∧ ∀ t, ‖u t ω‖ ^ 2 / 2 ≤ ener Φ h u N t ω := by
  filter_upwards [S.mart.1, S.zero, S.weak, S.energy, hYe] with ω h1 h2 h3 h4 h5
  refine ⟨?_, fun t => by rw [ener, ener, h5 t], ?_, fun t => ?_⟩
  · exact (continuous_const.add ((normG_path Φ h3).2.div_const 2)).add h1
  · simp [ener, h2, timeLInt]
  · exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (h4 t)

/-- Before the energy reaches `R` the coefficient is bounded by the energy. -/
theorem normG_le_ener (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2)
    {v : D.H} {e : ℝ} (he : ‖v‖ ^ 2 / 2 ≤ e) :
    ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 4 * (L : ℝ≥0∞) ^ 2 * ENNReal.ofReal e := by
  have h1 : ‖v‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal e := by
    have h2 : 2 * ENNReal.ofReal e = ENNReal.ofReal (2 * e) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [enorm_sq, h2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * (2 * ENNReal.ofReal e) := by
        refine (hL v).trans ?_; gcongr
    _ = _ := by ring

theorem lintegral_affine [IsProbabilityMeasure P] (c d : ℝ≥0∞) (hd : d ≠ ⊤) (g : Ω → ℝ≥0∞) :
    ∫⁻ ω, (c + d * g ω) ∂P = c + d * ∫⁻ ω, g ω ∂P := by
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hd]
  simp

/-- The time at which the energy exceeds `R`. -/
noncomputable def eTime (Φ : Diffusion D ι) (h : D.H) (u : ℝ≥0 → Ω → D.H) (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (R : ℝ) : Ω → ℝ≥0 := first (ener Φ h u Y) (fun _ => T) R

theorem eTime_opt (S : EnergySol Φ P ℱ h u N) (hY : ∀ t, Measurable[ℱ t] (Y t)) (T : ℝ≥0) (R : ℝ) :
    IsOpt ℱ (eTime Φ h u Y T R) := by
  refine first_opt (fun t => ?_) (isOpt_const T)
  have h1 := adapted_timeLInt S.prog (H := fun _ v => ‖Φ.G v‖ₑ ^ 2)
    ((measurable_normG Φ).comp measurable_snd) t
  exact ((h1.ennreal_toReal.div_const 2).const_add _).add (hY t)

/-- The mean of an integral up to a random time. -/
theorem stop_tonelli [SFinite P] {g : ℝ≥0 → Ω → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) (s : ℝ≥0) {b : ℝ≥0 → ℝ≥0∞}
    (hb : ∀ r ≤ s, ∫⁻ ω, {ω | r ≤ ρ ω}.indicator (g r) ω ∂P ≤ b r) :
    ∫⁻ ω, timeLInt (min (ρ ω) s) (fun r => g r ω) ∂P ≤ timeLInt s b := by
  have h7 : ∀ ω, timeLInt (min (ρ ω) s) (fun r => g r ω) = ∫⁻ r in Icc (0 : ℝ) s,
      {p : Ω × ℝ | p.2 ≤ ρ p.1}.indicator (fun p => g p.2.toNNReal p.1) (ω, r) := by
    intro ω
    have h8 : ∀ r, {p : Ω × ℝ | p.2 ≤ ρ p.1}.indicator (fun p => g p.2.toNNReal p.1) (ω, r)
        = (Iic (ρ ω : ℝ)).indicator (fun r => g r.toNNReal ω) r := fun r => rfl
    simp only [h8]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    simp only [timeLInt]
    congr 2
    ext r
    simp only [mem_Icc, mem_inter_iff, mem_Iic, NNReal.coe_min, le_min_iff]
    tauto
  simp only [h7]
  rw [lintegral_lintegral_swap]
  · refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
      (hb r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2))
    by_cases h9 : r ≤ ρ ω
    · rw [indicator_of_mem (show (ω, r) ∈ {p : Ω × ℝ | p.2 ≤ ρ p.1} from h9),
        indicator_of_mem (show ω ∈ {ω | r.toNNReal ≤ ρ ω} from Real.toNNReal_le_iff_le_coe.2 h9)]
    · rw [indicator_of_notMem (show (ω, r) ∉ {p : Ω × ℝ | p.2 ≤ ρ p.1} from h9),
        indicator_of_notMem (show ω ∉ {ω | r.toNNReal ≤ ρ ω} from
          fun h => h9 (Real.toNNReal_le_iff_le_coe.1 h))]
  · refine (Measurable.indicator ?_ ?_).aemeasurable
    · exact hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    · exact measurableSet_le measurable_snd
        (measurable_coe_nnreal_real.comp (hρ.comp measurable_fst))

/-- The mean of the stopped energy. -/
theorem stopped_mean [IsProbabilityMeasure P] (S : EnergySol Φ P ℱ h u N)
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2)
    (hY : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {T : ℝ≥0} {R : ℝ}
    (hR : ‖h‖ ^ 2 / 2 ≤ R) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (eTime Φ h u Y T R ω) t) ω) ∂P
      ≤ ENNReal.ofReal (Real.exp (2 * ((2 * L ^ 2 + 1 : ℝ≥0) : ℝ) * t))
        * (2 * (ENNReal.ofReal (‖h‖ ^ 2 / 2) + T * ‖Φ.G 0‖ₑ ^ 2)) := by
  set ρ := eTime Φ h u Y T R with hρdef
  have hρ : IsOpt ℱ ρ := eTime_opt S hY T R
  have hpath := S.path hYe
  -- before the stopping time the energy is at most `R`
  have hle : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ener Φ h u N s ω ≤ R := by
    filter_upwards [hpath] with ω ⟨h1, h2, h3, _⟩ s hs
    exact le_at_first h1 h2 (by rw [h3]; exact hR) hs
  have hum := prog_measurable S.prog
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp hum
  set c : ℝ≥0∞ := 2 * ‖Φ.G 0‖ₑ ^ 2 with hc
  set d : ℝ≥0∞ := 4 * (L : ℝ≥0∞) ^ 2 with hd
  have hct : c ≠ ⊤ := by rw [hc]; finiteness
  have hdt : d ≠ ⊤ := by rw [hd]; finiteness
  refine gronwall (y := fun t => ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (ρ ω) t) ω) ∂P) (T := T)
    (K := ENNReal.ofReal R) (by positivity) ENNReal.ofReal_ne_top (fun s _ => ?_) (fun s hs => ?_) ht
  · calc ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (ρ ω) s) ω) ∂P ≤ ∫⁻ _, ENNReal.ofReal R ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle] with ω hω
          exact ENNReal.ofReal_le_ofReal (hω _ (min_le_left _ _))
      _ = ENNReal.ofReal R := by simp
  · set ρ' : Ω → ℝ≥0 := fun ω => min (ρ ω) s with hρ'
    have hρo : IsOpt ℱ ρ' := isOpt_min hρ (isOpt_const s)
    set A : Ω → ℝ≥0∞ := fun ω => timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2 with hA
    have hAm : Measurable A := measurable_timeLInt_at hgm hρo.measurable
    have hAb : ∀ᵐ ω ∂P, A ω ≤ s * (c + d * ENNReal.ofReal R) := by
      filter_upwards [hle, hpath] with ω h1 ⟨_, _, _, h2⟩
      calc A ω ≤ ∫⁻ _ in Icc (0 : ℝ) (ρ' ω), (c + d * ENNReal.ofReal R) := by
            refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
            have h3 : r.toNNReal ≤ ρ ω :=
              (Real.toNNReal_le_iff_le_coe.2 hr.2).trans (min_le_left _ _)
            exact normG_le_ener hL ((h2 _).trans (h1 _ h3))
        _ = (ρ' ω : ℝ≥0∞) * (c + d * ENNReal.ofReal R) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
        _ ≤ s * (c + d * ENNReal.ofReal R) := by
            gcongr
            exact min_le_right _ _
    have hbt : (s : ℝ≥0∞) * (c + d * ENNReal.ofReal R) ≠ ⊤ := by finiteness
    set K : Ω → ℝ := fun ω => ‖h‖ ^ 2 / 2 + (A ω).toReal / 2 with hK
    have hKi : Integrable K P := by
      refine Integrable.of_bound ((hAm.ennreal_toReal.div_const 2).const_add _).aestronglyMeasurable
        (‖h‖ ^ 2 / 2 + (s * (c + d * ENNReal.ofReal R)).toReal / 2) ?_
      filter_upwards [hAb] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [hK]
      gcongr
    have hF := fatou_opt S.mart S.zero hρo (T := s) (fun ω => min_le_right _ _) hKi (by
      filter_upwards [hpath, hAb] with ω ⟨_, _, _, h2⟩ h3 r hr
      have h4 : 0 ≤ ener Φ h u N r ω := le_trans (by positivity) (h2 r)
      have h5 : (timeLInt r fun r => ‖Φ.G (u r ω)‖ₑ ^ 2).toReal ≤ (A ω).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top hbt h3) (timeLInt_mono_time hr)
      simp only [ener] at h4
      simp only [hK]
      linarith)
    have e1 : ∀ ω, ENNReal.ofReal (ener Φ h u N (min (ρ ω) s) ω)
        = ENNReal.ofReal (N (ρ' ω) ω + K ω) := fun ω => by
      congr 1; simp only [ener, hK, hA, hρ']; ring
    simp only [e1]
    refine hF.trans ?_
    -- the mean of the integrated coefficient
    have h6 : ∫⁻ ω, A ω ∂P ≤ s * c + d * timeLInt s fun t =>
        ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (ρ ω) t) ω) ∂P := by
      refine (stop_tonelli hgm hρ.measurable s (b := fun t => c + d *
        ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (ρ ω) t) ω) ∂P) fun r _ => ?_).trans (le_of_eq ?_)
      · refine le_trans (lintegral_mono_ae ?_) (lintegral_affine (P := P) c d hdt _).le
        filter_upwards [hpath] with ω ⟨_, _, _, h2⟩
        by_cases h9 : r ≤ ρ ω
        · rw [indicator_of_mem (show ω ∈ {ω | r ≤ ρ ω} from h9), min_eq_right h9]
          exact normG_le_ener hL (h2 _)
        · rw [indicator_of_notMem (show ω ∉ {ω | r ≤ ρ ω} from h9)]
          exact zero_le
      · simp only [timeLInt]
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hdt, setLIntegral_const,
          Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm c]
    calc ∫⁻ ω, ENNReal.ofReal (K ω) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (‖h‖ ^ 2 / 2) + 2⁻¹ * A ω) ∂P := by
          refine lintegral_mono fun ω => ENNReal.ofReal_add_le.trans ?_
          gcongr
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_eq_inv_mul]
          gcongr
          · simp
          · exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (‖h‖ ^ 2 / 2) + 2⁻¹ * ∫⁻ ω, A ω ∂P := lintegral_affine _ _ (by simp) _
      _ ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2) + 2⁻¹ * (s * c + d * timeLInt s fun t =>
            ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (ρ ω) t) ω) ∂P) := by gcongr
      _ ≤ _ := by
          have h10 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
          have h11 : (2⁻¹ : ℝ≥0∞) * (s * c) ≤ T * ‖Φ.G 0‖ₑ ^ 2 := by
            calc (2⁻¹ : ℝ≥0∞) * (s * c) = 2⁻¹ * 2 * (s * ‖Φ.G 0‖ₑ ^ 2) := by rw [hc]; ring
              _ ≤ _ := by rw [h10, one_mul]; gcongr
          have h12 : (2⁻¹ : ℝ≥0∞) * d ≤ ((2 * L ^ 2 + 1 : ℝ≥0) : ℝ≥0∞) := by
            calc (2⁻¹ : ℝ≥0∞) * d = 2⁻¹ * 2 * (2 * (L : ℝ≥0∞) ^ 2) := by rw [hd]; ring
              _ ≤ _ := by rw [h10, one_mul]; push_cast; exact le_self_add
          rw [mul_add, ← add_assoc, ← mul_assoc 2⁻¹ d]
          gcongr

/-- The constant in the energy bounds. -/
noncomputable def eConst (Φ : Diffusion D ι) (L : ℝ≥0) (A : ℝ) (T : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * ((2 * L ^ 2 + 1 : ℝ≥0) : ℝ) * T))
    * (2 * (ENNReal.ofReal (A ^ 2 / 2) + T * ‖Φ.G 0‖ₑ ^ 2))

theorem eConst_lt (Φ : Diffusion D ι) (L : ℝ≥0) (A : ℝ) (T : ℝ≥0) : eConst Φ L A T < ⊤ := by
  unfold eConst; exact lt_top_iff_ne_top.2 (by finiteness)

theorem stopped_mean' [IsProbabilityMeasure P] (S : EnergySol Φ P ℱ h u N)
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2)
    (hY : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω) {A : ℝ} (hA : ‖h‖ ≤ A)
    {T : ℝ≥0} {R : ℝ} (hR : ‖h‖ ^ 2 / 2 ≤ R) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (ener Φ h u N (min (eTime Φ h u Y T R ω) t) ω) ∂P ≤ eConst Φ L A T := by
  refine (stopped_mean S hL hY hYe hR ht).trans ?_
  unfold eConst
  gcongr

/-- **The energy exceeds `R` with probability at most `C / R`.** -/
theorem energy_prob [IsProbabilityMeasure P] (S : EnergySol Φ P ℱ h u N)
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2) {A : ℝ}
    (hA : ‖h‖ ≤ A) (T : ℝ≥0) {R : ℝ} (hR : ‖h‖ ^ 2 / 2 ≤ R) (hR0 : 0 < R) :
    P {ω | ¬ ∀ t ≤ T, ‖u t ω‖ ^ 2 / 2 + (timeLInt t fun r => D.dissip (u r ω)).toReal ≤ R}
      ≤ eConst Φ L A T / ENNReal.ofReal R := by
  obtain ⟨Y, hY, hYe⟩ := exists_adapted S.mart
  have h1 := stopped_mean' S hL hY hYe hA hR (le_refl T)
  set ρ := eTime Φ h u Y T R with hρ
  have hρT : ∀ ω, min (ρ ω) T = ρ ω := fun ω => min_eq_left (first_le ω)
  simp only [hρT] at h1
  have hR1 : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.2 hR0).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hR1) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ h1
  have hρo : IsOpt ℱ ρ := eTime_opt S hY T R
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp (prog_measurable S.prog)
  calc ENNReal.ofReal R * P {ω | ¬ ∀ t ≤ T, ‖u t ω‖ ^ 2 / 2
        + (timeLInt t fun r => D.dissip (u r ω)).toReal ≤ R}
      ≤ ENNReal.ofReal R * P {ω | ENNReal.ofReal R ≤ ENNReal.ofReal (ener Φ h u N (ρ ω) ω)} := by
        gcongr 1
        refine measure_mono_ae ?_
        filter_upwards [S.path hYe, S.energy] with ω ⟨h2, h3, _, _⟩ h4 h5
        obtain ⟨t, h6⟩ := not_forall.1 h5
        obtain ⟨ht, h6⟩ := Classical.not_imp.1 h6
        exact ENNReal.ofReal_le_ofReal
          (ge_at_first h2 h3 (τ := fun _ => T) ht ((not_le.1 h6).trans_le (h4 t)))
    _ ≤ _ := by
        refine mul_meas_ge_le_lintegral₀ (AEMeasurable.ennreal_ofReal ?_) _
        refine AEMeasurable.add ?_ (aemeas_opt S.mart hρo (T := T) fun ω => first_le ω).aemeasurable
        exact (((measurable_timeLInt_at hgm hρo.measurable).ennreal_toReal.div_const 2).const_add
          _).aemeasurable

/-- **Second moments.** -/
theorem energy_moment [IsProbabilityMeasure P] (S : EnergySol Φ P ℱ h u N)
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2) {A : ℝ}
    (hA : ‖h‖ ≤ A) {t T : ℝ≥0} (ht : t ≤ T) : ∫⁻ ω, ‖u t ω‖ₑ ^ 2 ∂P ≤ 2 * eConst Φ L A T := by
  obtain ⟨Y, hY, hYe⟩ := exists_adapted S.mart
  set r : ℕ → ℝ := fun n => ‖h‖ ^ 2 / 2 + n with hr
  have h1 := fun n : ℕ => stopped_mean' S hL hY hYe hA (R := r n)
    (le_add_of_nonneg_right n.cast_nonneg) ht
  have h2 : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ENNReal.ofReal (ener Φ h u N t ω)
      = ENNReal.ofReal (ener Φ h u N (min (eTime Φ h u Y T (r n) ω) t) ω) := by
    filter_upwards [S.path hYe] with ω ⟨h3, h4, _, _⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      h3.continuousOn
    filter_upwards [eventually_ge_atTop ⌈C⌉₊] with n hn
    have h5 : T ≤ eTime Φ h u Y T (r n) ω := by
      by_contra h6
      rcases first_lt_iff.1 (not_le.1 h6) with ⟨q, _, h7, h8⟩ | h7
      · rw [h4] at h8
        have h9 := (le_abs_self _).trans (hC q ⟨zero_le, h7.le⟩)
        have h10 : C ≤ n := (Nat.le_ceil C).trans (by exact_mod_cast hn)
        have h11 : (0 : ℝ) ≤ ‖h‖ ^ 2 / 2 := by positivity
        simp only [hr] at h8
        linarith
      · exact lt_irrefl _ h7
    rw [min_eq_right (ht.trans h5)]
  have hum := prog_measurable S.prog
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp hum
  have hm : ∀ n, AEMeasurable (fun ω =>
      ENNReal.ofReal (ener Φ h u N (min (eTime Φ h u Y T (r n) ω) t) ω)) P := by
    intro n
    have ho : IsOpt ℱ fun ω => min (eTime Φ h u Y T (r n) ω) t :=
      isOpt_min (eTime_opt S hY T _) (isOpt_const t)
    refine AEMeasurable.ennreal_ofReal (AEMeasurable.add ?_
      (aemeas_opt S.mart ho (T := t) fun ω => min_le_right _ _).aemeasurable)
    exact (((measurable_timeLInt_at hgm ho.measurable).ennreal_toReal.div_const 2).const_add
      _).aemeasurable
  have h3 : ∫⁻ ω, ENNReal.ofReal (ener Φ h u N t ω) ∂P ≤ eConst Φ L A T := by
    calc ∫⁻ ω, ENNReal.ofReal (ener Φ h u N t ω) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal
            (ener Φ h u N (min (eTime Φ h u Y T (r n) ω) t) ω)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [h2] with ω hω
          rw [← liminf_congr hω, liminf_const]
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal
            (ener Φ h u N (min (eTime Φ h u Y T (r n) ω) t) ω) ∂P) atTop := lintegral_liminf_le' hm
      _ ≤ eConst Φ L A T := (liminf_le_liminf (Eventually.of_forall h1)).trans (by simp)
  calc ∫⁻ ω, ‖u t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, 2 * ENNReal.ofReal (ener Φ h u N t ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [S.path hYe] with ω ⟨_, _, _, h4⟩
        have h5 : 2 * ENNReal.ofReal (ener Φ h u N t ω) = ENNReal.ofReal (2 * ener Φ h u N t ω) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
        rw [enorm_sq, h5]
        exact ENNReal.ofReal_le_ofReal (by linarith [h4 t])
    _ = 2 * ∫⁻ ω, ENNReal.ofReal (ener Φ h u N t ω) ∂P := lintegral_const_mul' _ _ (by simp)
    _ ≤ 2 * eConst Φ L A T := by gcongr

end NoFeller.Evt
