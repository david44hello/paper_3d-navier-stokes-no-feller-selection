-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Brown

@[expose] public section

/-!
# Itô integrals whose bracket has a second moment

Then `N`, `N² - ∫ ∑ fₖ²` and `N Wᵏ - ∫ fₖ` are true martingales, after a change on a null set.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- An adapted process that agrees almost surely with a dominated local martingale is a martingale. -/
theorem mart_of_dom [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMart ℱ P X)
    (hY : ∀ t, Measurable[ℱ t] (Y t)) (hYe : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) {K : ℝ≥0 → Ω → ℝ}
    (hK : ∀ t, Integrable (K t) P) (hb : ∀ t, ∀ᵐ ω ∂P, ∀ s ≤ t, |X s ω| ≤ K t ω) : Martingale Y ℱ P := by
  obtain ⟨hc, σ, hσ, hM⟩ := hX
  have hl : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => loc (σ n) X t ω) atTop (𝓝 (Y t ω)) := fun t => by
    filter_upwards [hσ.tendsto_top, hYe t] with ω h1 h2
    rw [h2]
    exact tendsto_const_nhds.congr' ((loc_tendsto h1 X t).mono fun n hn => hn.symm)
  have hd : ∀ t n, ∀ᵐ ω ∂P, ‖loc (σ n) X t ω‖ ≤ K t ω := fun t n => by
    filter_upwards [hb t] with ω h
    rcases loc_cases (σ n) X t ω with h1 | h1
    · rw [h1, norm_zero]; exact (abs_nonneg _).trans (h 0 zero_le)
    · rw [h1]; exact h _ (untopA_min_le _ _)
  have hi : ∀ t, Integrable (Y t) P := fun t => by
    refine (hK t).mono' ((hY t).mono (ℱ.le t) le_rfl).aestronglyMeasurable ?_
    filter_upwards [hYe t, hb t] with ω h1 h2
    rw [h1]; exact h2 t le_rfl
  refine ⟨fun t => (hY t).stronglyMeasurable, fun i j hij => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hi j) (fun s _ _ => (hi i).integrableOn)
    (fun s hs _ => ?_) (hY i).aestronglyMeasurable
  have key : ∀ t, Tendsto (fun n => ∫ ω in s, loc (σ n) X t ω ∂P) atTop (𝓝 (∫ ω in s, Y t ω ∂P)) := fun t =>
    tendsto_integral_of_dominated_convergence (K t) (fun n => ((hM n).integrable t).1.restrict)
      (hK t).integrableOn (fun n => ae_restrict_of_ae (hd t n)) (ae_restrict_of_ae (hl t))
  refine tendsto_nhds_unique (key i) ((key j).congr fun n => ?_)
  exact ((hM n).setIntegral_eq hij hs).symm

/-- A process that is adapted and agrees almost surely with a martingale is a martingale. -/
theorem mart_congr [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hY : ∀ t, Measurable[ℱ t] (Y t)) (h : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) : Martingale Y ℱ P := by
  refine ⟨fun t => (hY t).stronglyMeasurable, fun i j hij => ?_⟩
  exact (condExp_congr_ae (h j)).trans ((hX.condExp_ae_eq hij).trans (EventuallyEq.symm (h i)))

/-! ### Integrals of progressive processes -/

theorem measurable_timeInt_prog {Ω : Type} {m' : MeasurableSpace Ω} {s : ℝ≥0} {v : Iic s × Ω → ℝ}
    (hv : Measurable v) : Measurable fun ω => ∫ r in Icc (0 : ℝ) s,
      v (⟨min r.toNNReal s, min_le_right _ _⟩, ω) := by
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_left' (f := fun p : ℝ × Ω =>
    v (⟨min p.1.toNNReal s, min_le_right _ _⟩, p.2)) (hv.comp ?_).stronglyMeasurable)
  exact (Measurable.subtype_mk ((measurable_real_toNNReal.comp measurable_fst).min
    measurable_const)).prodMk measurable_snd

theorem adapted_timeInt {f : ℝ≥0 → Ω → ℝ} (hf : IsProgressive ℱ f) (s : ℝ≥0) :
    Measurable[ℱ s] fun ω => timeInt s fun r => f r ω := by
  have h1 : (fun ω => timeInt s (fun r => f r ω))
      = fun ω => ∫ r in Icc (0 : ℝ) s, (fun p : Iic s × Ω => f p.1 p.2)
          (⟨min r.toNNReal s, min_le_right _ _⟩, ω) := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [min_eq_left this]
  rw [h1]
  exact @measurable_timeInt_prog Ω (ℱ s) s (fun p : Iic s × Ω => f p.1 p.2) (hf s)

/-- The bracket density of an Itô integral. -/
noncomputable def dens (f : ι → ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ∑' k, ‖f k r ω‖ₑ ^ 2

variable {f : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}

theorem dens_prog [Countable ι] (hf : ∀ k, IsProgressive ℱ (f k)) : IsProgressive ℱ (dens f) := fun s =>
  meas_tsum_sq fun k => hf k s

theorem dens_meas [Countable ι] (hf : ∀ k, IsProgressive ℱ (f k)) : Measurable (Function.uncurry (dens f)) :=
  prog_measurable (dens_prog hf)

theorem sq_tsum_toReal (x : ι → ℝ) : ∑' k, x k ^ 2 = (∑' k, ‖x k‖ₑ ^ 2).toReal := by
  rw [ENNReal.tsum_toReal_eq fun k => by finiteness]
  refine tsum_congr fun k => ?_
  rw [enorm_sq, ENNReal.toReal_ofReal (sq_nonneg _), Real.norm_eq_abs, sq_abs]

theorem sq_prog [Countable ι] (hf : ∀ k, IsProgressive ℱ (f k)) :
    IsProgressive ℱ fun r ω => ∑' k, f k r ω ^ 2 := by
  have h : (fun r ω => ∑' k, f k r ω ^ 2) = fun (r : ℝ≥0) ω => (dens f r ω).toReal :=
    funext fun r => funext fun ω => sq_tsum_toReal _
  rw [h]
  exact fun s => (dens_prog hf s).ennreal_toReal

theorem dens_adap [Countable ι] (hf : ∀ k, IsProgressive ℱ (f k)) (s : ℝ≥0) :
    Measurable[ℱ s] fun ω => timeLInt s fun r => dens f r ω :=
  adapted_timeLInt (dens_prog hf) (H := fun _ x => x) measurable_snd s

theorem timeInt_dens [Countable ι] (hf : ∀ k, IsProgressive ℱ (f k)) {t : ℝ≥0} {ω : Ω}
    (ht : timeLInt t (fun r => dens f r ω) < ⊤) :
    timeInt t (fun r => ∑' k, f k r ω ^ 2) = (timeLInt t fun r => dens f r ω).toReal := by
  have hmr : Measurable fun r : ℝ => dens f r.toNNReal ω :=
    (dens_meas hf).comp (measurable_real_toNNReal.prodMk measurable_const)
  unfold timeInt timeLInt
  rw [← integral_toReal hmr.aemeasurable (ae_lt_top hmr ht.ne)]
  exact integral_congr_ae (ae_of_all _ fun r => sq_tsum_toReal _)

theorem ito_brk [Countable ι] (I : IsItoIntegral ℱ P W f N) : Brk ℱ P N (dens f) where
  mart := I.localMart
  zero := I.zero
  sq := ⟨_, I.bracket, ae_of_all _ fun _ _ ht => timeInt_dens I.progressive ht⟩
  meas := dens_meas I.progressive
  adap := dens_adap I.progressive

/-- One coordinate is bounded by the density. -/
theorem coord_le (k : ι) (r : ℝ≥0) (ω : Ω) : ‖f k r ω‖ₑ ^ 2 ≤ dens f r ω :=
  ENNReal.le_tsum (f := fun k => ‖f k r ω‖ₑ ^ 2) k

theorem timeInt_coord_le (k : ι) {t : ℝ≥0} {ω : Ω} (ht : timeLInt t (fun r => dens f r ω) < ⊤) :
    |timeInt t fun r => f k r ω| ≤ t + (timeLInt t fun r => dens f r ω).toReal := by
  have h1 : ‖timeInt t fun r => f k r ω‖ₑ ≤ t + timeLInt t fun r => dens f r ω := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ r in Icc (0 : ℝ) t, ‖f k r.toNNReal ω‖ₑ ≤ ∫⁻ r in Icc (0 : ℝ) t, (1 + dens f r.toNNReal ω) := by
          refine lintegral_mono fun r => ?_
          refine le_trans ?_ (add_le_add le_rfl (coord_le k r.toNNReal ω))
          rcases le_total ‖f k r.toNNReal ω‖ₑ 1 with h | h
          · exact h.trans le_self_add
          · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
      _ = _ := by
          rw [lintegral_add_left measurable_const]
          simp [timeLInt]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ht.ne⟩) h1
  rwa [ENNReal.toReal_add ENNReal.coe_ne_top ht.ne, toReal_enorm, Real.norm_eq_abs, ENNReal.coe_toReal] at h2

/-- What is used of an Itô integral with a square integrable bracket. -/
structure Nice (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ι → ℝ≥0 → Ω → ℝ) (f : ι → ℝ≥0 → Ω → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  prog : ∀ k, IsProgressive ℱ (f k)
  brk : Brk ℱ P Y (dens f)
  mart : Martingale Y ℱ P
  sq : Martingale (fun t ω => Y t ω ^ 2 - timeInt t fun r => ∑' k, f k r ω ^ 2) ℱ P
  cross : ∀ k, Martingale (fun t ω => Y t ω * W k t ω - timeInt t fun r => f k r ω) ℱ P
  bound : ∀ T, ∫⁻ ω, (timeLInt T fun r => dens f r ω) ^ 2 ∂P < ⊤

theorem contLocalMart_congr {X Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) (hX : IsContLocalMart ℱ P X)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) : IsContLocalMart ℱ P Y :=
  ⟨by filter_upwards [hX.1, h] with ω h1 h2; simpa only [h2] using h1, Locally.of_prop hY⟩

theorem integrable_toReal_pow [IsProbabilityMeasure P] {S : Ω → ℝ≥0∞} (hS : AEMeasurable S P) {n : ℕ}
    (h : ∫⁻ ω, S ω ^ n ∂P < ⊤) : Integrable (fun ω => (S ω).toReal ^ n) P := by
  have h1 := integrable_toReal_of_lintegral_ne_top (hS.pow_const n) h.ne
  simpa only [ENNReal.toReal_pow] using h1

theorem lintegral_sq_lt_of_four [IsProbabilityMeasure P] {S : Ω → ℝ≥0∞} (h : ∫⁻ ω, S ω ^ 4 ∂P < ⊤) :
    ∫⁻ ω, S ω ^ 2 ∂P < ⊤ := by
  have h1 : ∀ x : ℝ≥0∞, x ^ 2 ≤ 1 + x ^ 4 := fun x => by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  refine (lintegral_mono fun ω => h1 (S ω)).trans_lt ?_
  rw [lintegral_add_left measurable_const]
  simp [h]

theorem lintegral_lt_of_sq [IsProbabilityMeasure P] {S : Ω → ℝ≥0∞} (h : ∫⁻ ω, S ω ^ 2 ∂P < ⊤) :
    ∫⁻ ω, S ω ∂P < ⊤ := by
  have h1 : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ 2 := fun x => by
    rcases le_total x 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  refine (lintegral_mono fun ω => h1 (S ω)).trans_lt ?_
  rw [lintegral_add_left measurable_const]
  simp [h]

/-- **An Itô integral whose bracket has a second moment.** -/
theorem ito_nice [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W)
    (I : IsItoIntegral ℱ P W f N) (hA : ∀ T, ∫⁻ ω, (timeLInt T fun r => dens f r ω) ^ 2 ∂P < ⊤) :
    ∃ Y, Nice ℱ P W f Y ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω := by
  have B := ito_brk I
  obtain ⟨Y, hY, hYe⟩ := exists_adapted I.localMart
  set A : ℝ≥0 → Ω → ℝ≥0∞ := fun T ω => timeLInt T fun r => dens f r ω with hAdef
  have hAm : ∀ T, Measurable (A T) := fun T => (dens_adap I.progressive T).mono (ℱ.le T) le_rfl
  have hAf : ∀ T, ∀ᵐ ω ∂P, A T ω < ⊤ := fun T => by
    filter_upwards [ae_lt_top ((hAm T).pow_const 2) (hA T).ne] with ω h
    exact lt_top_iff_ne_top.2 fun h1 => by simp [h1] at h
  have hAi : ∀ T, Integrable (fun ω => (A T ω).toReal) P := fun T =>
    integrable_toReal_of_lintegral_ne_top (hAm T).aemeasurable (lintegral_lt_of_sq (hA T)).ne
  set S : ℝ≥0 → Ω → ℝ≥0∞ := fun T => absSup N fun _ => T with hSdef
  have hSm : ∀ T, AEMeasurable (S T) P := fun T => aemeas_absSup B (isOpt_const T) (T := T) fun _ => le_rfl
  have hS4 : ∀ T, ∫⁻ ω, S T ω ^ 4 ∂P < ⊤ := fun T =>
    (bdg_four B (isOpt_const T) (T := T) fun _ => le_rfl).trans_lt (ENNReal.mul_lt_top (by finiteness) (hA T))
  have hS2 := fun T => lintegral_sq_lt_of_four (hS4 T)
  have bnd : ∀ {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}, (∀ᵐ ω ∂P, Continuous fun t => M t ω) →
      AEMeasurable (absSup M fun _ => T) P → ∫⁻ ω, absSup M (fun _ => T) ω ^ 2 ∂P < ⊤ →
      ∀ᵐ ω ∂P, ∀ s ≤ T, |M s ω| ≤ (absSup M (fun _ => T) ω).toReal := by
    intro M T h1 h2 h3
    filter_upwards [h1, ae_lt_top' (h2.pow_const 2) h3.ne] with ω h4 h5 s hs
    have h6 : absSup M (fun _ => T) ω ≠ ⊤ := fun h => by simp [h] at h5
    have h7 := ENNReal.toReal_mono h6 (le_absSup (τ := fun _ => T) h4 hs)
    rwa [toReal_enorm, Real.norm_eq_abs] at h7
  have hSb : ∀ T, ∀ᵐ ω ∂P, ∀ s ≤ T, |N s ω| ≤ (S T ω).toReal := fun T => bnd I.localMart.1 (hSm T) (hS2 T)
  have hAmono : ∀ {s T : ℝ≥0}, s ≤ T → ∀ ω, A s ω ≤ A T ω := fun h ω => timeLInt_mono_time h
  -- the three martingales
  have m1 : Martingale Y ℱ P := mart_of_dom I.localMart hY (fun t => by filter_upwards [hYe] with ω h using h t)
    (K := fun T ω => (S T ω).toReal)
    (fun T => integrable_toReal_of_lintegral_ne_top (hSm T) (lintegral_lt_of_sq (hS2 T)).ne) hSb
  have m2 : Martingale (fun t ω => Y t ω ^ 2 - timeInt t fun r => ∑' k, f k r ω ^ 2) ℱ P := by
    refine mart_of_dom I.bracket (fun t => ((hY t).pow_const 2).sub ?_)
      (fun t => by filter_upwards [hYe] with ω h; rw [h t])
      (K := fun T ω => (S T ω).toReal ^ 2 + (A T ω).toReal)
      (fun T => (integrable_toReal_pow (hSm T) (hS2 T)).add (hAi T)) fun T => ?_
    · exact adapted_timeInt (sq_prog I.progressive) t
    · filter_upwards [hSb T, hAf T] with ω h1 h2 s hs
      have h3 := hAmono hs ω
      rw [timeInt_dens I.progressive (h3.trans_lt h2)]
      have h4 := ENNReal.toReal_mono h2.ne h3
      have h5 : N s ω ^ 2 ≤ (S T ω).toReal ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 s hs) 2
      have h6 : 0 ≤ (A s ω).toReal := ENNReal.toReal_nonneg
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (N s ω)], by linarith⟩
  have m3 : ∀ k, Martingale (fun t ω => Y t ω * W k t ω - timeInt t fun r => f k r ω) ℱ P := by
    intro k
    set V : ℝ≥0 → Ω → ℝ≥0∞ := fun T => absSup (W k) fun _ => T with hV
    have hVm : ∀ T, AEMeasurable (V T) P := fun T =>
      aemeas_absSup (brown_brk hW k) (isOpt_const T) (T := T) fun _ => le_rfl
    have hV2 : ∀ T, ∫⁻ ω, V T ω ^ 2 ∂P < ⊤ := fun T =>
      lintegral_sq_lt_of_four ((brown_four hW k T).trans_lt (by finiteness))
    refine mart_of_dom (I.bracket_noise k) (fun t => ((hY t).mul (hW.adapted k t).measurable).sub
        (adapted_timeInt (I.progressive k) t)) (fun t => by filter_upwards [hYe] with ω h; rw [h t])
      (K := fun T ω => (S T ω).toReal ^ 2 + (V T ω).toReal ^ 2 + (T + (A T ω).toReal))
      (fun T => ((integrable_toReal_pow (hSm T) (hS2 T)).add (integrable_toReal_pow (hVm T) (hV2 T))).add
        ((integrable_const _).add (hAi T))) fun T => ?_
    filter_upwards [hSb T, hAf T, bnd (brown_cont hW k) (hVm T) (hV2 T)] with ω h1 h2 h3 s hs
    have h4 := hAmono hs ω
    have h5 := timeInt_coord_le k (h4.trans_lt h2)
    have h6 := ENNReal.toReal_mono h2.ne h4
    have h7 : |N s ω * W k s ω| ≤ (S T ω).toReal ^ 2 + (V T ω).toReal ^ 2 := by
      rw [abs_mul]
      have h8 := h1 s hs
      have h9 : |W k s ω| ≤ (V T ω).toReal := h3 s hs
      have h10 := mul_le_mul h8 h9 (abs_nonneg _) ENNReal.toReal_nonneg
      nlinarith [sq_nonneg ((S T ω).toReal - (V T ω).toReal), sq_nonneg (S T ω).toReal, sq_nonneg (V T ω).toReal]
    have h11 : (s : ℝ) ≤ T := by exact_mod_cast hs
    refine (abs_sub _ _).trans ?_
    linarith
  refine ⟨Y, ⟨I.progressive, ⟨contLocalMart_congr m1 I.localMart hYe, ?_, ?_, B.meas, B.adap⟩, m1, m2, m3, hA⟩, hYe⟩
  · filter_upwards [hYe, I.zero] with ω h1 h2
    rw [h1, h2]
  · refine ⟨_, contLocalMart_congr m2 I.bracket ?_, ae_of_all _ fun _ _ ht => timeInt_dens I.progressive ht⟩
    filter_upwards [hYe] with ω h t
    rw [h t]

end NoFeller.Exa
