-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Nice

@[expose] public section

/-!
# Fourth moments of the supremum of the energy

For a process with the global energy inequality, `E (sup_{t ≤ T} e(t))⁴ ≤ C`, where `e` is the right side of the
inequality and `C` depends only on `|h|`, `T` and the coefficient.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

/-! ### Powers -/

theorem add_pow_le' (x y : ℝ≥0∞) (n : ℕ) : (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  have h1 : x + y ≤ 2 * max x y := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max x y ^ n ≤ x ^ n + y ^ n := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  calc (x + y) ^ n ≤ (2 * max x y) ^ n := by gcongr
    _ = 2 ^ n * max x y ^ n := mul_pow _ _ _
    _ ≤ _ := by gcongr

theorem add_three_pow_le (x y z : ℝ≥0∞) : (x + y + z) ^ 4 ≤ 256 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  calc (x + y + z) ^ 4 ≤ 2 ^ 4 * ((x + y) ^ 4 + z ^ 4) := add_pow_le' _ _ 4
    _ ≤ 2 ^ 4 * (2 ^ 4 * (x ^ 4 + y ^ 4) + 2 ^ 4 * z ^ 4) := by
        gcongr
        · exact add_pow_le' _ _ 4
        · exact le_mul_of_one_le_left zero_le (by norm_num)
    _ = _ := by ring

/-- The Cauchy-Schwarz inequality in time. -/
theorem timeLInt_sq_le {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable fun r : ℝ => g r.toNNReal) (t : ℝ≥0) :
    timeLInt t g ^ 2 ≤ t * timeLInt t fun r => g r ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (0 : ℝ) t)) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun r => g r.toNNReal) aemeasurable_const hg.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal] at h
  have h2 := pow_le_pow_left' h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num [timeLInt]

variable {D : Dom} {ι : Type}

/-- The bounds for the coefficient. -/
theorem exists_growth (Φ : Diffusion D ι) : ∃ K : ℝ≥0, ∀ v : D.H,
    (‖Φ.G v‖ₑ ^ 2) ^ 4 ≤ K * (1 + ‖v‖ₑ ^ 8) ∧ (‖v‖ₑ ^ 2 * ‖Φ.G v‖ₑ ^ 2) ^ 2 ≤ K * (1 + ‖v‖ₑ ^ 8) := by
  obtain ⟨L, hL⟩ := normG_le Φ
  set c : ℝ≥0 := 2 * ‖Φ.G 0‖₊ ^ 2 + 2 * L ^ 2 with hc
  refine ⟨16 * (c ^ 4 + c ^ 2), fun v => ?_⟩
  set q : ℝ≥0∞ := ‖v‖ₑ ^ 2 with hq
  have h1 : ‖Φ.G v‖ₑ ^ 2 ≤ c * (1 + q) := by
    refine (hL v).trans ?_
    rw [hc, hq]
    push_cast
    simp only [enorm_eq_nnnorm]
    calc (2 : ℝ≥0∞) * ‖Φ.G 0‖₊ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖₊ ^ 2
        ≤ 2 * ‖Φ.G 0‖₊ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖₊ ^ 2
          + (2 * ‖Φ.G 0‖₊ ^ 2 * ‖v‖₊ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2) := le_self_add
      _ = _ := by ring
  have h8 : ‖v‖ₑ ^ 8 = q ^ 4 := by rw [hq, ← pow_mul]
  have h2 : (1 + q) ^ 4 ≤ 16 * (1 + ‖v‖ₑ ^ 8) := by
    refine (add_pow_le' 1 q 4).trans (le_of_eq ?_)
    rw [h8]; norm_num
  have h3 : ((16 * (c ^ 4 + c ^ 2) : ℝ≥0) : ℝ≥0∞) = (c : ℝ≥0∞) ^ 4 * 16 + (c : ℝ≥0∞) ^ 2 * 16 := by
    push_cast; ring
  rw [h3]
  constructor
  · calc (‖Φ.G v‖ₑ ^ 2) ^ 4 ≤ (c * (1 + q)) ^ 4 := by gcongr
      _ = (c : ℝ≥0∞) ^ 4 * (1 + q) ^ 4 := mul_pow _ _ _
      _ ≤ (c : ℝ≥0∞) ^ 4 * (16 * (1 + ‖v‖ₑ ^ 8)) := by gcongr
      _ = (c : ℝ≥0∞) ^ 4 * 16 * (1 + ‖v‖ₑ ^ 8) := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · calc (q * ‖Φ.G v‖ₑ ^ 2) ^ 2 ≤ ((1 + q) * (c * (1 + q))) ^ 2 := by
          gcongr
          exact le_add_self
      _ = (c : ℝ≥0∞) ^ 2 * (1 + q) ^ 4 := by ring
      _ ≤ (c : ℝ≥0∞) ^ 2 * (16 * (1 + ‖v‖ₑ ^ 8)) := by gcongr
      _ = (c : ℝ≥0∞) ^ 2 * 16 * (1 + ‖v‖ₑ ^ 8) := by ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- The integrand of the noise in the global energy inequality. -/
noncomputable def oneF (Φ : Diffusion D ι) (k : ι) (v : D.H) : ℝ := inner ℝ v (Φ.G v k)

theorem oneF_le (Φ : Diffusion D ι) (v : D.H) : ∑' k, ‖oneF Φ k v‖ₑ ^ 2 ≤ ‖v‖ₑ ^ 2 * ‖Φ.G v‖ₑ ^ 2 := by
  rw [enormG_sum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← mul_pow]
  gcongr
  exact enorm_inner_le_enorm _ _

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Φ : Diffusion D ι}
  {h : D.H} {u : ℝ≥0 → Ω → D.H} {N Y : ℝ≥0 → Ω → ℝ}

theorem ener_aemeas [IsProbabilityMeasure P] (S : EnergySol Φ P ℱ h u N) {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ)
    {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) : AEMeasurable (supTo (ener Φ h u N) ρ) P := by
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp (prog_measurable S.prog)
  refine aemeasurable_supTo fun c => ?_
  have ho : IsOpt ℱ fun ω => min c (ρ ω) := isOpt_min (isOpt_const c) hρ
  refine AEMeasurable.add ?_ (aemeas_opt S.mart ho (T := T) fun ω => (min_le_right _ _).trans (hT ω)).aemeasurable
  exact (((measurable_timeLInt_at hgm ho.measurable).ennreal_toReal.div_const 2).const_add _).aemeasurable

/-- The estimate that enters Gronwall's lemma. -/
theorem sup_step [Countable ι] [IsProbabilityMeasure P] {W : ι → ℝ≥0 → Ω → ℝ} (S : EnergySol Φ P ℱ h u N)
    (I : IsItoIntegral ℱ P W (fun k r ω => oneF Φ k (u r ω)) N) {K : ℝ≥0}
    (hK : ∀ v : D.H, (‖Φ.G v‖ₑ ^ 2) ^ 4 ≤ K * (1 + ‖v‖ₑ ^ 8)
      ∧ (‖v‖ₑ ^ 2 * ‖Φ.G v‖ₑ ^ 2) ^ 2 ≤ K * (1 + ‖v‖ₑ ^ 8))
    {ρ : Ω → ℝ≥0} (hρ : IsOpt ℱ ρ) {s T : ℝ≥0} (hs : s ≤ T) :
    ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (ρ ω) s) ω ^ 4 ∂P
      ≤ 256 * ENNReal.ofReal (‖h‖ ^ 2 / 2) ^ 4 + 256 * (T ^ 3 * K + 2 ^ 16 * (T * K)) *
          (T + 16 * timeLInt s fun r => ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (ρ ω) r) ω ^ 4 ∂P) := by
  set ρ' : Ω → ℝ≥0 := fun ω => min (ρ ω) s with hρ'
  have ho : IsOpt ℱ ρ' := isOpt_min hρ (isOpt_const s)
  have hos : ∀ ω, ρ' ω ≤ s := fun ω => min_le_right _ _
  have hum := prog_measurable S.prog
  have hur : ∀ ω, Measurable fun r : ℝ => u r.toNNReal ω := fun ω =>
    hum.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) := (measurable_normG Φ).comp hum
  have hGr : ∀ ω, Measurable fun r : ℝ => ‖Φ.G (u r.toNNReal ω)‖ₑ ^ 2 := fun ω => (measurable_normG Φ).comp (hur ω)
  set q : ℝ≥0 → Ω → ℝ≥0∞ := fun r ω => 1 + ‖u r ω‖ₑ ^ 8 with hq
  have hqm : Measurable (Function.uncurry q) := (hum.enorm.pow_const 8).const_add 1
  set J : ℝ≥0∞ := ∫⁻ ω, timeLInt (ρ' ω) (fun r => q r ω) ∂P with hJ
  have B := ito_brk I
  have hqi : ∀ (c : ℝ≥0∞) (_ : c ≠ ⊤) (ω : Ω) (t : ℝ≥0), timeLInt t (fun r => c * q r ω) = c * timeLInt t fun r => q r ω :=
    fun c hc ω t => lintegral_const_mul' _ _ hc
  -- the integrated coefficient
  have hG4 : ∀ ω, (timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ^ 4 ≤ T ^ 3 * K * timeLInt (ρ' ω) fun r => q r ω := by
    intro ω
    have h0 : ((ρ' ω : ℝ≥0) : ℝ≥0∞) ≤ T := by exact_mod_cast (hos ω).trans hs
    have h1 := timeLInt_sq_le (g := fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) (hGr ω) (ρ' ω)
    have h2 := timeLInt_sq_le (g := fun r => (‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2) ((hGr ω).pow_const 2) (ρ' ω)
    calc _ = ((timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ (ρ' ω * timeLInt (ρ' ω) fun r => (‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2) ^ 2 := by gcongr
      _ = (ρ' ω : ℝ≥0∞) ^ 2 * (timeLInt (ρ' ω) fun r => (‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2) ^ 2 := mul_pow _ _ _
      _ ≤ (ρ' ω : ℝ≥0∞) ^ 2 * (ρ' ω * timeLInt (ρ' ω) fun r => ((‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2) ^ 2) := by gcongr
      _ ≤ T ^ 2 * (T * timeLInt (ρ' ω) fun r => K * q r ω) := by
          gcongr
          refine lintegral_mono fun r => ?_
          exact (le_of_eq (pow_mul _ 2 2).symm).trans (hK (u r.toNNReal ω)).1
      _ = _ := by rw [hqi _ ENNReal.coe_ne_top]; ring
  have hN2 : ∀ ω, (timeLInt (ρ' ω) fun r => dens (fun k r ω => oneF Φ k (u r ω)) r ω) ^ 2
      ≤ T * K * timeLInt (ρ' ω) fun r => q r ω := by
    intro ω
    have h0 : ((ρ' ω : ℝ≥0) : ℝ≥0∞) ≤ T := by exact_mod_cast (hos ω).trans hs
    calc _ ≤ (timeLInt (ρ' ω) fun r => ‖u r ω‖ₑ ^ 2 * ‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2 := by
          gcongr
          exact lintegral_mono fun r => oneF_le Φ _
      _ ≤ ρ' ω * timeLInt (ρ' ω) fun r => (‖u r ω‖ₑ ^ 2 * ‖Φ.G (u r ω)‖ₑ ^ 2) ^ 2 :=
          timeLInt_sq_le (((hur ω).enorm.pow_const 2).mul (hGr ω)) _
      _ ≤ T * timeLInt (ρ' ω) fun r => K * q r ω := by
          gcongr
          exact lintegral_mono fun r => (hK _).2
      _ = _ := by rw [hqi _ ENNReal.coe_ne_top]; ring
  -- the path estimate
  have hpath : ∀ᵐ ω ∂P, supTo (ener Φ h u N) ρ' ω ≤ ENNReal.ofReal (‖h‖ ^ 2 / 2)
      + (timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) + absSup N ρ' ω := by
    filter_upwards [S.mart.1] with ω hc
    refine supTo_le fun t ht => ?_
    unfold ener
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)) ?_)
    · refine le_trans (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)) ?_
      exact ENNReal.ofReal_toReal_le.trans (timeLInt_mono_time ht)
    · exact (Real.ofReal_le_enorm _).trans (le_absSup hc ht)
  have hJle : J ≤ T + 16 * timeLInt s fun r => ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (ρ ω) r) ω ^ 4 ∂P := by
    refine (stop_tonelli hqm hρ.measurable s (b := fun r => 1 + 16 *
      ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (ρ ω) r) ω ^ 4 ∂P) fun r _ => ?_).trans ?_
    · obtain ⟨Y, -, hYe⟩ := exists_adapted S.mart
      refine le_trans (lintegral_mono_ae ?_) (lintegral_affine (P := P) 1 16 (by simp) _).le
      filter_upwards [S.path hYe] with ω ⟨h1, _, _, h2⟩
      by_cases h3 : r ≤ ρ ω
      · rw [indicator_of_mem (show ω ∈ {ω | r ≤ ρ ω} from h3)]
        simp only [hq]
        gcongr
        have h4 := le_supTo (X := ener Φ h u N) (ρ := fun ω => min (ρ ω) r) h1 (t := r) (le_min h3 le_rfl)
        have h5 : ‖u r ω‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal (ener Φ h u N r ω) := by
          have h6 : 2 * ENNReal.ofReal (ener Φ h u N r ω) = ENNReal.ofReal (2 * ener Φ h u N r ω) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
          rw [enorm_sq, h6]
          exact ENNReal.ofReal_le_ofReal (by linarith [h2 r])
        calc ‖u r ω‖ₑ ^ 8 = (‖u r ω‖ₑ ^ 2) ^ 4 := by rw [← pow_mul]
          _ ≤ (2 * supTo (ener Φ h u N) (fun ω => min (ρ ω) r) ω) ^ 4 := by gcongr; exact h5.trans (by gcongr)
          _ = _ := by rw [mul_pow]; norm_num
      · rw [indicator_of_notMem (show ω ∉ {ω | r ≤ ρ ω} from h3)]
        exact zero_le
    · simp only [timeLInt]
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by simp), setLIntegral_const,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal, one_mul]
      gcongr
  have hAm : Measurable fun ω => timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2 := measurable_timeLInt_at hgm ho.measurable
  calc ∫⁻ ω, supTo (ener Φ h u N) ρ' ω ^ 4 ∂P
      ≤ ∫⁻ ω, (256 * ENNReal.ofReal (‖h‖ ^ 2 / 2) ^ 4 + 256 * ((timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ^ 4
          + absSup N ρ' ω ^ 4)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpath] with ω h1
        refine (pow_le_pow_left' h1 4).trans ((add_three_pow_le _ _ _).trans (le_of_eq ?_))
        ring
    _ = 256 * ENNReal.ofReal (‖h‖ ^ 2 / 2) ^ 4 + 256 * (∫⁻ ω, (timeLInt (ρ' ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ^ 4 ∂P
          + ∫⁻ ω, absSup N ρ' ω ^ 4 ∂P) := by
        rw [lintegral_affine _ _ (by simp), lintegral_add_left (hAm.pow_const 4)]
    _ ≤ 256 * ENNReal.ofReal (‖h‖ ^ 2 / 2) ^ 4 + 256 * (T ^ 3 * K * J + 2 ^ 16 * (T * K * J)) := by
        gcongr
        · rw [hJ, ← lintegral_const_mul' _ _ (by finiteness)]
          exact lintegral_mono hG4
        · refine (bdg_four B ho hos).trans ?_
          gcongr
          rw [hJ, ← lintegral_const_mul' _ _ (by finiteness)]
          exact lintegral_mono hN2
    _ = 256 * ENNReal.ofReal (‖h‖ ^ 2 / 2) ^ 4 + 256 * (T ^ 3 * K + 2 ^ 16 * (T * K)) * J := by ring
    _ ≤ _ := by gcongr

/-- **Fourth moments of the supremum of the energy, uniformly in the solution.** -/
theorem ener_four [Countable ι] (Φ : Diffusion D ι) (A : ℝ) (T : ℝ≥0) : ∃ C : ℝ≥0, ∀ (Ω : Type)
    (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 mΩ)
    (W : ι → ℝ≥0 → Ω → ℝ) (h : D.H) (u : ℝ≥0 → Ω → D.H) (N : ℝ≥0 → Ω → ℝ), ‖h‖ ≤ A →
    EnergySol Φ P ℱ h u N → IsItoIntegral ℱ P W (fun k r ω => oneF Φ k (u r ω)) N →
    ∫⁻ ω, supTo (ener Φ h u N) (fun _ => T) ω ^ 4 ∂P ≤ C := by
  obtain ⟨K, hK⟩ := exists_growth Φ
  set H : ℝ≥0 := 256 * (A ^ 2 / 2).toNNReal ^ 4 with hH
  set κ : ℝ≥0 := 256 * (T ^ 3 * K + 2 ^ 16 * (T * K)) with hκ
  set b : ℝ≥0 := 16 * κ + 1 with hb
  refine ⟨(Real.exp (2 * b * T)).toNNReal * (2 * (H + κ * T)), ?_⟩
  intro Ω mΩ P hP ℱ W h u N hA S I
  obtain ⟨Y, hY, hYe⟩ := exists_adapted S.mart
  have hpath := S.path hYe
  set r : ℕ → ℝ := fun n => ‖h‖ ^ 2 / 2 + n with hr
  set τ : ℕ → Ω → ℝ≥0 := fun n => eTime Φ h u Y T (r n) with hτ
  have hτo : ∀ n, IsOpt ℱ (τ n) := fun n => eTime_opt S hY T _
  have key : ∀ n, ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (τ n ω) T) ω ^ 4 ∂P
      ≤ ENNReal.ofReal (Real.exp (2 * b * T)) * (2 * (H + κ * T : ℝ≥0)) := by
    intro n
    have hR : ‖h‖ ^ 2 / 2 ≤ r n := le_add_of_nonneg_right n.cast_nonneg
    refine gronwall (y := fun t => ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (τ n ω) t) ω ^ 4 ∂P) (T := T)
      (K := ENNReal.ofReal (r n) ^ 4) (by positivity) (by finiteness) (fun s _ => ?_) (fun s hs => ?_) le_rfl
    · calc ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (τ n ω) s) ω ^ 4 ∂P
          ≤ ∫⁻ _, ENNReal.ofReal (r n) ^ 4 ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hpath] with ω ⟨h1, h2, h3, _⟩
            gcongr
            refine supTo_le fun t ht => ENNReal.ofReal_le_ofReal ?_
            exact le_at_first h1 h2 (by rw [h3]; exact hR) (ht.trans (min_le_left _ _))
        _ = _ := by simp
    · refine (sup_step S I hK (hτo n) hs).trans ?_
      have h1 : 256 * ENNReal.ofReal (‖h‖ ^ 2 / 2) ^ 4 ≤ (H : ℝ≥0∞) := by
        rw [hH]
        push_cast
        gcongr
        exact ENNReal.ofReal_le_ofReal (by gcongr)
      have h2 : (256 : ℝ≥0∞) * (T ^ 3 * K + 2 ^ 16 * (T * K)) = κ := by rw [hκ]; push_cast; ring
      rw [h2]
      set z := timeLInt s fun r => ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (τ n ω) r) ω ^ 4 ∂P with hz
      calc _ ≤ (H : ℝ≥0∞) + κ * (T + 16 * z) := by gcongr
        _ = ((H + κ * T : ℝ≥0) : ℝ≥0∞) + (16 * κ) * z := by push_cast; ring
        _ ≤ _ := by
            gcongr
            rw [hb]; push_cast; exact le_self_add
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, supTo (ener Φ h u N) (fun _ => T) ω
      = supTo (ener Φ h u N) (fun ω => min (τ n ω) T) ω := by
    filter_upwards [hpath] with ω ⟨h3, h4, _, _⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn h3.continuousOn
    filter_upwards [eventually_ge_atTop ⌈C⌉₊] with n hn
    have h5 : τ n ω = T := by
      refine first_eq (τ := fun _ => T) fun t ht => ?_
      rw [h4]
      have h9 := (le_abs_self _).trans (hC t ⟨zero_le, ht⟩)
      have h10 : C ≤ n := (Nat.le_ceil C).trans (by exact_mod_cast hn)
      have h11 : (0 : ℝ) ≤ ‖h‖ ^ 2 / 2 := by positivity
      simp only [hr]
      linarith
    simp only [supTo, h5, min_self]
  have hm : ∀ n, AEMeasurable (supTo (ener Φ h u N) fun ω => min (τ n ω) T) P := fun n =>
    ener_aemeas S (isOpt_min (hτo n) (isOpt_const T)) (T := T) fun ω => min_le_right _ _
  calc ∫⁻ ω, supTo (ener Φ h u N) (fun _ => T) ω ^ 4 ∂P
      = ∫⁻ ω, liminf (fun n => supTo (ener Φ h u N) (fun ω => min (τ n ω) T) ω ^ 4) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hev] with ω hω
        have h1 : ∀ᶠ n in atTop, supTo (ener Φ h u N) (fun ω => min (τ n ω) T) ω ^ 4
            = supTo (ener Φ h u N) (fun _ => T) ω ^ 4 := hω.mono fun n hn => by rw [hn]
        rw [liminf_congr h1, liminf_const]
    _ ≤ liminf (fun n => ∫⁻ ω, supTo (ener Φ h u N) (fun ω => min (τ n ω) T) ω ^ 4 ∂P) atTop :=
        lintegral_liminf_le' fun n => (hm n).pow_const 4
    _ ≤ ENNReal.ofReal (Real.exp (2 * b * T)) * (2 * (H + κ * T : ℝ≥0)) :=
        (liminf_le_liminf (Eventually.of_forall key)).trans (by simp)
    _ = _ := by push_cast; rfl

end NoFeller.Exa
