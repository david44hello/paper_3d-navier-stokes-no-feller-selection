-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Moments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# One coordinate of the velocity and of the solution of the linear equation

With `u = h + ∫ a + M` and `z = -μ ∫ z + M` the function `u z - z² / 2` is the integral of `a z - μ u z + μ z²` plus
`h M(t) + ∫ a(r) (M(t) - M(r)) dr + M(t)² / 2`. At a bounded first passage time the last three terms have the
means `0`, `0` and `c E τ / 2`.
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

/-! ### One path -/

/-- The product rule for two integrals. -/
theorem prod_int {f g : ℝ → ℝ} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    (∫ r in (0 : ℝ)..t, f r) * ∫ r in (0 : ℝ)..t, g r
      = ∫ r in (0 : ℝ)..t, (f r * (∫ s in (0 : ℝ)..r, g s) + (∫ s in (0 : ℝ)..r, f s) * g r) := by
  have h1 := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h2 := hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h3 := h1.integral_deriv_mul_eq_sub h2
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h3
  rw [← h3]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with r h4 h5 h6
  have h7 := uIoc_subset_uIcc h6
  rw [(h4 h7 0 left_mem_uIcc).deriv, (h5 h7 0 left_mem_uIcc).deriv]

/-- **The identity on one path.** -/
theorem path_id {μ h : ℝ} {u z m a : ℝ≥0 → ℝ} (hz : Continuous z) (hu : Continuous u) (hm : Continuous m)
    (hez : ∀ t, z t = -μ * timeInt t z + m t) (heu : ∀ t, u t = h + timeInt t a + m t) (t : ℝ≥0)
    (ha : IntervalIntegrable (fun r : ℝ => a r.toNNReal) volume 0 t) :
    u t * z t - z t ^ 2 / 2 = timeInt t (fun r => a r * z r - μ * (u r * z r) + μ * z r ^ 2)
      + (h * m t + timeInt t (fun r => a r * (m t - m r)) + m t ^ 2 / 2) := by
  have hc : ∀ f : ℝ≥0 → ℝ, Continuous f → Continuous fun r : ℝ => f r.toNNReal := fun f hf =>
    hf.comp continuous_real_toNNReal
  have iz : IntervalIntegrable (fun r : ℝ => -μ * z r.toNNReal) volume 0 t :=
    (continuous_const.mul (hc z hz)).intervalIntegrable _ _
  have h1 := prod_int ha iz
  have h2 := prod_int iz iz
  simp only [timeInt_eq_interval] at hez heu ⊢
  have ez : ∀ r ∈ uIcc (0 : ℝ) t, ∫ s in (0 : ℝ)..r, -μ * z s.toNNReal = z r.toNNReal - m r.toNNReal := fun r hr => by
    rw [uIcc_of_le t.coe_nonneg] at hr
    have h3 := hez r.toNNReal
    rw [Real.coe_toNNReal _ hr.1] at h3
    rw [intervalIntegral.integral_const_mul, h3]
    ring
  have eu : ∀ r ∈ uIcc (0 : ℝ) t, ∫ s in (0 : ℝ)..r, a s.toNNReal = u r.toNNReal - h - m r.toNNReal := fun r hr => by
    rw [uIcc_of_le t.coe_nonneg] at hr
    have h3 := heu r.toNNReal
    rw [Real.coe_toNNReal _ hr.1] at h3
    rw [h3]
    ring
  have h4 := ez t right_mem_uIcc
  have h5 := eu t right_mem_uIcc
  rw [Real.toNNReal_coe] at h4 h5
  have j1 : ∀ f : ℝ≥0 → ℝ, Continuous f → IntervalIntegrable (fun r : ℝ => a r.toNNReal * f r.toNNReal) volume 0 t :=
    fun f hf => ha.mul_continuousOn (hc f hf).continuousOn
  have j2 : ∀ f : ℝ≥0 → ℝ, Continuous f → IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 t :=
    fun f hf => (hc f hf).intervalIntegrable _ _
  have e1 : (∫ r in (0 : ℝ)..t, (a r.toNNReal * (∫ s in (0 : ℝ)..r, -μ * z s.toNNReal)
        + (∫ s in (0 : ℝ)..r, a s.toNNReal) * (-μ * z r.toNNReal)))
      = ∫ r in (0 : ℝ)..t, (a r.toNNReal * (z r.toNNReal - m r.toNNReal)
        + (u r.toNNReal - h - m r.toNNReal) * (-μ * z r.toNNReal)) :=
    intervalIntegral.integral_congr fun r hr => by simp only [ez r hr, eu r hr]
  have e2 : (∫ r in (0 : ℝ)..t, (-μ * z r.toNNReal * (∫ s in (0 : ℝ)..r, -μ * z s.toNNReal)
        + (∫ s in (0 : ℝ)..r, -μ * z s.toNNReal) * (-μ * z r.toNNReal)))
      = ∫ r in (0 : ℝ)..t, 2 * (-μ * z r.toNNReal * (z r.toNNReal - m r.toNNReal)) :=
    intervalIntegral.integral_congr fun r hr => by simp only [ez r hr]; ring
  rw [e1, h4, h5] at h1
  rw [e2, h4] at h2
  -- the three integrals
  set K : ℝ := ∫ r in (0 : ℝ)..t, (a r.toNNReal * z r.toNNReal - μ * (u r.toNNReal * z r.toNNReal)
    + μ * z r.toNNReal ^ 2) with hK
  have k1 : ∫ r in (0 : ℝ)..t, (a r.toNNReal * (z r.toNNReal - m r.toNNReal)
        + (u r.toNNReal - h - m r.toNNReal) * (-μ * z r.toNNReal))
      = K - (∫ r in (0 : ℝ)..t, a r.toNNReal * m r.toNNReal) - h * (∫ r in (0 : ℝ)..t, -μ * z r.toNNReal)
        + ∫ r in (0 : ℝ)..t, -μ * z r.toNNReal * (z r.toNNReal - m r.toNNReal) := by
    have i1 := j1 z hz
    have i2 := j1 m hm
    have i3 : IntervalIntegrable (fun r : ℝ => μ * (u r.toNNReal * z r.toNNReal)) volume 0 t :=
      j2 (fun r => μ * (u r * z r)) (by fun_prop)
    have i4 : IntervalIntegrable (fun r : ℝ => μ * z r.toNNReal ^ 2) volume 0 t :=
      j2 (fun r => μ * z r ^ 2) (by fun_prop)
    have i5 : IntervalIntegrable (fun r : ℝ => -μ * z r.toNNReal * (z r.toNNReal - m r.toNNReal)) volume 0 t :=
      j2 (fun r => -μ * z r * (z r - m r)) (by fun_prop)
    rw [hK, ← intervalIntegral.integral_const_mul h, ← intervalIntegral.integral_sub ((i1.sub i3).add i4) i2,
      ← intervalIntegral.integral_sub (((i1.sub i3).add i4).sub i2) (iz.const_mul h),
      ← intervalIntegral.integral_add ((((i1.sub i3).add i4).sub i2).sub (iz.const_mul h)) i5]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  have k2 : ∫ r in (0 : ℝ)..t, a r.toNNReal * (m t - m r.toNNReal)
      = (u t - h - m t) * m t - ∫ r in (0 : ℝ)..t, a r.toNNReal * m r.toNNReal := by
    rw [← h5, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (ha.mul_const _) (j1 m hm)]
    exact intervalIntegral.integral_congr fun r _ => by ring
  rw [k1, h4] at h1
  rw [intervalIntegral.integral_const_mul] at h2
  rw [k2]
  linear_combination h1 - h2 / 2

/-! ### The means -/

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {c : ℝ} {τ : Ω → ℝ≥0} {T : ℝ≥0}

/-- The martingale after time `r`, up to `τ`, is orthogonal to the past of `r`. -/
theorem future_zero [IsProbabilityMeasure P] (h : Sq ℱ P M fun _ _ => c) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T)
    {r : ℝ≥0} {g : Ω → ℝ} (hg : Measurable[ℱ r] g) {K : ℝ} (hK : ∀ ω, |g ω| ≤ K) :
    ∫ ω, (if r ≤ τ ω then g ω * (M (τ ω) ω - M r ω) else 0) ∂P = 0 := by
  classical
  have hB : MeasurableSet[ℱ r] {ω | r ≤ τ ω} := by
    have : {ω | r ≤ τ ω} = {ω | τ ω < r}ᶜ := by ext ω; simp
    rw [this]
    exact (hτ r).compl
  have i1 := (mart_sample_opt h.mart h.cont hτ hT).1
  set X : Ω → ℝ := {ω | r ≤ τ ω}.indicator fun ω => M (τ ω) ω - M r ω with hX
  have hXi : Integrable X P := (i1.sub (h.mart.integrable r)).indicator (ℱ.le r _ hB)
  have h1 : ∀ s, MeasurableSet[ℱ r] s → ∫ ω in s, X ω ∂P = 0 := fun s hs => by
    set A : Set Ω := s ∩ {ω | r ≤ τ ω} with hA
    have hAm : MeasurableSet[ℱ r] A := hs.inter hB
    set ρ : Ω → ℝ≥0 := fun ω => if ω ∈ A then τ ω else r with hρ
    have hρo : IsOpt ℱ ρ := fun t => by
      by_cases ht : t ≤ r
      · have : {ω | ρ ω < t} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hρ]
          split_ifs with h2
          · exact ht.trans h2.2
          · exact ht
        rw [this]
        exact @MeasurableSet.empty _ (ℱ t)
      · rw [not_le] at ht
        have : {ω | ρ ω < t} = (A ∩ {ω | τ ω < t}) ∪ Aᶜ := by
          ext ω
          simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, hρ]
          by_cases h2 : ω ∈ A <;> simp [h2, ht]
        rw [this]
        exact ((ℱ.mono ht.le _ hAm).inter (hτ t)).union (ℱ.mono ht.le _ hAm).compl
    have hρT : ∀ ω, ρ ω ≤ max T r := fun ω => by
      simp only [hρ]
      split_ifs
      · exact (hT ω).trans (le_max_left _ _)
      · exact le_max_right _ _
    have h2 := mart_sample_opt h.mart h.cont hρo hρT
    have h3 := mart_sample_opt h.mart h.cont (isOpt_const r) fun _ => le_rfl
    have h4 : ∀ ω, s.indicator X ω = M (ρ ω) ω - M r ω := fun ω => by
      by_cases h5 : ω ∈ s
      · by_cases h6 : r ≤ τ ω
        · have h7 : ω ∈ A := ⟨h5, h6⟩
          rw [indicator_of_mem h5, hX, indicator_of_mem (by exact h6)]
          simp only [hρ, h7, if_true]
        · have h7 : ω ∉ A := fun h8 => h6 h8.2
          rw [indicator_of_mem h5, hX, indicator_of_notMem (by exact h6)]
          simp only [hρ, h7, if_false, sub_self]
      · have h7 : ω ∉ A := fun h8 => h5 h8.1
        rw [indicator_of_notMem h5]
        simp only [hρ, h7, if_false, sub_self]
    rw [← integral_indicator (ℱ.le r _ hs)]
    simp only [h4]
    rw [integral_sub h2.1 h3.1, h2.2, h3.2, sub_self]
  have h2 : (0 : Ω → ℝ) =ᵐ[P] P[X | ℱ r] :=
    ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le r) hXi (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => by rw [h1 s hs]; simp) aestronglyMeasurable_zero
  have hgi : Integrable (g * X) P := by
    refine hXi.bdd_mul (c := K) (hg.mono (ℱ.le r) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hK ω
  have h3 := condExp_mul_of_stronglyMeasurable_left (m := ℱ r) hg.stronglyMeasurable hgi hXi
  calc ∫ ω, (if r ≤ τ ω then g ω * (M (τ ω) ω - M r ω) else 0) ∂P = ∫ ω, (g * X) ω ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [Pi.mul_apply, hX, indicator_apply, mem_ofPred_eq, mul_ite, mul_zero]
    _ = ∫ ω, (P[g * X | ℱ r]) ω ∂P := (integral_condExp (ℱ.le r)).symm
    _ = ∫ ω, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, h3] with ω h4 h5
        rw [h5, Pi.mul_apply, ← h4]
        simp
    _ = 0 := by simp

/-- The mean of the cross term. -/
theorem cross_zero [IsProbabilityMeasure P] (h : Sq ℱ P M fun _ _ => c) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T)
    {b : ℝ≥0 → Ω → ℝ} (hbm : Measurable (Function.uncurry b)) (hb : ∀ r, Measurable[ℱ r] (b r)) {K : ℝ}
    (hK : ∀ r ω, |b r ω| ≤ K) :
    Integrable (fun ω => timeInt (τ ω) fun r => b r ω * (M (τ ω) ω - M r ω)) P ∧
      ∫ ω, timeInt (τ ω) (fun r => b r ω * (M (τ ω) ω - M r ω)) ∂P = 0 := by
  classical
  obtain ⟨M', hMm, hMc, hMe⟩ := exists_cont_mod (P := P) h.measurable h.cont
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) T) with hν
  set F : Ω × ℝ → ℝ := fun p =>
    if p.2.toNNReal ≤ τ p.1 then b p.2.toNNReal p.1 * (M' (τ p.1) p.1 - M' p.2.toNNReal p.1) else 0 with hF
  have m1 : Measurable fun p : Ω × ℝ => (p.2.toNNReal, p.1) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have m2 : Measurable fun ω => M' (τ ω) ω := hMm.comp (hτ.measurable.prodMk measurable_id)
  have hFm : Measurable F := Measurable.ite
    (measurableSet_le (measurable_real_toNNReal.comp measurable_snd) (hτ.measurable.comp measurable_fst))
    ((hbm.comp m1).mul ((m2.comp measurable_fst).sub (hMm.comp m1))) measurable_const
  -- the integral over the time
  have e1 : ∀ᵐ ω ∂P, timeInt (τ ω) (fun r => b r ω * (M (τ ω) ω - M r ω)) = ∫ r, F (ω, r) ∂ν := by
    filter_upwards [hMe] with ω h1
    rw [timeInt, hν, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [hF, h1, indicator_apply, mem_Icc]
    have hTω : (τ ω : ℝ) ≤ T := by exact_mod_cast hT ω
    by_cases h2 : r ≤ τ ω
    · have h3 : r.toNNReal ≤ τ ω := Real.toNNReal_le_iff_le_coe.2 h2
      simp [h2, h3, h2.trans hTω]
    · have h3 : ¬ r.toNNReal ≤ τ ω := fun h4 => h2 (Real.toNNReal_le_iff_le_coe.1 h4)
      simp [h2, h3]
  -- integrability
  have i1 : Integrable (fun ω => M' (τ ω) ω) P := (mart_sample_opt h.mart h.cont hτ hT).1.congr (by
    filter_upwards [hMe] with ω h1 using (h1 _).symm)
  have hx : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ 4 := fun x => by
    rcases le_total x 1 with h1 | h1
    · exact h1.trans le_self_add
    · exact (le_self_pow₀ h1 (by norm_num)).trans le_add_self
  have i2 : Integrable (fun p : Ω × ℝ => M' p.2.toNNReal p.1) (P.prod ν) := by
    refine ⟨(hMm.comp m1).aestronglyMeasurable, ?_⟩
    have h0 : AEMeasurable (fun p : Ω × ℝ => ‖M' p.2.toNNReal p.1‖ₑ) (P.prod ν) := (hMm.comp m1).enorm.aemeasurable
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ h0]
    set B : ℝ≥0∞ := 4096 * (T * ∫⁻ ω, timeLInt T (fun _ => ENNReal.ofReal c ^ 2) ∂P) with hB
    have hBf : B < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) (h.fin T))
    calc ∫⁻ r, ∫⁻ ω, ‖M' r.toNNReal ω‖ₑ ∂P ∂ν ≤ ∫⁻ _, (1 + B) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          calc ∫⁻ ω, ‖M' r.toNNReal ω‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖M r.toNNReal ω‖ₑ ^ 4) ∂P := by
                refine lintegral_mono_ae ?_
                filter_upwards [hMe] with ω h1
                rw [h1]
                exact hx _
            _ ≤ 1 + B := by
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
                gcongr
                exact h.pt_le T (Real.toNNReal_le_iff_le_coe.2 hr.2)
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨by simp, hBf⟩) (measure_lt_top _ _)
  have hFi : Integrable F (P.prod ν) := by
    refine Integrable.mono' (((i1.comp_fst ν).norm.add i2.norm).const_mul K) hFm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 p.1)
    simp only [hF, Pi.add_apply]
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hK _ _) (norm_sub_le _ _) (norm_nonneg _) hK0
    · rw [norm_zero]
      positivity
  refine ⟨hFi.integral_prod_left.congr (by filter_upwards [e1] with ω h1 using h1.symm), ?_⟩
  rw [integral_congr_ae e1, ← integral_prod F hFi, integral_prod_symm F hFi]
  refine (integral_congr_ae (ae_of_all _ fun r => ?_)).trans (integral_zero _ _)
  refine Eq.trans (integral_congr_ae ?_) (future_zero h hτ hT (hb r.toNNReal) (hK r.toNNReal))
  filter_upwards [hMe] with ω h1
  simp only [hF, h1]

theorem timeInt_const (t : ℝ≥0) (c : ℝ) : timeInt t (fun _ => c) = c * t := by
  simp [timeInt, mul_comm]

/-- **The mean of one coordinate.** -/
theorem coord_mean [IsProbabilityMeasure P] (h : Sq ℱ P M fun _ _ => c) (hτ : IsOpt ℱ τ) (hT : ∀ ω, τ ω ≤ T)
    {a u z : ℝ≥0 → Ω → ℝ} (ham : Measurable (Function.uncurry a)) (haa : ∀ r, Measurable[ℱ r] (a r)) {K : ℝ}
    (haK : ∀ᵐ ω ∂P, ∀ r ≤ τ ω, |a r ω| ≤ K) {μ x : ℝ}
    (hz : ∀ᵐ ω ∂P, (Continuous fun t => z t ω) ∧ ∀ t, z t ω = -μ * timeInt t (fun r => z r ω) + M t ω)
    (hu : ∀ᵐ ω ∂P, (Continuous fun t => u t ω) ∧ ∀ t, u t ω = x + timeInt t (fun r => a r ω) + M t ω) :
    Integrable (fun ω => u (τ ω) ω * z (τ ω) ω - z (τ ω) ω ^ 2 / 2
        - timeInt (τ ω) (fun r => a r ω * z r ω - μ * (u r ω * z r ω) + μ * z r ω ^ 2)) P ∧
      ∫ ω, (u (τ ω) ω * z (τ ω) ω - z (τ ω) ω ^ 2 / 2
        - timeInt (τ ω) (fun r => a r ω * z r ω - μ * (u r ω * z r ω) + μ * z r ω ^ 2)) ∂P
          = c * (∫ ω, (τ ω : ℝ) ∂P) / 2 := by
  set b : ℝ≥0 → Ω → ℝ := fun r ω => max (-K) (min K (a r ω)) with hb
  have hbK : ∀ r ω, |b r ω| ≤ |K| := fun r ω => abs_le.2 ⟨(neg_abs_le K |> fun _ => by
      simp only [hb]; exact (neg_le_neg (le_abs_self K)).trans (le_max_left _ _)), by
      simp only [hb]; exact max_le (neg_le_abs K) ((min_le_left _ _).trans (le_abs_self K))⟩
  obtain ⟨j1, j2⟩ := cross_zero h hτ hT (b := b) (measurable_const.max (measurable_const.min ham))
    (fun r => measurable_const.max (measurable_const.min (haa r))) hbK
  obtain ⟨j3, j4⟩ := mart_sample_opt h.mart h.cont hτ hT
  obtain ⟨j5, j6⟩ := mart_sample_opt h.sq (by
    filter_upwards [h.cont] with ω h1
    simp only [timeInt_const]
    fun_prop) hτ hT
  simp only [timeInt_const] at j5 j6
  have hM0 : ∫ ω, M 0 ω ∂P = 0 := by rw [integral_congr_ae h.zero]; simp
  have hM0' : ∫ ω, (M 0 ω ^ 2 - c * ((0 : ℝ≥0) : ℝ)) ∂P = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h.zero] with ω h1
    simp [h1]
  have jτ : Integrable (fun ω => (τ ω : ℝ)) P := by
    refine Integrable.of_bound (hτ.measurable.coe_nnreal_real.aestronglyMeasurable) (T : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (τ ω).coe_nonneg]
    exact_mod_cast hT ω
  have j7 : Integrable (fun ω => M (τ ω) ω ^ 2) P := by
    refine (j5.add (jτ.const_mul c)).congr (ae_of_all _ fun ω => ?_)
    simp
  have j8 : ∫ ω, M (τ ω) ω ^ 2 ∂P = c * ∫ ω, (τ ω : ℝ) ∂P := by
    have h1 := j6
    rw [hM0', integral_sub j7 (jτ.const_mul c), integral_const_mul] at h1
    linarith
  have key : ∀ᵐ ω ∂P, x * M (τ ω) ω + timeInt (τ ω) (fun r => b r ω * (M (τ ω) ω - M r ω)) + M (τ ω) ω ^ 2 / 2
      = u (τ ω) ω * z (τ ω) ω - z (τ ω) ω ^ 2 / 2
        - timeInt (τ ω) (fun r => a r ω * z r ω - μ * (u r ω * z r ω) + μ * z r ω ^ 2) := by
    filter_upwards [haK, hz, hu, h.cont] with ω h1 h2 h3 h4
    have h5 : ∀ r : ℝ, r ∈ Icc (0 : ℝ) (τ ω) → r.toNNReal ≤ τ ω := fun r hr => Real.toNNReal_le_iff_le_coe.2 hr.2
    have ha : IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume 0 (τ ω) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (τ ω).coe_nonneg]
      refine Integrable.of_bound ((meas_path ham ω).comp measurable_real_toNNReal).aestronglyMeasurable K ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact h1 _ (h5 r hr)
    have h6 := path_id h2.1 h3.1 h4 h2.2 h3.2 (τ ω) ha
    have h7 : timeInt (τ ω) (fun r => b r ω * (M (τ ω) ω - M r ω))
        = timeInt (τ ω) (fun r => a r ω * (M (τ ω) ω - M r ω)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have h8 := abs_le.1 (h1 _ (h5 r hr))
      simp only [hb]
      rw [min_eq_right h8.2, max_eq_right h8.1]
    rw [h7, h6]
    ring
  have i0 : Integrable (fun ω => x * M (τ ω) ω + timeInt (τ ω) (fun r => b r ω * (M (τ ω) ω - M r ω))) P :=
    (j3.const_mul x).add j1
  have i := i0.add (j7.div_const 2)
  refine ⟨i.congr key, ?_⟩
  rw [← integral_congr_ae key, integral_add i0 (j7.div_const 2),
    integral_add (j3.const_mul x) j1, integral_const_mul, integral_div, j2, j4, hM0, j8]
  ring

end NoFeller.Rom
