-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Nice

@[expose] public section

/-!
# An Itô integral against sums of increments

For bounded step integrands `H` with the sum `S = ∑ g (Wᵏ(t') - Wᵏ(t))` one has
`E |N(T) - S|² = E ∫₀ᵀ ∑ₖ |fₖ - Hₖ|²`.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ} {f : ι → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}

/-! ### Squares -/

theorem integral_sq_sub {X : Type*} {_ : MeasurableSpace X} {μ : Measure X} {a b : X → ℝ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) : ∫ x, (a x - b x) ^ 2 ∂μ = ∫ x, a x ^ 2 ∂μ + ∫ x, b x ^ 2 ∂μ - 2 * ∫ x, a x * b x ∂μ := by
  have i1 : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have i2 : Integrable (fun x => b x ^ 2) μ := hb.integrable_sq
  have i3 : Integrable (fun x => 2 * (a x * b x)) μ := (ha.integrable_mul hb).const_mul 2
  have i4 : Integrable (fun x => a x ^ 2 + b x ^ 2) μ := i1.add i2
  have e : ∀ x, (a x - b x) ^ 2 = a x ^ 2 + b x ^ 2 - 2 * (a x * b x) := fun x => by ring
  simp only [e]
  rw [integral_sub i4 i3, integral_add i1 i2, integral_const_mul]

theorem integral_sq_add {X : Type*} {_ : MeasurableSpace X} {μ : Measure X} {a b : X → ℝ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) : ∫ x, (a x + b x) ^ 2 ∂μ = ∫ x, a x ^ 2 ∂μ + ∫ x, b x ^ 2 ∂μ + 2 * ∫ x, a x * b x ∂μ := by
  have i1 : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have i2 : Integrable (fun x => b x ^ 2) μ := hb.integrable_sq
  have i3 : Integrable (fun x => 2 * (a x * b x)) μ := (ha.integrable_mul hb).const_mul 2
  have i4 : Integrable (fun x => a x ^ 2 + b x ^ 2) μ := i1.add i2
  have e : ∀ x, (a x + b x) ^ 2 = a x ^ 2 + b x ^ 2 + 2 * (a x * b x) := fun x => by ring
  simp only [e]
  rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul]

/-! ### Products with bounded functions -/

theorem bdd_mul_memLp {g X : Ω → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ ω, |g ω| ≤ c) {p : ℝ≥0∞}
    (hX : MemLp X p P) : MemLp (fun ω => g ω * X ω) p P :=
  hX.of_le_mul (c := c) (hg.aestronglyMeasurable.mul hX.aestronglyMeasurable) (ae_of_all _ fun ω => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc ω) (norm_nonneg _))

/-- Increments of a martingale are orthogonal to bounded functions of the past. -/
theorem orth_bdd [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    {g : Ω → ℝ} (hg : Measurable[ℱ s] g) {c : ℝ} (hc : ∀ ω, |g ω| ≤ c) :
    ∫ ω, g ω * (X t ω - X s ω) ∂P = 0 := by
  have hd : Integrable (X t - X s) P := (hX.integrable t).sub (hX.integrable s)
  have h1 : Integrable (g * (X t - X s)) P :=
    hd.bdd_mul (hg.mono (ℱ.le s) le_rfl).aestronglyMeasurable (ae_of_all _ hc)
  have h2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hg.stronglyMeasurable h1 hd
  have h3 : P[X t - X s | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hX.integrable t) (hX.integrable s) (ℱ s), hX.condExp_ae_eq hst,
      hX.condExp_ae_eq (le_refl s)] with ω h5 h6 h7
    rw [h5, Pi.sub_apply, h6, h7, sub_self]; rfl
  calc ∫ ω, g ω * (X t ω - X s ω) ∂P = ∫ ω, (P[g * (X t - X s) | ℱ s]) ω ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, h3] with ω h5 h6
        rw [h5, Pi.mul_apply, h6]; simp
    _ = 0 := by simp

/-- A bounded function of the past times a function of the future. -/
theorem past_future [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) {s : ℝ≥0} {g Z : Ω → ℝ}
    (hg : Measurable[ℱ s] g) {c : ℝ} (hc : ∀ ω, |g ω| ≤ c) (hZ : Measurable[futureS W s] Z)
    (hZi : Integrable Z P) : ∫ ω, g ω * Z ω ∂P = (∫ ω, g ω ∂P) * ∫ ω, Z ω ∂P := by
  have h1 : Integrable (g * Z) P := hZi.bdd_mul (hg.mono (ℱ.le s) le_rfl).aestronglyMeasurable (ae_of_all _ hc)
  have h2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hg.stronglyMeasurable h1 hZi
  calc ∫ ω, g ω * Z ω ∂P = ∫ ω, (P[g * Z | ℱ s]) ω ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, g ω * ∫ ω, Z ω ∂P ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, condExp_future hW s hZ] with ω h5 h6
        rw [h5, Pi.mul_apply, h6]
    _ = _ := integral_mul_const _ _

/-- The terminal value of `M` against one increment of `V`, when `M V - θ` is a martingale. -/
theorem cross_core [IsProbabilityMeasure P] {M V θ : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hV : Martingale V ℱ P) (hQ : Martingale (fun t ω => M t ω * V t ω - θ t ω) ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hV2 : ∀ t, MemLp (V t) 2 P) (hθ : ∀ t, Integrable (θ t) P) {s t T : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) {g : Ω → ℝ} (hg : Measurable[ℱ s] g) {c : ℝ} (hc : ∀ ω, |g ω| ≤ c) :
    ∫ ω, M T ω * (g ω * (V t ω - V s ω)) ∂P = ∫ ω, g ω * (θ t ω - θ s ω) ∂P := by
  have hgm : Measurable g := hg.mono (ℱ.le s) le_rfl
  have hgt : Measurable[ℱ t] g := hg.mono (ℱ.mono hst) le_rfl
  have hVs : Measurable[ℱ t] (V s) := (hV.1 s).measurable.mono (ℱ.mono hst) le_rfl
  have a1 : MemLp (fun ω => g ω * (V t ω - V s ω)) 2 P := bdd_mul_memLp hgm hc ((hV2 t).sub (hV2 s))
  have a2 : MemLp (fun ω => g ω * V s ω) 2 P := bdd_mul_memLp hgm hc (hV2 s)
  have z1 := mart_orth hM htT (hM2 T) (hM2 t) (hgt.mul ((hV.1 t).measurable.sub hVs)) a1
  have z2 := mart_orth hM hst (hM2 t) (hM2 s) (hg.mul (hV.1 s).measurable) a2
  have z3 := orth_bdd hQ hst hg hc
  have i1 : Integrable (fun ω => g ω * (V t ω - V s ω) * (M T ω - M t ω)) P :=
    a1.integrable_mul ((hM2 T).sub (hM2 t))
  have i2 : Integrable (fun ω => g ω * V s ω * (M t ω - M s ω)) P := a2.integrable_mul ((hM2 t).sub (hM2 s))
  have i3 : Integrable (fun ω => g ω * ((M t ω * V t ω - θ t ω) - (M s ω * V s ω - θ s ω))) P :=
    ((hQ.integrable t).sub (hQ.integrable s)).bdd_mul hgm.aestronglyMeasurable (ae_of_all _ hc)
  have i4 : Integrable (fun ω => g ω * (θ t ω - θ s ω)) P :=
    ((hθ t).sub (hθ s)).bdd_mul hgm.aestronglyMeasurable (ae_of_all _ hc)
  have e : ∀ ω, M T ω * (g ω * (V t ω - V s ω)) = (g ω * (V t ω - V s ω) * (M T ω - M t ω)
      + g ω * ((M t ω * V t ω - θ t ω) - (M s ω * V s ω - θ s ω)) + g ω * (θ t ω - θ s ω))
      - g ω * V s ω * (M t ω - M s ω) := fun ω => by ring
  have i5 : Integrable (fun ω => g ω * (V t ω - V s ω) * (M T ω - M t ω)
      + g ω * ((M t ω * V t ω - θ t ω) - (M s ω * V s ω - θ s ω))) P := i1.add i3
  have i6 : Integrable (fun ω => g ω * (V t ω - V s ω) * (M T ω - M t ω)
      + g ω * ((M t ω * V t ω - θ t ω) - (M s ω * V s ω - θ s ω)) + g ω * (θ t ω - θ s ω)) P := i5.add i4
  simp only [e]
  rw [integral_sub i6 i2, integral_add i5 i4, integral_add i1 i3]
  rw [show ∫ ω, g ω * (V t ω - V s ω) * (M T ω - M t ω) ∂P = 0 from z1,
    show ∫ ω, g ω * V s ω * (M t ω - M s ω) ∂P = 0 from z2, z3]
  ring

/-! ### The space of times and events -/

/-- Times in `[0, T]` and events. -/
noncomputable def tP (P : Measure Ω) (T : ℝ≥0) : Measure (ℝ × Ω) := (volume.restrict (Icc (0 : ℝ) T)).prod P

/-- The integrand as a function of time and event. -/
def onR (f : ι → ℝ≥0 → Ω → ℝ) (k : ι) (p : ℝ × Ω) : ℝ := f k p.1.toNNReal p.2

theorem lintegral_tP [SFinite P] (T : ℝ≥0) {g : ℝ × Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂(tP P T) = ∫⁻ ω, (∫⁻ r in Icc (0 : ℝ) T, g (r, ω)) ∂P :=
  lintegral_prod_symm _ hg.aemeasurable

instance [IsProbabilityMeasure P] (T : ℝ≥0) : IsFiniteMeasure (tP P T) := by unfold tP; infer_instance

theorem onR_meas (hf : ∀ k, IsProgressive ℱ (f k)) (k : ι) : Measurable (onR f k) :=
  (prog_measurable (hf k)).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

variable [Countable ι]

theorem Nice.dens_lt [IsProbabilityMeasure P] (H : Nice ℱ P W f Y) (T : ℝ≥0) :
    ∫⁻ p, ∑' k, ‖onR f k p‖ₑ ^ 2 ∂(tP P T) < ⊤ := by
  rw [lintegral_tP T (meas_tsum_sq fun k => onR_meas H.prog k)]
  exact lintegral_lt_of_sq (H.bound T)

theorem Nice.memLp_onR [IsProbabilityMeasure P] (H : Nice ℱ P W f Y) (T : ℝ≥0) (k : ι) :
    MemLp (onR f k) 2 (tP P T) := by
  refine memLp_of_sq (onR_meas H.prog k).aestronglyMeasurable ((lintegral_mono fun p => ?_).trans_lt (H.dens_lt T))
  exact ENNReal.le_tsum (f := fun k => ‖onR f k p‖ₑ ^ 2) k

theorem Nice.memLp [IsProbabilityMeasure P] (H : Nice ℱ P W f Y) (t : ℝ≥0) : MemLp (Y t) 2 P := by
  have h4 := (bdg_four H.brk (isOpt_const t) (T := t) fun _ => le_rfl).trans_lt
    (ENNReal.mul_lt_top (by finiteness) (H.bound t))
  refine memLp_of_sq (H.mart.integrable t).1 (lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_sq_lt_of_four h4))
  filter_upwards [H.brk.mart.1] with ω hc
  gcongr
  exact le_absSup (τ := fun _ => t) hc le_rfl

/-- The time integral over a part of `[0, T]`. -/
theorem timeInt_sub {g : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hg : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 t)) :
    timeInt t g - timeInt s g = ∫ r in Ioc (s : ℝ) t, g r.toNNReal := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have h1 : Icc (0 : ℝ) t = Icc (0 : ℝ) s ∪ Ioc (s : ℝ) t := (Icc_union_Ioc_eq_Icc s.coe_nonneg hst').symm
  have h2 : Disjoint (Icc (0 : ℝ) s) (Ioc (s : ℝ) t) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  unfold timeInt
  rw [h1, setIntegral_union h2 measurableSet_Ioc (hg.mono_set (Icc_subset_Icc_right hst'))
    (hg.mono_set (h1 ▸ subset_union_right)), add_sub_cancel_left]

/-! ### Step integrands -/

/-- The step integrand. -/
noncomputable def stepH (t : ℕ → ℝ≥0) (g : ι → ℕ → Ω → ℝ) (n : ℕ) (k : ι) (p : ℝ × Ω) : ℝ :=
  ∑ l ∈ Finset.range n, (Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k l p.2

/-- The sum of increments. -/
noncomputable def stepS (W : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (g : ι → ℕ → Ω → ℝ) (K : Finset ι) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.range n, ∑ k ∈ K, g k l ω * (W k (t (l + 1)) ω - W k (t l) ω)

/-- The hypotheses for the coefficients. -/
structure StepData (ℱ : Filtration ℝ≥0 mΩ) (t : ℕ → ℝ≥0) (g : ι → ℕ → Ω → ℝ) (c : ℝ) : Prop where
  mono : Monotone t
  meas : ∀ k l, Measurable[ℱ (t l)] (g k l)
  bdd : ∀ k l ω, |g k l ω| ≤ c

variable {t : ℕ → ℝ≥0} {g : ι → ℕ → Ω → ℝ} {c : ℝ} {K : Finset ι}

omit [Countable ι] in
theorem StepData.meas' (hG : StepData ℱ t g c) (k : ι) (l : ℕ) : Measurable (g k l) :=
  (hG.meas k l).mono (ℱ.le _) le_rfl

omit [Countable ι] in
theorem stepH_meas (hG : StepData ℱ t g c) (n : ℕ) (k : ι) : Measurable (stepH t g n k) :=
  Finset.measurable_fun_sum _ fun l _ =>
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul ((hG.meas' k l).comp measurable_snd)

omit [Countable ι] in
theorem term_memLp [IsProbabilityMeasure P] (hG : StepData ℱ t g c) (T : ℝ≥0) (k : ι) (l : ℕ) :
    MemLp (fun p : ℝ × Ω => (Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k l p.2) 2
      (tP P T) := by
  refine MemLp.of_bound (((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
    ((hG.meas' k l).comp measurable_snd)).aestronglyMeasurable c (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  have h1 : ‖(Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) p.1‖ ≤ 1 := by
    by_cases h : p.1 ∈ Ioc (t l : ℝ) (t (l + 1)) <;> simp [h]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hG.bdd k l p.2)

omit [Countable ι] in
theorem stepH_memLp [IsProbabilityMeasure P] (hG : StepData ℱ t g c) (T : ℝ≥0) (n : ℕ) (k : ι) :
    MemLp (stepH t g n k) 2 (tP P T) := memLp_finsetSum _ fun l _ => term_memLp hG T k l

omit [Countable ι] in
theorem incr_memLp (hW : IsCylBrownian ℱ P W) (k : ι) (s t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun ω => W k t ω - W k s ω) p P := (brown_memLp hW k t hp).sub (brown_memLp hW k s hp)

omit [Countable ι] in
theorem stepS_memLp (hW : IsCylBrownian ℱ P W) (hG : StepData ℱ t g c) (n : ℕ) : MemLp (stepS W t g K n) 2 P :=
  memLp_finsetSum _ fun l _ => memLp_finsetSum _ fun k _ =>
    bdd_mul_memLp (hG.meas' k l) (hG.bdd k l) (incr_memLp hW k _ _ (by simp))

omit [Countable ι] in
theorem stepS_meas (hW : IsCylBrownian ℱ P W) (hG : StepData ℱ t g c) (n : ℕ) :
    Measurable[ℱ (t n)] (stepS W t g K n) := by
  refine Finset.measurable_fun_sum _ fun l hl => Finset.measurable_fun_sum _ fun k _ => ?_
  have hl : l + 1 ≤ n := Finset.mem_range.1 hl
  exact ((hG.meas k l).mono (ℱ.mono (hG.mono (Nat.le_of_succ_le hl))) le_rfl).mul
    (((hW.adapted k _).measurable.mono (ℱ.mono (hG.mono hl)) le_rfl).sub
      ((hW.adapted k _).measurable.mono (ℱ.mono (hG.mono (Nat.le_of_succ_le hl))) le_rfl))

-- The step integrand vanishes after its last grid point.
omit [Countable ι] in
theorem stepH_late (hm : Monotone t) {n : ℕ} {k : ι} {p : ℝ × Ω} (h : (t n : ℝ) < p.1) : stepH t g n k p = 0 := by
  refine Finset.sum_eq_zero fun l hl => ?_
  have h1 : (t (l + 1) : ℝ) ≤ t n := by exact_mod_cast hm (Finset.mem_range.1 hl)
  rw [indicator_of_notMem fun h2 => absurd h2.2 (not_le.2 (h1.trans_lt h)), zero_mul]

omit [Countable ι] in
theorem integral_term_sq [IsProbabilityMeasure P] {T : ℝ≥0} {l : ℕ} (hm : Monotone t) (hT : t (l + 1) ≤ T)
    (k : ι) : ∫ p, ((Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k l p.2) ^ 2 ∂(tP P T)
      = (∫ ω, g k l ω ^ 2 ∂P) * ((t (l + 1) : ℝ) - t l) := by
  have h1 : ∀ p : ℝ × Ω, ((Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k l p.2) ^ 2
      = (Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k l p.2 ^ 2 := fun p => by
    by_cases h : p.1 ∈ Ioc (t l : ℝ) (t (l + 1)) <;> simp [h]
  simp only [h1]
  unfold tP
  rw [integral_prod_mul (fun r : ℝ => (Ioc (t l : ℝ) (t (l + 1))).indicator (fun _ => (1 : ℝ)) r) fun ω => g k l ω ^ 2,
    mul_comm]
  have hsub : Ioc (t l : ℝ) (t (l + 1)) ⊆ Icc 0 (T : ℝ) := fun r hr =>
    ⟨(t l).coe_nonneg.trans hr.1.le, hr.2.trans (by exact_mod_cast hT)⟩
  congr 1
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
  simp [hm (Nat.le_succ l)]

omit [Countable ι] in
/-- **The isometry for sums.** -/
theorem stepS_sq [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (hG : StepData ℱ t g c) {T : ℝ≥0} (n : ℕ)
    (hT : t n ≤ T) : ∫ ω, stepS W t g K n ω ^ 2 ∂P = ∑ k ∈ K, ∫ p, stepH t g n k p ^ 2 ∂(tP P T) := by
  classical
  induction n with
  | zero => simp [stepS, stepH]
  | succ n ih =>
    have hn : t n ≤ t (n + 1) := hG.mono (Nat.le_succ n)
    have ih := ih (hn.trans hT)
    set X : ι → Ω → ℝ := fun k ω => W k (t (n + 1)) ω - W k (t n) ω with hX
    have hXm : ∀ k, Measurable[futureS W (t n)] (X k) := fun k => incr_meas_future W k hn
    have hX2 : ∀ k, MemLp (X k) 2 P := fun k => incr_memLp hW k _ _ (by simp)
    set Δ : Ω → ℝ := fun ω => ∑ k ∈ K, g k n ω * X k ω with hΔ
    have hΔ2 : MemLp Δ 2 P := memLp_finsetSum _ fun k _ => bdd_mul_memLp (hG.meas' k n) (hG.bdd k n) (hX2 k)
    have hS2 : MemLp (stepS W t g K n) 2 P := stepS_memLp hW hG n
    have e1 : ∀ ω, stepS W t g K (n + 1) ω = stepS W t g K n ω + Δ ω := fun ω => Finset.sum_range_succ _ _
    -- the new increments are orthogonal to the past
    have z1 : ∫ ω, stepS W t g K n ω * Δ ω ∂P = 0 := by
      have h1 : ∀ ω, stepS W t g K n ω * Δ ω = ∑ k ∈ K, (g k n ω * stepS W t g K n ω) * X k ω := fun ω => by
        simp only [hΔ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∀ k, MemLp (fun ω => g k n ω * stepS W t g K n ω) 2 P := fun k =>
        bdd_mul_memLp (hG.meas' k n) (hG.bdd k n) hS2
      have h3 : ∀ k, Integrable (fun ω => (g k n ω * stepS W t g K n ω) * X k ω) P := fun k =>
        (h2 k).integrable_mul (hX2 k)
      simp only [h1]
      rw [integral_finsetSum _ fun k _ => h3 k]
      refine Finset.sum_eq_zero fun k _ => ?_
      exact mart_orth (brown_mart hW k) hn (brown_memLp hW k _ (by simp)) (brown_memLp hW k _ (by simp))
        ((hG.meas k n).mul (stepS_meas hW hG n)) (h2 k)
    -- the new increments among each other
    have z2 : ∫ ω, Δ ω ^ 2 ∂P = ∑ k ∈ K, (∫ ω, g k n ω ^ 2 ∂P) * ((t (n + 1) : ℝ) - t n) := by
      have h1 : ∀ ω, Δ ω ^ 2 = ∑ k ∈ K, ∑ j ∈ K, (g k n ω * g j n ω) * (X k ω * X j ω) := fun ω => by
        simp only [hΔ, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      have hc0 : ∀ k ω, 0 ≤ |g k n ω| := fun k ω => abs_nonneg _
      have hbd : ∀ k j ω, |g k n ω * g j n ω| ≤ c * c := fun k j ω => by
        rw [abs_mul]
        exact mul_le_mul (hG.bdd k n ω) (hG.bdd j n ω) (hc0 j ω) ((hc0 k ω).trans (hG.bdd k n ω))
      have hi : ∀ k j, Integrable (fun ω => X k ω * X j ω) P := fun k j => (hX2 k).integrable_mul (hX2 j)
      have hi2 : ∀ k j, Integrable (fun ω => (g k n ω * g j n ω) * (X k ω * X j ω)) P := fun k j =>
        (hi k j).bdd_mul ((hG.meas' k n).mul (hG.meas' j n)).aestronglyMeasurable (ae_of_all _ (hbd k j))
      simp only [h1]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hi2 k j]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpf : ∀ j, ∫ ω, (g k n ω * g j n ω) * (X k ω * X j ω) ∂P
          = (∫ ω, g k n ω * g j n ω ∂P) * if k = j then ((t (n + 1) : ℝ) - t n) else 0 := fun j => by
        rw [← incr_mul hW k j hn]
        exact past_future hW ((hG.meas k n).mul (hG.meas j n)) (hbd k j) ((hXm k).mul (hXm j)) (hi k j)
      rw [integral_finsetSum _ fun j _ => hi2 k j, Finset.sum_eq_single k]
      · rw [hpf, ite_eq_left rfl]
        simp only [sq]
      · intro j _ hj
        rw [hpf, ite_eq_right (Ne.symm hj), mul_zero]
      · exact fun h => absurd hk h
    -- the step integrand
    have z3 : ∀ k, ∫ p, stepH t g (n + 1) k p ^ 2 ∂(tP P T)
        = ∫ p, stepH t g n k p ^ 2 ∂(tP P T) + (∫ ω, g k n ω ^ 2 ∂P) * ((t (n + 1) : ℝ) - t n) := by
      intro k
      have j1 := (stepH_memLp (P := P) hG T n k).integrable_sq
      have j2 := (term_memLp (P := P) hG T k n).integrable_sq
      rw [← integral_term_sq (P := P) (g := g) hG.mono hT k, ← integral_add j1 j2]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have h1 : stepH t g (n + 1) k p = stepH t g n k p
          + (Ioc (t n : ℝ) (t (n + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k n p.2 := Finset.sum_range_succ _ _
      simp only [h1]
      by_cases h : p.1 ∈ Ioc (t n : ℝ) (t (n + 1))
      · rw [stepH_late hG.mono h.1]; ring
      · rw [indicator_of_notMem h]; ring
    simp only [e1]
    rw [integral_sq_add hS2 hΔ2, z1, z2, ih, Finset.sum_congr rfl fun k _ => z3 k, Finset.sum_add_distrib]
    ring

/-- **The pairing of the integral with sums.** -/
theorem stepS_pair [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (N : Nice ℱ P W f Y)
    (hG : StepData ℱ t g c) {T : ℝ≥0} (n : ℕ) (hT : t n ≤ T) :
    ∫ ω, Y T ω * stepS W t g K n ω ∂P = ∑ k ∈ K, ∫ p, onR f k p * stepH t g n k p ∂(tP P T) := by
  induction n with
  | zero => simp [stepS, stepH]
  | succ n ih =>
    have hn : t n ≤ t (n + 1) := hG.mono (Nat.le_succ n)
    have ih := ih (hn.trans hT)
    have hX2 : ∀ k, MemLp (fun ω => W k (t (n + 1)) ω - W k (t n) ω) 2 P := fun k => incr_memLp hW k _ _ (by simp)
    have hF := fun k => N.memLp_onR T k
    have hFi : ∀ k, Integrable (onR f k) (tP P T) := fun k => (hF k).integrable (by norm_num)
    have hterm : ∀ k, ∫ ω, Y T ω * (g k n ω * (W k (t (n + 1)) ω - W k (t n) ω)) ∂P
        = ∫ p, onR f k p * ((Ioc (t n : ℝ) (t (n + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k n p.2) ∂(tP P T) := by
      intro k
      have hpath : ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ => f k r.toNNReal ω) (Icc 0 T) := (hFi k).prod_left_ae
      have hθ : ∀ s, Integrable (fun ω => timeInt s fun r => f k r ω) P := fun s => by
        have h1 := ((N.memLp_onR s k).integrable (by norm_num)).integral_prod_right
        exact h1
      rw [cross_core N.mart (brown_mart hW k) (N.cross k) N.memLp (fun s => brown_memLp hW k s (by simp)) hθ hn hT
        (hG.meas k n) (hG.bdd k n)]
      have hi := (hF k).integrable_mul (term_memLp hG T k n)
      unfold tP at hi ⊢
      refine Eq.trans ?_ (integral_prod_symm _ hi).symm
      refine integral_congr_ae ?_
      filter_upwards [hpath] with ω h1
      simp only [Pi.mul_apply]
      rw [timeInt_sub hn (h1.mono_set (Icc_subset_Icc_right (by exact_mod_cast hT))), mul_comm, ← integral_mul_const]
      have h2 : ∀ r : ℝ, onR f k (r, ω) * ((Ioc (t n : ℝ) (t (n + 1))).indicator (fun _ => (1 : ℝ)) r * g k n ω)
          = (Ioc (t n : ℝ) (t (n + 1))).indicator (fun r => f k r.toNNReal ω * g k n ω) r := fun r => by
        by_cases h : r ∈ Ioc (t n : ℝ) (t (n + 1)) <;> simp [h, onR]
      simp only [h2]
      have hsub : Ioc (t n : ℝ) (t (n + 1)) ⊆ Icc 0 (T : ℝ) := fun r hr =>
        ⟨(t n).coe_nonneg.trans hr.1.le, hr.2.trans (by exact_mod_cast hT)⟩
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
    have hg2 : ∀ k, MemLp (fun ω => g k n ω * (W k (t (n + 1)) ω - W k (t n) ω)) 2 P := fun k =>
      bdd_mul_memLp (hG.meas' k n) (hG.bdd k n) (hX2 k)
    have e1 : ∀ ω, Y T ω * stepS W t g K (n + 1) ω = Y T ω * stepS W t g K n ω
        + ∑ k ∈ K, Y T ω * (g k n ω * (W k (t (n + 1)) ω - W k (t n) ω)) := fun ω => by
      rw [show stepS W t g K (n + 1) ω = stepS W t g K n ω + ∑ k ∈ K, g k n ω * (W k (t (n + 1)) ω - W k (t n) ω)
        from Finset.sum_range_succ _ _, mul_add, Finset.mul_sum]
    have e2 : ∀ k p, onR f k p * stepH t g (n + 1) k p = onR f k p * stepH t g n k p
        + onR f k p * ((Ioc (t n : ℝ) (t (n + 1))).indicator (fun _ => (1 : ℝ)) p.1 * g k n p.2) := fun k p => by
      rw [← mul_add]; exact congrArg _ (Finset.sum_range_succ _ _)
    simp only [e1, e2]
    have i1 : Integrable (fun ω => Y T ω * stepS W t g K n ω) P := (N.memLp T).integrable_mul (stepS_memLp hW hG n)
    have i2 : ∀ k, Integrable (fun ω => Y T ω * (g k n ω * (W k (t (n + 1)) ω - W k (t n) ω))) P := fun k =>
      (N.memLp T).integrable_mul (hg2 k)
    rw [integral_add i1 (integrable_finsetSum _ fun k _ => i2 k), integral_finsetSum _ fun k _ => i2 k, ih,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm k]
    exact (integral_add ((hF k).integrable_mul (stepH_memLp hG T n k))
      ((hF k).integrable_mul (term_memLp hG T k n))).symm

/-- The second moment of the integral. -/
theorem Nice.sq_eq [IsProbabilityMeasure P] (N : Nice ℱ P W f Y) (T : ℝ≥0) :
    ∫ ω, Y T ω ^ 2 ∂P = (∫⁻ p, ∑' k, ‖onR f k p‖ₑ ^ 2 ∂(tP P T)).toReal := by
  set A : Ω → ℝ≥0∞ := fun ω => timeLInt T fun r => dens f r ω with hA
  have hAm : Measurable A := (dens_adap N.prog T).mono (ℱ.le T) le_rfl
  have hAt := lintegral_lt_of_sq (N.bound T)
  have hAf : ∀ᵐ ω ∂P, A ω < ⊤ := ae_lt_top hAm hAt.ne
  have hAi : Integrable (fun ω => (A ω).toReal) P := integrable_toReal_of_lintegral_ne_top hAm.aemeasurable hAt.ne
  have e1 : ∫⁻ p, ∑' k, ‖onR f k p‖ₑ ^ 2 ∂(tP P T) = ∫⁻ ω, A ω ∂P :=
    lintegral_tP T (meas_tsum_sq fun k => onR_meas N.prog k)
  rw [e1, ← integral_toReal hAm.aemeasurable hAf]
  have h1 : ∫ ω, (Y T ω ^ 2 - timeInt T fun r => ∑' k, f k r ω ^ 2) ∂P = 0 := by
    have h2 := N.sq.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simp only [setIntegral_univ] at h2
    rw [← h2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [N.brk.zero] with ω h3
    simp [h3, timeInt_zero]
  have h2 : ∀ᵐ ω ∂P, Y T ω ^ 2 - timeInt T (fun r => ∑' k, f k r ω ^ 2) = Y T ω ^ 2 - (A ω).toReal := by
    filter_upwards [hAf] with ω h
    rw [timeInt_dens N.prog h]
  rw [integral_congr_ae h2, integral_sub (N.memLp T).integrable_sq hAi] at h1
  linarith

/-- **The error of a sum of increments.** -/
theorem step_err [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (N : Nice ℱ P W f Y)
    (hG : StepData ℱ t g c) (hK : ∀ k ∉ K, ∀ l ω, g k l ω = 0) {T : ℝ≥0} (n : ℕ) (hT : t n ≤ T) :
    ∫⁻ ω, ‖Y T ω - stepS W t g K n ω‖ₑ ^ 2 ∂P = ∫⁻ p, ∑' k, ‖onR f k p - stepH t g n k p‖ₑ ^ 2 ∂(tP P T) := by
  have hF := fun k => N.memLp_onR T k
  have hH := fun k => stepH_memLp (P := P) hG T n k
  have hYT := N.memLp T
  have hS := stepS_memLp (K := K) hW hG n
  have h0 : ∀ k ∉ K, ∀ p, stepH t g n k p = 0 := fun k hk p =>
    Finset.sum_eq_zero fun l _ => by rw [hK k hk, mul_zero]
  -- the numbers
  set a : ι → ℝ := fun k => ∫ p, onR f k p ^ 2 ∂(tP P T) with ha
  set d : ι → ℝ := fun k => ∫ p, stepH t g n k p ^ 2 ∂(tP P T) - 2 * ∫ p, onR f k p * stepH t g n k p ∂(tP P T) with hd
  have ha0 : ∀ k, 0 ≤ a k := fun k => integral_nonneg fun _ => sq_nonneg _
  have hae : ∀ k, ∫⁻ p, ‖onR f k p‖ₑ ^ 2 ∂(tP P T) = ENNReal.ofReal (a k) := fun k => sq_eq_integral (hF k)
  have hsum : ∫⁻ p, ∑' k, ‖onR f k p‖ₑ ^ 2 ∂(tP P T) = ∑' k, ENNReal.ofReal (a k) := by
    rw [lintegral_tsum fun k => ((onR_meas N.prog k).enorm.pow_const 2).aemeasurable]
    exact tsum_congr hae
  have hlt := N.dens_lt T
  rw [hsum] at hlt
  have has : Summable a := by
    have h1 := ENNReal.summable_toReal hlt.ne
    simpa only [ENNReal.toReal_ofReal (ha0 _)] using h1
  have hds : ∀ k ∉ K, d k = 0 := fun k hk => by simp [hd, h0 k hk]
  have hdiff : ∀ k, ∫ p, (onR f k p - stepH t g n k p) ^ 2 ∂(tP P T) = a k + d k := by
    intro k
    rw [integral_sq_sub (hF k) (hH k)]
    simp only [ha, hd]; ring
  have hr : ∫⁻ p, ∑' k, ‖onR f k p - stepH t g n k p‖ₑ ^ 2 ∂(tP P T) = ENNReal.ofReal (∑' k, (a k + d k)) := by
    have h2 : ∀ k, AEMeasurable (fun p => ‖onR f k p - stepH t g n k p‖ₑ ^ 2) (tP P T) := fun k =>
      (((onR_meas N.prog k).sub (stepH_meas hG n k)).enorm.pow_const 2).aemeasurable
    rw [lintegral_tsum h2]
    have h1 : ∀ k, 0 ≤ a k + d k := fun k => by rw [← hdiff k]; exact integral_nonneg fun _ => sq_nonneg _
    rw [ENNReal.ofReal_tsum_of_nonneg h1 (has.add (summable_of_ne_finset_zero hds))]
    refine tsum_congr fun k => ?_
    rw [← hdiff k]
    exact sq_eq_integral ((hF k).sub (hH k))
  have hYS : MemLp (fun ω => Y T ω - stepS W t g K n ω) 2 P := hYT.sub hS
  rw [hr, sq_eq_integral hYS]
  congr 1
  rw [integral_sq_sub hYT hS, N.sq_eq, stepS_sq hW hG n hT, stepS_pair hW N hG n hT, hsum,
    ENNReal.tsum_toReal_eq fun k => ENNReal.ofReal_ne_top, has.tsum_add (summable_of_ne_finset_zero hds),
    tsum_eq_sum hds]
  simp only [ENNReal.toReal_ofReal (ha0 _), hd, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

end NoFeller.Exa
