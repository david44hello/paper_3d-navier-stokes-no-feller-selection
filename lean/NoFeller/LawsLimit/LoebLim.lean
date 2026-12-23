-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Loeb
public import NoFeller.LocalEvent.Incr
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

@[expose] public section

/-!
# Limits of events, sigma fields and means on the Loeb space
-/

namespace NoFeller.Loeb

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}

/-! ### Events -/

theorem IsLoeb.measure_box_le (L : IsLoeb U Pn P) {A : ∀ n, Set (Ωn n)} {c : ℝ≥0∞}
    (h : ∀ᶠ n in U, Pn n (A n) ≤ c) : P (box U A) ≤ c := by
  have h1 := L.lim (fun n => toMeasurable (Pn n) (A n)) fun n => measurableSet_toMeasurable _ _
  have h2 : box U A ⊆ box U fun n => toMeasurable (Pn n) (A n) :=
    fun ω hω => hω.mono fun n hn => subset_toMeasurable _ _ hn
  exact (measure_mono h2).trans (le_of_tendsto h1 (h.mono fun n hn => by rwa [measure_toMeasurable]))

theorem IsLoeb.ae_box (L : IsLoeb U Pn P) {Q : ∀ n, Ωn n → Prop}
    (h : ∀ᶠ n in U, ∀ᵐ ω ∂Pn n, Q n ω) : ∀ᵐ ω ∂P, ∀ᶠ n in U, Q n (ω n) := by
  have h1 := L.measure_box_le (A := fun n => {ω | ¬ Q n ω}) (c := 0)
    (h.mono fun n hn => (ae_iff.1 hn).le)
  rw [ae_iff]
  refine le_antisymm (le_trans (measure_mono fun ω hω => ?_) h1) zero_le'
  exact Ultrafilter.eventually_not.2 hω

/-- Convergence to zero in probability becomes almost sure convergence. -/
theorem IsLoeb.ae_small (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ≥0∞} (h : SmallInProb Pn X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 0) := by
  have h1 : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in U, X n (ω n) ≤ ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
    have h2 := (h ((k : ℝ≥0∞) + 1)⁻¹ (by simp)).mono_left L.le_atTop
    rw [ae_iff]
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) zero_le'
    have h3 := L.measure_box_le (A := fun n => {ω | ((k : ℝ≥0∞) + 1)⁻¹ < X n ω}) (c := c / 2)
      ((h2.eventually (gt_mem_nhds (ENNReal.half_pos hc.ne'))).mono fun n hn => hn.le)
    rcases eq_or_ne c ⊤ with rfl | hct
    · exact (measure_mono (subset_univ _)).trans_lt (by have := L.prob; simp)
    refine lt_of_le_of_lt (le_trans (measure_mono fun ω hω => ?_) h3) (ENNReal.half_lt_self hc.ne' hct)
    exact (Ultrafilter.eventually_not.2 hω).mono fun n hn => not_le.1 hn
  filter_upwards [ae_all_iff.2 h1] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  refine (hω k).mono fun n hn => hn.trans (le_trans ?_ hk.le)
  exact ENNReal.inv_le_inv.2 le_self_add

/-! ### Sigma fields -/

/-- The limit of a sequence of sigma fields, completed. -/
@[instance_reducible]
def lsig (U : Ultrafilter ℕ) (m : ∀ n, MeasurableSpace (Ωn n)) {mΩ : MeasurableSpace (Om Ωn)}
    (P : Measure (Om Ωn)) : MeasurableSpace (Om Ωn) :=
  @eventuallyMeasurableSpace _ (MeasurableSpace.generateFrom (internal U m)) (ae P) _

theorem IsLoeb.lsig_le (L : IsLoeb U Pn P) {m : ∀ n, MeasurableSpace (Ωn n)} (hm : ∀ n, m n ≤ mn n) : lsig U m P ≤ mΩ := by
  rintro s ⟨t, ht, hst⟩
  have ht' : MeasurableSet t := by
    refine MeasurableSpace.generateFrom_le (m := mΩ) ?_ t ht
    rintro _ ⟨A, hA, rfl⟩
    exact @IsLoeb.meas _ mn _ _ _ _ L A fun n => hm n _ (hA n)
  have := @IsLoeb.complete _ mn _ _ _ _ L
  exact (ht'.nullMeasurableSet.congr hst.symm).measurable_of_complete

omit mn in
theorem lsig_mono {m m' : ∀ n, MeasurableSpace (Ωn n)} (h : ∀ n, m n ≤ m' n) : lsig U m P ≤ lsig U m' P := by
  rintro s ⟨t, ht, hst⟩
  refine ⟨t, MeasurableSpace.generateFrom_mono ?_ t ht, hst⟩
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, fun n => h n _ (hA n), rfl⟩

omit mn in
theorem lsig_box {m : ∀ n, MeasurableSpace (Ωn n)} {A : ∀ n, Set (Ωn n)} (hA : ∀ n, MeasurableSet[m n] (A n)) :
    MeasurableSet[lsig U m P] (box U A) :=
  ⟨_, MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩, EventuallyEq.rfl⟩

omit mn in
theorem lsig_of_ae {m : ∀ n, MeasurableSpace (Ωn n)} {s : Set (Om Ωn)} (h : ∀ᵐ ω ∂P, ω ∈ s) : MeasurableSet[lsig U m P] s :=
  ⟨univ, @MeasurableSet.univ _ (_), eventuallyEqSet_univ.2 h⟩

omit mn in
theorem lsig_set_congr {m : ∀ n, MeasurableSpace (Ωn n)} {s t : Set (Om Ωn)} (ht : MeasurableSet[lsig U m P] t) (h : s =ᵐ[P] t) :
    MeasurableSet[lsig U m P] s := by
  obtain ⟨t', ht', htt'⟩ := ht
  exact ⟨t', ht', h.trans htt'⟩

omit mn in
theorem lsig_congr {m : ∀ n, MeasurableSpace (Ωn n)} {β : Type*} [MeasurableSpace β] {f g : Om Ωn → β} (hg : Measurable[lsig U m P] g)
    (h : f =ᵐ[P] g) : Measurable[lsig U m P] f := fun s hs => by
  refine lsig_set_congr (hg hs) ?_
  filter_upwards [h] with ω hω
  exact propext (by simp [mem_preimage, hω])

omit mn in
/-- Pointwise limits along the ultrafilter are measurable for the limit sigma field. -/
theorem measurable_lim {m : ∀ n, MeasurableSpace (Ωn n)} {E : Type*} [TopologicalSpace E] [LinearOrder E] [OrderTopology E]
    [DenselyOrdered E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ωn n → E} (hX : ∀ n, Measurable[m n] (X n)) {Y : Om Ωn → E}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) : Measurable[lsig U m P] Y := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  refine @measurable_of_Iio E (Om Ωn) _ _ _ (_) _ _ _ _ fun a => ?_
  have h1 : MeasurableSet[lsig U m P] (⋃ q ∈ D ∩ Iio a, box U fun n => {ω | X n ω ≤ q}) :=
    @MeasurableSet.biUnion _ _ (lsig U m P) _ _ (hDc.mono inter_subset_left) fun q _ =>
      lsig_box fun n => (hX n) measurableSet_Iic
  refine lsig_set_congr h1 ?_
  filter_upwards [hY] with ω hω
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, hq, hq1, hq2⟩ := hDd.exists_between (show Y ω < a from h)
    exact mem_biUnion (⟨hq, hq2⟩ : q ∈ D ∩ Iio a)
      ((hω.eventually (gt_mem_nhds hq1)).mono fun n hn => le_of_lt hn)
  · obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 h
    exact lt_of_le_of_lt (le_of_tendsto hω hq') hq.2

/-- The limit of filtrations. -/
def IsLoeb.fil (L : IsLoeb U Pn P) (ℱn : ∀ n, Filtration ℝ≥0 (mn n)) : Filtration ℝ≥0 mΩ where
  seq t := lsig U (fun n => ℱn n t) P
  mono' _ _ hst := lsig_mono fun n => (ℱn n).mono hst
  le' t := L.lsig_le fun n => (ℱn n).le t

theorem IsLoeb.fil_apply (L : IsLoeb U Pn P) (ℱn : ∀ n, Filtration ℝ≥0 (mn n)) (t : ℝ≥0) :
    (L.fil ℱn) t = lsig U (fun n => ℱn n t) P := rfl

/-! ### Means -/

/-- Approximation by finitely many layers. -/
theorem layer_le {J : ℕ} (hJ : 0 < J) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |x - ∑ j ∈ Finset.range J, (if ((j : ℝ) + 1) / J ≤ x then (1 : ℝ) / J else 0)| ≤ 1 / J := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hs : (Finset.range J).filter (fun j : ℕ => ((j : ℝ) + 1) / J ≤ x) = Finset.range ⌊x * J⌋₊ := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, div_le_iff₀ hJ', ← Nat.succ_le_iff (m := j)
      (n := ⌊x * J⌋₊), Nat.le_floor_iff (by positivity)]
    push_cast
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have : ((j : ℝ) + 1) ≤ J := h.trans (by nlinarith)
    exact_mod_cast this
  rw [← Finset.sum_filter, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_le]
  have h2 := Nat.floor_le (a := x * J) (by positivity)
  have h3 := Nat.lt_floor_add_one (x * J)
  constructor
  · rw [neg_le_sub_iff_le_add, mul_one_div, div_le_iff₀ hJ', add_mul, one_div, inv_mul_cancel₀ hJ'.ne']; linarith
  · rw [sub_le_iff_le_add, mul_one_div, ← add_div, le_div_iff₀ hJ']; linarith

/-- Means of functions with values in `[0, 1]`. -/
theorem IsLoeb.tendsto_integral_unit (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ}
    (hX : ∀ n, Measurable (X n)) (h0 : ∀ n ω, 0 ≤ X n ω) (h1 : ∀ n ω, X n ω ≤ 1) {Y : Om Ωn → ℝ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, X n ω ∂Pn n) U (𝓝 (∫ ω, Y ω ∂P)) := by
  classical
  have hPn := L.probn
  have hP := L.prob
  have hYm : Measurable Y := (measurable_lim (m := mn) hX hY).mono (L.lsig_le fun _ => le_rfl) le_rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / ε)
  have hJ0 : (0 : ℝ) < J := lt_trans (by positivity) hJ
  have hJ0' : 0 < J := by exact_mod_cast hJ0
  have hJε : 1 / (J : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hJ0]; rw [div_lt_iff₀ hε] at hJ; linarith
  let A : ℕ → ∀ n, Set (Ωn n) := fun j n => {ω | ((j : ℝ) + 1) / J ≤ X n ω}
  have hA : ∀ j n, MeasurableSet (A j n) := fun j n => measurableSet_le measurable_const (hX n)
  let sn : ∀ n, Ωn n → ℝ := fun n ω => ∑ j ∈ Finset.range J, (if ω ∈ A j n then (1 : ℝ) / J else 0)
  let S : Om Ωn → ℝ := fun ω => ∑ j ∈ Finset.range J, (if ω ∈ box U (A j) then (1 : ℝ) / J else 0)
  have hsn : ∀ n, ∫ ω, sn n ω ∂Pn n = ∑ j ∈ Finset.range J, (Pn n).real (A j n) * (1 / J) := fun n => by
    simp only [sn]
    rw [integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun ω => if ω ∈ A j n then (1 : ℝ) / J else 0) = (A j n).indicator fun _ => (1 : ℝ) / J := by
        ext ω; simp [indicator_apply]
      rw [this, integral_indicator_const _ (hA j n), smul_eq_mul]
    · exact (integrable_const ((1 : ℝ) / J)).indicator (hA j n) |>.congr
        (Eventually.of_forall fun ω => by simp [indicator_apply])
  have hS : ∫ ω, S ω ∂P = ∑ j ∈ Finset.range J, P.real (box U (A j)) * (1 / J) := by
    simp only [S]
    rw [integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun ω => if ω ∈ box U (A j) then (1 : ℝ) / J else 0)
          = (box U (A j)).indicator fun _ => (1 : ℝ) / J := by
        ext ω; simp [indicator_apply]
      rw [this, integral_indicator_const _ (L.meas _ (hA j)), smul_eq_mul]
    · exact (integrable_const ((1 : ℝ) / J)).indicator (L.meas _ (hA j)) |>.congr
        (Eventually.of_forall fun ω => by simp [indicator_apply])
  have hlim : Tendsto (fun n => ∫ ω, sn n ω ∂Pn n) U (𝓝 (∫ ω, S ω ∂P)) := by
    simp only [hsn, hS]
    refine tendsto_finsetSum _ fun j _ => Tendsto.mul_const _ ?_
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (L.lim _ (hA j))
  have hsnm : ∀ n, Integrable (sn n) (Pn n) := fun n => by
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((integrable_const ((1 : ℝ) / J)).indicator (hA j n)).congr
      (Eventually.of_forall fun ω => by simp [indicator_apply])
  have hSm : Integrable S P := by
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((integrable_const ((1 : ℝ) / J)).indicator (L.meas _ (hA j))).congr
      (Eventually.of_forall fun ω => by simp [indicator_apply])
  have hXi : ∀ n, Integrable (X n) (Pn n) := fun n =>
    Integrable.of_bound (hX n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (h0 n ω)]; exact h1 n ω)
  have hY01 : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ 1 := by
    filter_upwards [hY] with ω hω
    exact ⟨ge_of_tendsto' hω fun n => h0 n _, le_of_tendsto' hω fun n => h1 n _⟩
  have hYi : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable 1
    (hY01.mono fun ω hω => by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hYS : ∀ᵐ ω ∂P, ‖Y ω - S ω‖ ≤ 1 / J := by
    filter_upwards [hY] with ω hω
    have h2 : Tendsto (fun n => sn n (ω n)) U (𝓝 (S ω)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      by_cases hj : ω ∈ box U (A j)
      · rw [ite_eq_left hj]
        exact tendsto_const_nhds.congr' (hj.mono fun n hn => (ite_eq_left hn).symm)
      · rw [ite_eq_right hj]
        have hj' : ∀ᶠ n in U, ω n ∉ A j n := Ultrafilter.eventually_not.2 hj
        exact tendsto_const_nhds.congr' (hj'.mono fun n hn => (ite_eq_right hn).symm)
    exact le_of_tendsto' (hω.sub h2).norm fun n => layer_le hJ0' (h0 n _) (h1 n _)
  have h3 : ‖∫ ω, Y ω ∂P - ∫ ω, S ω ∂P‖ ≤ 1 / J := by
    rw [← integral_sub hYi hSm]
    simpa using norm_integral_le_of_norm_le_const hYS
  have h4 : ∀ n, ‖∫ ω, X n ω ∂Pn n - ∫ ω, sn n ω ∂Pn n‖ ≤ 1 / J := fun n => by
    rw [← integral_sub (hXi n) (hsnm n)]
    have h6 : ∀ᵐ ω ∂Pn n, ‖X n ω - sn n ω‖ ≤ 1 / J :=
      Eventually.of_forall fun ω => layer_le hJ0' (h0 n ω) (h1 n ω)
    simpa using norm_integral_le_of_norm_le_const h6
  filter_upwards [(Metric.tendsto_nhds.1 hlim) (ε / 3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h5 := h4 n
  rw [Real.norm_eq_abs] at h3 h5
  rw [abs_le] at h3 h5
  rw [abs_lt] at hn ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2, hn.1, hn.2]

/-- Fatou's lemma along the ultrafilter. -/
theorem IsLoeb.fatou (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    {Y : Om Ωn → ℝ≥0∞} (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) {c : ℝ≥0∞}
    (hc : ∀ᶠ n in U, ∫⁻ ω, X n ω ∂Pn n ≤ c) : ∫⁻ ω, Y ω ∂P ≤ c := by
  have hPn := L.probn
  have hP := L.prob
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact le_top
  have hYm : Measurable Y := (measurable_lim (m := mn) hX hY).mono (L.lsig_le fun _ => le_rfl) le_rfl
  have key : ∀ k : ℕ, ∫⁻ ω, min (Y ω) ((k : ℝ≥0∞) + 1) ∂P ≤ c := fun k => by
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkt : ((k : ℝ≥0∞) + 1) ≠ ⊤ := by simp
    have hkr : ((k : ℝ≥0∞) + 1).toReal = (k : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    let φ : ℝ≥0∞ → ℝ := fun y => (min y ((k : ℝ≥0∞) + 1)).toReal / ((k : ℝ) + 1)
    have hφm : Measurable φ := by fun_prop
    have hφ0 : ∀ y, 0 ≤ φ y := fun y => by positivity
    have hle : ∀ y, (min y ((k : ℝ≥0∞) + 1)).toReal ≤ (k : ℝ) + 1 := fun y => by
      rw [← hkr]; exact ENNReal.toReal_mono hkt (min_le_right _ _)
    have hφ1 : ∀ y, φ y ≤ 1 := fun y => (div_le_one hk0).2 (hle y)
    have hφc : Continuous φ := by
      refine Continuous.div_const ?_ _
      rw [continuous_iff_continuousAt]
      intro y
      exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hkt (min_le_right _ _))).comp
        ((continuous_id.min continuous_const).tendsto y)
    have h1 := L.tendsto_integral_unit (X := fun n ω => φ (X n ω)) (fun n => hφm.comp (hX n))
      (fun n ω => hφ0 _) (fun n ω => hφ1 _) (Y := fun ω => φ (Y ω))
      (hY.mono fun ω hω => (hφc.tendsto _).comp hω)
    have h2 : ∀ {α : Type} {mα : MeasurableSpace α} (μ : Measure α) [IsProbabilityMeasure μ] {Z : α → ℝ≥0∞},
        Measurable Z → ∫⁻ ω, min (Z ω) ((k : ℝ≥0∞) + 1) ∂μ
          = ENNReal.ofReal (((k : ℝ) + 1) * ∫ ω, φ (Z ω) ∂μ) := fun μ _ Z hZ => by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun ω => ?_
        rw [mul_div_cancel₀ _ hk0.ne', ENNReal.ofReal_toReal (ne_top_of_le_ne_top hkt (min_le_right _ _))]
      · refine Integrable.of_bound (by fun_prop) ((k : ℝ) + 1) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hk0.le (hφ0 _))]
        nlinarith [hφ1 (Z ω), hφ0 (Z ω)]
      · exact Eventually.of_forall fun ω => mul_nonneg hk0.le (hφ0 _)
    rw [h2 P hYm]
    refine le_of_tendsto (ENNReal.tendsto_ofReal (h1.const_mul _)) (hc.mono fun n hn => ?_)
    rw [← h2 (Pn n) (hX n)]
    exact (lintegral_mono fun ω => min_le_left _ _).trans hn
  have hm : Tendsto (fun k : ℕ => ∫⁻ ω, min (Y ω) ((k : ℝ≥0∞) + 1) ∂P) atTop (𝓝 (∫⁻ ω, Y ω ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => (hYm.min measurable_const).aemeasurable)
      (Eventually.of_forall fun ω i j hij => min_le_min_left _ (by gcongr))
      (Eventually.of_forall fun ω => ?_)
    have h1 : Tendsto (fun k : ℕ => (k : ℝ≥0∞) + 1) atTop (𝓝 ⊤) := by
      simpa using ENNReal.tendsto_nat_nhds_top.add (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    simpa using (tendsto_const_nhds (x := Y ω)).min h1
  exact le_of_tendsto' hm key

/-- Random variables with bounded means are bounded along the ultrafilter. -/
theorem IsLoeb.ae_lt_top (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    {c : ℝ≥0∞} (hct : c ≠ ⊤) (hc : ∀ᶠ n in U, ∫⁻ ω, X n ω ∂Pn n ≤ c) :
    ∀ᵐ ω ∂P, ∃ M : ℝ≥0, ∀ᶠ n in U, X n (ω n) ≤ M := by
  have h1 := L.fatou hX (Y := fun ω => ulim U fun n => X n (ω n))
    (Eventually.of_forall fun ω => tendsto_ulim _) hc
  have hm : Measurable fun ω : Om Ωn => ulim U fun n => X n (ω n) :=
    (measurable_lim (P := P) (m := mn) hX (Eventually.of_forall fun ω => tendsto_ulim _)).mono
      (L.lsig_le fun _ => le_rfl) le_rfl
  filter_upwards [MeasureTheory.ae_lt_top hm (ne_top_of_le_ne_top hct h1)] with ω hω
  obtain ⟨M, hM1, hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hω
  exact ⟨M, ((tendsto_ulim _).eventually (gt_mem_nhds hM1)).mono fun n hn => le_of_lt hn⟩

/-- The cutoff of a number at `R`. -/
noncomputable def clamp (R x : ℝ) : ℝ := max (-R) (min R x)

theorem continuous_clamp (R : ℝ) : Continuous (clamp R) := by unfold clamp; fun_prop

theorem clamp_mem {R : ℝ} (hR : 0 < R) (x : ℝ) : -R ≤ clamp R x ∧ clamp R x ≤ R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem sub_clamp_le {R : ℝ} (hR : 0 < R) (x : ℝ) : |x - clamp R x| ≤ x ^ 2 / R := by
  rw [le_div_iff₀ hR]
  unfold clamp
  rcases le_total x R with h | h
  · rw [min_eq_right h]
    rcases le_total (-R) x with h' | h'
    · rw [max_eq_right h']; simp; positivity
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith

theorem integral_clamp_le {α : Type} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) {K : ℝ≥0} (hK : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ ≤ K) {R : ℝ} (hR : 0 < R) :
    Integrable Z μ ∧ |∫ ω, Z ω ∂μ - ∫ ω, clamp R (Z ω) ∂μ| ≤ K / R := by
  have h2 : MemLp Z 2 μ := by
    refine Evt.memLp_of_sq hZ.aestronglyMeasurable (lt_of_le_of_lt hK ENNReal.coe_lt_top)
  have hi : Integrable Z μ := h2.integrable (by norm_num)
  have hc : Integrable (fun ω => clamp R (Z ω)) μ := by
    refine Integrable.of_bound ((continuous_clamp R).measurable.comp hZ).aestronglyMeasurable R
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact clamp_mem hR _
  refine ⟨hi, ?_⟩
  rw [← integral_sub hi hc]
  refine (abs_integral_le_integral_abs).trans ?_
  have h3 : Integrable (fun ω => Z ω ^ 2 / R) μ := h2.integrable_sq.div_const R
  refine (integral_mono (hi.sub hc).abs h3 fun ω => sub_clamp_le hR _).trans ?_
  rw [integral_div]
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    (hZ.pow_const 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal K.coe_nonneg ?_
  rw [ENNReal.ofReal_coe_nnreal]
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) hK
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- **Means of random variables with bounded second moments.** -/
theorem IsLoeb.tendsto_integral (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ} (hX : ∀ n, Measurable (X n))
    {K : ℝ≥0} (hK : ∀ᶠ n in U, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂Pn n ≤ K) {Y : Om Ωn → ℝ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ K ∧ Integrable Y P ∧
      Tendsto (fun n => ∫ ω, X n ω ∂Pn n) U (𝓝 (∫ ω, Y ω ∂P)) := by
  have hPn := L.probn
  have hP := L.prob
  have hYm : Measurable Y := (measurable_lim (m := mn) hX hY).mono (L.lsig_le fun _ => le_rfl) le_rfl
  have hY2 : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ K := by
    refine L.fatou (X := fun n ω => ‖X n ω‖ₑ ^ 2) (fun n => (hX n).enorm.pow_const 2) ?_ hK
    filter_upwards [hY] with ω hω
    exact ((ENNReal.continuous_pow 2).tendsto _).comp hω.enorm
  refine ⟨hY2, (integral_clamp_le hYm hY2 one_pos).1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ (K : ℝ) / R < ε / 3 := by
    refine ⟨3 * (K + 1) / ε, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 3 * (3 * (K + 1) / ε) = K + 1 := by field_simp
    rw [this]; linarith
  have h1 := L.tendsto_integral_unit (X := fun n ω => (clamp R (X n ω) + R) / (2 * R))
    (fun n => (((continuous_clamp R).measurable.comp (hX n)).add_const R).div_const _)
    (fun n ω => div_nonneg (by linarith [(clamp_mem hR0 (X n ω)).1]) (by positivity))
    (fun n ω => (div_le_one (by positivity)).2 (by linarith [(clamp_mem hR0 (X n ω)).2]))
    (Y := fun ω => (clamp R (Y ω) + R) / (2 * R)) (hY.mono fun ω hω =>
      ((((continuous_clamp R).tendsto _).comp hω).add_const R).div_const _)
  have h2 : ∀ {α : Type} {mα : MeasurableSpace α} (μ : Measure α) [IsProbabilityMeasure μ] {Z : α → ℝ},
      Measurable Z → ∫ ω, clamp R (Z ω) ∂μ = 2 * R * (∫ ω, (clamp R (Z ω) + R) / (2 * R) ∂μ) - R := by
    intro α mα μ _ Z hZ
    have hc : Integrable (fun ω => clamp R (Z ω)) μ := by
      refine Integrable.of_bound ((continuous_clamp R).measurable.comp hZ).aestronglyMeasurable R
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact clamp_mem hR0 _
    rw [integral_div, integral_add hc (integrable_const _)]
    simp
    field_simp
    ring
  have h3 : Tendsto (fun n => ∫ ω, clamp R (X n ω) ∂Pn n) U (𝓝 (∫ ω, clamp R (Y ω) ∂P)) := by
    rw [h2 P hYm]
    refine ((h1.const_mul (2 * R)).sub_const R).congr fun n => (h2 (Pn n) (hX n)).symm
  filter_upwards [(Metric.tendsto_nhds.1 h3) (ε / 3) (by positivity), hK] with n hn hKn
  have h4 := (integral_clamp_le (hX n) hKn hR0).2
  have h5 := (integral_clamp_le hYm hY2 hR0).2
  rw [Real.dist_eq] at hn ⊢
  rw [abs_le] at h4 h5
  rw [abs_lt] at hn ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hn.1, hn.2]

end NoFeller.Loeb
