-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.LoebLim

@[expose] public section

/-!
# Martingales and Brownian motions on the Loeb space
-/

namespace NoFeller.Loeb

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}

theorem IsLoeb.measurable_lim' (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ} (hX : ∀ n, Measurable (X n))
    {Y : Om Ωn → ℝ} (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) : Measurable Y :=
  (measurable_lim (m := mn) hX hY).mono (L.lsig_le fun _ => le_rfl) le_rfl

/-- Means over events. -/
theorem IsLoeb.tendsto_setIntegral (L : IsLoeb U Pn P) {X : ∀ n, Ωn n → ℝ} (hX : ∀ n, Measurable (X n))
    {K : ℝ≥0} (hK : ∀ᶠ n in U, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂Pn n ≤ K) {Y : Om Ωn → ℝ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) {A : ∀ n, Set (Ωn n)}
    (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => ∫ ω in A n, X n ω ∂Pn n) U (𝓝 (∫ ω in box U A, Y ω ∂P)) := by
  classical
  have h := (L.tendsto_integral (X := fun n => (A n).indicator (X n)) (fun n => (hX n).indicator (hA n))
    (K := K) (hK.mono fun n hn => (lintegral_mono fun ω => ?_).trans hn)
    (Y := (box U A).indicator Y) (hY.mono fun ω hω => ?_)).2.2
  · rw [← integral_indicator (L.meas A hA)]
    exact h.congr fun n => integral_indicator (hA n)
  · by_cases hω : ω ∈ A n <;> simp [hω]
  · by_cases hj : ω ∈ box U A
    · rw [indicator_of_mem hj]
      exact hω.congr' (hj.mono fun n hn => (indicator_of_mem hn _).symm)
    · rw [indicator_of_notMem hj]
      have hj' : ∀ᶠ n in U, ω n ∉ A n := Ultrafilter.eventually_not.2 hj
      exact tendsto_const_nhds.congr' (hj'.mono fun n hn => (indicator_of_notMem hn _).symm)

/-- Means over all events of the limit sigma field are determined by the internal events. -/
theorem IsLoeb.setIntegral_eq (L : IsLoeb U Pn P) {m : ∀ n, MeasurableSpace (Ωn n)}
    (hm : ∀ n, m n ≤ mn n) {f g : Om Ωn → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ A : ∀ n, Set (Ωn n), (∀ n, MeasurableSet[m n] (A n)) →
      ∫ ω in box U A, f ω ∂P = ∫ ω in box U A, g ω ∂P) {S : Set (Om Ωn)}
    (hS : MeasurableSet[lsig U m P] S) : ∫ ω in S, f ω ∂P = ∫ ω in S, g ω ∂P := by
  obtain ⟨T, hT, hST⟩ := hS
  rw [setIntegral_congr_set hST, setIntegral_congr_set hST]
  clear hST
  have hle : MeasurableSpace.generateFrom (internal U m) ≤ mΩ := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, hA, rfl⟩
    exact @IsLoeb.meas _ mn _ _ _ _ L A fun n => hm n _ (hA n)
  have hpi : IsPiSystem (internal U m) := (isSetRing_internal m).isSetSemiring.isPiSystem
  induction T, hT using MeasurableSpace.induction_on_inter rfl hpi with
  | empty => simp
  | basic t ht => obtain ⟨A, hA, rfl⟩ := ht; exact h A hA
  | compl t ht ih =>
    have huniv := h (fun _ => univ) fun n => @MeasurableSet.univ _ (m n)
    rw [box_univ, setIntegral_univ, setIntegral_univ] at huniv
    have h1 := integral_add_compl (hle t ht) hf
    have h2 := integral_add_compl (hle t ht) hg
    have h3 := ih
    linarith
  | iUnion t hd ht ih =>
    rw [integral_iUnion (fun i => hle _ (ht i)) hd hf.integrableOn,
      integral_iUnion (fun i => hle _ (ht i)) hd hg.integrableOn]
    exact tsum_congr fun i => ih i

/-- **Limits of martingales with bounded second moments are martingales.** -/
theorem IsLoeb.martingale (L : IsLoeb U Pn P) {ℱn : ∀ n, Filtration ℝ≥0 (mn n)}
    {Y : ∀ n, ℝ≥0 → Ωn n → ℝ} (hY : ∀ n, Martingale (Y n) (ℱn n) (Pn n)) {K : ℝ≥0 → ℝ≥0}
    (hK : ∀ t, ∀ᶠ n in U, ∫⁻ ω, ‖Y n t ω‖ₑ ^ 2 ∂Pn n ≤ K t) {Z : ℝ≥0 → Om Ωn → ℝ}
    (hZ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Y n t (ω n)) U (𝓝 (Z t ω))) :
    Martingale Z (L.fil ℱn) P := by
  have hP := L.prob
  have hPn := L.probn
  have hYm : ∀ n t, Measurable (Y n t) := fun n t => ((hY n).1 t).measurable.mono ((ℱn n).le t) le_rfl
  have hZm : ∀ t, Measurable[(L.fil ℱn) t] (Z t) := fun t =>
    measurable_lim (m := fun n => ℱn n t) (fun n => ((hY n).1 t).measurable) (hZ t)
  have hZi : ∀ t, Integrable (Z t) P := fun t =>
    (L.tendsto_integral (fun n => hYm n t) (hK t) (hZ t)).2.1
  refine ⟨fun t => (hZm t).stronglyMeasurable, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((L.fil ℱn).le s) (hZi t)
    (fun S _ _ => (hZi s).integrableOn) (fun S hS _ => ?_) (hZm s).stronglyMeasurable.aestronglyMeasurable
  refine L.setIntegral_eq (fun n => (ℱn n).le s) (hZi s) (hZi t) (fun A hA => ?_) hS
  have hA' : ∀ n, MeasurableSet (A n) := fun n => (ℱn n).le s _ (hA n)
  refine tendsto_nhds_unique (L.tendsto_setIntegral (fun n => hYm n s) (hK s) (hZ s) hA') ?_
  refine (L.tendsto_setIntegral (fun n => hYm n t) (hK t) (hZ t) hA').congr fun n => ?_
  exact ((hY n).setIntegral_eq hst (hA n)).symm

/-! ### Bounded continuous functions and laws -/

variable {E : Type*} [TopologicalSpace E]

theorem bcf_sq_le {α : Type} {mα : MeasurableSpace α} (μ : Measure α) [IsProbabilityMeasure μ] (f : E →ᵇ ℝ)
    (Z : α → E) : ∫⁻ ω, ‖f (Z ω)‖ₑ ^ 2 ∂μ ≤ (‖f‖₊ ^ 2 : ℝ≥0) := by
  refine (lintegral_mono (g := fun _ => ((‖f‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) fun ω => ?_).trans (by simp)
  push_cast
  gcongr
  exact enorm_le_iff_norm_le.2 (f.norm_coe_le_norm _)

theorem IsLoeb.tendsto_bcf (L : IsLoeb U Pn P) (f : E →ᵇ ℝ) {X : ∀ n, Ωn n → E}
    (hX : ∀ n, Measurable fun ω => f (X n ω)) {Y : Om Ωn → E}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂Pn n) U (𝓝 (∫ ω, f (Y ω) ∂P)) := by
  have hPn := L.probn
  exact (L.tendsto_integral hX (Eventually.of_forall fun n => bcf_sq_le (Pn n) f (X n))
    (hY.mono fun ω hω => (f.continuous.tendsto _).comp hω)).2.2

/-- A constant law stays. -/
theorem IsLoeb.map_eq [HasOuterApproxClosed E] [MeasurableSpace E] [BorelSpace E] (L : IsLoeb U Pn P)
    {X : ∀ n, Ωn n → E} (hX : ∀ n, Measurable (X n)) {Y : Om Ωn → E} (hYm : Measurable Y)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => X n (ω n)) U (𝓝 (Y ω))) {γ : Measure E} [IsFiniteMeasure γ]
    (h : ∀ n, (Pn n).map (X n) = γ) : P.map Y = γ := by
  have hP := L.prob
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hYm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine tendsto_nhds_unique (L.tendsto_bcf f (fun n => f.continuous.measurable.comp (hX n)) hY) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [← h n, integral_map (hX n).aemeasurable f.continuous.measurable.aestronglyMeasurable]

/-- Two processes with the same finite dimensional laws have the same law. -/
theorem map_eq_of_fin {Ω Ω' T : Type*} {_ : MeasurableSpace Ω} {_ : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (h : ∀ I : Finset T, P.map (fun ω => I.restrict fun t => X t ω)
      = P'.map fun ω => I.restrict fun t => Y t ω) :
    P.map (fun ω t => X t ω) = P'.map fun ω t => Y t ω := by
  have h1 := isProjectiveLimit_map (P := P) (X := X) (measurable_pi_iff.2 hX).aemeasurable
  have h2 := isProjectiveLimit_map (P := P') (X := Y) (measurable_pi_iff.2 hY).aemeasurable
  simp_rw [h] at h1
  exact h1.unique h2

/-- All cylindrical Brownian motions have the same law. -/
theorem brownian_law {ι Ω Ω' : Type} [Countable ι] {m₁ : MeasurableSpace Ω} {m₂ : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ℱ : Filtration ℝ≥0 m₁} {ℱ' : Filtration ℝ≥0 m₂} {W : ι → ℝ≥0 → Ω → ℝ} {W' : ι → ℝ≥0 → Ω' → ℝ}
    (h : IsCylBrownian ℱ P W) (h' : IsCylBrownian ℱ' P' W') :
    P.map (fun ω k t => W k t ω) = P'.map fun ω k t => W' k t ω := by
  have hm : ∀ k t, Measurable (W k t) := fun k t => (h.adapted k t).measurable.mono (ℱ.le t) le_rfl
  have hm' : ∀ k t, Measurable (W' k t) := fun k t =>
    (h'.adapted k t).measurable.mono (ℱ'.le t) le_rfl
  refine (IdentDistrib.pi (X := fun k ω t => W k t ω) (Y := fun k ω t => W' k t ω) (fun k => ?_)
    h.independent h'.independent).map_eq
  refine ⟨(measurable_pi_iff.2 (hm k)).aemeasurable, (measurable_pi_iff.2 (hm' k)).aemeasurable, ?_⟩
  refine map_eq_of_fin (hm k) (hm' k) fun I => ?_
  rw [((h.brownian k).hasLaw I).map_eq, ((h'.brownian k).hasLaw I).map_eq]

/-- **Limits of cylindrical Brownian motions.** -/
theorem IsLoeb.brownian (L : IsLoeb U Pn P) {ι : Type} [Countable ι] {ℱn : ∀ n, Filtration ℝ≥0 (mn n)}
    {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} (hW : ∀ n, IsCylBrownian (ℱn n) (Pn n) (W n)) {B : ι → ℝ≥0 → Om Ωn → ℝ}
    (hB : ∀ k t, ∀ᵐ ω ∂P, Tendsto (fun n => W n k t (ω n)) U (𝓝 (B k t ω)))
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous fun t => B k t ω) : IsCylBrownian (L.fil ℱn) P B := by
  have hP := L.prob
  have hPn := L.probn
  have hWm : ∀ n k t, Measurable (W n k t) := fun n k t =>
    ((hW n).adapted k t).measurable.mono ((ℱn n).le t) le_rfl
  have hBa : ∀ k t, Measurable[(L.fil ℱn) t] (B k t) := fun k t =>
    measurable_lim (m := fun n => ℱn n t) (fun n => ((hW n).adapted k t).measurable) (hB k t)
  have hBm : ∀ k t, Measurable (B k t) := fun k t => (hBa k t).mono ((L.fil ℱn).le t) le_rfl
  have hlim : ∀ (S : Type) [Countable S] (κ : S → ι) (τ : S → ℝ≥0), ∀ᵐ ω ∂P,
      Tendsto (fun n => fun i : S => W n (κ i) (τ i) (ω n)) U (𝓝 fun i => B (κ i) (τ i) ω) :=
    fun S _ κ τ => by
      filter_upwards [ae_all_iff.2 fun i : S => hB (κ i) (τ i)] with ω hω
      exact tendsto_pi_nhds.2 hω
  have hbr : ∀ k, IsBrownianReal (B k) P := fun k => by
    refine { hasLaw := fun I => ⟨?_, ?_⟩, cont := hc k }
    · have h1 : Measurable fun ω (i : I) => B k i ω := measurable_pi_iff.2 fun i => hBm k i
      exact h1.aemeasurable
    · exact L.map_eq (X := fun n ω (i : I) => W n k i ω) (fun n => measurable_pi_iff.2 fun i => hWm n k i)
        (measurable_pi_iff.2 fun i => hBm k i) (hlim I (fun _ => k) fun i => i)
        fun n => ((hW n).brownian k |>.hasLaw I).map_eq
  refine ⟨hbr, ?_, fun k t => (hBa k t).stronglyMeasurable, fun s => ?_⟩
  · -- the law of all coordinates is the law for `n = 0`
    have hj : P.map (fun ω (x : ι × ℝ≥0) => B x.1 x.2 ω) = (Pn 0).map fun ω (x : ι × ℝ≥0) => W 0 x.1 x.2 ω := by
      refine map_eq_of_fin (X := fun x : ι × ℝ≥0 => B x.1 x.2) (Y := fun x : ι × ℝ≥0 => W 0 x.1 x.2)
        (fun x => hBm _ _) (fun x => hWm _ _ _) fun I => ?_
      refine L.map_eq (X := fun n ω (i : I) => W n i.1.1 i.1.2 ω)
        (fun n => measurable_pi_iff.2 fun i => hWm n _ _)
        (measurable_pi_iff.2 fun i => hBm _ _) (hlim I (fun i => i.1.1) fun i => i.1.2) fun n => ?_
      have h1 := brownian_law (hW n) (hW 0)
      have hg : Measurable fun (w : ι → ℝ≥0 → ℝ) (i : I) => w i.1.1 i.1.2 :=
        measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
      have h2 := congrArg (Measure.map fun (w : ι → ℝ≥0 → ℝ) (i : I) => w i.1.1 i.1.2) h1
      rw [Measure.map_map hg (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun t => hWm n k t),
        Measure.map_map hg (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun t => hWm 0 k t)] at h2
      exact h2
    have hcu : Measurable fun (w : ι × ℝ≥0 → ℝ) k t => w (k, t) :=
      measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun t => measurable_pi_apply _
    have hj' : P.map (fun ω k t => B k t ω) = (Pn 0).map fun ω k t => W 0 k t ω := by
      have h2 := congrArg (Measure.map fun (w : ι × ℝ≥0 → ℝ) k t => w (k, t)) hj
      rw [Measure.map_map hcu (measurable_pi_iff.2 fun x => hBm _ _),
        Measure.map_map hcu (measurable_pi_iff.2 fun x => hWm 0 _ _)] at h2
      exact h2
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun k => measurable_pi_iff.2 fun t => hBm k t]
    refine hj'.trans ?_
    rw [((hW 0).independent).map_fun_eq_infinitePi_map fun k => measurable_pi_iff.2 fun t => hWm 0 k t]
    congr 1
    ext1 k
    symm
    refine map_eq_of_fin (hBm k) (hWm 0 k) fun I => ?_
    rw [((hbr k).hasLaw I).map_eq, ((hW 0).brownian k |>.hasLaw I).map_eq]
  · have h1 := indep_comap_process_of_bcf (P := P) (m := (L.fil ℱn) s) (S := ι × ℝ≥0)
      (X := fun x ω => B x.1 (s + x.2) ω - B x.1 s ω) ((L.fil ℱn).le s)
      (fun x => ((hBm _ _).sub (hBm _ _)).aemeasurable) fun A hA I f => ?_
    · refine (Indep.symm ?_)
      convert h1 using 1
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_prod]
      simp only [MeasurableSpace.comap_comp]
      rfl
    · have hfm : Measurable fun ω => f fun i : I => B i.1.1 (s + i.1.2) ω - B i.1.1 s ω :=
        f.continuous.measurable.comp (measurable_pi_iff.2 fun i => (hBm _ _).sub (hBm _ _))
      have hfi : Integrable (fun ω => f fun i : I => B i.1.1 (s + i.1.2) ω - B i.1.1 s ω) P :=
        Integrable.of_bound hfm.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
      have hl : ∀ᵐ ω ∂P, Tendsto (fun n => fun i : I => W n i.1.1 (s + i.1.2) (ω n) - W n i.1.1 s (ω n)) U
          (𝓝 fun i : I => B i.1.1 (s + i.1.2) ω - B i.1.1 s ω) := by
        filter_upwards [hlim I (fun i => i.1.1) fun i => s + i.1.2, hlim I (fun i => i.1.1) fun _ => s]
          with ω h1 h2 using h1.sub h2
      have hnm : ∀ n, Measurable fun ω => f fun i : I => W n i.1.1 (s + i.1.2) ω - W n i.1.1 s ω :=
        fun n => f.continuous.measurable.comp (measurable_pi_iff.2 fun i => (hWm n _ _).sub (hWm n _ _))
      have h3 := L.setIntegral_eq (fun n => (ℱn n).le s) hfi
        (integrable_const (∫ ω, f (fun i : I => B i.1.1 (s + i.1.2) ω - B i.1.1 s ω) ∂P))
        (fun A hA => ?_) hA
      · refine h3.trans ?_
        rw [setIntegral_const, smul_eq_mul]
      · have hA' : ∀ n, MeasurableSet (A n) := fun n => (ℱn n).le s _ (hA n)
        rw [setIntegral_const, smul_eq_mul]
        refine tendsto_nhds_unique (L.tendsto_setIntegral hnm (Eventually.of_forall fun n =>
          bcf_sq_le (Pn n) f _) (hl.mono fun ω hω => (f.continuous.tendsto _).comp hω) hA') ?_
        refine (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (L.lim A hA')).mul
          (L.tendsto_bcf f hnm hl)).congr fun n => ?_
        have hle : (⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap (fun ω => W n k (s + t) ω - W n k s ω)
            inferInstance) ≤ mn n := by
          refine iSup_le fun k => iSup_le fun t => ?_
          exact ((hWm n k (s + t)).sub (hWm n k s)).comap_le
        have hsm : StronglyMeasurable[⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap
            (fun ω => W n k (s + t) ω - W n k s ω) inferInstance]
              fun ω => f fun i : I => W n i.1.1 (s + i.1.2) ω - W n i.1.1 s ω := by
          have hg : @Measurable _ _ (⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap
              (fun ω => W n k (s + t) ω - W n k s ω) inferInstance) _
              fun ω (i : I) => W n i.1.1 (s + i.1.2) ω - W n i.1.1 s ω :=
            @measurable_pi_lambda _ _ _ (_) _ _ fun i V hV => le_iSup₂ (f := fun (k : ι) (t : ℝ≥0) =>
              MeasurableSpace.comap (fun ω => W n k (s + t) ω - W n k s ω) inferInstance) i.1.1 i.1.2 _
                ⟨V, hV, rfl⟩
          exact f.continuous.comp_stronglyMeasurable hg.stronglyMeasurable
        have hin : Integrable (fun ω => f fun i : I => W n i.1.1 (s + i.1.2) ω - W n i.1.1 s ω) (Pn n) :=
          Integrable.of_bound (hnm n).aestronglyMeasurable ‖f‖
            (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
        have h4 := condExp_indep_eq hle ((ℱn n).le s) hsm ((hW n).future s)
        rw [← setIntegral_condExp ((ℱn n).le s) hin (hA n), setIntegral_congr_ae (hA' n)
          (h4.mono fun ω hω _ => hω), setIntegral_const, smul_eq_mul]
        rfl

end NoFeller.Loeb
