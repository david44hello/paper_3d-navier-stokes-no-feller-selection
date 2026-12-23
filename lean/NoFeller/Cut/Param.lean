-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Calc

@[expose] public section

/-!
# Smooth functions of time and space, and integrals with parameters
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

/-! ### Differentiation under an integral over a compact set -/

section Param

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] {μ : Measure Z} {K : Set Z} {k : Z → ℝ} {U : Set P}

theorem hasFDerivAt_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hK : IsCompact K)
    (hk : IntegrableOn k K μ) (hU : IsOpen U) {f : P × Z → E}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) {p : P} (hp : p ∈ U) :
    HasFDerivAt (fun p => ∫ z in K, k z • f (p, z) ∂μ)
      (∫ z in K, k z • (fderiv ℝ f (p, z)).comp (ContinuousLinearMap.inl ℝ P Z) ∂μ) p := by
  have hO : IsOpen (U ×ˢ (univ : Set Z)) := hU.prod isOpen_univ
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  have hcf : ContinuousOn (fderiv ℝ f) (U ×ˢ univ) :=
    hf.continuousOn_fderiv_of_isOpen hO (by simp)
  have hcomp : IsCompact (Metric.closedBall p r ×ˢ K) := (isCompact_closedBall p r).prod hK
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hcf.mono (prod_mono hrU (subset_univ K)))
  have hslice : ∀ q ∈ U, Continuous fun z => f (q, z) := fun q hq =>
    continuousOn_univ.1 (hf.continuousOn.comp (by fun_prop) fun z _ => ⟨hq, mem_univ z⟩)
  have hslice' : Continuous fun z => (fderiv ℝ f (p, z)).comp (ContinuousLinearMap.inl ℝ P Z) :=
    (continuousOn_univ.1 (hcf.comp (f := fun z : Z => (p, z)) (by fun_prop)
      fun z _ => ⟨hp, mem_univ z⟩)).clm_comp continuous_const
  have hkm : AEStronglyMeasurable k (μ.restrict K) := hk.aestronglyMeasurable
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hslice p hp).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict K)
    (F := fun q z => k z • f (q, z))
    (F' := fun q z => k z • (fderiv ℝ f (q, z)).comp (ContinuousLinearMap.inl ℝ P Z))
    (bound := fun z => ‖k z‖ * M) (s := Metric.closedBall p r) (Metric.closedBall_mem_nhds p hr)
    ?_ ?_ (hkm.smul hslice'.aestronglyMeasurable) ?_ (hk.norm.mul_const M) ?_
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact hkm.smul (hslice q hq).aestronglyMeasurable
  · refine (hk.norm.mul_const M0).mono' (hkm.smul (hslice p hp).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM0 z hz) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz q hq
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ P Z)).trans
      (hM (q, z) ⟨hq, hz⟩)
  · refine Eventually.of_forall fun z q hq => ?_
    have hd : HasFDerivAt f (fderiv ℝ f (q, z)) (q, z) :=
      ((hf.contDiffAt (hO.mem_nhds ⟨hrU hq, mem_univ z⟩)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp q (hasFDerivAt_prodMk_left q z)).const_smul (k z)

theorem contDiffOn_param (hK : IsCompact K) (hk : IntegrableOn k K μ) (hU : IsOpen U) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P × Z → E}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => ∫ z in K, k z • f (p, z) ∂μ) U := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing E with
  | zero =>
    exact contDiffOn_zero.2 fun p hp =>
      (hasFDerivAt_param hK hk hU hf hp).continuousAt.continuousWithinAt
  | succ n ih =>
    have hO : IsOpen (U ×ˢ (univ : Set Z)) := hU.prod isOpen_univ
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hasFDerivAt_param hK hk hU hf hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have h1 : ContDiffOn ℝ ∞
        (fun q : P × Z => (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ P Z)) (U ×ˢ univ) :=
      (hf.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const
    exact (ih h1).congr fun p hp => (hasFDerivAt_param hK hk hU hf hp).fderiv

end Param

/-! ### Functions of time and space -/

/-- Smooth for times in `I`. -/
def JS (I : Set ℝ) (F : ℝ → E3 → ℝ) : Prop := ContDiffOn ℝ ∞ (uncurry F) (I ×ˢ univ)

/-- The time derivative. -/
noncomputable def dt (F : ℝ → E3 → ℝ) (t : ℝ) (x : E3) : ℝ := deriv (fun r => F r x) t

variable {I : Set ℝ} {F G : ℝ → E3 → ℝ}

theorem isOpen_strip (hI : IsOpen I) : IsOpen (I ×ˢ (univ : Set E3)) := hI.prod isOpen_univ

theorem JS.mono {J : Set ℝ} (hF : JS I F) (h : J ⊆ I) : JS J F :=
  ContDiffOn.mono hF (prod_mono h le_rfl)

theorem JS.congr (hF : JS I F) (h : ∀ t ∈ I, ∀ x, G t x = F t x) : JS I G :=
  ContDiffOn.congr hF fun p hp => h p.1 hp.1 p.2

theorem JS.hasFDerivAt (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I) (x : E3) :
    HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (t, x)) (t, x) :=
  ((ContDiffOn.contDiffAt hF ((isOpen_strip hI).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
    (by simp)).hasFDerivAt

theorem JS.slice (hF : JS I F) {t : ℝ} (ht : t ∈ I) : ContDiff ℝ ∞ (F t) :=
  contDiffOn_univ.1 (ContDiffOn.comp (g := uncurry F) hF (f := fun x : E3 => (t, x))
    (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨ht, mem_univ x⟩)

theorem JS.dd_eq (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I) (i : Fin 3) (x : E3) :
    dd i (F t) x = fderiv ℝ (uncurry F) (t, x) (0, ee i) := by
  have h := (hF.hasFDerivAt hI ht x).comp x (hasFDerivAt_prodMk_right t x)
  have h' : fderiv ℝ (F t) x = _ := h.fderiv
  rw [dd, h']; simp

theorem JS.hasDerivAt' (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I) (x : E3) :
    HasDerivAt (fun r => F r x) (fderiv ℝ (uncurry F) (t, x) (1, 0)) t := by
  have h := (hF.hasFDerivAt hI ht x).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h

theorem JS.dt_eq (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I) (x : E3) :
    dt F t x = fderiv ℝ (uncurry F) (t, x) (1, 0) := (hF.hasDerivAt' hI ht x).deriv

theorem JS.hasDerivAt (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I) (x : E3) :
    HasDerivAt (fun r => F r x) (dt F t x) t := by
  rw [hF.dt_eq hI ht]; exact hF.hasDerivAt' hI ht x

theorem JS.dir (hI : IsOpen I) (hF : JS I F) (v : ℝ × E3) :
    JS I fun t x => fderiv ℝ (uncurry F) (t, x) v :=
  (ContDiffOn.fderiv_of_isOpen hF (isOpen_strip hI) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem JS.dd (hI : IsOpen I) (hF : JS I F) (i : Fin 3) : JS I fun t => dd i (F t) :=
  (hF.dir hI (0, ee i)).congr fun _ ht x => hF.dd_eq hI ht i x

theorem JS.dt (hI : IsOpen I) (hF : JS I F) : JS I (dt F) :=
  (hF.dir hI (1, 0)).congr fun _ ht x => hF.dt_eq hI ht x

theorem JS.dt_dd (hI : IsOpen I) (hF : JS I F) {t : ℝ} (ht : t ∈ I) (i : Fin 3) (x : E3) :
    Cut.dt (fun s => Cut.dd i (F s)) t x = Cut.dd i (Cut.dt F t) x := by
  have hc : ContDiffAt ℝ ∞ (uncurry F) (t, x) :=
    ContDiffOn.contDiffAt hF ((isOpen_strip hI).mem_nhds ⟨ht, mem_univ x⟩)
  have hs := hc.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (uncurry F)) (t, x) :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ v w : ℝ × E3, fderiv ℝ (fun p => fderiv ℝ (uncurry F) p v) (t, x) w
      = fderiv ℝ (fderiv ℝ (uncurry F)) (t, x) w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h1 : Cut.dt (fun s => Cut.dd i (F s)) t x
      = fderiv ℝ (fun p => fderiv ℝ (uncurry F) p (0, ee i)) (t, x) (1, 0) := by
    have : (fun r => Cut.dd i (F r) x) =ᶠ[𝓝 t] fun r => fderiv ℝ (uncurry F) (r, x) (0, ee i) := by
      filter_upwards [hI.mem_nhds ht] with r hr using hF.dd_eq hI hr i x
    rw [Cut.dt, this.deriv_eq]
    exact ((hF.dir hI (0, ee i)).hasDerivAt' hI ht x).deriv
  have h2 : Cut.dd i (Cut.dt F t) x
      = fderiv ℝ (fun p => fderiv ℝ (uncurry F) p (1, 0)) (t, x) (0, ee i) := by
    have : Cut.dt F t = fun y => fderiv ℝ (uncurry F) (t, y) (1, 0) :=
      funext fun y => hF.dt_eq hI ht y
    rw [this]
    exact (hF.dir hI (1, 0)).dd_eq hI ht i x
  rw [h1, h2, key, key]
  exact hs _ _

theorem JS.of_space {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) : JS I fun _ => g :=
  (hg.comp contDiff_snd).contDiffOn

theorem JS.of_time {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a I) : JS I fun t _ => a t :=
  ha.comp contDiffOn_fst fun _ hp => hp.1

theorem JS.add (hF : JS I F) (hG : JS I G) : JS I fun t x => F t x + G t x :=
  ContDiffOn.add hF hG

theorem JS.sub (hF : JS I F) (hG : JS I G) : JS I fun t x => F t x - G t x :=
  ContDiffOn.sub hF hG

theorem JS.neg (hF : JS I F) : JS I fun t x => -F t x := ContDiffOn.neg hF

theorem JS.mul (hF : JS I F) (hG : JS I G) : JS I fun t x => F t x * G t x :=
  ContDiffOn.mul hF hG

theorem JS.sum {ι : Type*} (S : Finset ι) {H : ι → ℝ → E3 → ℝ} (h : ∀ i, JS I (H i)) :
    JS I fun t x => ∑ i ∈ S, H i t x := ContDiffOn.sum fun i _ => h i

theorem JS.lap (hI : IsOpen I) (hF : JS I F) : JS I fun t => lap (F t) :=
  JS.sum _ fun i => (hF.dd hI i).dd hI i

theorem JS.dt_mul (hI : IsOpen I) (hF : JS I F) (hG : JS I G) {t : ℝ} (ht : t ∈ I) (x : E3) :
    Cut.dt (fun s x => F s x * G s x) t x = Cut.dt F t x * G t x + F t x * Cut.dt G t x :=
  ((hF.hasDerivAt hI ht x).mul (hG.hasDerivAt hI ht x)).deriv

theorem JS.sub_right (hF : JS I F) (x₀ : E3) : JS I fun t x => F t (x - x₀) :=
  ContDiffOn.comp (g := uncurry F) hF (f := fun p : ℝ × E3 => (p.1, p.2 - x₀))
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
    fun _ hp => ⟨hp.1, mem_univ _⟩

/-! ### Integrals of smooth functions of time and space -/

section Integral

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} {K : Set Z} {k : Z → ℝ}

theorem JS.integral (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K μ)
    {H : ℝ → E3 → Z → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2) ((I ×ˢ univ) ×ˢ univ)) :
    JS I fun t x => ∫ z in K, k z * H t x z ∂μ :=
  contDiffOn_param hK hk (isOpen_strip hI) hH

theorem dir_integral (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K μ)
    {H : ℝ → E3 → Z → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2) ((I ×ˢ univ) ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (x : E3) (v : ℝ × E3) :
    fderiv ℝ (uncurry fun t x => ∫ z in K, k z * H t x z ∂μ) (t, x) v
      = ∫ z in K, k z * fderiv ℝ (uncurry fun t x => H t x z) (t, x) v ∂μ := by
  have hO := isOpen_strip hI
  have hO2 : IsOpen ((I ×ˢ (univ : Set E3)) ×ˢ (univ : Set Z)) := hO.prod isOpen_univ
  have hp : (t, x) ∈ I ×ˢ (univ : Set E3) := ⟨ht, mem_univ x⟩
  have h := hasFDerivAt_param hK hk hO hH hp
  have h' : fderiv ℝ (uncurry fun t x => ∫ z in K, k z * H t x z ∂μ) (t, x) = _ := h.fderiv
  have hcf : ContinuousOn (fderiv ℝ fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2)
      ((I ×ˢ univ) ×ˢ univ) := hH.continuousOn_fderiv_of_isOpen hO2 (by simp)
  have hslice : Continuous fun z => (fderiv ℝ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2)
      ((t, x), z)).comp (ContinuousLinearMap.inl ℝ (ℝ × E3) Z) :=
    (continuousOn_univ.1 (hcf.comp (f := fun z : Z => ((t, x), z)) (by fun_prop)
      fun z _ => ⟨hp, mem_univ z⟩)).clm_comp continuous_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hslice.continuousOn
  have hint : Integrable (fun z => k z • (fderiv ℝ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2)
      ((t, x), z)).comp (ContinuousLinearMap.inl ℝ (ℝ × E3) Z)) (μ.restrict K) := by
    refine (hk.norm.mul_const M).mono'
      (hk.aestronglyMeasurable.smul hslice.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)
  rw [h', ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hd := ((hH.contDiffAt (hO2.mem_nhds ⟨hp, mem_univ z⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp (t, x) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (t, x) z)
  have hd' : fderiv ℝ (uncurry fun t x => H t x z) (t, x) = _ := hd.fderiv
  simp only [hd', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem JS.slice_param {H : ℝ → E3 → Z → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2) ((I ×ˢ univ) ×ˢ univ))
    (z : Z) : JS I fun t x => H t x z :=
  ContDiffOn.comp hH (f := fun p : ℝ × E3 => (p, z))
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hp => ⟨hp, mem_univ z⟩

theorem dt_integral (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K μ)
    {H : ℝ → E3 → Z → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2) ((I ×ˢ univ) ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (x : E3) :
    dt (fun t x => ∫ z in K, k z * H t x z ∂μ) t x
      = ∫ z in K, k z * dt (fun t x => H t x z) t x ∂μ := by
  rw [(JS.integral hI hK hk hH).dt_eq hI ht, dir_integral hI hK hk hH ht]
  simp only [(JS.slice_param hH _).dt_eq hI ht]

theorem dd_integral (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K μ)
    {H : ℝ → E3 → Z → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × Z => H p.1.1 p.1.2 p.2) ((I ×ˢ univ) ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (i : Fin 3) (x : E3) :
    dd i (fun x => ∫ z in K, k z * H t x z ∂μ) x
      = ∫ z in K, k z * dd i (fun x => H t x z) x ∂μ := by
  rw [(JS.integral hI hK hk hH).dd_eq hI ht, dir_integral hI hK hk hH ht]
  simp only [(JS.slice_param hH _).dd_eq hI ht]

end Integral

/-- The time derivative of the integral of a function with compact support in space. -/
theorem JS.hasDerivAt_integral (hI : IsOpen I) (hF : JS I F) {K : Set E3} (hK : IsCompact K)
    (hz : ∀ t ∈ I, ∀ x ∉ K, F t x = 0) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r => ∫ x, F r x) (∫ x, Cut.dt F t x) t := by
  have hk : IntegrableOn (fun _ : E3 => (1 : ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  have hH : ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × E3 => F p.1.1 p.2) ((I ×ˢ univ) ×ˢ univ) :=
    ContDiffOn.comp (g := uncurry F) hF (f := fun p : (ℝ × E3) × E3 => (p.1.1, p.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp => ⟨hp.1.1, mem_univ _⟩
  have h1 := (JS.integral (H := fun t _ x => F t x) hI hK hk hH).hasDerivAt hI ht 0
  rw [dt_integral (H := fun t _ x => F t x) hI hK hk hH ht] at h1
  simp only [one_mul] at h1
  have hz' : ∀ x ∉ K, Cut.dt F t x = 0 := by
    intro x hx
    have : (fun r => F r x) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hI.mem_nhds ht] with r hr using hz r hr x hx
    rw [Cut.dt, this.deriv_eq, deriv_const]
  have e1 : ∫ x in K, Cut.dt (fun t _ => F t x) t 0 = ∫ x, Cut.dt F t x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz'
  rw [e1] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hI.mem_nhds ht] with r hr
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hz r hr)).symm

theorem JS.dt_support (hI : IsOpen I) {K : Set E3} (hz : ∀ t ∈ I, ∀ x ∉ K, F t x = 0) :
    ∀ t ∈ I, ∀ x ∉ K, Cut.dt F t x = 0 := by
  intro t ht x hx
  have : (fun r => F r x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hI.mem_nhds ht] with r hr using hz r hr x hx
  rw [Cut.dt, this.deriv_eq, deriv_const]

theorem JS.continuousOn_integral (hI : IsOpen I) (hF : JS I F) {K : Set E3} (hK : IsCompact K)
    (hz : ∀ t ∈ I, ∀ x ∉ K, F t x = 0) : ContinuousOn (fun r => ∫ x, F r x) I :=
  fun _ ht => (hF.hasDerivAt_integral hI hK hz ht).continuousAt.continuousWithinAt

/-! ### Convolutions with a kernel of compact support -/

variable {K : Set E3} {k : E3 → ℝ}

theorem conv_smooth (hF : JS I F) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × E3 => F p.1.1 (p.1.2 - p.2)) ((I ×ˢ univ) ×ˢ univ) :=
  ContDiffOn.comp (g := uncurry F) hF (f := fun p : (ℝ × E3) × E3 => (p.1.1, p.1.2 - p.2))
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)).contDiffOn
    fun _ hp => ⟨hp.1.1, mem_univ _⟩

theorem JS.conv (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K) (hF : JS I F) :
    JS I fun t x => ∫ z in K, k z * F t (x - z) :=
  JS.integral (H := fun t x z => F t (x - z)) hI hK hk (conv_smooth hF)

theorem dd_conv (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K) (hF : JS I F) {t : ℝ}
    (ht : t ∈ I) (i : Fin 3) (x : E3) :
    dd i (fun x => ∫ z in K, k z * F t (x - z)) x = ∫ z in K, k z * dd i (F t) (x - z) := by
  rw [dd_integral (H := fun t x z => F t (x - z)) hI hK hk (conv_smooth hF) ht]
  simp only [dd_sub_right]

theorem dt_conv (hI : IsOpen I) (hK : IsCompact K) (hk : IntegrableOn k K) (hF : JS I F) {t : ℝ}
    (ht : t ∈ I) (x : E3) :
    dt (fun t x => ∫ z in K, k z * F t (x - z)) t x = ∫ z in K, k z * dt F t (x - z) := by
  rw [dt_integral (H := fun t x z => F t (x - z)) hI hK hk (conv_smooth hF) ht]
  rfl

end NoFeller.Cut
