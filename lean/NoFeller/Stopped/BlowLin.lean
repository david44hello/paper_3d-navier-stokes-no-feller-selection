-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowTests
public import NoFeller.Stopped.BlowHilb
public import NavierStokesPrevalence.Analysis.ForcedHeat.Curry
import Mathlib

@[expose] public section

/-!
# Section 6: the field `linK V φ` as an element of `L²`, for one time and for a curve
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### Pointwise bounds -/

theorem norm_clm_le_sum (L : E3 →L[ℝ] E3) : ‖L‖ ≤ ∑ i, ‖L (basis3 i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • basis3 i := by
    ext j
    simp [basis3, Finset.sum_apply, Pi.single_apply]
  calc ‖L v‖ = ‖∑ i, v i • L (basis3 i)‖ := by
        conv_lhs => rw [hv, map_sum]
        simp only [map_smul]
    _ ≤ ∑ i, ‖v i • L (basis3 i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖L (basis3 i)‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- The size of the first derivatives. -/
noncomputable def dsum (φ : E3 → E3) (y : E3) : ℝ := ∑ i, ‖fderiv ℝ φ y (basis3 i)‖

theorem norm_adj_add_le (L : E3 →L[ℝ] E3) (v : E3) :
    ‖ContinuousLinearMap.adjoint L v + L v‖ ≤ 2 * ‖v‖ * ∑ i, ‖L (basis3 i)‖ := by
  have h1 : ‖ContinuousLinearMap.adjoint L v‖ ≤ ‖L‖ * ‖v‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
  have h2 := L.le_opNorm v
  have h3 := mul_le_mul_of_nonneg_right (norm_clm_le_sum L) (norm_nonneg v)
  calc _ ≤ ‖L‖ * ‖v‖ + ‖L‖ * ‖v‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ _ := by linarith

theorem norm_linK_le {V φ : E3 → E3} {B : ℝ} {y : E3} (hV : ‖V y‖ ≤ B) :
    ‖linK V φ y‖ ≤ ‖lap3 φ y‖ + 2 * B * ∑ i, ‖fderiv ℝ φ y (basis3 i)‖ := by
  rw [linK, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_adj_add_le _ _).trans ?_))
  have : 0 ≤ ∑ i, ‖fderiv ℝ φ y (basis3 i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  gcongr

theorem norm_linK_sub_test_le {V φ ψ : E3 → E3} {B : ℝ} {y : E3} (hV : ‖V y‖ ≤ B) :
    ‖linK V φ y - linK V ψ y‖ ≤ ‖lap3 φ y - lap3 ψ y‖
      + 2 * B * ∑ i, ‖fderiv ℝ φ y (basis3 i) - fderiv ℝ ψ y (basis3 i)‖ := by
  have e : linK V φ y - linK V ψ y = (lap3 φ y - lap3 ψ y)
      + (ContinuousLinearMap.adjoint (fderiv ℝ φ y - fderiv ℝ ψ y) (V y) + (fderiv ℝ φ y - fderiv ℝ ψ y) (V y)) := by
    simp only [linK, map_sub, sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_adj_add_le _ _).trans ?_))
  simp only [sub_apply]
  have : 0 ≤ ∑ i, ‖fderiv ℝ φ y (basis3 i) - fderiv ℝ ψ y (basis3 i)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  gcongr

theorem norm_linK_sub_le {V V' φ : E3 → E3} {η : ℝ} {y : E3} (hV : y ∈ tsupport φ → ‖V y - V' y‖ ≤ η) :
    ‖linK V φ y - linK V' φ y‖ ≤ 2 * η * ∑ i, ‖fderiv ℝ φ y (basis3 i)‖ := by
  have e : linK V φ y - linK V' φ y =
      ContinuousLinearMap.adjoint (fderiv ℝ φ y) (V y - V' y) + fderiv ℝ φ y (V y - V' y) := by
    simp only [linK, map_sub]
    abel
  rw [e]
  by_cases hy : y ∈ tsupport φ
  · refine (norm_adj_add_le _ _).trans ?_
    have : 0 ≤ ∑ i, ‖fderiv ℝ φ y (basis3 i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have := hV hy
    gcongr
  · rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hy]
    simp

/-! ### Bounds in `L²` -/

theorem norm_le_four {u a : L2Field} {b : Fin 3 → L2Field} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ y, ‖u y‖ ≤ ‖a y‖ + B * ∑ i, ‖b i y‖) : ‖u‖ ≤ ‖a‖ + B * ∑ i, ‖b i‖ := by
  let N : L2Field → Lp ℝ 2 (volume : Measure E3) := fun f => (Lp.memLp f).norm.toLp _
  have hN : ∀ f, ‖N f‖ = ‖f‖ := fun f => by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]
  have hN' : ∀ f, N f =ᵐ[volume] fun y => ‖f y‖ := fun f => (Lp.memLp f).norm.coeFn_toLp
  have h1 : ‖u‖ ≤ ‖N a + B • (N (b 0) + N (b 1) + N (b 2))‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, hN' a, hN' (b 0), hN' (b 1), hN' (b 2), Lp.coeFn_add (N a) (B • (N (b 0) + N (b 1) + N (b 2))),
      Lp.coeFn_smul B (N (b 0) + N (b 1) + N (b 2)), Lp.coeFn_add (N (b 0) + N (b 1)) (N (b 2)),
      Lp.coeFn_add (N (b 0)) (N (b 1))] with y h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [h5, Pi.add_apply, h6, Pi.smul_apply, h7, Pi.add_apply, h8, Pi.add_apply, h1, h2, h3, h4]
    rw [Fin.sum_univ_three] at h0
    exact h0.trans (le_abs_self _)
  refine h1.trans ((norm_add_le _ _).trans ?_)
  rw [hN, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB, Fin.sum_univ_three]
  have h2 : ‖N (b 0) + N (b 1) + N (b 2)‖ ≤ ‖b 0‖ + ‖b 1‖ + ‖b 2‖ := by
    rw [← hN (b 0), ← hN (b 1), ← hN (b 2)]
    exact norm_add₃_le
  gcongr

theorem stronglyMeasurable_linK {X : Type*} [MeasurableSpace X] {V : X → E3} {Y : X → E3} {φ : E3 → E3}
    (hφ : IsSmoothCompactVec φ) (hV : Measurable V) (hY : Measurable Y) :
    StronglyMeasurable fun x => lap3 φ (Y x) + ContinuousLinearMap.adjoint (fderiv ℝ φ (Y x)) (V x)
      + fderiv ℝ φ (Y x) (V x) := by
  have hd : Continuous fun y => fderiv ℝ φ y := hφ.1.continuous_fderiv (by simp)
  have h1 : Continuous fun p : E3 × E3 => lap3 φ p.1 + ContinuousLinearMap.adjoint (fderiv ℝ φ p.1) p.2
      + fderiv ℝ φ p.1 p.2 := by
    have h2 : Continuous fun y => ContinuousLinearMap.adjoint (fderiv ℝ φ y) :=
      (LinearIsometryEquiv.continuous _).comp hd
    exact (((test_lap hφ).1.continuous.comp continuous_fst).add
      ((h2.comp continuous_fst).clm_apply continuous_snd)).add ((hd.comp continuous_fst).clm_apply continuous_snd)
  exact (h1.measurable.comp (hY.prodMk hV)).stronglyMeasurable

/-- The dominating function. -/
theorem memLp_dom {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (B : ℝ) :
    MemLp (fun y => ‖lap3 φ y‖ + 2 * B * ∑ i, ‖fderiv ℝ φ y (basis3 i)‖) 2 (volume : Measure E3) := by
  refine (test_memLp (test_lap hφ)).norm.add (MemLp.const_mul ?_ _)
  exact memLp_finsetSum _ fun i _ => (test_memLp (test_deriv hφ i)).norm

theorem memLp_linK {V φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hV : Measurable V) {B : ℝ}
    (hB : ∀ y, ‖V y‖ ≤ B) : MemLp (linK V φ) 2 (volume : Measure E3) :=
  (memLp_dom hφ B).of_le (stronglyMeasurable_linK hφ hV measurable_id).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_linK_le (hB y)).trans (le_abs_self _))

/-- The drift is a pairing in `L²`. -/
theorem linD_eq_inner_toLp (z : L2Field) {V φ : E3 → E3} (h : MemLp (linK V φ) 2 (volume : Measure E3)) :
    linD z V φ = inner ℝ z (h.toLp _) := by
  rw [linD_eq, AubinLions.inner_toLp_right]

theorem linD_eq_inner' (z k : L2Field) {V φ : E3 → E3} (h : k =ᵐ[volume] linK V φ) :
    linD z V φ = inner ℝ z k := by
  rw [linD_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem norm_linK_Lp_le {V φ : E3 → E3} (hφ : IsSmoothCompactVec φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖V y‖ ≤ B) {k : L2Field} (hk : k =ᵐ[volume] linK V φ) :
    ‖k‖ ≤ ‖tLp (test_lap hφ)‖ + 2 * B * ∑ i, ‖tLp (test_deriv hφ i)‖ := by
  refine norm_le_four (by positivity) ?_
  filter_upwards [hk, tLp_ae (test_lap hφ), ae_all_iff.2 fun i => tLp_ae (test_deriv hφ i)] with y h1 h2 h3
  rw [h1, h2]
  simp only [h3]
  exact norm_linK_le (hB y)

theorem norm_linK_Lp_sub_le {V V' φ : E3 → E3} (hφ : IsSmoothCompactVec φ) {η : ℝ} (hη : 0 ≤ η)
    (hV : ∀ y ∈ tsupport φ, ‖V y - V' y‖ ≤ η) {k k' : L2Field} (hk : k =ᵐ[volume] linK V φ)
    (hk' : k' =ᵐ[volume] linK V' φ) : ‖k - k'‖ ≤ 2 * η * ∑ i, ‖tLp (test_deriv hφ i)‖ := by
  have := norm_le_four (u := k - k') (a := 0) (b := fun i => tLp (test_deriv hφ i)) (B := 2 * η) (by positivity) ?_
  · simpa using this
  filter_upwards [hk, hk', Lp.coeFn_sub k k', ae_all_iff.2 fun i => tLp_ae (test_deriv hφ i),
    Lp.coeFn_zero E3 2 (volume : Measure E3)] with y h1 h2 h3 h4 h5
  rw [h3, Pi.sub_apply, h1, h2, h5]
  simp only [h4, Pi.zero_apply, norm_zero, zero_add]
  exact norm_linK_sub_le (hV y)

/-- The coefficient of the drift depends continuously on the test. -/
theorem norm_linK_Lp_test_sub_le {V φ ψ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hψ : IsSmoothCompactVec ψ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, ‖V y‖ ≤ B) {k k' : L2Field} (hk : k =ᵐ[volume] linK V φ)
    (hk' : k' =ᵐ[volume] linK V ψ) :
    ‖k - k'‖ ≤ ‖tLp (test_lap hφ) - tLp (test_lap hψ)‖
      + 2 * B * ∑ i, ‖tLp (test_deriv hφ i) - tLp (test_deriv hψ i)‖ := by
  refine norm_le_four (by positivity) ?_
  have h4 : ∀ i, ∀ᵐ y, (tLp (test_deriv hφ i) - tLp (test_deriv hψ i) : L2Field) y =
      fderiv ℝ φ y (basis3 i) - fderiv ℝ ψ y (basis3 i) := fun i => by
    filter_upwards [Lp.coeFn_sub (tLp (test_deriv hφ i)) (tLp (test_deriv hψ i)), tLp_ae (test_deriv hφ i),
      tLp_ae (test_deriv hψ i)] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  filter_upwards [hk, hk', Lp.coeFn_sub k k',
    Lp.coeFn_sub (tLp (test_lap hφ)) (tLp (test_lap hψ)), tLp_ae (test_lap hφ), tLp_ae (test_lap hψ),
    ae_all_iff.2 h4] with y h1 h2 h3 h5 h6 h7 h8
  rw [h3, Pi.sub_apply, h1, h2, h5, Pi.sub_apply, h6, h7]
  simp only [h8]
  exact norm_linK_sub_test_le (hB y)

/-! ### Curves -/

/-- Lebesgue measure on the time interval. -/
noncomputable abbrev tim (κ : ℝ) : Measure ℝ := volume.restrict (Icc κ 1)

/-- The curve `s ↦ linK (V s) φ` in `L²`. -/
theorem exists_linK_curve {κ : ℝ} {V : ℝ → E3 → E3} (hV : Measurable (Function.uncurry V)) {B : ℝ}
    (hB : ∀ s ∈ Icc κ 1, ∀ y, ‖V s y‖ ≤ B) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    ∃ K : Lp L2Field 2 (tim κ), ∀ᵐ s ∂(tim κ), (K s : L2Field) =ᵐ[volume] linK (V s) φ := by
  have := secondCountable_L2Field
  have hm : StronglyMeasurable fun p : ℝ × E3 => linK (V p.1) φ p.2 :=
    stronglyMeasurable_linK hφ hV measurable_snd
  have hF : MemLp (fun p : ℝ × E3 => linK (V p.1) φ p.2) 2 ((tim κ).prod (volume : Measure E3)) := by
    refine ((memLp_dom hφ B).comp_snd (tim κ)).of_le hm.aestronglyMeasurable ?_
    have h1 : ∀ᵐ p ∂((tim κ).prod (volume : Measure E3)), p.1 ∈ Icc κ 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h1] with p hp
    exact (norm_linK_le (hB _ hp _)).trans (le_abs_self _)
  obtain ⟨f, -, hf, hfF⟩ := ForcedHeat.exists_curry hF
  refine ⟨hf.toLp f, ?_⟩
  filter_upwards [hf.coeFn_toLp, hfF] with s h1 h2
  rw [h1]
  exact h2.symm

end NoFeller.Stp
