-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LinUnique
public import NavierStokesPrevalence.Analysis.ForcedHeat
public import NavierStokesPrevalence.Analysis.ForcedHeat.Curry
public import NavierStokesPrevalence.Analysis.LocalEnergy.TimePairing

@[expose] public section

/-!
# Section 6: a square integrable solution of the linearized equation has a continuous version
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem memLp_two_iff_lintegral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]

/-- The tensor `a ⊗ b` against the gradient of a test. -/
theorem sum_tensor {φ : E3 → E3} {x : E3} (h : DifferentiableAt ℝ φ x) (a b : E3) :
    ∑ i : Fin 3, ∑ k : Fin 3, a i * b k * partialDerivScalar k (fun y => φ y i) x
      = inner ℝ a (fderiv ℝ φ x b) := by
  have hb : b = ∑ k, b k • basis3 k := by
    ext j
    simp [basis3, Finset.sum_apply, Pi.single_apply]
  have h1 : ∀ i : Fin 3, fderiv ℝ φ x b i = ∑ k, b k * fderiv ℝ φ x (basis3 k) i := by
    intro i
    conv_lhs => rw [hb, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialDerivScalar_apply h]
  ring

/-- An element of the energy space of the library as an element of `H`. -/
noncomputable def toH (u : EnergySpace) : Dom.space.H := ⟨u.1, (mem_sol_space u.1).2 u.2⟩

/-- The solution of the forced equation with the drift of `z` as forcing. -/
theorem exists_comparison {V : ℝ → E3 → E3} {σ h M : ℝ} (hσh : σ < h)
    (hV : ContinuousOn (Function.uncurry V) (Icc σ h ×ˢ univ))
    (hVb : ∀ r ∈ Icc σ h, ∀ y, ‖V r y‖ ≤ M) (z0 : EnergySpace) {z : ℝ → L2Field}
    (hz : MemLp z 2 (volume.restrict (Ioo σ h))) :
    ∃ v : ℝ → EnergySpace, ContinuousOn v (Icc σ h) ∧ v σ = z0 ∧
      ∫⁻ s in Ioo σ h, Dom.space.dissip (toH (v s)) < ⊤ ∧
      ∀ φ, IsSmoothCompactSolenoidal φ → ∀ t ∈ Icc σ h,
        inner ℝ (v t).1 (toL2 φ) = inner ℝ z0.1 (toL2 φ) + ∫ r in σ..t,
          (linD (z r) (V r) φ - inner ℝ (z r - (v r).1) (toL2 (lap3 φ))) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hVb σ (left_mem_Icc.2 hσh.le) 0)
  -- a jointly measurable version of `z`
  let z1 : ℝ → L2Field := hz.aestronglyMeasurable.mk z
  have hz1 : StronglyMeasurable z1 := hz.aestronglyMeasurable.stronglyMeasurable_mk
  have hzz : z =ᵐ[volume.restrict (Ioo σ h)] z1 := hz.aestronglyMeasurable.ae_eq_mk
  obtain ⟨F, hF2, hFz⟩ := ForcedHeat.exists_uncurry_memLp (E := E3) (ν := (volume : Measure E3))
    hz1 (hz.ae_eq hzz)
  let G : ℝ → E3 → Fin 3 → Fin 3 → ℝ := fun t x i k => V t x i * F (t, x) k + F (t, x) i * V t x k
  have hμ : (volume.restrict (Ioo σ h)).prod (volume : Measure E3)
      = (volume : Measure (ℝ × E3)).restrict (Ioo σ h ×ˢ univ) := by
    have h2 := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure E3)) (Ioo σ h) univ
    rwa [Measure.restrict_univ] at h2
  have hmI : MeasurableSet (Ioo σ h ×ˢ (univ : Set E3)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hVm : AEStronglyMeasurable (Function.uncurry V)
      ((volume.restrict (Ioo σ h)).prod (volume : Measure E3)) := by
    rw [hμ]
    exact (hV.mono (prod_mono_left Ioo_subset_Icc_self)).aestronglyMeasurable hmI
  have hcoord : ∀ {f : ℝ × E3 → E3} (i : Fin 3), AEStronglyMeasurable f
      ((volume.restrict (Ioo σ h)).prod (volume : Measure E3)) → AEStronglyMeasurable (fun p => f p i)
      ((volume.restrict (Ioo σ h)).prod (volume : Measure E3)) := fun i hf =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf
  have hG : ∀ i k : Fin 3, MemLp (fun tx : ℝ × E3 => G tx.1 tx.2 i k) 2
      ((volume.restrict (Ioo σ h)).prod (volume : Measure E3)) := by
    intro i k
    refine MemLp.of_le_mul (c := 2 * M) hF2
      (((hcoord i hVm).mul (hcoord k hF2.aestronglyMeasurable)).add
        ((hcoord i hF2.aestronglyMeasurable).mul (hcoord k hVm))) ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Ioo σ h)).prod (volume : Measure E3)), p.1 ∈ Ioo σ h := by
      rw [hμ]
      filter_upwards [ae_restrict_mem hmI] with p hp using hp.1
    filter_upwards [hmem] with p hp
    have a1 : ∀ (w : E3) (j : Fin 3), |w j| ≤ ‖w‖ := fun w j => PiLp.norm_apply_le w j
    have a2 := hVb p.1 (Ioo_subset_Icc_self hp) p.2
    change |V p.1 p.2 i * F p k + F p i * V p.1 p.2 k| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_mul ((a1 (V p.1 p.2) i).trans a2) (a1 (F p) k) (abs_nonneg _) hM
    have b2 := mul_le_mul (a1 (F p) i) ((a1 (V p.1 p.2) k).trans a2) (abs_nonneg _) (norm_nonneg _)
    linarith
  obtain ⟨v, gradV, p, hvc, hvσ, hgr, hweak, hp, heq, -, -⟩ := forcedHeat_solution σ h hσh G hG z0
  refine ⟨v, hvc, hvσ, ?_, ?_⟩
  · -- the gradient
    choose g hgm hg2 hgG using fun i => ForcedHeat.exists_curry (E := E3) (hgr i)
    have h1 : ∫⁻ s in Ioo σ h, Dom.space.dissip (toH (v s)) ≤ ∫⁻ s in Ioo σ h, ∑ i, ‖g i s‖ₑ ^ 2 := by
      refine lintegral_mono_ae ?_
      filter_upwards [hweak, ae_all_iff.2 hgG] with s hs hgs
      refine iInf₂_le (fun i => g i s) ((isWeakGrad_space (v s).1 fun i => g i s).2 fun i η hη => ?_)
      rw [← hs i η hη]
      refine integral_congr_ae ?_
      filter_upwards [hgs i] with x hx
      rw [← hx]
    refine h1.trans_lt ?_
    rw [lintegral_finsetSum _ fun i _ => (hgm i).enorm.pow_const 2]
    exact ENNReal.sum_lt_top.2 fun i _ =>
      (memLp_two_iff_lintegral (hgm i).aestronglyMeasurable).1 (hg2 i)
  · -- the equation
    intro φ hφ t ht
    have hid := LocalEnergy.time_window_pairing_identity hσh v hvc G hG p hp heq φ hφ.1
      (left_mem_Icc.2 hσh.le) ht ht.1
    rw [inner_toL2 _ (memLp_test hφ.1), inner_toL2 _ (memLp_test hφ.1), ← hvσ,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, ← sub_eq_iff_eq_add']
    refine hid.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hzz] with q hq hzq
    have hqI : q ∈ Icc σ h := ⟨hq.1.le, hq.2.le.trans ht.2⟩
    have hL := memLp_test (isSmoothCompactVec_lap3 hφ.1)
    have hK := (linK_curve hV hφ.1).1 q hqI
    have i1 := Recovery.integrable_inner_memLp (Lp.memLp (v q).1) hL
    have i2 := Recovery.integrable_inner_memLp (Lp.memLp (z q)) hK
    have i3 := Recovery.integrable_inner_memLp (Lp.memLp (z q)) hL
    have i4 := integral_sub i2 (i3.sub i1)
    simp only [Pi.sub_apply] at i4
    rw [linD_eq_inner_curve hV hφ.1 hqI, inner_sub_left, inner_toL2 _ hK, inner_toL2 _ hL, inner_toL2 _ hL,
      ← integral_sub i3 i1, ← i4]
    refine integral_congr_ae ?_
    filter_upwards [hFz q] with y hy
    have hFy : F (q, y) = z q y := by rw [hzq]; exact hy
    have hd := hφ.1.1.differentiable (by simp) y
    have hsum : ∑ i : Fin 3, ∑ k : Fin 3, G q y i k * partialDerivScalar k (fun y => φ y i) y
        = inner ℝ (V q y) (fderiv ℝ φ y (z q y)) + inner ℝ (z q y) (fderiv ℝ φ y (V q y)) := by
      rw [← sum_tensor hd, ← sum_tensor hd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (V q y i * F (q, y) k + F (q, y) i * V q y k) * _ = _
      rw [hFy]
      ring
    rw [hsum, hφ.2 y, laplacianVec_eq_lap3 hφ.1.1, inner_linK]
    ring

/-- A square integrable solution of the linearized equation has a continuous version. -/
theorem exists_continuous_version {V : ℝ → E3 → E3} {σ h M : ℝ} (h0 : 0 ≤ σ) (hσh : σ < h)
    (h1 : h ≤ 1) (hV : ContinuousOn (Function.uncurry V) (Icc σ h ×ˢ univ))
    (hVb : ∀ r ∈ Icc σ h, ∀ y, ‖V r y‖ ≤ M) {z0 : L2Field} (hz0 : IsWeaklyDivFree z0)
    {z : ℝ → L2Field} (hz : MemLp z 2 (volume.restrict (Ioo σ h)))
    (hdiv : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), IsWeaklyDivFree (z s))
    (heq : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), ∀ φ, IsSmoothCompactSolenoidal φ →
      ∫ y, inner ℝ (z s y) (φ y) = (∫ y, inner ℝ (z0 y) (φ y)) + ∫ r in σ..s, linD (z r) (V r) φ) :
    ∃ v : ℝ → EnergySpace, ContinuousOn v (Icc σ h) ∧ (v σ).1 = z0 ∧
      (∀ᵐ s ∂(volume.restrict (Ioo σ h)), z s = (v s).1) ∧
      ∫⁻ s in Ioo σ h, Dom.space.dissip (toH (v s)) < ⊤ ∧
      ∀ φ, IsSmoothCompactSolenoidal φ → ∀ t ∈ Icc σ h,
        inner ℝ (v t).1 (toL2 φ) = inner ℝ z0 (toL2 φ) + ∫ r in σ..t, linD (v r).1 (V r) φ := by
  obtain ⟨v, hvc, hvσ, hgr, hv⟩ := exists_comparison hσh hV hVb ⟨z0, hz0⟩ hz
  have hvc' : ContinuousOn (fun s => (v s).1) (Icc σ h) := continuous_subtype_val.comp_continuousOn hvc
  have hv2 : MemLp (fun s => (v s).1) 2 (volume.restrict (Ioo σ h)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc'
    refine MemLp.of_bound ((hvc'.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hC s (Ioo_subset_Icc_self hs)
  have he : MemLp (fun s => z s - (v s).1) 2 (volume.restrict (Ioo σ h)) := hz.sub hv2
  have hsub : ∀ {f : ℝ → ℝ} {t : ℝ}, IntegrableOn f (Ioo σ h) → t ∈ Icc σ h →
      IntervalIntegrable f volume σ t := fun hf ht =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2 (hf.mono_set (Ioo_subset_Ioo_right ht.2))
  have hzero : ∀ᵐ s ∂(volume.restrict (Ioo σ h)), z s - (v s).1 = 0 := by
    refine heat_unique_ae h0 hσh h1 he ?_ ?_
    · filter_upwards [hdiv] with s hs
      exact SolenoidalSubmodule.sub_mem hs (v s).2
    · filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with s hs hsI φ hφ
      have hsI' := Ioo_subset_Icc_self hsI
      have i1 := hsub (integrableOn_linD hV hφ.1 hz) hsI'
      have i2 : IntervalIntegrable (fun r => inner ℝ (z r - (v r).1) (toL2 (lap3 φ))) volume σ s :=
        hsub ((he.integrable (by norm_num)).inner_const _) hsI'
      have h2 := hs φ hφ
      rw [← inner_toL2 _ (memLp_test hφ.1), ← inner_toL2 _ (memLp_test hφ.1)] at h2
      rw [inner_sub_left, h2, hv φ hφ s hsI', intervalIntegral.integral_sub i1 i2]
      ring
  refine ⟨v, hvc, by rw [hvσ], ?_, hgr, fun φ hφ t ht => ?_⟩
  · filter_upwards [hzero] with s hs using sub_eq_zero.1 hs
  · rw [hv φ hφ t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioo] at hzero
    filter_upwards [hzero, Measure.ae_ne volume h] with r hr hrh hrt
    rw [uIoc_of_le ht.1] at hrt
    have h2 := hr ⟨hrt.1, lt_of_le_of_ne (hrt.2.trans ht.2) hrh⟩
    rw [h2, inner_zero_left, sub_zero, sub_eq_zero.1 h2]

end NoFeller.Stp
