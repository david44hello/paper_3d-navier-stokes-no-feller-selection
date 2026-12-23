-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Weak
public import NoFeller.Spectral.MildExist
public import NavierStokesPrevalence.Analysis.HeatTests
import Mathlib

@[expose] public section

/-!
# Solutions of the weak equation are mild

The difference of a weak and a mild solution solves the free equation with zero datum. In physical variables this is the
heat equation, and uniqueness is known there.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (slice slice_ae hasDerivAt_slice)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

theorem slice_eq_cl (η : ℝ × Space3 → Space3) (t : ℝ) : slice η t = cl fun x => η (t, x) := rfl

theorem ce_neg_sq (t : ℝ) : ce (-t) * ce (-t) = Real.exp t := by unfold ce; rw [← Real.exp_add]; congr 1; ring

theorem ce_log {s : ℝ} (hs : 0 < s) : ce (Real.log s) = (Real.sqrt s)⁻¹ := by
  unfold ce
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs, ← Real.exp_neg]; congr 1; ring

theorem inner_dl_ce (t : ℝ) (f g : L2Field) : inner ℝ (dl (ce t) f) g = inner ℝ f (Ed (-t) g) := by
  have h := inner_dl_exp (-t) f g
  rwa [show -t / 2 = -(t / 2) by ring] at h

/-- The generator acts on dilated tests. -/
theorem cl_Ladj_dilF {ψ : Space3 → Space3} (hψ : IsSmoothCompactVec ψ) (t : ℝ) :
    cl (Ladj (dilF (-t) ψ)) = Real.exp t • Ed (-t) (cl (lap3 ψ)) + Ed (-t) (cl (Bf ψ)) := by
  rw [cl_Ladj (test_dilF hψ _), Bf_dilF hψ.1, ← Ed_cl (test_Bf hψ), ← ce_neg_sq, Ed_cl (test_lap3 hψ),
    ← cl_smul (memLp_test (test_dilF (test_lap3 hψ) _))]
  congr 2
  funext x
  rw [lap3_eq]
  have h1 : ∀ k, dk k (dk k (dilF (-t) ψ)) x = (ce (-t) * ce (-t)) • dilF (-t) (dk k (dk k ψ)) x := fun k => by
    rw [dk_dilF hψ.1]
    have h2 : dk k (fun x => ce (-t) • dilF (-t) (dk k ψ) x) x = ce (-t) • dk k (dilF (-t) (dk k ψ)) x := by
      unfold dk
      have h3 := ((test_dilF (test_dk hψ k) (-t)).1.differentiable (by simp) x).hasFDerivAt.const_smul (ce (-t))
      have h4 : fderiv ℝ (fun x => ce (-t) • dilF (-t) (dk k ψ) x) x = ce (-t) • fderiv ℝ (dilF (-t) (dk k ψ)) x := h3.fderiv
      have h5 := congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 k)) h4
      exact h5
    rw [h2, dk_dilF (contDiff_dk hψ.1 k), smul_smul]
  simp_rw [h1]
  rw [← Finset.smul_sum]
  congr 1
  simp only [dilF]
  rw [← Finset.smul_sum]; rfl

/-- The derivative of the pairing of a weak solution of the free equation with moving tests. -/
theorem hasDerivWithinAt_moving {σ τ : ℝ} {d : ℝ → EnergySpace} (hd : WeakF (fun _ => 0) σ τ d) {η : ℝ × Space3 → Space3}
    (hη : ForcedHeat.IsTest η) (hdiv : ∀ s y, divVec (fun x => η (s, x)) y = 0) {t : ℝ} (ht : t ∈ Ico σ τ) :
    HasDerivWithinAt (fun t => inner ℝ (d t).1 (Ed (-t) (slice η (Real.exp t))))
      (inner ℝ (d t).1 (Ed (-t) (Real.exp t • (slice (ForcedHeat.dt η) (Real.exp t) + cl (lap3 fun x => η (Real.exp t, x))))))
      (Ioi t) t := by
  set ψ : ℝ → Space3 → Space3 := fun s x => η (s, x) with hψd
  have hψ : ∀ s, IsSmoothCompactSolenoidal (ψ s) := fun s => ⟨hη.isSmoothCompactVec s, hdiv s⟩
  -- the moving test
  have h1 : HasDerivAt (fun r => slice η (Real.exp r)) (Real.exp t • slice (ForcedHeat.dt η) (Real.exp t)) t :=
    (hasDerivAt_slice hη (Real.exp t)).scomp t (Real.hasDerivAt_exp t)
  have h2 : HasDerivAt (fun r => Ed (-r) (slice η (Real.exp t))) (-Ed (-t) (cl (Bf (ψ (Real.exp t))))) t := by
    have h3 := (hasDerivAt_Ed (hψ (Real.exp t)).1 (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h3
    exact h3
  have h1' := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).1 h1.hasDerivWithinAt
  have h2' := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).1 h2.hasDerivWithinAt
  have hEb : ∀ᶠ r in 𝓝[>] t, ‖Ed (-r)‖ ≤ Real.exp (|t| + 1) := by
    have : ∀ᶠ r in 𝓝[>] t, r < t + 1 := (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [this, self_mem_nhdsWithin] with r hr hr2
    have hr3 : t < r := hr2
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun g => ?_
    rw [Ed_apply, norm_smul, norm_dil_apply, Real.norm_of_nonneg (ce_pos _).le, abs_of_pos (ce_pos _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h5 : Real.sqrt (ce (-r))⁻¹ = Real.exp (-r / 4) := by
      unfold ce; rw [← Real.exp_neg, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [h5, ce, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := le_abs_self t; have := neg_abs_le t; linarith
  have h3 : Tendsto (slope (fun r => Ed (-r) (slice η (Real.exp r))) t) (𝓝[>] t)
      (𝓝 (Ed (-t) (Real.exp t • slice (ForcedHeat.dt η) (Real.exp t)) - Ed (-t) (cl (Bf (ψ (Real.exp t)))))) := by
    have hcE : Tendsto (fun r => Ed (-r) (Real.exp t • slice (ForcedHeat.dt η) (Real.exp t))) (𝓝[>] t)
        (𝓝 (Ed (-t) (Real.exp t • slice (ForcedHeat.dt η) (Real.exp t)))) :=
      (((continuous_Ed_apply _).comp continuous_neg).tendsto t).mono_left nhdsWithin_le_nhds
    have h5 := (tendsto_clm_apply_of_bdd (A := fun r => Ed (-r)) hEb hcE h1').add h2'
    rw [← sub_eq_add_neg] at h5
    refine h5.congr fun r => ?_
    rw [slope_def_module, slope_def_module, slope_def_module, map_smul, ← smul_add, map_sub]
    congr 1; abel
  -- the two parts of the difference quotient
  have hφ := sol_dilF (hψ (Real.exp t)) (-t)
  have h4 : HasDerivWithinAt (fun r => inner ℝ (d r).1 (Ed (-t) (slice η (Real.exp t))))
      (inner ℝ (d t).1 (cl (Ladj (dilF (-t) (ψ (Real.exp t)))))) (Ioi t) t := by
    have hc := continuousOn_pair hd.cont (cl (Ladj (dilF (-t) (ψ (Real.exp t)))))
    have hmem : Icc t τ ∈ 𝓝[Ioi t] t := nhdsWithin_mono t Ioi_subset_Ici_self (Icc_mem_nhdsGE ht.2)
    have hc' := hc.mono (Icc_subset_Icc_left ht.1)
    have h5 : HasDerivWithinAt (fun r => ∫ s in σ..r, inner ℝ (d s).1 (cl (Ladj (dilF (-t) (ψ (Real.exp t))))))
        (inner ℝ (d t).1 (cl (Ladj (dilF (-t) (ψ (Real.exp t)))))) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (a := σ) (b := t) (s := Ici t) (t := Ioi t)
        ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1)
        ⟨Icc t τ, hmem, hc'.aestronglyMeasurable measurableSet_Icc⟩
        ((hc' t ⟨le_rfl, ht.2.le⟩).mono_of_mem_nhdsWithin hmem)
    refine ((h5.mono Ioi_subset_Ici_self).const_add (inner ℝ (d σ).1 (cl (dilF (-t) (ψ (Real.exp t)))))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hmem] with r hr
      rw [slice_eq_cl, Ed_cl (hψ (Real.exp t)).1, hd.eq _ hφ r ⟨ht.1.trans hr.1, hr.2⟩]
      simp [pT]
    · rw [slice_eq_cl, Ed_cl (hψ (Real.exp t)).1, hd.eq _ hφ t ⟨ht.1, ht.2.le⟩]
      simp [pT]
  have h4' := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).1 h4
  have hdt : Tendsto (fun r => (d r).1) (𝓝[>] t) (𝓝 (d t).1) := by
    have h5 : ContinuousWithinAt d (Icc t τ) t := (hd.cont t ⟨ht.1, ht.2.le⟩).mono (Icc_subset_Icc_left ht.1)
    exact (continuous_subtype_val.tendsto _).comp
      (h5.mono_of_mem_nhdsWithin (nhdsWithin_mono t Ioi_subset_Ici_self (Icc_mem_nhdsGE ht.2)))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h6 := (hdt.inner (𝕜 := ℝ) h3).add h4'
  have e : inner ℝ (d t).1 (Ed (-t) (Real.exp t • slice (ForcedHeat.dt η) (Real.exp t)) - Ed (-t) (cl (Bf (ψ (Real.exp t)))))
      + inner ℝ (d t).1 (cl (Ladj (dilF (-t) (ψ (Real.exp t))))) =
      inner ℝ (d t).1 (Ed (-t) (Real.exp t • (slice (ForcedHeat.dt η) (Real.exp t) + cl (lap3 fun x => η (Real.exp t, x))))) := by
    rw [← inner_add_right, cl_Ladj_dilF (hψ (Real.exp t)).1, smul_add, map_add, map_smul (Ed (-t)) _ (cl (lap3 _))]
    congr 1; abel
  rw [e] at h6
  refine h6.congr fun r => ?_
  rw [slope_def_module, slope_def_module, slope_def_module, real_inner_smul_right, smul_eq_mul, smul_eq_mul, ← mul_add,
    inner_sub_right]
  congr 1; ring

/-- A continuous solution of the weak free equation with zero datum vanishes. -/
theorem weak_zero {σ τ : ℝ} (hστ : σ ≤ τ) {d : ℝ → EnergySpace} (hd : WeakF (fun _ => 0) σ τ d) (h0 : d σ = 0) :
    ∀ t ∈ Icc σ τ, d t = 0 := by
  rcases hστ.eq_or_lt with rfl | hlt
  · intro t ht; rw [le_antisymm ht.2 ht.1, h0]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ ⟨le_rfl, hστ⟩)
  have hes : 0 < Real.exp σ := Real.exp_pos σ
  have hest : Real.exp σ < Real.exp τ := Real.exp_lt_exp.2 hlt
  have hpos : ∀ s ∈ Icc (Real.exp σ) (Real.exp τ), 0 < s := fun s hs => hes.trans_le hs.1
  have hlog : ∀ s ∈ Icc (Real.exp σ) (Real.exp τ), Real.log s ∈ Icc σ τ := fun s hs =>
    ⟨(Real.le_log_iff_exp_le (hpos s hs)).2 hs.1, (Real.log_le_iff_le_exp (hpos s hs)).2 hs.2⟩
  have hlogc : ContinuousOn Real.log (Icc (Real.exp σ) (Real.exp τ)) := Real.continuousOn_log.mono fun s hs => (hpos s hs).ne'
  -- the field in physical variables
  set w : ℝ → L2Field := fun s => dl (ce (Real.log s)) (d (Real.log s)).1 with hw
  have hwpair : ∀ s g, inner ℝ (w s) g = inner ℝ (d (Real.log s)).1 (Ed (-Real.log s) g) := fun s g => inner_dl_ce _ _ _
  have hdiv : ∀ s, IsWeaklyDivFree (w s) := fun s => isWeaklyDivFree_dil (ce_pos _) (d (Real.log s)).2
  set B := Real.sqrt (Real.exp (τ / 2)) * M with hB
  have hB0 : 0 ≤ B := by positivity
  have hwn : ∀ s ∈ Icc (Real.exp σ) (Real.exp τ), ‖w s‖ ≤ B := by
    intro s hs
    rw [hw]; simp only
    rw [norm_dil_apply]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (hM _ (hlog s hs)) (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_pos (ce_pos _), ce, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 (by linarith [(hlog s hs).2])
  have hpairc : ∀ g : L2Field, ContinuousOn (fun s => inner ℝ (w s) g) (Icc (Real.exp σ) (Real.exp τ)) := by
    intro g
    simp only [hwpair]
    refine ContinuousOn.inner (continuous_subtype_val.comp_continuousOn (hd.cont.comp hlogc hlog)) ?_
    exact ((continuous_Ed_apply g).comp continuous_neg).comp_continuousOn hlogc
  have hzero := heat_uniqueness (Real.exp σ) (Real.exp τ) (1 / 2) B hest (by norm_num) (by norm_num) hB0
    (fun s => (w s : Space3 → Space3)) (fun s hs => ⟨fun R _ => (Lp.memLp (w s)).restrict _, fun R hR => ?_⟩)
    (fun s _ φ hφ => hdiv s φ hφ) (fun η hη => ?_) (fun η hη hηs hηt hηd => ?_) (fun η hη => ?_)
  · intro t ht
    have hs : Real.exp t ∈ Icc (Real.exp σ) (Real.exp τ) := ⟨Real.exp_le_exp.2 ht.1, Real.exp_le_exp.2 ht.2⟩
    have h1 : w (Real.exp t) = 0 := by
      refine Lp.ext ?_
      filter_upwards [hzero _ hs, Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x h1 h2
      rw [h1, h2, Pi.zero_apply]
    have h2 : ‖w (Real.exp t)‖ = 0 := by rw [h1, norm_zero]
    simp only [hw, Real.log_exp] at h2
    rw [norm_dil_apply] at h2
    have h3 : Real.sqrt |ce t|⁻¹ ≠ 0 := (Real.sqrt_pos.2 (inv_pos.2 (abs_pos.2 (ce_pos t).ne'))).ne'
    have h4 := (mul_eq_zero.1 h2).resolve_left h3
    exact Subtype.ext (norm_eq_zero.1 h4)
  · -- growth
    have h1 : ∫ y in Metric.ball (0 : Space3) R, ‖(w s : Space3 → Space3) y‖ ^ 2 ≤ ‖w s‖ ^ 2 := by
      rw [norm_sq_Lp_two]
      exact setIntegral_le_integral ((Lp.memLp (w s)).integrable_norm_pow two_ne_zero) (Eventually.of_forall fun y => by positivity)
    refine h1.trans (pow_le_pow_left₀ (norm_nonneg _) ((hwn s hs).trans ?_) 2)
    have : 0 ≤ R ^ (1 / 2 : ℝ) := Real.rpow_nonneg hR.le _
    nlinarith
  · -- continuity of the pairings
    refine (hpairc (cl η)).congr fun s _ => ?_
    exact (inner_cl (memLp_test hη.1) (w s)).symm
  · -- the equation
    have hη' : ForcedHeat.IsTest η := ⟨hη, hηs⟩
    set Θ : ℝ → ℝ := fun s => inner ℝ (w s) (slice (ForcedHeat.dt η) s + cl (lap3 fun x => η (s, x))) with hΘ
    have hlapsl : ∀ s, cl (lap3 fun x => η (s, x)) = ∑ k, slice (ForcedHeat.dx k (ForcedHeat.dx k η)) s := by
      intro s
      have h1 := fun k => memLp_test ((hη'.dx k).dx k |>.isSmoothCompactVec s)
      simp_rw [slice_eq_cl]
      rw [Fin.sum_univ_three, ← cl_add (h1 0) (h1 1), ← cl_add (φ := fun x => _ + _) ((h1 0).add (h1 1)) (h1 2)]
      congr 1; funext x
      rw [lap3_eq, Fin.sum_univ_three]
      have h2 : ∀ k, dk k (dk k fun x => η (s, x)) x = ForcedHeat.dx k (ForcedHeat.dx k η) (s, x) := fun k => by
        have h3 : dk k (fun x => η (s, x)) = fun x => ForcedHeat.dx k η (s, x) := funext fun x => ForcedHeat.partialDerivVec_eq hη' k s x
        rw [h3]; exact ForcedHeat.partialDerivVec_eq (hη'.dx k) k s x
      rw [h2, h2, h2]
    have hsum : Continuous fun s : ℝ => slice (ForcedHeat.dt η) s + cl (lap3 fun x => η (s, x)) := by
      simp_rw [hlapsl]
      exact (ForcedHeat.continuous_slice hη'.dt).add (continuous_finsetSum _ fun k _ => ForcedHeat.continuous_slice ((hη'.dx k).dx k))
    have hΘc : ContinuousOn Θ (Icc (Real.exp σ) (Real.exp τ)) := by
      have h1 : ContinuousOn w (Icc (Real.exp σ) (Real.exp τ)) := by
        intro s hs
        refine tendsto_clm_apply_of_bdd (A := fun s => (dl (ce (Real.log s)) : L2Field →L[ℝ] L2Field)) (M := Real.sqrt (Real.exp (τ / 2)))
          (v := fun s => (d (Real.log s)).1) (v₀ := (d (Real.log s)).1) ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with r hr
          refine (norm_dil_le _).trans (Real.sqrt_le_sqrt ?_)
          rw [abs_of_pos (ce_pos _), ce, ← Real.exp_neg, neg_neg]
          exact Real.exp_le_exp.2 (by linarith [(hlog r hr).2])
        · exact tendsto_dil (ce_pos _) ((continuous_ce.tendsto _).comp (hlogc s hs)) _
        · exact (continuous_subtype_val.tendsto _).comp ((hd.cont.comp hlogc hlog) s hs)
      exact h1.inner hsum.continuousOn
    have hderiv : ∀ t ∈ Ioo σ τ, HasDerivWithinAt (fun t => inner ℝ (d t).1 (Ed (-t) (slice η (Real.exp t))))
        (Θ (Real.exp t) * Real.exp t) (Ioi t) t := by
      intro t ht
      refine (hasDerivWithinAt_moving hd hη' hηd (Ioo_subset_Ico_self ht)).congr_deriv ?_
      simp only [hΘ, hwpair, Real.log_exp, map_smul, real_inner_smul_right]; ring
    have hcomp : ContinuousOn (fun t => Θ (Real.exp t) * Real.exp t) (Icc σ τ) :=
      (hΘc.comp Real.continuous_exp.continuousOn fun t ht => ⟨Real.exp_le_exp.2 ht.1, Real.exp_le_exp.2 ht.2⟩).mul Real.continuous_exp.continuousOn
    have hcmov : ContinuousOn (fun t => inner ℝ (d t).1 (Ed (-t) (slice η (Real.exp t)))) (Icc σ τ) := by
      refine ContinuousOn.inner (continuous_subtype_val.comp_continuousOn hd.cont) (Continuous.continuousOn ?_)
      have h1 : Continuous fun t => (ce (-t)) • dl (ce (-t)) (slice η (Real.exp t)) :=
        (continuous_ce.comp continuous_neg).smul (continuous_dil (continuous_ce.comp continuous_neg) (fun _ => ce_pos _)
          ((ForcedHeat.continuous_slice hη').comp Real.continuous_exp))
      exact h1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hστ hcmov hderiv (hcomp.intervalIntegrable_of_Icc hστ)
    have hend : ∀ s, s ∉ Ioo (Real.exp σ) (Real.exp τ) → slice η s = 0 := fun s hs =>
      ForcedHeat.slice_eq_zero hη' fun x => by
        by_contra h1
        exact hs (hηt (subset_tsupport _ h1)).1
    simp only [hend (Real.exp σ) (fun h => lt_irrefl _ h.1), hend (Real.exp τ) (fun h => lt_irrefl _ h.2), map_zero,
      inner_zero_right, sub_zero] at hFTC
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := σ) (b := τ) (f := Real.exp) (f' := Real.exp) (g := Θ)
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn (by
        rw [uIcc_of_le hστ]
        refine hΘc.mono ?_
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨Real.exp_le_exp.2 ht.1, Real.exp_le_exp.2 ht.2⟩)
    simp only [Function.comp_apply] at hsub
    rw [hsub, intervalIntegral.integral_of_le hest.le, integral_Ioc_eq_integral_Ioo] at hFTC
    rw [← neg_eq_zero, ← integral_neg]
    refine Eq.trans ?_ hFTC
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    have hT : IsSmoothCompactVec fun x => ForcedHeat.dt η (s, x) + lap3 (fun x => η (s, x)) x :=
      test_add (hη'.dt.isSmoothCompactVec s) (test_lap3 (hη'.isSmoothCompactVec s))
    have e1 : slice (ForcedHeat.dt η) s + cl (lap3 fun x => η (s, x)) = cl fun x => ForcedHeat.dt η (s, x) + lap3 (fun x => η (s, x)) x := by
      rw [slice_eq_cl, ← cl_add (memLp_test (hη'.dt.isSmoothCompactVec s)) (memLp_test (test_lap3 (hη'.isSmoothCompactVec s)))]
    simp only [hΘ]
    rw [e1, inner_cl (memLp_test hT), integral_neg, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [ForcedHeat.timeDerivVec_eq hη' s x, ForcedHeat.laplacianVec_eq hη' s x]
    congr 2
    rw [lap3_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : dk k (fun x => η (s, x)) = fun x => ForcedHeat.dx k η (s, x) := funext fun x => ForcedHeat.partialDerivVec_eq hη' k s x
    rw [h3]; exact (ForcedHeat.partialDerivVec_eq (hη'.dx k) k s x).symm
  · -- the initial value
    have h1 : w (Real.exp σ) = 0 := by
      simp only [hw, Real.log_exp, h0]; exact map_zero _
    have h2 := inner_cl (memLp_test hη.1) (w (Real.exp σ))
    rw [← h2, h1, inner_zero_left]

/-- Solutions of the weak equation are mild. -/
theorem weak_mild {G : ℝ → Ten} {σ τ : ℝ} (hστ : σ ≤ τ) {f : ℝ → EnergySpace} (hf : WeakF G σ τ f)
    (hG : ContinuousOn G (Icc σ τ)) : freeSys.Mild G σ τ f := by
  obtain ⟨g, hg, hg0⟩ := freeSys.exists_mild hστ hG (f σ)
  have hgw := mild_weak hg hG
  have hd : WeakF (fun _ => 0) σ τ fun t => f t - g t := by
    refine ⟨hf.cont.sub hg.cont, fun φ hφ t ht => ?_⟩
    have hsub : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc_right ht.2
    have i1 := (continuousOn_weak_rhs (hf.cont.mono hsub) (hG.mono hsub) (cl (Ladj φ)) (Dt φ)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have i2 := (continuousOn_weak_rhs (hg.cont.mono hsub) (hG.mono hsub) (cl (Ladj φ)) (Dt φ)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have e : ∀ r, inner ℝ (f r - g r).1 (cl (Ladj φ)) + pT 0 (Dt φ) =
        (inner ℝ (f r).1 (cl (Ladj φ)) + pT (G r) (Dt φ)) - (inner ℝ (g r).1 (cl (Ladj φ)) + pT (G r) (Dt φ)) := fun r => by
      have : (f r - g r).1 = (f r).1 - (g r).1 := rfl
      rw [this, inner_sub_left]; simp [pT]
    simp_rw [e]
    rw [intervalIntegral.integral_sub i1 i2]
    have h1 := hf.eq φ hφ t ht
    have h2 := hgw.eq φ hφ t ht
    have e1 : (f t - g t).1 = (f t).1 - (g t).1 := rfl
    have e2 : (f σ - g σ).1 = (f σ).1 - (g σ).1 := rfl
    rw [e1, e2, inner_sub_left, inner_sub_left, h1, h2]; ring
  have h0 := weak_zero hστ hd (by rw [hg0, sub_self])
  exact hg.congr (fun t ht => sub_eq_zero.1 (h0 t ht)) (fun _ _ => rfl) hστ

end NoFeller.Spectral
