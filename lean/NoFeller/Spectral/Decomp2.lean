-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Decomp1
import Mathlib

@[expose] public section

/-!
# The projected difference is a mild solution with an explicit tensor source
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (lerayE lerayL inner_lerayL lerayL_eq_self lerayE_coe)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

/-- Dilations of a fixed coefficient. -/
theorem sc_scale {f : Space3 → ℝ} (hf : SC (fun _ => f) univ) {c : ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I) (hc : ContinuousOn c I) :
    SC (fun t x => c t * f (c t • x)) I := by
  have hs : ContDiff ℝ ∞ f := hf.smooth 0 (mem_univ _)
  have hw : ∀ w, Continuous (pdw w f) := fun w => (contDiff_pdw hs w).continuous
  refine ⟨fun t _ => by generalize c t = d; fun_prop, fun w => ?_, fun w => ?_⟩
  · simp only [fun t x => pdw_scale hs (c t) (c t) w x]
    have h1 : ContinuousOn (fun q : ℝ × Space3 => c q.1) (I ×ˢ univ) := hc.comp continuousOn_fst fun q hq => hq.1
    exact (h1.mul (h1.pow _)).mul ((hw w).comp_continuousOn (h1.smul continuousOn_snd))
  · obtain ⟨C, hC⟩ := hf.bdd w
    obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hc
    refine ⟨|B| * |B| ^ w.length * |C|, fun t ht x => ?_⟩
    rw [pdw_scale hs, abs_mul, abs_mul, abs_pow]
    have h1 : |c t| ≤ |B| := (hB t ht).trans (le_abs_self B)
    have h2 := (hC 0 (mem_univ _) (c t • x)).trans (le_abs_self C)
    gcongr

/-- The tensor `U ⊗ U - ∇(cut off datum)` in similarity variables. -/
noncomputable def GS (U : ℝ → E3 → E3) (A : E3 → E3) (τ : ℝ) : Ten := fun j k =>
  ce (-τ) • dl (ce (-τ)) (clS fun x => cutA A x j * cutA A x k) +
    (mulB (fun y => U τ y k) (compL2 j (wSim U A τ)) + mulB (fun y => zoom (cutA A) τ y j) (compL2 k (wSim U A τ))) -
    ce (-τ) • dl (ce (-τ)) (clS (partialDerivScalar k fun y => cutA A y j))

theorem Back.sc_zoom (h : Back P U A) (j : Fin 3) {I : Set ℝ} (hI : IsCompact I) : SC (fun τ y => zoom (cutA A) τ y j) I := by
  have h1 := sc_scale ((h.dec_cutA j).sc univ) (c := fun τ => ce (-τ)) hI (continuous_ce.comp continuous_neg).continuousOn
  exact h1.congr fun τ _ => funext fun y => by rw [zoom_eq]; rfl

theorem Back.memLp_prod (h : Back P U A) (j k : Fin 3) : MemLp (fun x => cutA A x j * cutA A x k) 2 volume := (h.dec_cutA j).memLp_mul (h.dec_cutA k) []

theorem Back.memLp_dcut (h : Back P U A) (j k : Fin 3) : MemLp (partialDerivScalar k fun y => cutA A y j) 2 volume := h.memLp_deriv_cutA j k []

theorem Back.wSim_comp_ae (h : Back P U A) (τ : ℝ) (j : Fin 3) : compL2 j (wSim U A τ) =ᵐ[volume] fun y => U τ y j - zoom (cutA A) τ y j := by
  filter_upwards [compL2_ae j (wSim U A τ), cl_ae (h.wSim_memLp τ)] with y a b
  rw [a, wSim, b]; rfl

theorem Back.GS_ae (h : Back P U A) (τ : ℝ) (j k : Fin 3) :
    GS U A τ j k =ᵐ[volume] fun y => U τ y j * U τ y k - partialDerivScalar k (fun y => zoom (cutA A) τ y j) y := by
  set c := ce (-τ) with hc
  have hc0 : 0 < c := ce_pos _
  obtain ⟨C, -, hCU⟩ := (h.sc univ k).isBddMeas
  obtain ⟨C', -, hCz⟩ := (h.sc_zoom j (isCompact_singleton (x := τ))).isBddMeas
  have hzz : ∀ y i, zoom (cutA A) τ y i = c * cutA A (c • y) i := fun y i => by rw [zoom_eq]; rfl
  have hdz : ∀ y, partialDerivScalar k (fun y => zoom (cutA A) τ y j) y = c * c * partialDerivScalar k (fun y => cutA A y j) (c • y) := fun y => by
    have h1 := pdw_scale (h.dec_cutA j).1 c c [k] y
    have e : (fun y => zoom (cutA A) τ y j) = fun x => c * cutA A (c • x) j := funext fun y => hzz y j
    rw [e]; simpa [pdw] using h1
  set u₁ := c • dl c (clS fun x => cutA A x j * cutA A x k) with hu₁
  set u₂ := mulB (fun y => U τ y k) (compL2 j (wSim U A τ)) with hu₂
  set u₃ := mulB (fun y => zoom (cutA A) τ y j) (compL2 k (wSim U A τ)) with hu₃
  set u₄ := c • dl c (clS (partialDerivScalar k fun y => cutA A y j)) with hu₄
  have e0 : GS U A τ j k = u₁ + (u₂ + u₃) - u₄ := rfl
  rw [e0]
  filter_upwards [Lp.coeFn_sub (u₁ + (u₂ + u₃)) u₄, Lp.coeFn_add u₁ (u₂ + u₃), Lp.coeFn_add u₂ u₃, Lp.coeFn_smul c (dl c (clS fun x => cutA A x j * cutA A x k)),
    dil_ae c (clS fun x => cutA A x j * cutA A x k), ae_comp_smul hc0.ne' (clS_ae (h.memLp_prod j k)), mulB_ae (hCU τ (mem_univ _)) (compL2 j (wSim U A τ)),
    mulB_ae (hCz τ rfl) (compL2 k (wSim U A τ)), Lp.coeFn_smul c (dl c (clS (partialDerivScalar k fun y => cutA A y j))),
    dil_ae c (clS (partialDerivScalar k fun y => cutA A y j)), ae_comp_smul hc0.ne' (clS_ae (h.memLp_dcut j k)), h.wSim_comp_ae τ j, h.wSim_comp_ae τ k]
    with y a1 a2 a3 b1 b2 b3 c1 c2 d1 d2 d3 e1 e2
  rw [a1, Pi.sub_apply, a2, Pi.add_apply, a3, Pi.add_apply, b1, Pi.smul_apply, b2, b3, c1, c2, d1, Pi.smul_apply, d2, d3, e1, e2, hdz, hzz, hzz]
  simp only [smul_eq_mul]; ring

theorem Back.continuousOn_GS (h : Back P U A) {I : Set ℝ} (hI : IsCompact I) : ContinuousOn (GS U A) I := by
  have hc : Continuous fun τ : ℝ => ce (-τ) := continuous_ce.comp continuous_neg
  have hd : ∀ u : L2Scalar, Continuous fun τ : ℝ => ce (-τ) • dl (ce (-τ)) u := fun u => hc.smul (continuous_dil hc (fun _ => ce_pos _) continuous_const)
  have hw : ∀ i, ContinuousOn (fun τ => compL2 i (wSim U A τ)) I := fun i => ((compL2 i).continuous.comp h.continuous_wSim).continuousOn
  refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
  exact ((hd _).continuousOn.add ((((h.sc univ k).mono (subset_univ I)).continuousOn_mul (hw j)).add ((h.sc_zoom j hI).continuousOn_mul (hw k)))).sub (hd _).continuousOn

theorem sol_Ladj {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) : IsSmoothCompactSolenoidal (Ladj φ) := by
  refine ⟨test_Ladj hφ.1, ?_⟩
  -- the class of a test field is solenoidal in the weak sense, and `Ladj φ` is a limit of such classes
  have h1 : IsWeaklyDivFree (cl (Ladj φ)) := by
    have hlim := tendsto_Ts_slope hφ.1
    refine HeatDrift.isClosed_solenoidalSubmodule.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk0 : (0 : ℝ) < k := hk
    have a1 : IsWeaklyDivFree (Ts k (cl φ)) := by
      rw [Ts_apply, Ed_cl hφ.1]
      exact isWeaklyDivFree_heatV (exp_sub_one_pos hk0).le (isWeaklyDivFree_cl (sol_dilF hφ k))
    exact SolenoidalSubmodule.smul_mem _ (SolenoidalSubmodule.sub_mem a1 (isWeaklyDivFree_cl hφ))
  -- a smooth field that is weakly solenoidal is solenoidal
  have hs := test_Ladj hφ.1
  set ψ := Ladj φ with hψ
  have hdc : Continuous (divVec ψ) := by
    unfold divVec; exact continuous_finsetSum _ fun i _ => (contDiff_pdS (contDiff_comp_i hs.1 i) i).continuous
  have hz : ∀ g : Space3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x • divVec ψ x = 0 := by
    intro g hg hgc
    have h2 := h1 g ⟨hg, hgc⟩
    have e1 : ∫ x, inner ℝ (cl ψ x) (gradScalar g x) = ∫ x, ∑ i, ψ x i * partialDerivScalar i g x := by
      refine integral_congr_ae ?_
      filter_upwards [cl_test_ae hs] with x hx
      rw [hx, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_real_mul]; rfl
    have hgi : ∀ i, MemLp (partialDerivScalar i g) 2 volume := fun i => (contDiff_pdS hg i).continuous.memLp_of_hasCompactSupport (hgc.fderiv_apply ℝ _)
    have hg2 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have hψi : ∀ i, MemLp (fun x => ψ x i) 2 volume := fun i => (contDiff_comp_i hs.1 i).continuous.memLp_of_hasCompactSupport
      (hs.2.comp_left (g := fun v : Space3 => v i) rfl)
    have hψd : ∀ i, MemLp (partialDerivScalar i fun x => ψ x i) 2 volume := fun i => (contDiff_pdS (contDiff_comp_i hs.1 i) i).continuous.memLp_of_hasCompactSupport
      ((hs.2.comp_left (g := fun v : Space3 => v i) rfl).fderiv_apply ℝ _)
    have i1 : ∀ i, Integrable fun x => ψ x i * partialDerivScalar i g x := fun i => (hψi i).integrable_mul (hgi i)
    have i2 : ∀ i, Integrable fun x => partialDerivScalar i (fun x => ψ x i) x * g x := fun i => (hψd i).integrable_mul hg2
    rw [e1, integral_finsetSum _ fun i _ => i1 i] at h2
    have e2 : ∀ i, ∫ x, ψ x i * partialDerivScalar i g x = -∫ x, partialDerivScalar i (fun x => ψ x i) x * g x := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) ((hψd i).integrable_mul hg2) ((hψi i).integrable_mul (hgi i))
        ((hψi i).integrable_mul hg2) (fun x _ => (contDiff_comp_i hs.1 i).differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
    simp_rw [e2] at h2
    rw [Finset.sum_neg_distrib, neg_eq_zero, ← integral_finsetSum _ fun i _ => i2 i] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, divVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h3 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hdc.locallyIntegrable hz
  have h4 := (hdc.ae_eq_iff_eq volume (continuous_const (y := (0 : ℝ)))).1 h3
  exact fun x => congrFun h4 x

theorem Back.pT_GS (h : Back P U A) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) (τ : ℝ) :
    pT (GS U A τ) (Dt φ) = (∫ y, inner ℝ (U τ y) (fderiv ℝ φ y (U τ y))) - ∑ k, ∫ y, inner ℝ (dk k (zoom (cutA A) τ) y) (dk k φ y) := by
  have hU := h.smooth_slice τ
  have hZ := h.contDiff_zoom_slice τ
  have hint : ∀ j k, Integrable fun y => GS U A τ j k y * compL2 j (cl (dk k φ)) y := fun j k => (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hi1 : ∀ k, Integrable fun y => inner ℝ (dk k (zoom (cutA A) τ) y) (dk k φ y) := fun k =>
    integrable_pair_smooth (contDiff_dk hZ k).continuous (test_dk hφ k).1.continuous (test_dk hφ k).2
  have hi2 : Integrable fun y => inner ℝ (U τ y) (fderiv ℝ φ y (U τ y)) := by
    have hc : Continuous fun y => fderiv ℝ φ y (U τ y) := (hφ.1.continuous_fderiv (by simp)).clm_apply hU.continuous
    refine integrable_pair_smooth hU.continuous hc ((hφ.2.fderiv ℝ).mono fun x hx h0 => hx ?_)
    have h1 : fderiv ℝ φ x = 0 := h0
    simp only [h1, zero_apply]
  unfold pT Dt
  simp_rw [L2.inner_def, inner_real_mul]
  simp_rw [← integral_finsetSum Finset.univ fun k _ => hint _ k]
  rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k, ← integral_finsetSum _ fun k _ => hi1 k, ← integral_sub hi2 (integrable_finsetSum _ fun k _ => hi1 k)]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ y : E3, ∀ j k, compL2 j (cl (dk k φ)) y = dk k φ y j := eventually_all.2 fun j => eventually_all.2 fun k => by
    filter_upwards [compL2_ae j (cl (dk k φ)), cl_test_ae (test_dk hφ k)] with y a b
    rw [a, b]
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun k => h.GS_ae τ j k, h1] with y a b
  simp_rw [a, b]
  rw [fderiv_eq_sum φ y (U τ y), inner_sum]
  have e1 : ∀ k, inner ℝ (dk k (zoom (cutA A) τ) y) (dk k φ y) = ∑ j, partialDerivScalar k (fun y => zoom (cutA A) τ y j) y * dk k φ y j := fun k => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_real_mul, dk_apply (hZ.differentiable (by simp))]
  have e2 : ∀ k, inner ℝ (U τ y) (U τ y k • dk k φ y) = ∑ j, U τ y j * U τ y k * dk k φ y j := fun k => by
    rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_real_mul]; ring
  simp_rw [e1, e2]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j => U τ y j * U τ y k * dk k φ y j),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j => partialDerivScalar k (fun y => zoom (cutA A) τ y j) y * dk k φ y j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem inner_lerayE_cl (u : L2Field) {φ : E3 → E3} (hφ : IsSmoothCompactSolenoidal φ) : inner ℝ (lerayE u).1 (cl φ) = inner ℝ u (cl φ) := by
  rw [lerayE_coe, inner_lerayL, lerayL_eq_self (isWeaklyDivFree_cl hφ)]

/-- The projected difference solves the weak equation. -/
theorem Back.weak_wSim (h : Back P U A) {σ τ : ℝ} (hστ : σ ≤ τ) : WeakF (GS U A) σ τ fun r => lerayE (wSim U A r) := by
  refine ⟨(lerayE.continuous.comp h.continuous_wSim).continuousOn, fun φ hφ t ht => ?_⟩
  have hpair : ∀ r, inner ℝ (lerayE (wSim U A r)).1 (cl φ) = ∫ y, inner ℝ (U r y - zoom (cutA A) r y) (φ y) := fun r => by
    rw [inner_lerayE_cl _ hφ, inner_cl (memLp_test hφ.1)]
    refine integral_congr_ae ?_
    filter_upwards [cl_ae (h.wSim_memLp r)] with y hy; rw [wSim, hy]
  have hpair2 : ∀ r, inner ℝ (lerayE (wSim U A r)).1 (cl (Ladj φ)) = ∫ y, inner ℝ (U r y - zoom (cutA A) r y) (Ladj φ y) := fun r => by
    rw [inner_lerayE_cl _ (sol_Ladj hφ), inner_cl (memLp_test (test_Ladj hφ.1))]
    refine integral_congr_ae ?_
    filter_upwards [cl_ae (h.wSim_memLp r)] with y hy; rw [wSim, hy]
  have hd : ∀ r, HasDerivAt (fun r => inner ℝ (lerayE (wSim U A r)).1 (cl φ)) (inner ℝ (lerayE (wSim U A r)).1 (cl (Ladj φ)) + pT (GS U A r) (Dt φ)) r := fun r => by
    simp_rw [hpair]
    rw [hpair2, h.pT_GS hφ.1]
    exact h.hasDerivAt_pair hφ r
  have hc : ContinuousOn (fun r => inner ℝ (lerayE (wSim U A r)).1 (cl (Ladj φ)) + pT (GS U A r) (Dt φ)) (Icc σ t) :=
    continuousOn_weak_rhs (lerayE.continuous.comp h.continuous_wSim).continuousOn (h.continuousOn_GS isCompact_Icc) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable_of_Icc ht.1)]
  ring

end NoFeller.Spectral
