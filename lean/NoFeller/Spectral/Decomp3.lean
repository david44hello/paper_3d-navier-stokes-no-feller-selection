-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Decomp2
import Mathlib

@[expose] public section

/-!
# The background is a time independent smooth field plus a smooth curve in `H^∞`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (lerayE lerayL inner_lerayL lerayL_eq_self lerayE_coe isWeaklyDivFree_lerayL hatL2_lerayL leraySym_eq)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

/-- Integration by parts of a smooth field against the gradient of a scalar test. -/
theorem integral_grad_test {F : E3 → E3} (hF : ContDiff ℝ ∞ F) {g : Space3 → ℝ} (hg : IsSmoothCompactScalar g) :
    ∫ x, inner ℝ (F x) (gradScalar g x) = -∫ x, (∑ i, partialDerivScalar i (fun x => F x i) x) * g x := by
  have hFi := fun i => contDiff_comp_i hF i
  have i1 : ∀ i, Integrable fun x => F x i * partialDerivScalar i g x := fun i =>
    ((hFi i).continuous.mul (contDiff_pdS hg.1 i).continuous).integrable_of_hasCompactSupport (hg.2.fderiv_apply ℝ _).mul_left
  have i2 : ∀ i, Integrable fun x => partialDerivScalar i (fun x => F x i) x * g x := fun i =>
    ((contDiff_pdS (hFi i) i).continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.mul_left
  have i3 : ∀ i, Integrable fun x => F x i * g x := fun i => ((hFi i).continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.mul_left
  have e1 : ∀ x, inner ℝ (F x) (gradScalar g x) = ∑ i, F x i * partialDerivScalar i g x := fun x => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by rw [inner_real_mul]; rfl
  simp_rw [e1, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (i2 i) (i1 i) (i3 i)
    (fun x _ => (hFi i).differentiable (by simp) x) (fun x _ => hg.1.differentiable (by simp) x)

theorem div3_eq {F : E3 → E3} (hF : ContDiff ℝ ∞ F) (x : E3) : div3 F x = ∑ i, partialDerivScalar i (fun x => F x i) x :=
  Finset.sum_congr rfl fun i _ => dk_apply (hF.differentiable (by simp)) i i x

theorem isWeaklyDivFree_of_smooth {u : L2Field} {F : E3 → E3} (hF : ContDiff ℝ ∞ F) (hu : u =ᵐ[volume] F) (hdiv : ∀ x, div3 F x = 0) :
    IsWeaklyDivFree u := by
  intro g hg
  have e1 : ∫ x, inner ℝ (u x) (gradScalar g x) = ∫ x, inner ℝ (F x) (gradScalar g x) := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx; rw [hx]
  rw [e1, integral_grad_test hF hg]
  simp_rw [← div3_eq hF, hdiv, zero_mul]; simp

theorem Back.contDiff_uPh (h : Back P U A) (t : ℝ) : ContDiff ℝ ∞ (uPh U t) := by
  have h1 := h.smooth_slice (Real.log t)
  unfold uPh
  generalize ce (Real.log t) = c
  fun_prop

theorem Back.div_uPh (h : Back P U A) (t : ℝ) (x : E3) : div3 (uPh U t) x = 0 := by
  have hs := h.smooth_slice (Real.log t)
  rw [div3_eq (h.contDiff_uPh t)]
  have e : ∀ i, partialDerivScalar i (fun x => uPh U t x i) x = ce (Real.log t) * ce (Real.log t) * partialDerivScalar i (fun y => U (Real.log t) y i) (ce (Real.log t) • x) := fun i => by
    have := pdw_scale (contDiff_comp_i hs i) (ce (Real.log t)) (ce (Real.log t)) [i] x
    simp only [pdw, List.length_singleton, pow_one] at this
    exact this
  simp_rw [e, ← Finset.mul_sum, ← div3_eq hs, h.div_free, mul_zero]

/-- The difference to the cut off datum in physical variables. -/
noncomputable def wPh (U : ℝ → E3 → E3) (A : E3 → E3) (t : ℝ) : L2Field := dl (ce (Real.log t)) (wSim U A (Real.log t))

theorem ce_mul_exp (s : ℝ) : ce s * ce (-s) = 1 := by rw [← ce_add, add_neg_cancel, ce_zero]

theorem Back.wPh_ae (h : Back P U A) (t : ℝ) : wPh U A t =ᵐ[volume] fun x => uPh U t x - cutA A x := by
  set c := ce (Real.log t) with hc
  have hc0 : 0 < c := ce_pos _
  filter_upwards [dil_ae c (wSim U A (Real.log t)), ae_comp_smul hc0.ne' (cl_ae (h.wSim_memLp (Real.log t)))] with x a b
  rw [wPh, a, wSim, b, zoom_eq, smul_sub, smul_smul, smul_smul]
  have h1 : c * ce (-Real.log t) = 1 := ce_mul_exp _
  have h2 : ce (-Real.log t) * c = 1 := by rw [mul_comm]; exact h1
  rw [h1, h2, one_smul, one_smul]; rfl

/-- The projected difference in physical variables. -/
noncomputable def zPh (U : ℝ → E3 → E3) (A : E3 → E3) : ℝ → L2Field := toPh fun r => lerayE (wSim U A r)

theorem zPh_div (U : ℝ → E3 → E3) (A : E3 → E3) (t : ℝ) : IsWeaklyDivFree (zPh U A t) := isWeaklyDivFree_dil (ce_pos _) (lerayE _).2

theorem orth_part (t : ℝ) {v : L2Field} (hv : IsWeaklyDivFree v) : inner ℝ (wPh U A t - zPh U A t) v = 0 := by
  have e : wPh U A t - zPh U A t = dl (ce (Real.log t)) (wSim U A (Real.log t) - lerayL (wSim U A (Real.log t))) := by rw [map_sub]; rfl
  have h1 : IsWeaklyDivFree (Ed (-Real.log t) v) := SolenoidalSubmodule.smul_mem _ (isWeaklyDivFree_dil (ce_pos _) hv)
  rw [e, inner_dl_ce, inner_sub_left, inner_lerayL, lerayL_eq_self h1, sub_self]

/-- The gradient part does not depend on time. -/
theorem Back.const_part (h : Back P U A) (t s : ℝ) : wPh U A t - zPh U A t = wPh U A s - zPh U A s := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
  set d := (wPh U A t - zPh U A t) - (wPh U A s - zPh U A s) with hd
  have h1 : IsWeaklyDivFree d := by
    have e : d = (wPh U A t - wPh U A s) - (zPh U A t - zPh U A s) := by rw [hd]; abel
    rw [e]
    refine SolenoidalSubmodule.sub_mem ?_ (SolenoidalSubmodule.sub_mem (zPh_div U A t) (zPh_div U A s))
    refine isWeaklyDivFree_of_smooth (F := uPh U t - uPh U s) ((h.contDiff_uPh t).sub (h.contDiff_uPh s)) ?_ fun x => ?_
    · filter_upwards [Lp.coeFn_sub (wPh U A t) (wPh U A s), h.wPh_ae t, h.wPh_ae s] with x a b c
      rw [a, Pi.sub_apply, b, c]; simp only [Pi.sub_apply]; abel
    · have h2 : ∀ i : Fin 3, fderiv ℝ (uPh U t - uPh U s) x (EuclideanSpace.single i 1) i =
          fderiv ℝ (uPh U t) x (EuclideanSpace.single i 1) i - fderiv ℝ (uPh U s) x (EuclideanSpace.single i 1) i := fun i => by
        rw [fderiv_sub ((h.contDiff_uPh t).differentiable (by simp) x) ((h.contDiff_uPh s).differentiable (by simp) x)]; rfl
      unfold div3
      simp_rw [h2]
      rw [Finset.sum_sub_distrib]
      have a := h.div_uPh t x
      have b := h.div_uPh s x
      unfold div3 at a b
      rw [a, b, sub_zero]
  rw [hd, inner_sub_left, orth_part t h1, orth_part s h1, sub_zero]

/-- The time independent gradient part. -/
noncomputable def cInf (U : ℝ → E3 → E3) (A : E3 → E3) : L2Field := wPh U A 1 - zPh U A 1

theorem Back.wPh_eq (h : Back P U A) (t : ℝ) : wPh U A t = zPh U A t + cInf U A := by
  rw [cInf, ← h.const_part t 1]; abel

/-- The divergence of the cut off datum. -/
noncomputable def divA (A : E3 → E3) (x : E3) : ℝ := ∑ i, partialDerivScalar i (fun y => cutA A y i) x

theorem Back.regI_divA (h : Back P U A) (I : Set ℝ) : RegI I fun _ => clS (divA A) := by
  have hs : ∀ i, ContDiff ℝ ∞ (partialDerivScalar i fun y => cutA A y i) := fun i => contDiff_pdS (contDiff_comp_i h.contDiff_cutA i) i
  have e : divA A = fun x => (partialDerivScalar 0 (fun y => cutA A y 0) x + partialDerivScalar 1 (fun y => cutA A y 1) x) + partialDerivScalar 2 (fun y => cutA A y 2) x :=
    funext fun x => by unfold divA; rw [Fin.sum_univ_three]
  rw [e]
  refine regI_clS (((hs 0).add (hs 1)).add (hs 2)) (fun w => ?_) I
  rw [pdw_add ((hs 0).add (hs 1)) (hs 2), pdw_add (hs 0) (hs 1)]
  exact ((h.memLp_deriv_cutA 0 0 w).add (h.memLp_deriv_cutA 1 1 w)).add (h.memLp_deriv_cutA 2 2 w)

theorem Back.memLp_divA (h : Back P U A) : MemLp (divA A) 2 volume := by
  have e : divA A = fun x => (partialDerivScalar 0 (fun y => cutA A y 0) x + partialDerivScalar 1 (fun y => cutA A y 1) x) + partialDerivScalar 2 (fun y => cutA A y 2) x :=
    funext fun x => by unfold divA; rw [Fin.sum_univ_three]
  rw [e]
  exact ((h.memLp_deriv_cutA 0 0 []).add (h.memLp_deriv_cutA 1 1 [])).add (h.memLp_deriv_cutA 2 2 [])

theorem Back.isDS_cInf (h : Back P U A) (l i : Fin 3) : IsDS l (compL2 i (cInf U A)) (mult (rieszSym l i) (clS (divA A))) := by
  -- the weak divergence
  have hdiv : hatL2 (-clS (divA A)) =ᵐ[volume] fun ξ => ∑ j, derivSym j ξ * hatL2 (compL2 j (cInf U A)) ξ := by
    refine (isWeakDivergence_iff _ _).1 fun φ hφ => ?_
    have h1 : ∑ j, ∫ x, compL2 j (cInf U A) x * partialDerivScalar j φ x = ∫ x, inner ℝ (cInf U A x) (gradScalar φ x) := by
      have hm : ∀ j, MemLp (partialDerivScalar j φ) 2 volume := fun j => (contDiff_pdS hφ.1 j).continuous.memLp_of_hasCompactSupport (hφ.2.fderiv_apply ℝ _)
      have hi : ∀ j, Integrable fun x => compL2 j (cInf U A) x * partialDerivScalar j φ x := fun j => (Lp.memLp _).integrable_mul (hm j)
      rw [← integral_finsetSum _ fun j _ => hi j]
      refine integral_congr_ae ?_
      filter_upwards [eventually_all.2 fun j => compL2_ae j (cInf U A)] with x hx
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hx j, inner_real_mul]; rfl
    have hg2 : MemLp (gradScalar φ) 2 volume := (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
    have h2 : ∫ x, inner ℝ (cInf U A x) (gradScalar φ x) = ∫ x, divA A x * φ x := by
      have e1 : ∫ x, inner ℝ (cInf U A x) (gradScalar φ x) = (∫ x, inner ℝ (wPh U A 1 x) (gradScalar φ x)) - ∫ x, inner ℝ (zPh U A 1 x) (gradScalar φ x) := by
        rw [← integral_sub (integrable_inner_gradScalar _ hφ) (integrable_inner_gradScalar _ hφ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wPh U A 1) (zPh U A 1)] with x hx
        rw [cInf, hx, Pi.sub_apply, inner_sub_left]
      have e2 : ∫ x, inner ℝ (wPh U A 1 x) (gradScalar φ x) = ∫ x, inner ℝ (uPh U 1 x - cutA A x) (gradScalar φ x) := by
        refine integral_congr_ae ?_
        filter_upwards [h.wPh_ae 1] with x hx; rw [hx]
      have e3 : ∫ x, inner ℝ (uPh U 1 x - cutA A x) (gradScalar φ x) = ∫ x, divA A x * φ x := by
        have hc := continuous_gradScalar_of_smooth hφ.1
        have hcs := hasCompactSupport_gradScalar hφ
        simp_rw [inner_sub_left]
        rw [integral_sub (integrable_pair_smooth (h.contDiff_uPh 1).continuous hc hcs) (integrable_pair_smooth h.contDiff_cutA.continuous hc hcs),
          integral_grad_test (h.contDiff_uPh 1) hφ, integral_grad_test h.contDiff_cutA hφ]
        simp_rw [← div3_eq (h.contDiff_uPh 1), h.div_uPh, zero_mul]
        simp [divA]
      have e4 : ∫ x, inner ℝ (zPh U A 1 x) (gradScalar φ x) = 0 := zPh_div U A 1 φ hφ
      rw [e1, e2, e3, e4, sub_zero]
    rw [h1, h2, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (clS (divA A)), clS_ae h.memLp_divA] with x a b
    rw [a, Pi.neg_apply, b, neg_mul]
  -- the projection vanishes
  have hler : lerayL (cInf U A) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_lerayL, lerayL_eq_self (isWeaklyDivFree_lerayL _)]
    exact orth_part 1 (isWeaklyDivFree_lerayL _)
  have h3 := hatL2_lerayL (cInf U A) i
  rw [hler, map_zero] at h3
  have hneg : hatL2 (-clS (divA A)) = -hatL2 (clS (divA A)) := map_neg hatIso _
  rw [hneg] at hdiv
  unfold IsDS
  filter_upwards [h3, hatL2_zero_ae, hdiv, Lp.coeFn_neg (hatL2 (clS (divA A))), hatL2_mult (isSymbol_rieszSym l i) (clS (divA A))] with ξ a b c d e
  rw [b] at a
  rw [d, Pi.neg_apply] at c
  rw [e]
  have h4 : hatL2 (clS (divA A)) ξ = -∑ j, derivSym j ξ * hatL2 (compL2 j (cInf U A)) ξ := by rw [← c, neg_neg]
  rw [h4]
  simp_rw [leraySym_eq, add_mul, Finset.sum_add_distrib] at a
  have h5 : ∑ j, (if i = j then (1 : ℂ) else 0) * hatL2 (compL2 j (cInf U A)) ξ = hatL2 (compL2 i (cInf U A)) ξ := by simp
  rw [h5] at a
  have h6 : hatL2 (compL2 i (cInf U A)) ξ = -∑ j, rieszSym i j ξ * hatL2 (compL2 j (cInf U A)) ξ := by linear_combination -a
  rw [h6, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rieszSym derivSym
  push_cast; ring

theorem Back.regI_cInf (h : Back P U A) (I : Set ℝ) (i : Fin 3) : RegI I fun _ => compL2 i (cInf U A) := by
  intro n
  cases n with
  | zero => exact continuousOn_const
  | succ n => exact ⟨continuousOn_const, fun l => ⟨fun _ => mult (rieszSym l i) (clS (divA A)), fun t _ => h.isDS_cInf l i,
      ((h.regI_divA I) n).mult (isSymbol_rieszSym l i)⟩⟩

/-- The time independent part of the background. -/
noncomputable def aInf (U : ℝ → E3 → E3) (A : E3 → E3) (i : Fin 3) (x : E3) : ℝ := cutA A x i + rp (compL2 i (cInf U A)) x

theorem SC.add {b b' : ℝ → Space3 → ℝ} {I : Set ℝ} (h : SC b I) (h' : SC b' I) : SC (fun t x => b t x + b' t x) I := by
  refine ⟨fun t ht => (h.smooth t ht).add (h'.smooth t ht), fun w => ?_, fun w => ?_⟩
  · refine ((h.cont w).add (h'.cont w)).congr fun q hq => ?_
    exact congrFun (pdw_add (h.smooth _ hq.1) (h'.smooth _ hq.1) w) q.2
  · obtain ⟨C, hC⟩ := h.bdd w
    obtain ⟨C', hC'⟩ := h'.bdd w
    refine ⟨C + C', fun t ht x => ?_⟩
    rw [congrFun (pdw_add (h.smooth _ ht) (h'.smooth _ ht) w) x]
    exact (abs_add_le _ _).trans (add_le_add (hC t ht x) (hC' t ht x))

theorem Back.sc_aInf (h : Back P U A) (i : Fin 3) {I : Set ℝ} (hI : IsCompact I) : SC (fun _ => aInf U A i) I :=
  ((h.dec_cutA i).sc I).add (RegI.sc hI (h.regI_cInf I i))

theorem Back.cInf_ae (h : Back P U A) (i : Fin 3) : compL2 i (cInf U A) =ᵐ[volume] rp (compL2 i (cInf U A)) :=
  (h.regI_cInf {0} i).ae_rp (t := 0) rfl

/-- The decomposition holds almost everywhere. -/
theorem Back.decomp_ae (h : Back P U A) (t : ℝ) (i : Fin 3) :
    ∀ᵐ x : E3, uPh U t x i = aInf U A i x + compL2 i (zPh U A t) x := by
  have h1 := h.wPh_eq t
  filter_upwards [h.wPh_ae t, compL2_ae i (wPh U A t), h.cInf_ae i, Lp.coeFn_add (compL2 i (zPh U A t)) (compL2 i (cInf U A))] with x a b c d
  have h2 : compL2 i (wPh U A t) x = compL2 i (zPh U A t) x + compL2 i (cInf U A) x := by rw [h1, map_add, d]; rfl
  rw [b, a] at h2
  have h3 : (uPh U t x - cutA A x) i = uPh U t x i - cutA A x i := rfl
  rw [h3] at h2
  rw [aInf, ← c]; linarith

/-- The tensor source of the projected difference in physical variables. -/
theorem Back.source_ae (h : Back P U A) {t : ℝ} (ht : 0 < t) (j k : Fin 3) :
    toPhT (GS U A) t j k =ᵐ[volume] fun x => uPh U t x j * uPh U t x k - partialDerivScalar k (fun y => cutA A y j) x := by
  set c := ce (Real.log t) with hc
  have hc0 : 0 < c := ce_pos _
  change ((c • dl c (GS U A (Real.log t) j k) : L2Scalar) : Space3 → ℝ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul c (dl c (GS U A (Real.log t) j k)), dil_ae c (GS U A (Real.log t) j k),
    ae_comp_smul hc0.ne' (h.GS_ae (Real.log t) j k)] with x a1 a2 a3
  rw [a1, Pi.smul_apply, a2, a3]
  have h1 : partialDerivScalar k (fun y => zoom (cutA A) (Real.log t) y j) (c • x) =
      ce (-Real.log t) * ce (-Real.log t) * partialDerivScalar k (fun y => cutA A y j) (ce (-Real.log t) • c • x) := by
    have h2 := pdw_scale (h.dec_cutA j).1 (ce (-Real.log t)) (ce (-Real.log t)) [k] (c • x)
    have e : (fun y => zoom (cutA A) (Real.log t) y j) = fun x => ce (-Real.log t) * cutA A (ce (-Real.log t) • x) j := funext fun y => by rw [zoom_eq]; rfl
    rw [e]; simpa [pdw] using h2
  have h3 : c * ce (-Real.log t) = 1 := ce_mul_exp _
  have h5 : ce (-Real.log t) • c • x = x := by rw [smul_smul, mul_comm, h3, one_smul]
  rw [h1, h5]
  have h4 : ∀ i, uPh U t x i = c * U (Real.log t) (c • x) i := fun i => rfl
  rw [h4, h4]
  simp only [smul_eq_mul]
  linear_combination (-(c * ce (-Real.log t) + 1) * partialDerivScalar k (fun y => cutA A y j) x) * h3

/-- The time independent part of the source. -/
noncomputable def F0 (U : ℝ → E3 → E3) (A : E3 → E3) : Ten := fun j k =>
  clS (fun x => cutA A x j * cutA A x k) + mulB (fun x => cutA A x j) (compL2 k (cInf U A)) + mulB (fun x => cutA A x k) (compL2 j (cInf U A))
    + mulB (rp (compL2 j (cInf U A))) (compL2 k (cInf U A)) - clS (partialDerivScalar k fun y => cutA A y j)

theorem Back.regI_F0 (h : Back P U A) {I : Set ℝ} (hI : IsCompact I) (j k : Fin 3) : RegI I fun _ => F0 U A j k := by
  intro n
  have a1 := regI_clS ((h.dec_cutA j).1.mul (h.dec_cutA k).1) (fun w => (h.dec_cutA j).memLp_mul (h.dec_cutA k) w) I n
  have a2 := ((h.regI_cInf I k) n).mulB ((h.dec_cutA j).sc I)
  have a3 := ((h.regI_cInf I j) n).mulB ((h.dec_cutA k).sc I)
  have a4 := ((h.regI_cInf I k) n).mulB (RegI.sc hI (h.regI_cInf I j))
  have a5 := (regI_clS (h.dec_cutA j |>.deriv k).1 (fun w => h.memLp_deriv_cutA j k w) I n).smul (-1)
  refine ((((a1.add a2).add a3).add a4).add a5).congr fun t _ => ?_
  rw [F0, neg_one_smul, sub_eq_add_neg]

theorem Back.F0_ae (h : Back P U A) (j k : Fin 3) :
    F0 U A j k =ᵐ[volume] fun x => aInf U A j x * aInf U A k x - partialDerivScalar k (fun y => cutA A y j) x := by
  obtain ⟨C, -, hC⟩ := ((h.dec_cutA j).sc univ).isBddMeas
  obtain ⟨C', -, hC'⟩ := ((h.dec_cutA k).sc univ).isBddMeas
  obtain ⟨C'', -, hC''⟩ := (RegI.sc (isCompact_singleton (x := (0 : ℝ))) (h.regI_cInf {0} j)).isBddMeas
  set u₁ := clS fun x => cutA A x j * cutA A x k with hu₁
  set u₂ := mulB (fun x => cutA A x j) (compL2 k (cInf U A)) with hu₂
  set u₃ := mulB (fun x => cutA A x k) (compL2 j (cInf U A)) with hu₃
  set u₄ := mulB (rp (compL2 j (cInf U A))) (compL2 k (cInf U A)) with hu₄
  set u₅ := clS (partialDerivScalar k fun y => cutA A y j) with hu₅
  have e0 : F0 U A j k = u₁ + u₂ + u₃ + u₄ - u₅ := rfl
  rw [e0]
  filter_upwards [Lp.coeFn_sub (u₁ + u₂ + u₃ + u₄) u₅, Lp.coeFn_add (u₁ + u₂ + u₃) u₄, Lp.coeFn_add (u₁ + u₂) u₃, Lp.coeFn_add u₁ u₂,
    clS_ae (h.memLp_prod j k), mulB_ae (hC 0 (mem_univ _)) (compL2 k (cInf U A)), mulB_ae (hC' 0 (mem_univ _)) (compL2 j (cInf U A)),
    mulB_ae (hC'' 0 rfl) (compL2 k (cInf U A)), clS_ae (h.memLp_dcut j k), h.cInf_ae j, h.cInf_ae k] with x a1 a2 a3 a4 b1 b2 b3 b4 b5 c1 c2
  rw [a1, Pi.sub_apply, a2, Pi.add_apply, a3, Pi.add_apply, a4, Pi.add_apply, b1, b2, b3, b4, b5, c1, c2, aInf, aInf, ← c1, ← c2]; ring

/-- The coefficient `(a + u)/2` of the equation of the projected difference. -/
noncomputable def vHalf (U : ℝ → E3 → E3) (A : E3 → E3) (t : ℝ) (x : E3) : E3 := WithLp.toLp 2 fun i => 2⁻¹ * aInf U A i x + 2⁻¹ * uPh U t x i

theorem SC.smul {b : ℝ → Space3 → ℝ} {I : Set ℝ} (h : SC b I) (d : ℝ) : SC (fun t x => d * b t x) I := by
  have e : ∀ t ∈ I, ∀ w x, pdw w (fun x => d * b t x) x = d * pdw w (b t) x := fun t ht w x => by
    have := pdw_scale (h.smooth t ht) 1 d w x
    simpa using this
  refine ⟨fun t ht => contDiff_const.mul (h.smooth t ht), fun w => ?_, fun w => ?_⟩
  · exact (continuousOn_const.mul (h.cont w)).congr fun q hq => e q.1 hq.1 w q.2
  · obtain ⟨C, hC⟩ := h.bdd w
    refine ⟨|d| * C, fun t ht x => ?_⟩
    rw [e t ht, abs_mul]; exact mul_le_mul_of_nonneg_left (hC t ht x) (abs_nonneg _)

theorem Back.sc_vHalf (h : Back P U A) {a b : ℝ} (ha : 0 < a) : SCV (vHalf U A) (Icc a b) := fun i =>
  ((h.sc_aInf i isCompact_Icc).smul 2⁻¹).add ((h.sc_ph ha i).smul 2⁻¹)

/-- The projected difference is regular in space and time, and the decomposition holds everywhere. -/
theorem Back.decomp (h : Back P U A) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∀ m i, TReg a b m fun t => compL2 i (zPh U A t)) ∧ ∀ t ∈ Icc a b, ∀ i x, uPh U t x i = aInf U A i x + rp (compL2 i (zPh U A t)) x := by
  set a₀ := a / 2 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀a : a₀ < a := by rw [ha₀]; linarith
  have hb : 0 < b := ha.trans hab
  set σ := Real.log a₀ with hσ
  set τ := Real.log b with hτ
  have eσ : Real.exp σ = a₀ := Real.exp_log ha₀0
  have eτ : Real.exp τ = b := Real.exp_log hb
  have hστ : σ ≤ τ := Real.log_le_log ha₀0 (by linarith)
  have hG := h.continuousOn_GS (isCompact_Icc (a := σ) (b := τ))
  have hmild := mild_toPh (weak_mild hστ (h.weak_wSim hστ) hG) hG
  rw [eσ, eτ] at hmild
  have hsv := h.sc_vHalf (b := b) ha₀0
  -- the source in linear form
  have hsrc : ∀ t ∈ Icc a₀ b, fluxT (vHalf U A t) (zPh U A t) + F0 U A = toPhT (GS U A) t := by
    intro t ht
    obtain ⟨C, -, hC⟩ := hsv.bdd
    funext j k
    refine Lp.ext ?_
    change ((fluxT (vHalf U A t) (zPh U A t) j k + F0 U A j k : L2Scalar) : Space3 → ℝ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (fluxT (vHalf U A t) (zPh U A t) j k) (F0 U A j k), fluxT_ae (hC t ht) (zPh U A t) j k, h.F0_ae j k,
      h.source_ae (ha₀0.trans_le ht.1) j k, h.decomp_ae t j, h.decomp_ae t k, compL2_ae j (zPh U A t), compL2_ae k (zPh U A t)] with x a1 a2 a3 a4 a5 a6 a7 a8
    rw [a1, Pi.add_apply, a2, a3, a4, ← a7, ← a8]
    have h1 : ∀ i, vHalf U A t x i = 2⁻¹ * aInf U A i x + 2⁻¹ * uPh U t x i := fun i => rfl
    rw [h1, h1, a5, a6]; ring
  have hmild' : MildPh (fun t => fluxT (vHalf U A t) (zPh U A t) + F0 U A) a₀ b (zPh U A) := hmild.congr (fun _ _ => rfl) hsrc
  have hreg : ∀ i, RegI (Icc a b) fun t => compL2 i (zPh U A t) := fun i n =>
    space_regularity n hmild' hsv (fun j k => h.regI_F0 isCompact_Icc j k n) a ⟨ha₀a, hab⟩ i
  have hall : ∀ t ∈ Icc a b, ∀ i x, uPh U t x i = aInf U A i x + rp (compL2 i (zPh U A t)) x := by
    intro t ht i
    have hc1 : Continuous fun x => uPh U t x i := (contDiff_comp_i (h.contDiff_uPh t) i).continuous
    have hc2 : Continuous fun x => aInf U A i x + rp (compL2 i (zPh U A t)) x :=
      ((h.sc_aInf i (isCompact_singleton (x := (0 : ℝ)))).smooth 0 rfl).continuous.add ((RegI.sc isCompact_Icc (hreg i)).smooth t ht).continuous
    have h1 : (fun x => uPh U t x i) =ᵐ[volume] fun x => aInf U A i x + rp (compL2 i (zPh U A t)) x := by
      filter_upwards [h.decomp_ae t i, (hreg i).ae_rp ht] with x a b; rw [a, ← b]
    exact fun x => congrFun ((hc1.ae_eq_iff_eq volume hc2).1 h1) x
  refine ⟨time_boot (hmild'.mono ha₀a.le le_rfl) hreg fun m ih j k => ?_, hall⟩
  -- the source is as regular as the solution
  have t0 : TReg a b m fun _ => F0 U A j k := TReg.const m (h.regI_F0 isCompact_Icc j k)
  have t1 := (ih k).mulC (h.sc_aInf j isCompact_Icc)
  have t2 := (ih j).mulC (h.sc_aInf k isCompact_Icc)
  have t3 := (ih j).prod (ih k)
  refine (((t1.add t2).add t3).add t0).congr fun t ht => ?_
  obtain ⟨C, -, hC⟩ := hsv.bdd
  obtain ⟨C₁, -, hC₁⟩ := (h.sc_aInf j (isCompact_Icc (a := a) (b := b))).isBddMeas
  obtain ⟨C₂, -, hC₂⟩ := (h.sc_aInf k (isCompact_Icc (a := a) (b := b))).isBddMeas
  obtain ⟨C₃, -, hC₃⟩ := (RegI.sc isCompact_Icc (hreg j)).isBddMeas
  have ht' : t ∈ Icc a₀ b := ⟨ha₀a.le.trans ht.1, ht.2⟩
  change fluxT (vHalf U A t) (zPh U A t) j k + F0 U A j k = _
  congr 1
  set v₁ := mulB (aInf U A j) (compL2 k (zPh U A t)) with hv₁
  set v₂ := mulB (aInf U A k) (compL2 j (zPh U A t)) with hv₂
  set v₃ := mulB (rp (compL2 j (zPh U A t))) (compL2 k (zPh U A t)) with hv₃
  refine Lp.ext ?_
  filter_upwards [fluxT_ae (hC t ht') (zPh U A t) j k, Lp.coeFn_add (v₁ + v₂) v₃, Lp.coeFn_add v₁ v₂, mulB_ae (hC₁ t ht) (compL2 k (zPh U A t)),
    mulB_ae (hC₂ t ht) (compL2 j (zPh U A t)), mulB_ae (hC₃ t ht) (compL2 k (zPh U A t)), compL2_ae j (zPh U A t), compL2_ae k (zPh U A t),
    (hreg j).ae_rp ht, (hreg k).ae_rp ht] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  rw [a1, a2, Pi.add_apply, a3, Pi.add_apply, a4, a5, a6, ← a7, ← a8]
  have h1 : ∀ i, vHalf U A t x i = 2⁻¹ * aInf U A i x + 2⁻¹ * uPh U t x i := fun i => rfl
  rw [h1, h1, hall t ht, hall t ht, ← a9, ← a10]; ring

end NoFeller.Spectral
