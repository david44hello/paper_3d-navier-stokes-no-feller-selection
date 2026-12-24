-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockZoom
public import NoFeller.Stopped.BlowLin
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the flux splits into the linear drift and a rest
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- The quadratic term and the residual term of the flux. -/
noncomputable def restF (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) (w : D.H) (φ : E3 → E3) : ℝ :=
  ∫ x, (inner ℝ (w.1 x) (fderiv ℝ φ x (w.1 x))
    + ∑ j, inner ℝ (resid F f b q j x) (fderiv ℝ φ x (ej j))) ∂D.vol

/-- The part of the flux that is linear in `w`. -/
noncomputable def linF (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) (w : D.H) (φ : E3 → E3) : ℝ :=
  ∫ x, inner ℝ (w.1 x) (linK (vt F f b q) φ x) ∂D.vol

theorem lb_f_memLp (hf : NiceRep D g f C₀) : MemLp f 2 D.vol := (memLp_congr_ae hf.ae).1 (Lp.memLp g.1)

theorem lb_C0_nonneg (hf : NiceRep D g f C₀) : 0 ≤ C₀ := (norm_nonneg _).trans (hf.bound 0)

theorem lb_vb_cont (hρ' : ρ < 1 / 8) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) :
    Continuous (vb F b q) := (vb_solTest F hρ' hb hq).1.smooth.continuous

theorem lb_vt_cont (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioc (0 : ℝ) 1) : Continuous (vt F f b q) :=
  (lb_vb_cont F hρ' hb hq).add hf.per.smooth.continuous

theorem lb_vt_le (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) (x : E3) :
    ‖vt F f b q x‖ ≤ F.C / √q + C₀ :=
  (norm_add_le _ _).trans (add_le_add (vb_le F hb hq x) (hf.bound x))

theorem lb_resid_memLp (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioc (0 : ℝ) 1) (j : Fin 3) : MemLp (resid F f b q j) 2 D.vol := by
  have h1 : MemLp (fun x => fderiv ℝ f x (ej j)) 2 D.vol := by
    refine MemLp.of_le hf.grad ?_ (Eventually.of_forall fun x => ?_)
    · exact (hf.per.fderiv_apply (ej j)).smooth.continuous.aestronglyMeasurable
    · refine ((fderiv ℝ f x).le_opNorm _).trans (le_of_eq ?_)
      simp [ej]
  have h2 : MemLp (fun x => vt F f b q x j • f x) 2 D.vol := by
    refine MemLp.of_le_mul (c := F.C / √q + C₀) (lb_f_memLp hf) ?_ (Eventually.of_forall fun x => ?_)
    · exact (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp (lb_vt_cont F hρ' hf hb hq)).smul
        hf.per.smooth.continuous).aestronglyMeasurable
    · rw [norm_smul]
      gcongr
      exact (abs_coord_le _ j).trans (lb_vt_le F hf hb hq x)
  have h3 : MemLp (fun x => f x j • vb F b q x) 2 D.vol := by
    refine MemLp.of_le_mul (c := F.C / √q) (lb_f_memLp hf) ?_ (Eventually.of_forall fun x => ?_)
    · exact (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp hf.per.smooth.continuous).smul
        (lb_vb_cont F hρ' hb hq)).aestronglyMeasurable
    · rw [norm_smul, mul_comm]
      gcongr
      · exact div_nonneg (C_nonneg F) (Real.sqrt_nonneg _)
      · exact vb_le F hb hq x
      · exact abs_coord_le _ j
  exact (((Lp.memLp (F.defect b q j)).sub h1).add h2).add h3

theorem lb_linK_cont {V φ : E3 → E3} (hV : Continuous V) (hφ : ContDiff ℝ ∞ φ) : Continuous (linK V φ) := by
  have hd : Continuous fun y => fderiv ℝ φ y := hφ.continuous_fderiv (by simp)
  have h2 : ContDiff ℝ ∞ (lap3 φ) := ContDiff.sum fun i _ =>
    ((((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const)
  have h3 : Continuous fun y => ContinuousLinearMap.adjoint (fderiv ℝ φ y) :=
    ContinuousLinearMap.adjoint.continuous.comp hd
  exact (h2.continuous.add (h3.clm_apply hV)).add (hd.clm_apply hV)

theorem lb_linK_memLp_dom {V φ : E3 → E3} (hV : Continuous V) (hφ : D.IsTest φ) {B : ℝ} (hB : ∀ x, ‖V x‖ ≤ B) :
    MemLp (linK V φ) 2 D.vol := by
  have h1 : MemLp (fun y => ‖lap3 φ y‖ + 2 * B * ∑ i, ‖fderiv ℝ φ y (basis3 i)‖) 2 D.vol := by
    refine ((isTest_lap3 hφ).memLp 2).norm.add (MemLp.const_mul ?_ _)
    exact memLp_finsetSum _ fun i _ => ((hφ.fderiv_apply (basis3 i)).memLp 2).norm
  exact h1.of_le (lb_linK_cont hV hφ.smooth).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_linK_le (hB y)).trans (le_abs_self _))

theorem lb_inner_int {u v : E3 → E3} (hu : MemLp u 2 D.vol) (hv : MemLp v 2 D.vol) :
    Integrable (fun x => (inner ℝ (u x) (v x) : ℝ)) D.vol := by
  refine (hu.norm.integrable_mul hv.norm).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  exact abs_real_inner_le_norm _ _

theorem lb_test_clm_bound {φ : E3 → E3} (hφ : D.IsTest φ) : ∃ B, 0 ≤ B ∧ ∀ x v, ‖fderiv ℝ φ x v‖ ≤ B * ‖v‖ := by
  choose B hB0 hB using fun i : Fin 3 => (hφ.fderiv_apply (basis3 i)).bdd
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i, fun x v => ?_⟩
  refine ((fderiv ℝ φ x).le_opNorm v).trans ?_
  gcongr
  exact (norm_clm_le_sum _).trans (Finset.sum_le_sum fun i _ => hB i x)

theorem lb_clm_memLp {φ : E3 → E3} (hφ : D.IsTest φ) {w : E3 → E3} (hw : MemLp w 2 D.vol) :
    MemLp (fun x => fderiv ℝ φ x (w x)) 2 D.vol := by
  obtain ⟨B, -, hB⟩ := lb_test_clm_bound hφ
  refine MemLp.of_le_mul (c := B) hw ?_ (Eventually.of_forall fun x => hB x (w x))
  have hd : Continuous fun y => fderiv ℝ φ y := hφ.smooth.continuous_fderiv (by simp)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := E3)).continuous.comp_aestronglyMeasurable
    (hd.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)

theorem lb_flux_split (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioc (0 : ℝ) 1) (w : D.H) {φ : E3 → E3} (hφ : D.IsTest φ) :
    flux F f b q w φ = linF F f b q w φ + restF F f b q w φ := by
  have h1 : Integrable (fun x => (inner ℝ (w.1 x) (linK (vt F f b q) φ x) : ℝ)) D.vol :=
    lb_inner_int (Lp.memLp w.1) (lb_linK_memLp_dom (lb_vt_cont F hρ' hf hb hq) hφ (lb_vt_le F hf hb hq))
  have h2 : Integrable (fun x => (inner ℝ (w.1 x) (fderiv ℝ φ x (w.1 x)) : ℝ)
      + ∑ j, inner ℝ (resid F f b q j x) (fderiv ℝ φ x (ej j))) D.vol :=
    (lb_inner_int (Lp.memLp w.1) (lb_clm_memLp hφ (Lp.memLp w.1))).add (integrable_finsetSum _ fun j _ =>
      lb_inner_int (lb_resid_memLp F hρ' hf hb hq j) ((hφ.fderiv_apply (ej j)).memLp 2))
  rw [linF, restF, ← integral_add h1 h2, flux]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_linK]
  ring

end NoFeller.Stp
