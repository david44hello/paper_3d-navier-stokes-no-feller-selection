-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DomLin
public import NoFeller.LocalPath.ConvV
public import NoFeller.Stopped.PathEqBack
import Mathlib

@[expose] public section

/-!
# The equation of the background with its pressure, for all tests
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ}

theorem coordD {μ : Measure E3} {f : E3 → E3} (hf : MemLp f 2 μ) (j : Fin 3) : MemLp (fun x => f x j) 2 μ :=
  hf.of_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (f x) j)

theorem smul_ej {μ : Measure E3} {f : E3 → ℝ} (hf : MemLp f 2 μ) (j : Fin 3) : MemLp (fun x => f x • (ej j : E3)) 2 μ :=
  hf.of_le (hf.aestronglyMeasurable.smul_const _) (Eventually.of_forall fun x => by rw [norm_smul, ej_norm, mul_one])

theorem ej_apply (i j : Fin 3) : (ej j : E3) i = if i = j then 1 else 0 := by
  simp [PiLp.single_apply]

/-- The tensor `V_b ⊗ V_b - D_b`. -/
noncomputable def tenB (b s : ℝ) (ik : Fin 3 × Fin 3) (x : E3) : ℝ :=
  Vc F b s x ik.1 * Vc F b s x ik.2 - F.defect b s ik.2 x ik.1

theorem Vc_test (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) : IsSmoothCompactVec (Vc F b s) := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [Vc_eq F b hs]
    exact ⟨V_contDiff F hb hs, hasCompactSupport_of_ball (V_tsupport F hρ' hb hs)⟩
  · have : Vc F b s = fun _ => 0 := by
      funext x
      rw [Vc, ite_eq_right hs]
    rw [this]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

theorem VcVc_mem (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) (i k : Fin 3) : MemLp (fun x => Vc F b s x i * Vc F b s x k) 2 D.vol := by
  have h := Vc_test F hρ' hb s
  have h1 : MemLp (fun x => Vc F b s x i * Vc F b s x k) 2 (volume : Measure E3) :=
    ((contDiff_coord h.1 i).continuous.mul (contDiff_coord h.1 k).continuous).memLp_of_hasCompactSupport
      ((h.2.comp_left (g := fun v : E3 => v i) rfl).mul_right)
  exact h1.mono_measure (vol_le D)

theorem tenB_mem (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) (ik : Fin 3 × Fin 3) : MemLp (tenB F b s ik) 2 D.vol :=
  (VcVc_mem F hρ' hb s ik.1 ik.2).sub (coordD (Lp.memLp (F.defect b s ik.2)) ik.1)

/-- The tensor as an element of `L²`. -/
noncomputable def tenT (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) : T2 D :=
  WithLp.toLp 2 fun ik => (tenB_mem F hρ' hb s ik).toLp

theorem tenT_ae (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) (ik : Fin 3 × Fin 3) : tenT F hρ' hb s ik =ᵐ[D.vol] tenB F b s ik :=
  (tenB_mem F hρ' hb s ik).coeFn_toLp

/-- The first order part of the equation. -/
noncomputable def backH (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) (j : Fin 3) (x : E3) : E3 :=
  -(vb F b s x j • vb F b s x) + F.defect b s j x - pressD D (tenT F hρ' hb s) x • ej j

variable {F}

theorem backH_mem (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (j : Fin 3) : MemLp (backH F hρ' hb s j) 2 D.vol := by
  have hv := (vb_solTest F hρ' hb (Ioo_subset_Ioc_self hs)).1
  have h1 : MemLp (fun x => vb F b s x j • vb F b s x) 2 D.vol := (isTest_smul (isTest_coord hv j) hv).memLp 2
  have h2 : MemLp (fun x => pressD D (tenT F hρ' hb s) x • (ej j : E3)) 2 D.vol := smul_ej (Lp.memLp (pressD D (tenT F hρ' hb s))) j
  exact (h1.neg.add (Lp.memLp (F.defect b s j))).sub h2

/-- The functional of the background as one integral. -/
theorem back_int (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {φ : E3 → E3} (hφ : D.IsTest φ) :
    linF1 D (fun x => dvb F b s x - lap3 (vb F b s) x) (backH F hρ' hb s) φ
      = ∫ x, ((inner ℝ (dvb F b s x - lap3 (vb F b s) x) (φ x) : ℝ) - inner ℝ (vb F b s x) (fderiv ℝ φ x (vb F b s x))
        + (∑ j, inner ℝ (F.defect b s j x) (fderiv ℝ φ x (ej j))) - pressD D (tenT F hρ' hb s) x * div3 φ x) ∂D.vol := by
  have hv := (vb_solTest F hρ' hb (Ioo_subset_Ioc_self hs)).1
  have hdv := (dvb_solTest F hρ' hb hs).1
  have hf : MemLp (fun x => dvb F b s x - lap3 (vb F b s) x) 2 D.vol := (hdv.memLp 2).sub ((isTest_lap3 hv).memLp 2)
  have i1 : ∀ j, Integrable (fun x => (inner ℝ (backH F hρ' hb s j x) (fderiv ℝ φ x (ej j)) : ℝ)) D.vol := fun j =>
    int_inner (backH_mem hρ' hb hs j) ((isTest_fderiv hφ (ej j)).memLp 2)
  rw [linF1, ← integral_finsetSum _ fun j _ => i1 j, ← integral_add (int_inner hf (hφ.memLp 2)) (integrable_finsetSum _ fun j _ => i1 j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have hej : ∀ (j : Fin 3) (v : E3), (inner ℝ (ej j) v : ℝ) = v j := fun j v => by simp [EuclideanSpace.inner_single_left]
  rw [clm_eq_sum (fderiv ℝ φ x) (vb F b s x), div3_pdv]
  simp only [backH, inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left, hej, pdv, Fin.sum_univ_three, inner_add_right, inner_smul_right,
    conj_trivial]
  ring

/-- **The equation of the background for all tests.** -/
theorem back_all (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {φ : E3 → E3} (hφ : D.IsTest φ) :
    ∫ x, ((inner ℝ (dvb F b s x - lap3 (vb F b s) x) (φ x) : ℝ) - inner ℝ (vb F b s x) (fderiv ℝ φ x (vb F b s x))
        + (∑ j, inner ℝ (F.defect b s j x) (fderiv ℝ φ x (ej j))) - pressD D (tenT F hρ' hb s) x * div3 φ x) ∂D.vol = 0 := by
  have hs' := Ioo_subset_Ioc_self hs
  have hvs := vb_solTest F hρ' hb hs'
  have hdvs := dvb_solTest F hρ' hb hs
  have hv := hvs.1
  have hdv := hdvs.1
  have hl := isTest_lap3 hv
  have hls : D.IsSolTest (lap3 (vb F b s)) := ⟨hl, fun x => by
    rw [div3_lap3 hv.smooth, show div3 (vb F b s) = fun _ => 0 from funext hvs.2]
    simp [lapS]⟩
  have hf : MemLp (fun x => dvb F b s x - lap3 (vb F b s) x) 2 D.vol := (hdv.memLp 2).sub (hl.memLp 2)
  rw [← back_int hρ' hb hs hφ]
  refine linF1_zero hf (backH_mem hρ' hb hs) (fun ψ hψ => ?_) (fun g hg => ?_) φ hφ
  · rw [back_int hρ' hb hs hψ.1]
    have h1 := backDot_eq F hρ' hb hs hψ
    have h0 : backDot F b s ψ = ∫ x, inner ℝ (dvb F b s x) (ψ x) ∂D.vol := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_cell D] with x hx
      rw [dvb, ext_apply_cell D _ hx]
    rw [h0, ← integral_lap_comm hv hψ.1] at h1
    have i1 : Integrable (fun x => (inner ℝ (dvb F b s x) (ψ x) : ℝ)) D.vol := (hdv.innerPer hψ.1.per).integrable
    have i2 : Integrable (fun x => (inner ℝ (lap3 (vb F b s) x) (ψ x) : ℝ)) D.vol := (hl.innerPer hψ.1.per).integrable
    have i3 : Integrable (fun x => (inner ℝ (vb F b s x) (fderiv ℝ ψ x (vb F b s x)) : ℝ)) D.vol := test_quad hv hv.per hψ.1.per
    have i4 : Integrable (fun x => ∑ j, (inner ℝ (F.defect b s j x) (fderiv ℝ ψ x (ej j)) : ℝ)) D.vol :=
      integrable_finsetSum _ fun j _ => int_inner (Lp.memLp (F.defect b s j)) ((isTest_fderiv hψ.1 (ej j)).memLp 2)
    have e1 : ∫ x, ((inner ℝ (dvb F b s x - lap3 (vb F b s) x) (ψ x) : ℝ) - inner ℝ (vb F b s x) (fderiv ℝ ψ x (vb F b s x))
        + (∑ j, inner ℝ (F.defect b s j x) (fderiv ℝ ψ x (ej j))) - pressD D (tenT F hρ' hb s) x * div3 ψ x) ∂D.vol
        = ∫ x, ((inner ℝ (dvb F b s x) (ψ x) : ℝ) - inner ℝ (lap3 (vb F b s) x) (ψ x) - inner ℝ (vb F b s x) (fderiv ℝ ψ x (vb F b s x))
          + (∑ j, inner ℝ (F.defect b s j x) (fderiv ℝ ψ x (ej j)))) ∂D.vol := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hψ.2 x, inner_sub_left]
      ring
    have i12 : Integrable (fun x => (inner ℝ (dvb F b s x) (ψ x) : ℝ) - inner ℝ (lap3 (vb F b s) x) (ψ x)) D.vol := i1.sub i2
    have i123 : Integrable (fun x => (inner ℝ (dvb F b s x) (ψ x) : ℝ) - inner ℝ (lap3 (vb F b s) x) (ψ x)
      - inner ℝ (vb F b s x) (fderiv ℝ ψ x (vb F b s x))) D.vol := i12.sub i3
    rw [e1, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, h1]
    ring
  · -- gradients
    have hgg := isTest_gradient hg
    have e0 : ∫ x, (inner ℝ (dvb F b s x - lap3 (vb F b s) x) (gradient g x) : ℝ) ∂D.vol = 0 := by
      simp only [inner_sub_left]
      rw [integral_sub (hdv.innerPer hgg.per).integrable (hl.innerPer hgg.per).integrable, integral_inner_gradient hdvs hg,
        integral_inner_gradient hls hg, sub_zero]
    have hT := pressD_eq (tenT F hρ' hb s) hg
    have j1 : ∀ i k, Integrable (fun x => tenT F hρ' hb s (i, k) x * pd2 g i k x) D.vol := fun i k => by
      have := int_inner (Lp.memLp (tenT F hρ' hb s (i, k))) ((isTest_pd2 hg i k).memLp 2)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have j2 : Integrable (fun x => pressD D (tenT F hρ' hb s) x * lapS g x) D.vol := by
      have := int_inner (Lp.memLp (pressD D (tenT F hρ' hb s))) ((isTest_lapS hg).memLp 2)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have i1 : ∀ j, Integrable (fun x => (inner ℝ (backH F hρ' hb s j x) (fderiv ℝ (gradient g) x (ej j)) : ℝ)) D.vol := fun j =>
      int_inner (backH_mem hρ' hb hs j) ((isTest_fderiv hgg (ej j)).memLp 2)
    rw [linF1, e0, zero_add, ← integral_finsetSum _ fun j _ => i1 j]
    have e2 : ∀ᵐ x ∂D.vol, ∑ j, (inner ℝ (backH F hρ' hb s j x) (fderiv ℝ (gradient g) x (ej j)) : ℝ)
        = -(∑ i, ∑ k, tenT F hρ' hb s (i, k) x * pd2 g i k x) - pressD D (tenT F hρ' hb s) x * lapS g x := by
      have hall := ae_all_iff.2 fun ik => tenT_ae F hρ' hb s ik
      filter_upwards [hall, ae_mem_cell D] with x hx hxc
      have hV : vb F b s x = Vc F b s x := by rw [vb, ext_apply_cell D _ hxc, Vc_eq F b hs']
      simp only [hx, tenB, inner_sum3, fderiv_gradient hg.smooth, backH, lapS_eq_pd2, hV, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, ej_apply]
      norm_num
      ring
    have j3 : Integrable (fun x => ∑ i, ∑ k, tenT F hρ' hb s (i, k) x * pd2 g i k x) D.vol :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => j1 i k
    have j4 : Integrable (fun x => -∑ i, ∑ k, tenT F hρ' hb s (i, k) x * pd2 g i k x) D.vol := j3.neg
    rw [integral_congr_ae e2, integral_sub j4 j2, integral_neg,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => j1 i k, hT]
    simp only [integral_finsetSum _ fun k _ => j1 _ k]
    ring

end NoFeller.Pth
