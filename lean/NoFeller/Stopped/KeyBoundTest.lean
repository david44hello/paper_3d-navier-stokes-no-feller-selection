-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundDiv

@[expose] public section

/-!
# Section 6: the quadratic form of the energy identity vanishes on smooth solenoidal tests
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem isTest_fd {φ : E3 → E3} (h : D.IsTest φ) : D.IsTest (fderiv ℝ φ) :=
  ⟨h.smooth.fderiv_right (by simp), fun hD => (h.support hD).fderiv ℝ,
    fun hD k x => fderiv_periodic (h.periodic hD k) x⟩

theorem sum_col (L : E3 →L[ℝ] E3) (a c : E3) :
    ∑ j, a j * inner ℝ c (L (ej j)) = inner ℝ c (L a) := by
  rw [clm_eq_sum L a, inner_sum]
  exact Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).symm

/-! ## The field `V = V_b + f` at one time -/

section Field

variable (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
  (hq : q ∈ Ioc (0 : ℝ) 1)
include hρ' hf hb hq

theorem vt_per : Per D (vt F f b q) := by
  have h := (vb_solTest F hρ' hb hq).1
  exact ⟨h.smooth.add hf.per.smooth, fun hD k x => by
    rw [vt, vt, h.periodic hD, hf.per.periodic hD]⟩

theorem vt_fderiv (x : E3) : fderiv ℝ (vt F f b q) x = fderiv ℝ (vb F b q) x + fderiv ℝ f x :=
  fderiv_fun_add ((vb_solTest F hρ' hb hq).1.smooth.differentiable (by simp) x)
    (hf.per.smooth.differentiable (by simp) x)

theorem vt_memLp : MemLp (vt F f b q) 2 D.vol := ((vb_solTest F hρ' hb hq).1.memLp 2).add hf.memLp

theorem vt_bdd : ∃ K, 0 ≤ K ∧ ∀ x, ‖vt F f b q x‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := (vb_solTest F hρ' hb hq).1.bdd
  exact ⟨K + C₀, add_nonneg hK hf.nonneg, fun x => (norm_add_le _ _).trans
    (add_le_add (h x) (hf.bound x))⟩

theorem vt_fderiv_bdd : ∃ K, 0 ≤ K ∧ ∀ x, ‖fderiv ℝ (vt F f b q) x‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := (isTest_fd (vb_solTest F hρ' hb hq).1).bdd
  refine ⟨K + C₀, add_nonneg hK hf.nonneg, fun x => ?_⟩
  rw [vt_fderiv hρ' hf hb hq]
  exact (norm_add_le _ _).trans (add_le_add (h x) (hf.dbound x))

theorem vt_div (x : E3) : div3 (vt F f b q) x = 0 := by
  have h1 := (vb_solTest F hρ' hb hq).2 x
  have h2 := hf.div_zero x
  simp only [div3] at h1 h2 ⊢
  simp only [vt_fderiv hρ' hf hb hq, add_apply, PiLp.add_apply, Finset.sum_add_distrib, h1, h2,
    add_zero]

/-- The transport part of the quadratic form is the integral of `Y · ∇p`. -/
theorem flow_test {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    Integrable (fun x => inner ℝ (φ x + vt F f b q x) (fderiv ℝ (vt F f b q) x (φ x + vt F f b q x))
        + inner ℝ (vt F f b q x) (fderiv ℝ φ x (φ x + vt F f b q x))) D.vol ∧
      ∫ x, (inner ℝ (φ x + vt F f b q x) (fderiv ℝ (vt F f b q) x (φ x + vt F f b q x))
        + inner ℝ (vt F f b q x) (fderiv ℝ φ x (φ x + vt F f b q x))) ∂D.vol = 0 := by
  set V := vt F f b q with hV
  have hVp : Per D V := vt_per hρ' hf hb hq
  have hV2 : MemLp V 2 D.vol := vt_memLp hρ' hf hb hq
  obtain ⟨K, hK, hVK⟩ := vt_bdd hρ' hf hb hq
  obtain ⟨K', hK', hVK'⟩ := vt_fderiv_bdd hρ' hf hb hq
  obtain ⟨K₂, hK₂, hφK⟩ := (isTest_fd hφ.1).bdd
  have hφ2 : MemLp φ 2 D.vol := hφ.1.memLp 2
  set p : E3 → ℝ := fun x => (1 / 2 : ℝ) * inner ℝ (V x) (V x) + inner ℝ (φ x) (V x) with hp
  have hVV : ContDiff ℝ ∞ fun x => (inner ℝ (V x) (V x) : ℝ) := hVp.smooth.inner ℝ hVp.smooth
  have hφV : ContDiff ℝ ∞ fun x => (inner ℝ (φ x) (V x) : ℝ) := hφ.1.smooth.inner ℝ hVp.smooth
  have hpp : Per D p := ⟨(contDiff_const.mul hVV).add hφV, fun hD k x => by
    simp only [hp, hVp.periodic hD, hφ.1.periodic hD]⟩
  have hder : ∀ x v, fderiv ℝ p x v = inner ℝ (φ x + V x) (fderiv ℝ V x v)
      + inner ℝ (V x) (fderiv ℝ φ x v) := by
    intro x v
    rw [hp, fderiv_fun_add ((hVV.differentiable (by simp) x).const_mul _)
      (hφV.differentiable (by simp) x), fderiv_const_mul (hVV.differentiable (by simp) x),
      add_apply, smul_apply, fderiv_inner_apply' hVp.smooth hVp.smooth,
      fderiv_inner_apply' hφ.1.smooth hVp.smooth, inner_add_left,
      real_inner_comm (V x) (fderiv ℝ V x v), real_inner_comm (V x) (fderiv ℝ φ x v), smul_eq_mul]
    ring
  have hn1 : MemLp (fun x => ‖V x‖) 2 D.vol := hV2.norm
  have hn2 : MemLp (fun x => ‖φ x‖) 2 D.vol := hφ2.norm
  have hp2 : MemLp p 2 D.vol := by
    refine ((hn1.const_mul K).add (hn2.const_mul K)).mono' hpp.smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h1 : ‖(inner ℝ (V x) (V x) : ℝ)‖ ≤ K * ‖V x‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hVK x) (norm_nonneg _))
    have h2 : ‖(inner ℝ (φ x) (V x) : ℝ)‖ ≤ K * ‖φ x‖ := by
      rw [mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hVK x) (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ h2)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h1
    norm_num
  have hdp : MemLp (fderiv ℝ p) 2 D.vol := by
    refine (((hn2.add hn1).const_mul K').add (hn1.const_mul K₂)).mono'
      (hpp.smooth.continuous_fderiv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp only [Pi.add_apply]; positivity) fun v => ?_
    rw [hder]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(inner ℝ (φ x + V x) (fderiv ℝ V x v) : ℝ)‖ ≤ (‖φ x‖ + ‖V x‖) * (K' * ‖v‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (norm_add_le _ _)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hVK' x) (norm_nonneg _))) (norm_nonneg _) (by positivity))
    have h2 : ‖(inner ℝ (V x) (fderiv ℝ φ x v) : ℝ)‖ ≤ ‖V x‖ * (K₂ * ‖v‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hφK x) (norm_nonneg _))) (norm_nonneg _))
    simp only [Pi.add_apply]
    linarith
  have hY : Per D fun x => φ x + V x := ⟨hφ.1.smooth.add hVp.smooth, fun hD k x => by
    rw [hφ.1.periodic hD, hVp.periodic hD]⟩
  have hYd : ∀ x, div3 (fun x => φ x + V x) x = 0 := fun x => by
    have h1 := hφ.2 x
    have h2 := vt_div (F := F) hρ' hf hb hq x
    simp only [div3] at h1 h2 ⊢
    simp only [fderiv_fun_add (hφ.1.smooth.differentiable (by simp) x)
      (hVp.smooth.differentiable (by simp) x), add_apply, PiLp.add_apply, Finset.sum_add_distrib,
      h1, add_zero, zero_add]
    exact h2
  have hY2 : MemLp (fun x => φ x + V x) 2 D.vol := hφ2.add hV2
  simp only [← hder]
  refine ⟨(hdp.norm.integrable_mul hY2.norm).mono'
    ((hpp.smooth.continuous_fderiv (by simp)).clm_apply hY.smooth.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ContinuousLinearMap.le_opNorm _ _),
    integral_flow_zero hpp hY hYd hp2 hdp hY2⟩

end Field

/-! ## The equation of the background, tested -/

/-- The equation of `V_b` in terms of the periodic extensions. -/
theorem background_test (hρ' : ρ < 1 / 8) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    Integrable (fun x => inner ℝ (dvb F b q x) (φ x) + ∑ j, inner ℝ (fderiv ℝ (vb F b q) x (ej j))
        (fderiv ℝ φ x (ej j)) - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x))
        + ∑ j, inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j))) D.vol ∧
      ∫ x, (inner ℝ (dvb F b q x) (φ x) + ∑ j, inner ℝ (fderiv ℝ (vb F b q) x (ej j))
        (fderiv ℝ φ x (ej j)) - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x))
        + ∑ j, inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j))) ∂D.vol = 0 := by
  have hq' : q ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hv := (vb_solTest F hρ' hb hq').1
  have hv' := (dvb_solTest F hρ' hb hq).1
  have hI1 : Integrable (fun x => (inner ℝ (dvb F b q x - lap3 (vb F b q) x) (φ x) : ℝ)
      - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x))) D.vol := by
    have h1 := (isTest_inner hv' hφ.1).integrable
    have h2 := (isTest_inner (isTest_lap3 hv) hφ.1).integrable
    have h3 : Integrable (fun x => (inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x)) : ℝ)) D.vol := by
      have h4 := (isTest_sum (D := D) Finset.univ fun j _ =>
        isTest_smul (isTest_coord hv j) (isTest_inner hv (isTest_fderiv hφ.1 (ej j)))).integrable
      refine h4.congr (Eventually.of_forall fun x => ?_)
      exact sum_col (fderiv ℝ φ x) (vb F b q x) (vb F b q x)
    refine ((h1.sub h2).sub h3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, inner_sub_left]
  have hI2 : Integrable (fun x => ∑ j, (inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j)) : ℝ))
      D.vol := integrable_finsetSum _ fun j _ => integrable_inner_test _ (isTest_fderiv hφ.1 _)
  have hI3 : ∀ j, D.IsTest fun x => (inner ℝ (fderiv ℝ (vb F b q) x (ej j))
      (fderiv ℝ φ x (ej j)) : ℝ) := fun j => isTest_inner (isTest_fderiv hv _) (isTest_fderiv hφ.1 _)
  have hI4 : ∀ j, D.IsTest fun x => (inner ℝ (φ x) (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x
      (ej j)) : ℝ) := fun j => isTest_inner hφ.1 (isTest_fderiv (isTest_fderiv hv _) _)
  have he1 : ∫ x, ((inner ℝ (dvb F b q x - lap3 (vb F b q) x) (φ x) : ℝ)
      - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x))) ∂D.vol
      = -∫ x, ∑ j, inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j)) ∂D.vol := by
    rw [← F.equation b hb q hq φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cell D] with x hx
    have h1 : vb F b q x = F.V b q x := ext_apply_cell D _ hx
    have h2 : dvb F b q x = deriv (fun r => F.V b r x) q := ext_apply_cell D _ hx
    have h3 : lap3 (vb F b q) x = lap3 (F.V b q) x :=
      lap3_congr (ext_eventuallyEq D (V_tsupport F hρ' hb hq') hx)
    rw [h1, h2, h3]
  have he2 : ∀ j, ∫ x, (inner ℝ (φ x) (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x (ej j))
      + inner ℝ (fderiv ℝ (vb F b q) x (ej j)) (fderiv ℝ φ x (ej j))) ∂D.vol = 0 := fun j => by
    rw [integral_add (hI4 j).integrable (hI3 j).integrable,
      integral_parts hφ.1 (isTest_fderiv hv (ej j)).per (ej j)]
    simp only [real_inner_comm]
    exact neg_add_cancel _
  have hI6 : ∀ j, Integrable (fun x => (inner ℝ (φ x)
      (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x (ej j)) : ℝ)
      + inner ℝ (fderiv ℝ (vb F b q) x (ej j)) (fderiv ℝ φ x (ej j))) D.vol := fun j =>
    (hI4 j).integrable.add (hI3 j).integrable
  have hI7 : Integrable (fun x => ((inner ℝ (dvb F b q x - lap3 (vb F b q) x) (φ x) : ℝ)
      - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x)))
      + ∑ j, inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j))) D.vol := hI1.add hI2
  have hI5 : Integrable (fun x => ∑ j, ((inner ℝ (φ x)
      (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x (ej j)) : ℝ)
      + inner ℝ (fderiv ℝ (vb F b q) x (ej j)) (fderiv ℝ φ x (ej j)))) D.vol :=
    integrable_finsetSum _ fun j _ => hI6 j
  have he3 : ∫ x, ∑ j, ((inner ℝ (φ x)
      (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x (ej j)) : ℝ)
      + inner ℝ (fderiv ℝ (vb F b q) x (ej j)) (fderiv ℝ φ x (ej j))) ∂D.vol = 0 := by
    rw [integral_finsetSum _ fun j _ => hI6 j]
    exact Finset.sum_eq_zero fun j _ => he2 j
  have hpt : ∀ x, inner ℝ (dvb F b q x) (φ x) + ∑ j, inner ℝ (fderiv ℝ (vb F b q) x (ej j))
        (fderiv ℝ φ x (ej j)) - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x))
        + ∑ j, inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j))
      = ((inner ℝ (dvb F b q x - lap3 (vb F b q) x) (φ x)
        - inner ℝ (vb F b q x) (fderiv ℝ φ x (vb F b q x)))
        + ∑ j, inner ℝ (F.defect b q j x) (fderiv ℝ φ x (ej j)))
        + ∑ j, (inner ℝ (φ x) (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x (ej j))
          + inner ℝ (fderiv ℝ (vb F b q) x (ej j)) (fderiv ℝ φ x (ej j))) := by
    intro x
    have h1 : (inner ℝ (lap3 (vb F b q) x) (φ x) : ℝ)
        = ∑ j, inner ℝ (φ x) (fderiv ℝ (fun z => fderiv ℝ (vb F b q) z (ej j)) x (ej j)) := by
      rw [real_inner_comm, lap3, inner_sum]
    rw [inner_sub_left, h1, Finset.sum_add_distrib]
    ring
  simp only [hpt]
  refine ⟨hI7.add hI5, ?_⟩
  rw [integral_add hI7 hI5, he3, add_zero, integral_add hI1 hI2, he1, neg_add_cancel]

end NoFeller.Stp
