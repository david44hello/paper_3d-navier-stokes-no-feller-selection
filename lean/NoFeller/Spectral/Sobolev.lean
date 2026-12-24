-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Space
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib

@[expose] public section

/-!
# Smooth representatives of functions with derivatives in `L²`

`rp f` is the inverse Fourier integral of `hatL2 f`.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology ComplexConjugate SchwartzMap FourierTransform

/-- The inverse Fourier integral of the transform of `f`. -/
noncomputable def rp (f : L2Scalar) (x : Space3) : ℝ := (𝓕 (hatL2 f : Space3 → ℂ) (-x)).re

theorem rp_ae {f : L2Scalar} (hf : Integrable (hatL2 f)) : f =ᵐ[volume] rp f := by
  have hcont : Continuous (𝓕 (hatL2 f : Space3 → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) hf
  have key : (fun x => (f x : ℂ)) =ᵐ[volume] fun x => 𝓕 (hatL2 f : Space3 → ℂ) (-x) := by
    refine ae_eq_of_integral_contDiff_smul_eq (((Lp.memLp f).ofReal (K := ℂ)).locallyIntegrable one_le_two)
      (hcont.comp continuous_neg).locallyIntegrable ?_
    intro φ hφ hφc
    set Φ : 𝓢(Space3, ℂ) := (hφc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
    have hΦx : ∀ x, Φ x = (φ x : ℂ) := fun x => rfl
    have h1 := integral_mul_hatL2 f (𝓕⁻ Φ)
    have h2 : 𝓕 (𝓕⁻ Φ : 𝓢(Space3, ℂ)) = Φ := FourierTransform.fourier_fourierInv_eq Φ
    rw [h2] at h1
    -- the reflected test
    have hneg : HasCompactSupport fun x => φ (-x) := hφc.comp_homeomorph (Homeomorph.neg Space3)
    set Ψ : 𝓢(Space3, ℂ) := (hneg.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_neg)) with hΨ
    have hΨx : ∀ x, Ψ x = (φ (-x) : ℂ) := fun x => rfl
    have h3 : ∀ ξ, (𝓕⁻ Φ : 𝓢(Space3, ℂ)) ξ = 𝓕 (Ψ : Space3 → ℂ) ξ := by
      intro ξ
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourier_eq',
        ← integral_neg_eq_self (fun v : Space3 => Complex.exp ((2 * Real.pi * inner ℝ v ξ : ℝ) * Complex.I) • Φ v)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [hΦx, hΨx, inner_neg_left]
      congr 2; push_cast; ring
    have h4 : ∫ x, 𝓕 (Ψ : Space3 → ℂ) x • (hatL2 f : Space3 → ℂ) x = ∫ x, Ψ x • 𝓕 (hatL2 f : Space3 → ℂ) x := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure Space3))
        (ν := (volume : Measure Space3)) (L := innerₗ Space3) Real.continuous_fourierChar (by exact continuous_inner) Ψ.integrable hf
      rw [flip_innerₗ] at h
      exact h
    have h5 : ∫ x, φ x • (f x : ℂ) = ∫ x, Φ x * (f x : ℂ) := integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hΦx, Complex.real_smul])
    have h6 : ∫ x, φ x • 𝓕 (hatL2 f : Space3 → ℂ) (-x) = ∫ x, Ψ x • 𝓕 (hatL2 f : Space3 → ℂ) x := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hΨx, neg_neg, Complex.real_smul, smul_eq_mul]
    rw [h5, ← h1, h6, ← h4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [h3, smul_eq_mul]
  filter_upwards [key] with x hx
  rw [rp, ← hx, Complex.ofReal_re]

theorem abs_rp_le (f : L2Scalar) (x : Space3) : |rp f x| ≤ ∫ ξ, ‖hatL2 f ξ‖ :=
  (Complex.abs_re_le_norm _).trans (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)

theorem rp_sub {f g : L2Scalar} (hf : Integrable (hatL2 f)) (hg : Integrable (hatL2 g)) (x : Space3) : rp (f - g) x = rp f x - rp g x := by
  have h1 : 𝓕 (hatL2 (f - g) : Space3 → ℂ) (-x) = 𝓕 (hatL2 f : Space3 → ℂ) (-x) - 𝓕 (hatL2 g : Space3 → ℂ) (-x) := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
    · refine integral_congr_ae ?_
      filter_upwards [hatL2_sub_ae f g] with ξ hξ
      rw [hξ, smul_sub]
    · exact (Real.fourierIntegral_convergent_iff (-x)).2 hf
    · exact (Real.fourierIntegral_convergent_iff (-x)).2 hg
  unfold rp; rw [h1, Complex.sub_re]

/-! ### Integrability of the transform -/

/-- `f` has two derivatives in each direction. -/
def HasTwo (f : L2Scalar) (f₁ f₂ : Fin 3 → L2Scalar) : Prop := ∀ l, IsDS l f (f₁ l) ∧ IsDS l (f₁ l) (f₂ l)

/-- The weight `(1 + 4π²|ξ|²)⁻¹`. -/
noncomputable def wS (ξ : Space3) : ℝ := (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹

theorem wS_pos (ξ : Space3) : 0 < wS ξ := by unfold wS; positivity

theorem memLp_wS : MemLp wS 2 (volume : Measure Space3) := by
  have hm : AEStronglyMeasurable wS (volume : Measure Space3) := by unfold wS; exact (by fun_prop : Measurable _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4) (by simp; norm_num)
  refine h1.mono' (hm.norm.pow 2) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (wS_pos ξ).le]
  have h2 : (1 : ℝ) + ‖ξ‖ ^ 2 ≤ 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    have h4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sq_nonneg ‖ξ‖)]
  have h3 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [show (-4 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h3.le, Real.rpow_natCast, wS, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h3.le h2 2)

/-- The constant of the Sobolev embedding `H² ⊂ L^∞`. -/
noncomputable def cS : ℝ := ‖memLp_wS.toLp wS‖

theorem hat_two {f : L2Scalar} {f₁ f₂ : Fin 3 → L2Scalar} (h : HasTwo f f₁ f₂) :
    hatL2 (f - ∑ l, f₂ l) =ᵐ[volume] fun ξ => ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 f ξ := by
  filter_upwards [hatL2_sub_ae f (∑ l, f₂ l), ForcedHeat.hatL2_sum_three f₂, eventually_all.2 fun l => (h l).1, eventually_all.2 fun l => (h l).2]
    with ξ a b c d
  rw [a, b]
  simp_rw [d, c]
  have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [hn, Fin.sum_univ_three]
  unfold derivSym
  push_cast
  linear_combination (-(4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) * hatL2 f ξ)) * Complex.I_sq

theorem hat_integrable {f : L2Scalar} {f₁ f₂ : Fin 3 → L2Scalar} (h : HasTwo f f₁ f₂) :
    Integrable (hatL2 f) ∧ ∫ ξ, ‖hatL2 f ξ‖ ≤ cS * (‖f‖ + ∑ l, ‖f₂ l‖) := by
  set g : L2Scalar := f - ∑ l, f₂ l with hg
  have h1 : ∀ᵐ ξ : Space3, ‖hatL2 f ξ‖ = wS ξ * ‖hatL2 g ξ‖ := by
    filter_upwards [hat_two h] with ξ hξ
    have h2 : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le, wS, ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
  have hG : MemLp (fun ξ => ‖hatL2 g ξ‖) 2 (volume : Measure Space3) := (Lp.memLp (hatL2 g)).norm
  have hi : Integrable (fun ξ => wS ξ * ‖hatL2 g ξ‖) := memLp_wS.integrable_mul hG
  have hf : Integrable (hatL2 f) := by
    rw [← integrable_norm_iff (Lp.aestronglyMeasurable _)]
    exact hi.congr (h1.mono fun ξ hξ => hξ.symm)
  refine ⟨hf, ?_⟩
  rw [integral_congr_ae h1]
  have e1 : ∫ ξ, wS ξ * ‖hatL2 g ξ‖ = inner ℝ (memLp_wS.toLp wS) (hG.toLp _) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [memLp_wS.coeFn_toLp, hG.coeFn_toLp] with ξ a b
    rw [a, b, inner_real_mul]
  have e2 : ‖hG.toLp _‖ = ‖g‖ := by
    rw [← norm_hatL2 g, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  rw [e1]
  refine (real_inner_le_norm _ _).trans ?_
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

theorem abs_rp_le_two {f : L2Scalar} {f₁ f₂ : Fin 3 → L2Scalar} (h : HasTwo f f₁ f₂) (x : Space3) :
    |rp f x| ≤ cS * (‖f‖ + ∑ l, ‖f₂ l‖) := (abs_rp_le f x).trans (hat_integrable h).2

/-! ### Derivatives of the representative -/

theorem continuous_rp {f : L2Scalar} (hf : Integrable (hatL2 f)) : Continuous (rp f) :=
  Complex.continuous_re.comp ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) hf).comp continuous_neg)

/-- The derivative of the representative is the representative of the derivative. -/
theorem hasFDerivAt_rp {f : L2Scalar} {f' : Fin 3 → L2Scalar} (h : ∀ l, IsDS l f (f' l)) (hf : Integrable (hatL2 f))
    (hf' : ∀ l, Integrable (hatL2 (f' l))) (x : Space3) :
    HasFDerivAt (rp f) (∑ l, rp (f' l) x • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ)) x := by
  have hv : Integrable fun v : Space3 => ‖v‖ * ‖hatL2 f v‖ := by
    have h1 : Integrable fun v : Space3 => ∑ l, ‖hatL2 (f' l) v‖ := integrable_finsetSum _ fun l _ => (hf' l).norm
    refine h1.mono' (continuous_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).norm) ?_
    filter_upwards [eventually_all.2 h] with v hv
    rw [Real.norm_of_nonneg (by positivity)]
    simp_rw [hv, norm_mul]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp_rw [ForcedHeat.norm_derivSym]
    rw [← Finset.mul_sum]
    have h2 : ‖v‖ ≤ ∑ l, |v l| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
        mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]
    have h3 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h4 : 0 ≤ ∑ l, |v l| := by positivity
    nlinarith
  have h1 := Real.hasFDerivAt_fourier hf hv (-x)
  have h2 := (Complex.reCLM.hasFDerivAt.comp (-x) h1).comp x (hasFDerivAt_id x).neg
  have hgi : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) (hatL2 f : Space3 → ℂ)) := by
    refine (hv.const_mul (2 * Real.pi)).mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (Lp.aestronglyMeasurable _).fourierSMulRight
    · refine (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) _ v).trans ?_
      have h3 : ‖(innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
      calc _ ≤ 2 * Real.pi * 1 * ‖v‖ * ‖hatL2 f v‖ := by gcongr
        _ = _ := by ring
  have key : ∀ l, (𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) (hatL2 f : Space3 → ℂ)) (-x) (-basis3 l)).re = rp (f' l) x := by
    intro l
    rw [Real.fourier_continuousLinearMap_apply hgi, rp]
    congr 1
    rw [Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [h l] with v hv'
    congr 1
    rw [hv', VectorFourier.fourierSMulRight_apply]
    have h4 : (innerSL ℝ v) (-basis3 l) = -(v l) := by
      rw [map_neg]; congr 1; exact inner_basis3 l v
    rw [h4]
    unfold derivSym
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast; ring
  refine h2.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = ∑ l, w l • basis3 l := by
    ext i
    simp [basis3, Fin.sum_univ_three]
    fin_cases i <;> simp
  have e1 : ∀ L : Space3 →L[ℝ] ℝ, L w = ∑ l, w l * L (basis3 l) := fun L => by
    conv_lhs => rw [hw]
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
  rw [e1, sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_apply, smul_eq_mul, ← key l, mul_comm]
  rfl

/-- All derivatives exist and are in `L²`. -/
def HInf (f : L2Scalar) : Prop := ∃ D : List (Fin 3) → L2Scalar, D [] = f ∧ ∀ w l, IsDS l (D w) (D (l :: w))

theorem HInf.two {D : List (Fin 3) → L2Scalar} (hD : ∀ w l, IsDS l (D w) (D (l :: w))) (w : List (Fin 3)) :
    HasTwo (D w) (fun l => D (l :: w)) (fun l => D (l :: l :: w)) := fun l => ⟨hD w l, hD _ l⟩

theorem HInf.hasFD {D : List (Fin 3) → L2Scalar} (hD : ∀ w l, IsDS l (D w) (D (l :: w))) (w : List (Fin 3)) (x : Space3) :
    HasFDerivAt (rp (D w)) (∑ l, rp (D (l :: w)) x • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ)) x :=
  hasFDerivAt_rp (hD w) (hat_integrable (HInf.two hD w)).1 (fun l => (hat_integrable (HInf.two hD _)).1) x

theorem HInf.contDiff {D : List (Fin 3) → L2Scalar} (hD : ∀ w l, IsDS l (D w) (D (l :: w))) (w : List (Fin 3)) : ContDiff ℝ ∞ (rp (D w)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing w with
  | zero => exact contDiff_zero.2 (continuous_rp (hat_integrable (HInf.two hD w)).1)
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [h1, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (HInf.hasFD hD w x).differentiableAt, by simp, ?_⟩
    have h2 : fderiv ℝ (rp (D w)) = fun x => ∑ l, rp (D (l :: w)) x • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ) :=
      funext fun x => (HInf.hasFD hD w x).fderiv
    rw [h2]
    exact ContDiff.sum fun l _ => (ih (l :: w)).smul contDiff_const

theorem HInf.pd_rp {D : List (Fin 3) → L2Scalar} (hD : ∀ w l, IsDS l (D w) (D (l :: w))) (w : List (Fin 3)) (l : Fin 3) :
    partialDerivScalar l (rp (D w)) = rp (D (l :: w)) := by
  funext x
  unfold partialDerivScalar
  rw [(HInf.hasFD hD w x).fderiv, sum_apply, Fin.sum_univ_three]
  simp only [smul_apply, smul_eq_mul, basis3]
  fin_cases l <;> simp

theorem HInf.pdw_rp {D : List (Fin 3) → L2Scalar} (hD : ∀ w l, IsDS l (D w) (D (l :: w))) (w : List (Fin 3)) :
    pdw w (rp (D [])) = rp (D w) := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [pdw, ih, HInf.pd_rp hD]

end NoFeller.Spectral
