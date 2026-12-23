-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.TimeBoot
import Mathlib

@[expose] public section

/-!
# Partial derivatives and iterated Fréchet derivatives; functions with all derivatives in `L²`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The partial derivative named by a word is a value of the iterated derivative. -/
theorem iteratedFDeriv_word {f : Space3 → Space3} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (w : List (Fin 3)) (x : Space3) :
    (iteratedFDeriv ℝ w.length f x fun j => basis3 (w.get j)) i = pdw w (fun y => f y i) x := by
  induction w generalizing x with
  | nil => simp [pdw]
  | cons k w ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x :=
      (hf.differentiable_iteratedFDeriv (m := w.length) (by exact_mod_cast ENat.coe_lt_top _)) x
    have h1 := (hd.hasFDerivAt.continuousMultilinear_apply_const fun j => basis3 (w.get j))
    have h2 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x h1
    have e : (fun y => pdw w (fun y => f y i) y) = (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) ∘ fun y => iteratedFDeriv ℝ w.length f y fun j => basis3 (w.get j) :=
      funext fun y => (ih y).symm
    change _ = fderiv ℝ (fun y => pdw w (fun y => f y i) y) x (basis3 k)
    rw [e, h2.fderiv]
    change (iteratedFDeriv ℝ (w.length + 1) f x fun j => basis3 ((k :: w).get j)) i = _
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem norm_basis3 (i : Fin 3) : ‖basis3 i‖ = 1 := by simp [basis3]

theorem abs_pdw_le {f : Space3 → Space3} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (w : List (Fin 3)) (x : Space3) :
    |pdw w (fun y => f y i) x| ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  rw [← iteratedFDeriv_word hf, ← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ i).trans (((iteratedFDeriv ℝ w.length f x).le_opNorm _).trans (le_of_eq ?_))
  simp [norm_basis3]

/-! ### Scalars as elements of `L²` -/

open Classical in
/-- The class of a square integrable scalar function. -/
noncomputable def clS (φ : Space3 → ℝ) : L2Scalar := if h : MemLp φ 2 volume then h.toLp φ else 0

theorem clS_ae {φ : Space3 → ℝ} (h : MemLp φ 2 volume) : clS φ =ᵐ[volume] φ := by
  rw [clS, dite_eq_left h]; exact h.coeFn_toLp

theorem eq_clS {φ : Space3 → ℝ} (h : MemLp φ 2 volume) {u : L2Scalar} (hu : u =ᵐ[volume] φ) : u = clS φ :=
  Lp.ext (hu.trans (clS_ae h).symm)

theorem contDiff_comp_i {f : Space3 → Space3} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ fun y => f y i :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp hf

/-- Classical derivatives are weak derivatives. -/
theorem isDS_clS {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : MemLp φ 2 volume) {l : Fin 3} (h' : MemLp (partialDerivScalar l φ) 2 volume) :
    IsDS l (clS φ) (clS (partialDerivScalar l φ)) := by
  refine (weakDeriv_iff _ _ l).1 fun ψ hψ => ?_
  have hψ2 : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
  have hψ' : MemLp (partialDerivScalar l ψ) 2 volume := (contDiff_pdS hψ.1 l).continuous.memLp_of_hasCompactSupport (hψ.2.fderiv_apply ℝ _)
  have e1 : ∫ x, clS (partialDerivScalar l φ) x * ψ x = ∫ x, partialDerivScalar l φ x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [clS_ae h'] with x hx; rw [hx]
  have e2 : ∫ x, clS φ x * partialDerivScalar l ψ x = ∫ x, φ x * partialDerivScalar l ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [clS_ae h] with x hx; rw [hx]
  rw [e1, e2]
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (f := φ) (g := ψ) (v := basis3 l)
    (h'.integrable_mul hψ2) (h.integrable_mul hψ') (h.integrable_mul hψ2) (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)
  unfold partialDerivScalar at *
  linarith

/-- Smooth functions with all derivatives in `L²`, as curves that do not depend on time. -/
theorem regI_clS {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ∀ w, MemLp (pdw w φ) 2 volume) (I : Set ℝ) : RegI I fun _ => clS φ := by
  intro n
  induction n generalizing φ with
  | zero => exact continuousOn_const
  | succ n ih =>
    refine ⟨continuousOn_const, fun l => ⟨fun _ => clS (partialDerivScalar l φ), fun t _ => isDS_clS hφ (h []) (h [l]), ih (contDiff_pdS hφ l) fun w => ?_⟩⟩
    have := h (w ++ [l])
    rwa [pdw_append] at this

/-! ### Decay -/

/-- `(1 + |x|)^{-2}` is square integrable. -/
theorem memLp_decay : MemLp (fun x : Space3 => ((1 + ‖x‖) ^ 2)⁻¹) 2 (volume : Measure Space3) := by
  have hm : AEStronglyMeasurable (fun x : Space3 => ((1 + ‖x‖) ^ 2)⁻¹) (volume : Measure Space3) :=
    (by fun_prop : Measurable fun x : Space3 => ((1 + ‖x‖) ^ 2)⁻¹).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 := integrable_one_add_norm (E := Space3) (μ := volume) (r := 4) (by simp; norm_num)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  have h2 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  simp only
  rw [Real.norm_of_nonneg (by positivity), show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2.le, Real.rpow_natCast, inv_pow, ← pow_mul]

theorem memLp_of_decay {φ : Space3 → ℝ} (hφ : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C * ((1 + ‖x‖) ^ 2)⁻¹) : MemLp φ 2 volume :=
  (memLp_decay.const_mul C).of_le_mul (c := 1) hφ.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact (h x).trans (le_abs_self _))

/-- The product rule for words: derivatives of a product are sums of products of derivatives. -/
theorem pdS_mul {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : Fin 3) :
    partialDerivScalar l (fun x => f x * g x) = fun x => partialDerivScalar l f x * g x + f x * partialDerivScalar l g x := by
  funext x
  unfold partialDerivScalar
  have h1 := (hf.differentiable (by simp) x).hasFDerivAt.mul (hg.differentiable (by simp) x).hasFDerivAt
  have h2 : fderiv ℝ (fun x => f x * g x) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x := h1.fderiv
  rw [h2]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

theorem pdS_add {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : Fin 3) :
    partialDerivScalar l (fun x => f x + g x) = fun x => partialDerivScalar l f x + partialDerivScalar l g x := by
  funext x
  unfold partialDerivScalar
  have h1 := (hf.differentiable (by simp) x).hasFDerivAt.add (hg.differentiable (by simp) x).hasFDerivAt
  have h2 : fderiv ℝ (fun x => f x + g x) x = fderiv ℝ f x + fderiv ℝ g x := h1.fderiv
  rw [h2]; rfl

theorem pdw_add {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List (Fin 3)) :
    pdw w (fun x => f x + g x) = fun x => pdw w f x + pdw w g x := by
  induction w with
  | nil => rfl
  | cons l w ih => simp only [pdw]; rw [ih, pdS_add (contDiff_pdw hf w) (contDiff_pdw hg w)]

/-- Functions whose derivatives of order `n` are at most `C (1 + |x|)^{-1}` and whose products are therefore in every `H^n`. -/
def Dec (f : Space3 → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ w, ∃ C, ∀ x, |pdw w f x| ≤ C * (1 + ‖x‖)⁻¹

theorem Dec.deriv {f : Space3 → ℝ} (h : Dec f) (l : Fin 3) : Dec (partialDerivScalar l f) :=
  ⟨contDiff_pdS h.1 l, fun w => by have := h.2 (w ++ [l]); rwa [pdw_append] at this⟩

theorem Dec.memLp_mul {f g : Space3 → ℝ} (hf : Dec f) (hg : Dec g) (w : List (Fin 3)) : MemLp (pdw w fun x => f x * g x) 2 volume := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨C, hC⟩ := hf.2 []
    obtain ⟨C', hC'⟩ := hg.2 []
    refine memLp_of_decay (hf.1.continuous.mul hg.1.continuous) (C := C * C') fun x => ?_
    have h1 : 0 < (1 + ‖x‖)⁻¹ := by positivity
    change |f x * g x| ≤ _
    rw [abs_mul, ← inv_pow]
    calc |f x| * |g x| ≤ (C * (1 + ‖x‖)⁻¹) * (C' * (1 + ‖x‖)⁻¹) := mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
      _ = _ := by ring
  | append_singleton w l ih =>
    rw [pdw_append]
    change MemLp (pdw w (partialDerivScalar l fun x => f x * g x)) 2 volume
    rw [pdS_mul hf.1 hg.1, pdw_add ((contDiff_pdS hf.1 l).mul hg.1) (hf.1.mul (contDiff_pdS hg.1 l))]
    exact (ih (hf.deriv l) hg).add (ih hf (hg.deriv l))

theorem Dec.sc {f : Space3 → ℝ} (h : Dec f) (I : Set ℝ) : SC (fun _ => f) I := by
  refine ⟨fun _ _ => h.1, fun w => ((contDiff_pdw h.1 w).continuous.comp continuous_snd).continuousOn, fun w => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w
  refine ⟨|C|, fun _ _ x => (hC x).trans ?_⟩
  have h1 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
  have h2 : 0 ≤ (1 + ‖x‖)⁻¹ := by positivity
  calc C * (1 + ‖x‖)⁻¹ ≤ |C| * (1 + ‖x‖)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) h2
    _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) h1

end NoFeller.Spectral
