-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib

@[expose] public section

/-!
# Section 6: weak convergence in `L²(μ; H)`
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section Abstract

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

/-- Weak convergence of a sequence in a Hilbert space. -/
def WTo (u : ℕ → E) (v : E) : Prop :=
  ∀ e, Tendsto (fun j => (inner ℝ (u j) e : ℝ)) atTop (𝓝 (inner ℝ v e))

/-- Weak times strong convergence. -/
theorem WTo.inner_strong {u : ℕ → E} {v : E} (h : WTo u v) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) {w : ℕ → E}
    {w0 : E} (hw : Tendsto w atTop (𝓝 w0)) :
    Tendsto (fun j => (inner ℝ (u j) (w j) : ℝ)) atTop (𝓝 (inner ℝ v w0)) := by
  have h1 : Tendsto (fun j => C * ‖w j - w0‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hw).const_mul C
    rwa [mul_zero] at this
  have h2 : Tendsto (fun j => (inner ℝ (u j) (w j - w0) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _))) h1
  have h3 := h2.add (h w0)
  rw [zero_add] at h3
  refine h3.congr fun j => ?_
  rw [inner_sub_right]
  ring

theorem WTo.clm [CompleteSpace E] [CompleteSpace G] {u : ℕ → E} {v : E} (h : WTo u v) (T : E →L[ℝ] G) :
    WTo (fun j => T (u j)) (T v) := by
  intro e
  have := h (ContinuousLinearMap.adjoint T e)
  simpa only [ContinuousLinearMap.adjoint_inner_right] using this

theorem WTo.eq_of_tendsto {u : ℕ → E} {v w : E} (h : WTo u v) (hw : Tendsto u atTop (𝓝 w)) : v = w := by
  refine ext_inner_right ℝ fun e => ?_
  exact tendsto_nhds_unique (h e) (hw.inner tendsto_const_nhds)

theorem WTo.norm_le {u : ℕ → E} {v : E} (h : WTo u v) {C : ℝ} (hu : ∀ᶠ j in atTop, ‖u j‖ ≤ C) : ‖v‖ ≤ C := by
  have h1 : (inner ℝ v v : ℝ) ≤ C * ‖v‖ := by
    refine le_of_tendsto (h v) (hu.mono fun j hj => ?_)
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  have hC : 0 ≤ C := by
    obtain ⟨j, hj⟩ := hu.exists
    exact (norm_nonneg _).trans hj
  rw [real_inner_self_eq_norm_sq] at h1
  by_contra hlt
  push Not at hlt
  have : 0 < ‖v‖ := hC.trans_lt hlt
  nlinarith

end Abstract

section Curves

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem enorm_sq_Lp {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem enorm_sq_toLp {F : Type*} [NormedAddCommGroup F] {f : X → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [enorm_sq_Lp]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem memLp_two_iff {F : Type*} [NormedAddCommGroup F] {f : X → F} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

/-- The pairing of a curve with a fixed vector. -/
noncomputable def pairL (μ : Measure X) (e : H) : Lp H 2 μ →L[ℝ] Lp ℝ 2 μ := (innerSL ℝ e).compLpL 2 μ

theorem pairL_ae (e : H) (f : Lp H 2 μ) : pairL μ e f =ᵐ[μ] fun s => (inner ℝ (f s) e : ℝ) := by
  filter_upwards [(innerSL ℝ e).coeFn_compLpL (p := 2) f] with s hs
  rw [pairL, hs, innerSL_apply_apply, real_inner_comm]

theorem norm_pairL_le (e : H) (f : Lp H 2 μ) : ‖pairL μ e f‖ ≤ ‖e‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [pairL_ae e f] with s hs
  rw [hs, mul_comm]
  exact norm_inner_le_norm _ _

theorem pairL_add (e e' : H) (f : Lp H 2 μ) : pairL μ (e + e') f = pairL μ e f + pairL μ e' f := by
  refine Lp.ext ?_
  filter_upwards [pairL_ae e f, pairL_ae e' f, pairL_ae (e + e') f, Lp.coeFn_add (pairL μ e f) (pairL μ e' f)]
    with s h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2, inner_add_right]

theorem pairL_smul (c : ℝ) (e : H) (f : Lp H 2 μ) : pairL μ (c • e) f = c • pairL μ e f := by
  refine Lp.ext ?_
  filter_upwards [pairL_ae e f, pairL_ae (c • e) f, Lp.coeFn_smul c (pairL μ e f)] with s h1 h2 h3
  rw [h2, h3, Pi.smul_apply, h1, inner_smul_right, smul_eq_mul]

/-- The vectors along which the pairings with the curves tend to zero in `L²`. -/
def nullSub (u : ℕ → Lp H 2 μ) : Submodule ℝ H where
  carrier := {e | Tendsto (fun j => pairL μ e (u j)) atTop (𝓝 0)}
  zero_mem' := by
    have h : ∀ j, pairL μ (0 : H) (u j) = 0 := fun j => by
      have := pairL_smul 0 (0 : H) (u j)
      simpa using this
    simp only [mem_ofPred_eq, h]
    exact tendsto_const_nhds
  add_mem' := by
    intro e e' h h'
    have := Tendsto.add h h'
    simp only [mem_ofPred_eq, pairL_add]
    simpa using this
  smul_mem' := by
    intro c e h
    have := Tendsto.const_smul h c
    simp only [mem_ofPred_eq, pairL_smul]
    simpa using this

theorem mem_nullSub {u : ℕ → Lp H 2 μ} {e : H} :
    e ∈ nullSub u ↔ Tendsto (fun j => pairL μ e (u j)) atTop (𝓝 0) := Iff.rfl

theorem isClosed_nullSub {u : ℕ → Lp H 2 μ} {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) : IsClosed (nullSub u : Set H) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  refine isClosed_of_closure_subset fun e he => ?_
  refine mem_nullSub.2 (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨e', he', hee'⟩ := Metric.mem_closure_iff.1 he (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (mem_nullSub.1 he') (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := norm_pairL_le (e - e') (u n)
  have h3 : pairL μ e (u n) = pairL μ (e - e') (u n) + pairL μ e' (u n) := by
    rw [← pairL_add, sub_add_cancel]
  rw [dist_zero_right] at h1 ⊢
  rw [dist_eq_norm] at hee'
  have h4 : ‖e - e'‖ * ‖u n‖ ≤ ε / (2 * (C + 1)) * (C + 1) :=
    mul_le_mul hee'.le ((hu n).trans (by linarith)) (norm_nonneg _) (by positivity)
  have h5 : ε / (2 * (C + 1)) * (C + 1) = ε / 2 := by field_simp
  rw [h3]
  linarith [norm_add_le (pairL μ (e - e') (u n)) (pairL μ e' (u n))]

/-- Pairings that tend to zero on a total set tend to zero everywhere. -/
theorem pairL_tendsto_of_total [CompleteSpace H] {u : ℕ → Lp H 2 μ} {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) {T : Set H}
    (hT : ∀ v : H, (∀ e ∈ T, (inner ℝ v e : ℝ) = 0) → v = 0)
    (h : ∀ e ∈ T, Tendsto (fun j => pairL μ e (u j)) atTop (𝓝 0)) (e : H) :
    Tendsto (fun j => pairL μ e (u j)) atTop (𝓝 0) := by
  have htop : nullSub u = ⊤ := by
    have hcl := isClosed_nullSub hu
    have : CompleteSpace (nullSub u) := hcl.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    refine hT v fun e he => ?_
    exact Submodule.inner_left_of_mem_orthogonal (mem_nullSub.2 (h e he)) hv
  exact mem_nullSub.1 (htop ▸ Submodule.mem_top)

/-- The pairings of a weakly convergent sequence of curves that converge in `L²` converge to the
pairing of the limit. -/
theorem WTo.pairL_eq [CompleteSpace H] {u : ℕ → Lp H 2 μ} {v : Lp H 2 μ} (h : WTo u v) {e : H} {c : Lp ℝ 2 μ}
    (hc : Tendsto (fun j => pairL μ e (u j)) atTop (𝓝 c)) : pairL μ e v = c :=
  (h.clm (pairL μ e)).eq_of_tendsto hc

omit [InnerProductSpace ℝ H] in
/-- The restriction of a curve to a set of times. -/
theorem norm_indicator_le {A : Set X} (hA : MeasurableSet A) (f : Lp H 2 μ) :
    ‖((Lp.memLp f).indicator hA.nullMeasurableSet).toLp (A.indicator f)‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp] with s hs
  rw [hs]
  exact norm_indicator_le_norm_self _ _

theorem inner_indicator {A : Set X} (hA : MeasurableSet A) (f g : Lp H 2 μ) :
    (inner ℝ f (((Lp.memLp g).indicator hA.nullMeasurableSet).toLp (A.indicator g)) : ℝ)
      = ∫ s in A, (inner ℝ (f s) (g s) : ℝ) ∂μ := by
  rw [L2.inner_def, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [((Lp.memLp g).indicator hA.nullMeasurableSet).coeFn_toLp] with s hs
  rw [hs]
  by_cases h : s ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_right]

/-- Integrals of the pairings over a set of times pass to the limit. -/
theorem WTo.setIntegral {u : ℕ → Lp H 2 μ} {v : Lp H 2 μ} (h : WTo u v) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C)
    {w : ℕ → Lp H 2 μ} {w0 : Lp H 2 μ} (hw : Tendsto w atTop (𝓝 w0)) {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun j => ∫ s in A, (inner ℝ (u j s) (w j s) : ℝ) ∂μ) atTop
      (𝓝 (∫ s in A, (inner ℝ (v s) (w0 s) : ℝ) ∂μ)) := by
  simp only [← inner_indicator hA]
  refine h.inner_strong hu ?_
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hw
  refine le_trans (le_of_eq ?_) (norm_indicator_le hA (w j - w0))
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [((Lp.memLp (w j)).indicator hA.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp w0).indicator hA.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp (w j - w0)).indicator hA.nullMeasurableSet).coeFn_toLp, Lp.coeFn_sub (w j) w0,
    Lp.coeFn_sub (((Lp.memLp (w j)).indicator hA.nullMeasurableSet).toLp (A.indicator (w j)))
      (((Lp.memLp w0).indicator hA.nullMeasurableSet).toLp (A.indicator w0))] with s h1 h2 h3 h4 h5
  rw [h5, Pi.sub_apply, h1, h2, h3]
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem hs, indicator_of_mem hs, h4, Pi.sub_apply]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, indicator_of_notMem hs, sub_zero]

theorem abs_setIntegral_inner_le {f g : Lp H 2 μ} {A : Set X} (hA : MeasurableSet A) :
    |∫ s in A, (inner ℝ (f s) (g s) : ℝ) ∂μ| ≤ ‖f‖ * ‖g‖ := by
  rw [← inner_indicator hA]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_indicator_le hA g) (norm_nonneg _))

end Curves

end NoFeller.Stp
