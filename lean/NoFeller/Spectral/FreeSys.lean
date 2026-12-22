-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import NavierStokesPrevalence.Analysis.HeatDrift.Abstract
import Mathlib

@[expose] public section

/-!
# An abstract free semigroup with a singular kernel

`S` is a strongly continuous semigroup of contractions on a Hilbert space `H` and `K h : T → H` is a kernel with
`‖K h‖ ≤ C h^{-1/2}` and `K (s + t) = S s ∘ K t`. In the application `S` is the free linear flow in similarity variables,
`T` the space of square integrable tensors and `K h = S h ∘ P div`.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence.HeatDrift
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

/-! ### Compact operators and strong convergence of adjoints -/

section Adjoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The adjoint of a compact operator on a Hilbert space is compact. -/
theorem isCompactOperator_adjoint {A : E →L[ℝ] E} (hA : IsCompactOperator A) : IsCompactOperator (adjoint A) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (f := (adjoint A : E →ₗ[ℝ] E)) one_pos).2 ?_
  have hAA : IsCompactOperator (A.comp (adjoint A)) := hA.comp_clm (adjoint A)
  have hK : IsCompact (closure ((A.comp (adjoint A) : E →L[ℝ] E) '' Metric.closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (A.comp (adjoint A) : E →ₗ[ℝ] E)) hAA 1
  refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have htb := (hK.totallyBounded.subset subset_closure)
  obtain ⟨s, hs, hsf, hcov⟩ := Metric.finite_approx_of_totallyBounded htb (ε ^ 2 / 2) (by positivity)
  choose! g hg using fun y (hy : y ∈ s) => hs hy
  refine ⟨(fun y => adjoint A (g y)) '' s, hsf.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨x, hx, rfl⟩)
  refine mem_iUnion₂.2 ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  obtain ⟨hgy, hgy2⟩ := hg y hy
  rw [← hgy2, Metric.mem_ball, dist_eq_norm] at hxy
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖adjoint A x - adjoint A (g y)‖ < ε
  rw [← map_sub] at hxy ⊢
  have h1 : ‖adjoint A (x - g y)‖ ^ 2 ≤ ‖(A.comp (adjoint A)) (x - g y)‖ * ‖x - g y‖ := by
    rw [← real_inner_self_eq_norm_sq, adjoint_inner_right]
    exact real_inner_le_norm _ _
  have h2 : ‖x - g y‖ ≤ 2 := by
    have a1 : ‖x‖ ≤ 1 := by simpa using hx
    have a2 : ‖g y‖ ≤ 1 := by simpa using hgy
    linarith [norm_sub_le x (g y)]
  have h3 : ‖adjoint A (x - g y)‖ ^ 2 < ε ^ 2 := by
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

/-- A compact operator turns strong convergence of adjoints on its right into convergence in norm. -/
theorem tendsto_compact_comp {ι : Type*} {l : Filter ι} {T : ι → E →L[ℝ] E} {T₀ : E →L[ℝ] E} {M : ℝ}
    (hM : ∀ᶠ j in l, ‖adjoint (T j)‖ ≤ M) (hT : ∀ y, Tendsto (fun j => adjoint (T j) y) l (𝓝 (adjoint T₀ y)))
    {A : E →L[ℝ] E} (hA : IsCompactOperator A) : Tendsto (fun j => A.comp (T j)) l (𝓝 (A.comp T₀)) := by
  have h1 := tendsto_comp_compact hM hT (isCompactOperator_adjoint hA)
  have h2 := ((adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto _).comp h1
  have e : ∀ B : E →L[ℝ] E, adjoint ((adjoint B).comp (adjoint A)) = A.comp B := fun B => by
    rw [adjoint_comp, adjoint_adjoint, adjoint_adjoint]
  simp only [Function.comp_def, e] at h2
  exact h2

end Adjoint

/-- A free semigroup with its kernel on tensors. -/
structure FreeSys (H T : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  /-- the free semigroup -/
  S : ℝ → H →L[ℝ] H
  /-- the kernel -/
  K : ℝ → T →L[ℝ] H
  /-- the constant of the kernel -/
  C : ℝ
  C_pos : 0 < C
  S_zero : S 0 = ContinuousLinearMap.id ℝ H
  S_add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)
  S_norm : ∀ s, 0 ≤ s → ‖S s‖ ≤ Real.exp (-s / 4)
  S_cont : ∀ x, ContinuousOn (fun s => S s x) (Ici 0)
  S_adj : ∀ x, ContinuousOn (fun s => adjoint (S s) x) (Ici 0)
  K_norm : ∀ h, ‖K h‖ ≤ C * h ^ (-(1 / 2) : ℝ)
  K_zero : ∀ h ≤ 0, K h = 0
  K_add : ∀ s t, 0 ≤ s → 0 < t → K (s + t) = (S s).comp (K t)

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (F : FreeSys H T)

theorem S_norm_one {s : ℝ} (hs : 0 ≤ s) : ‖F.S s‖ ≤ 1 :=
  (F.S_norm s hs).trans (Real.exp_le_one_iff.2 (by linarith))

theorem K_rpow_nonneg (h : ℝ) : 0 ≤ F.C * h ^ (-(1 / 2) : ℝ) := le_trans (norm_nonneg (F.K h)) (F.K_norm h)

/-- The kernel with a coefficient is compact at each positive lag, hence norm continuous in the lag. -/
theorem tendsto_KA {ι : Type*} {l : Filter ι} {A : ι → H →L[ℝ] T} {A₀ : H →L[ℝ] T} {h : ι → ℝ} {h₀ : ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hc : ∀ r > 0, IsCompactOperator ((F.K r).comp A₀)) (hh₀ : 0 < h₀)
    (hh : Tendsto h l (𝓝 h₀)) : Tendsto (fun j => (F.K (h j)).comp (A j)) l (𝓝 ((F.K h₀).comp A₀)) := by
  have hnear : ∀ᶠ j in l, h₀ / 2 < h j := hh.eventually_const_lt (by linarith)
  have h1 : Tendsto (fun j => (F.K (h j)).comp A₀) l (𝓝 ((F.K h₀).comp A₀)) := by
    have e : ∀ r, h₀ / 2 < r → (F.K r).comp A₀ = (F.S (r - h₀ / 2)).comp ((F.K (h₀ / 2)).comp A₀) := fun r hr => by
      rw [← ContinuousLinearMap.comp_assoc, ← F.K_add _ _ (by linarith) (by linarith), sub_add_cancel]
    rw [e h₀ (by linarith)]
    refine Tendsto.congr' (hnear.mono fun j hj => (e (h j) hj).symm) ?_
    refine tendsto_comp_compact (M := 1) (hnear.mono fun j hj => F.S_norm_one (by linarith)) (fun y => ?_)
      (hc _ (by linarith))
    refine (F.S_cont y (h₀ - h₀ / 2) (mem_Ici.2 (by linarith))).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨hh.sub_const _, ?_⟩
    filter_upwards [hnear] with j hj
    exact mem_Ici.2 (by linarith)
  have h2 : Tendsto (fun j => (F.K (h j)).comp (A j - A₀)) l (𝓝 0) := by
    have h3 : Tendsto (fun j => F.C * (h₀ / 2) ^ (-(1 / 2) : ℝ) * ‖A j - A₀‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hA).const_mul (F.C * (h₀ / 2) ^ (-(1 / 2) : ℝ))
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hnear] with j hj
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (F.K_norm _).trans (mul_le_mul_of_nonneg_left ?_ F.C_pos.le)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hj.le (by norm_num)
  have h4 := h2.add h1
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  rw [ContinuousLinearMap.comp_sub, sub_add_cancel]

/-- The same with the free semigroup on the right. -/
theorem tendsto_KA_S {ι : Type*} {l : Filter ι} {A : ι → H →L[ℝ] T} {A₀ : H →L[ℝ] T} {h : ι → ℝ} {h₀ : ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hc : ∀ r > 0, IsCompactOperator ((F.K r).comp A₀)) (hh₀ : 0 < h₀)
    (hh : Tendsto h l (𝓝 h₀)) {s : ι → ℝ} {s₀ : ℝ} (hs : ∀ᶠ j in l, 0 ≤ s j) (hs₀ : 0 ≤ s₀)
    (hss : Tendsto s l (𝓝 s₀)) :
    Tendsto (fun j => ((F.K (h j)).comp (A j)).comp (F.S (s j))) l (𝓝 (((F.K h₀).comp A₀).comp (F.S s₀))) := by
  have h1 := F.tendsto_KA hA hc hh₀ hh
  have h2 : Tendsto (fun j => ((F.K h₀).comp A₀).comp (F.S (s j))) l (𝓝 (((F.K h₀).comp A₀).comp (F.S s₀))) := by
    refine tendsto_compact_comp (M := 1) (hs.mono fun j hj => ?_) (fun y => ?_) (hc _ hh₀)
    · rw [LinearIsometryEquiv.norm_map]; exact F.S_norm_one hj
    · exact (F.S_adj y s₀ (mem_Ici.2 hs₀)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hss, hs.mono fun j hj => mem_Ici.2 hj⟩)
  have h3 : Tendsto (fun j => ((F.K (h j)).comp (A j) - (F.K h₀).comp A₀).comp (F.S (s j))) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j => ‖(F.K (h j)).comp (A j) - (F.K h₀).comp A₀‖) ?_
      (tendsto_iff_norm_sub_tendsto_zero.1 h1)
    filter_upwards [hs] with j hj
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (F.S_norm_one hj)
  have h4 := h3.add h2
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  rw [ContinuousLinearMap.sub_comp, sub_add_cancel]

/-- The kernel applied to vectors is jointly continuous. -/
theorem tendsto_K_apply {ι : Type*} {l : Filter ι} {g : ι → T} {g₀ : T} {h : ι → ℝ} {h₀ : ℝ}
    (hg : Tendsto g l (𝓝 g₀)) (hh₀ : 0 < h₀) (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun j => F.K (h j) (g j)) l (𝓝 (F.K h₀ g₀)) := by
  have hnear : ∀ᶠ j in l, h₀ / 2 < h j := hh.eventually_const_lt (by linarith)
  refine tendsto_clm_apply_of_bdd (M := F.C * (h₀ / 2) ^ (-(1 / 2) : ℝ)) ?_ ?_ hg
  · filter_upwards [hnear] with j hj
    refine (F.K_norm _).trans (mul_le_mul_of_nonneg_left ?_ F.C_pos.le)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hj.le (by norm_num)
  · have e : ∀ r, h₀ / 2 < r → F.K r g₀ = F.S (r - h₀ / 2) (F.K (h₀ / 2) g₀) := fun r hr => by
      rw [← ContinuousLinearMap.comp_apply, ← F.K_add _ _ (by linarith) (by linarith), sub_add_cancel]
    rw [e h₀ (by linarith)]
    refine Tendsto.congr' (hnear.mono fun j hj => (e (h j) hj).symm) ?_
    refine (F.S_cont _ (h₀ - h₀ / 2) (mem_Ici.2 (by linarith))).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨hh.sub_const _, ?_⟩
    filter_upwards [hnear] with j hj
    exact mem_Ici.2 (by linarith)

end FreeSys

end NoFeller.Spectral
