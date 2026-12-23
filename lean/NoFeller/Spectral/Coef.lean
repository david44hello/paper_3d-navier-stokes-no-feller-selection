-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Trans
import Mathlib

@[expose] public section

/-!
# Smooth coefficients and curves with spatial derivatives in `L²`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### Iterated partial derivatives -/

/-- The partial derivative named by a word. -/
noncomputable def pdw : List (Fin 3) → (Space3 → ℝ) → Space3 → ℝ
  | [], f => f
  | k :: w, f => partialDerivScalar k (pdw w f)

theorem pdw_append (w v : List (Fin 3)) (f : Space3 → ℝ) : pdw (w ++ v) f = pdw w (pdw v f) := by
  induction w with
  | nil => rfl
  | cons k w ih => simp only [List.cons_append, pdw, ih]

theorem contDiff_pdS {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) : ContDiff ℝ ∞ (partialDerivScalar k f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_pdw {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) : ContDiff ℝ ∞ (pdw w f) := by
  induction w with
  | nil => exact hf
  | cons k w ih => exact contDiff_pdS ih k

/-- Coefficients that are smooth in space, with all spatial derivatives bounded on `I` and jointly continuous. -/
structure SC (b : ℝ → Space3 → ℝ) (I : Set ℝ) : Prop where
  smooth : ∀ t ∈ I, ContDiff ℝ ∞ (b t)
  cont : ∀ w, ContinuousOn (fun q : ℝ × Space3 => pdw w (b q.1) q.2) (I ×ˢ univ)
  bdd : ∀ w, ∃ C, ∀ t ∈ I, ∀ x, |pdw w (b t) x| ≤ C

theorem SC.mono {b : ℝ → Space3 → ℝ} {I J : Set ℝ} (h : SC b I) (hJ : J ⊆ I) : SC b J :=
  ⟨fun t ht => h.smooth t (hJ ht), fun w => (h.cont w).mono (prod_mono hJ subset_rfl), fun w => by
    obtain ⟨C, hC⟩ := h.bdd w; exact ⟨C, fun t ht => hC t (hJ ht)⟩⟩

theorem SC.deriv {b : ℝ → Space3 → ℝ} {I : Set ℝ} (h : SC b I) (l : Fin 3) : SC (fun t => partialDerivScalar l (b t)) I := by
  have e : ∀ w f, pdw w (partialDerivScalar l f) = pdw (w ++ [l]) f := fun w f => by rw [pdw_append]; rfl
  refine ⟨fun t ht => contDiff_pdS (h.smooth t ht) l, fun w => ?_, fun w => ?_⟩
  · simp only [e]; exact h.cont _
  · simp only [e]; exact h.bdd _

theorem SC.isBddMeas {b : ℝ → Space3 → ℝ} {I : Set ℝ} (h : SC b I) : ∃ C, 0 < C ∧ ∀ t ∈ I, IsBddMeas (b t) C := by
  obtain ⟨C, hC⟩ := h.bdd []
  exact ⟨|C| + 1, by positivity, fun t ht => ⟨(h.smooth t ht).continuous.measurable, fun x =>
    (hC t ht x).trans ((le_abs_self C).trans (by linarith))⟩⟩

/-- Multiplication by a smooth coefficient preserves continuity in time. -/
theorem SC.continuousOn_mul {b : ℝ → Space3 → ℝ} {I : Set ℝ} (h : SC b I) {f : ℝ → L2Scalar} (hf : ContinuousOn f I) :
    ContinuousOn (fun t => mulB (b t) (f t)) I := by
  obtain ⟨C, hC, hb⟩ := h.isBddMeas
  intro t₀ ht₀
  have hmem : ∀ᶠ t in 𝓝[I] t₀, t ∈ I := self_mem_nhdsWithin
  refine tendsto_clm_apply_of_bdd (A := fun t => mulB (b t)) (v₀ := f t₀) (M := C) (hmem.mono fun t ht => norm_mulB_le (hb t ht)) ?_ (hf t₀ ht₀)
  refine tendsto_Lp_two_of_dominated (G := fun t x => b t x * f t₀ x) (G₀ := fun x => b t₀ x * f t₀ x) (g := fun x => C * ‖f t₀ x‖)
    ((Lp.memLp (f t₀)).norm.const_mul C) (hmem.mono fun t ht => mulB_ae (hb t ht) _) (mulB_ae (hb t₀ ht₀) _)
    (hmem.mono fun t ht => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hb t ht).bound x) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hb t₀ ht₀).bound x) (norm_nonneg _)
  · have h1 : ContinuousOn (fun t => b t x) I :=
      (h.cont []).comp (f := fun t : ℝ => (t, x)) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
    exact (h1 t₀ ht₀).mul tendsto_const_nhds

/-- The product rule for weak derivatives. -/
theorem IsDS.mulB {l : Fin 3} {f f' : L2Scalar} (hf : IsDS l f f') {b : Space3 → ℝ} (hb : ContDiff ℝ ∞ b) {C C' : ℝ}
    (hbC : IsBddMeas b C) (hbC' : IsBddMeas (partialDerivScalar l b) C') :
    IsDS l (mulB b f) (HeatDrift.mulB b f' + HeatDrift.mulB (partialDerivScalar l b) f) := by
  refine (weakDeriv_iff _ _ l).1 fun φ hφ => ?_
  have hf' := (weakDeriv_iff f f' l).2 hf (fun x => b x * φ x) ⟨hb.mul hφ.1, hφ.2.mul_left⟩
  have hprod : ∀ x, partialDerivScalar l (fun x => b x * φ x) x = b x * partialDerivScalar l φ x + partialDerivScalar l b x * φ x := fun x => by
    unfold partialDerivScalar
    have h1 := (hb.differentiable (by simp) x).hasFDerivAt.mul (hφ.1.differentiable (by simp) x).hasFDerivAt
    have h2 : fderiv ℝ (fun x => b x * φ x) x = b x • fderiv ℝ φ x + φ x • fderiv ℝ b x := h1.fderiv
    rw [h2]; simp [mul_comm]
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hφ' : MemLp (partialDerivScalar l φ) 2 volume := (contDiff_pdS hφ.1 l).continuous.memLp_of_hasCompactSupport (hφ.2.fderiv_apply ℝ _)
  have hi : ∀ (u : L2Scalar) {ψ : Space3 → ℝ}, MemLp ψ 2 volume → Integrable fun x => u x * ψ x := fun u ψ hψ => (Lp.memLp u).integrable_mul hψ
  have e1 : ∫ x, (HeatDrift.mulB b f' + HeatDrift.mulB (partialDerivScalar l b) f : L2Scalar) x * φ x =
      (∫ x, f' x * (b x * φ x)) + ∫ x, HeatDrift.mulB (partialDerivScalar l b) f x * φ x := by
    have h1 : ∫ x, f' x * (b x * φ x) = ∫ x, HeatDrift.mulB b f' x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [mulB_ae hbC f'] with x hx
      rw [hx]; ring
    rw [h1, ← integral_add (hi _ hφ2) (hi _ hφ2)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (HeatDrift.mulB b f') (HeatDrift.mulB (partialDerivScalar l b) f)] with x hx
    rw [hx, Pi.add_apply]; ring
  have e2 : ∫ x, f x * partialDerivScalar l (fun x => b x * φ x) x =
      (∫ x, HeatDrift.mulB b f x * partialDerivScalar l φ x) + ∫ x, HeatDrift.mulB (partialDerivScalar l b) f x * φ x := by
    rw [← integral_add (hi _ hφ') (hi _ hφ2)]
    refine integral_congr_ae ?_
    filter_upwards [mulB_ae hbC f, mulB_ae hbC' f] with x h1 h2
    rw [hprod, h1, h2]; ring
  rw [e1, hf', e2]; ring

/-- Multipliers commute with weak derivatives. -/
theorem IsDS.mult {l : Fin 3} {f f' : L2Scalar} (hf : IsDS l f f') {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) :
    IsDS l (NavierStokesPrevalence.mult m f) (NavierStokesPrevalence.mult m f') := by
  unfold IsDS at *
  filter_upwards [hf, hatL2_mult hm f, hatL2_mult hm f'] with ξ h1 h2 h3
  rw [h3, h2, h1]; ring

/-! ### Curves with spatial derivatives -/

/-- `f` is continuous on `I` with values in `H^n`. -/
def RegS : ℕ → Set ℝ → (ℝ → L2Scalar) → Prop
  | 0, I, f => ContinuousOn f I
  | n + 1, I, f => ContinuousOn f I ∧ ∀ l, ∃ f', (∀ t ∈ I, IsDS l (f t) (f' t)) ∧ RegS n I f'

theorem RegS.cont {n : ℕ} {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegS n I f) : ContinuousOn f I := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem RegS.mono_set {n : ℕ} {I J : Set ℝ} (hJ : J ⊆ I) {f : ℝ → L2Scalar} (h : RegS n I f) : RegS n J f := by
  induction n generalizing f with
  | zero => exact ContinuousOn.mono h hJ
  | succ n ih =>
    refine ⟨h.1.mono hJ, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    exact ⟨f', fun t ht => h1 t (hJ ht), ih h2⟩

theorem RegS.pred {n : ℕ} {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegS (n + 1) I f) : RegS n I f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    exact ⟨f', h1, ih h2⟩

theorem RegS.add {n : ℕ} {I : Set ℝ} {f g : ℝ → L2Scalar} (h : RegS n I f) (h' : RegS n I g) : RegS n I fun t => f t + g t := by
  induction n generalizing f g with
  | zero => exact ContinuousOn.add h h'
  | succ n ih =>
    refine ⟨h.1.add h'.1, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    obtain ⟨g', h3, h4⟩ := h'.2 l
    exact ⟨_, fun t ht => (h1 t ht).add (h3 t ht), ih h2 h4⟩

theorem RegS.smul {n : ℕ} {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegS n I f) (c : ℝ) : RegS n I fun t => c • f t := by
  induction n generalizing f with
  | zero => exact ContinuousOn.const_smul h c
  | succ n ih =>
    refine ⟨h.1.const_smul c, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    exact ⟨_, fun t ht => (h1 t ht).smul c, ih h2⟩

theorem RegS.congr {n : ℕ} {I : Set ℝ} {f g : ℝ → L2Scalar} (h : RegS n I f) (hg : ∀ t ∈ I, g t = f t) : RegS n I g := by
  cases n with
  | zero => exact ContinuousOn.congr h hg
  | succ n =>
    refine ⟨h.1.congr hg, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    exact ⟨f', fun t ht => by rw [hg t ht]; exact h1 t ht, h2⟩

theorem RegS.mult {n : ℕ} {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegS n I f) {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) :
    RegS n I fun t => NavierStokesPrevalence.mult m (f t) := by
  induction n generalizing f with
  | zero => exact (NavierStokesPrevalence.mult m).continuous.comp_continuousOn h
  | succ n ih =>
    refine ⟨(NavierStokesPrevalence.mult m).continuous.comp_continuousOn h.1, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    exact ⟨_, fun t ht => (h1 t ht).mult hm, ih h2⟩

theorem RegS.mulB {n : ℕ} {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegS n I f) {b : ℝ → Space3 → ℝ} (hb : SC b I) :
    RegS n I fun t => HeatDrift.mulB (b t) (f t) := by
  induction n generalizing f b with
  | zero => exact hb.continuousOn_mul h
  | succ n ih =>
    refine ⟨hb.continuousOn_mul h.1, fun l => ?_⟩
    obtain ⟨f', h1, h2⟩ := h.2 l
    obtain ⟨C, -, hC⟩ := hb.isBddMeas
    obtain ⟨C', -, hC'⟩ := (hb.deriv l).isBddMeas
    exact ⟨_, fun t ht => (h1 t ht).mulB (hb.smooth t ht) (hC t ht) (hC' t ht), (ih h2 hb).add (ih h.pred (hb.deriv l))⟩

/-- The same for fields and tensors. -/
def RegV (n : ℕ) (I : Set ℝ) (z : ℝ → L2Field) : Prop := ∀ i, RegS n I fun t => compL2 i (z t)

/-- Tensors with components in `C(I; H^n)`. -/
def RegT (n : ℕ) (I : Set ℝ) (g : ℝ → Ten) : Prop := ∀ j k, RegS n I fun t => g t j k

/-- Vector coefficients. -/
def SCV (V : ℝ → Space3 → Space3) (I : Set ℝ) : Prop := ∀ i, SC (fun t x => V t x i) I

theorem dk_apply {φ : Space3 → Space3} (hφ : Differentiable ℝ φ) (l i : Fin 3) (x : Space3) :
    dk l φ x i = partialDerivScalar l (fun y => φ y i) x := by
  have h1 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x (hφ x).hasFDerivAt
  have h2 : fderiv ℝ (fun y => φ y i) x = (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (fderiv ℝ φ x) := h1.fderiv
  unfold partialDerivScalar dk
  rw [h2]; rfl

theorem SCV.smooth {V : ℝ → Space3 → Space3} {I : Set ℝ} (h : SCV V I) {t : ℝ} (ht : t ∈ I) : ContDiff ℝ ∞ (V t) :=
  contDiff_euclidean.2 fun i => (h i).smooth t ht

theorem SCV.mono {V : ℝ → Space3 → Space3} {I J : Set ℝ} (h : SCV V I) (hJ : J ⊆ I) : SCV V J := fun i => (h i).mono hJ

theorem SC.congr {b b' : ℝ → Space3 → ℝ} {I : Set ℝ} (h : SC b I) (hb : ∀ t ∈ I, b' t = b t) : SC b' I :=
  ⟨fun t ht => by rw [hb t ht]; exact h.smooth t ht, fun w => (h.cont w).congr fun q hq => by simp only [hb q.1 hq.1], fun w => by
    obtain ⟨C, hC⟩ := h.bdd w; exact ⟨C, fun t ht x => by rw [hb t ht]; exact hC t ht x⟩⟩

theorem SCV.deriv {V : ℝ → Space3 → Space3} {I : Set ℝ} (h : SCV V I) (l : Fin 3) : SCV (fun t => dk l (V t)) I := fun i =>
  ((h i).deriv l).congr fun t ht => funext fun x => dk_apply ((h.smooth ht).differentiable (by simp)) l i x

theorem SCV.bdd {V : ℝ → Space3 → Space3} {I : Set ℝ} (h : SCV V I) : ∃ C, 0 < C ∧ ∀ t ∈ I, Bdd (V t) C := by
  choose C hC0 hC using fun i => (h i).isBddMeas
  refine ⟨C 0 + C 1 + C 2, by have := hC0 0; have := hC0 1; have := hC0 2; positivity, fun t ht => ⟨(h.smooth ht).continuous.measurable, fun x => ?_⟩⟩
  have h1 := fun i => (hC i t ht).bound x
  refine le_of_sq_le_sq ?_ (by have := hC0 0; have := hC0 1; have := hC0 2; positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have a := fun i => abs_le.1 (h1 i)
  have b := fun i => sq_le_sq' (a i).1 (a i).2
  nlinarith [b 0, b 1, b 2, hC0 0, hC0 1, hC0 2]

theorem fluxT_comp (V : Space3 → Space3) (u : L2Field) (j k : Fin 3) :
    fluxT V u j k = HeatDrift.mulB (fun y => V y j) (compL2 k u) + HeatDrift.mulB (fun y => V y k) (compL2 j u) := rfl

theorem RegV.flux {n : ℕ} {I : Set ℝ} {z : ℝ → L2Field} (hz : RegV n I z) {V : ℝ → Space3 → Space3} (hV : SCV V I) :
    RegT n I fun t => fluxT (V t) (z t) := fun j k => ((hz k).mulB (hV j)).add ((hz j).mulB (hV k))

theorem RegT.add {n : ℕ} {I : Set ℝ} {g g' : ℝ → Ten} (h : RegT n I g) (h' : RegT n I g') : RegT n I fun t => g t + g' t :=
  fun j k => (h j k).add (h' j k)

theorem RegT.cont {n : ℕ} {I : Set ℝ} {g : ℝ → Ten} (h : RegT n I g) : ContinuousOn g I :=
  continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => (h j k).cont

theorem regV_zero {I : Set ℝ} {z : ℝ → L2Field} (h : ContinuousOn z I) : RegV 0 I z := fun i => (compL2 i).continuous.comp_continuousOn h

end NoFeller.Spectral
