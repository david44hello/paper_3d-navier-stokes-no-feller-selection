-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Chart

@[expose] public section

/-!
# Calculus of the mixed partial derivatives at positive ages
-/

namespace NoFeller

open Set Filter
open scoped ContDiff Topology

/-- Smooth at positive ages. -/
abbrev Sm (f : Pt → ℝ) : Prop := ContDiffOn ℝ ∞ f ages

theorem isOpen_ages : IsOpen ages :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

theorem Sm.diffAt {f : Pt → ℝ} (hf : Sm f) {x : Pt} (hx : x ∈ ages) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (isOpen_ages.mem_nhds hx)).differentiableAt (by simp)

theorem Sm.pd {f : Pt → ℝ} (hf : Sm f) (i : Fin 3) : Sm (pd i f) := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ f) ages :=
    hf.fderiv_of_isOpen isOpen_ages (by simp)
  exact h.clm_apply contDiffOn_const

theorem Sm.pds {f : Pt → ℝ} (hf : Sm f) : ∀ w : List (Fin 3), Sm (pds w f)
  | [] => hf
  | i :: w => (Sm.pds hf w).pd i

theorem sm_eta : Sm fun x => x.2.1 := (contDiff_fst.comp contDiff_snd).contDiffOn
theorem sm_age : Sm fun x => x.2.2 := (contDiff_snd.comp contDiff_snd).contDiffOn

theorem pd_congr {f g : Pt → ℝ} (h : ∀ x ∈ ages, f x = g x) (i : Fin 3) :
    ∀ x ∈ ages, pd i f x = pd i g x := by
  intro x hx
  have : f =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ages.mem_nhds hx] with y hy using h y hy
  simp only [pd, this.fderiv_eq]

theorem pds_congr {f g : Pt → ℝ} (h : ∀ x ∈ ages, f x = g x) :
    ∀ (w : List (Fin 3)), ∀ x ∈ ages, pds w f x = pds w g x
  | [] => h
  | i :: w => pd_congr (pds_congr h w) i

theorem pds_append (w w' : List (Fin 3)) (f : Pt → ℝ) : pds (w ++ w') f = pds w (pds w' f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, pds, ih]

theorem pds_concat (w : List (Fin 3)) (i : Fin 3) (f : Pt → ℝ) :
    pds (w ++ [i]) f = pds w (pd i f) := pds_append w [i] f

theorem pd_add {f g : Pt → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp only [pd]
  rw [fderiv_fun_add (hf.diffAt hx) (hg.diffAt hx)]; rfl

theorem pd_const_mul {f : Pt → ℝ} (hf : Sm f) (a : ℝ) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (fun y => a * f y) x = a * pd i f x := by
  simp only [pd]
  rw [fderiv_const_mul (hf.diffAt hx)]; rfl

theorem pd_mul {f g : Pt → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  simp only [pd]
  rw [fderiv_fun_mul (hf.diffAt hx) (hg.diffAt hx)]
  simp [mul_comm, add_comm]

theorem pd_eta (i : Fin 3) (x : Pt) : pd i (fun y => y.2.1) x = if i = 1 then 1 else 0 := by
  have h : HasFDerivAt (fun y : Pt => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [pd, h.fderiv]
  fin_cases i <;> simp [dir]

theorem pd_age (i : Fin 3) (x : Pt) : pd i (fun y => y.2.2) x = if i = 2 then 1 else 0 := by
  have h : HasFDerivAt (fun y : Pt => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [pd, h.fderiv]
  fin_cases i <;> simp [dir]

theorem pds_add {f g : Pt → ℝ} (hf : Sm f) (hg : Sm g) :
    ∀ (w : List (Fin 3)), ∀ x ∈ ages, pds w (fun y => f y + g y) x = pds w f x + pds w g x
  | [] => fun _ _ => rfl
  | i :: w => fun x hx => by
    simp only [pds]
    rw [pd_congr (pds_add hf hg w) i x hx, pd_add (hf.pds w) (hg.pds w) i hx]

theorem pds_const_mul {f : Pt → ℝ} (hf : Sm f) (a : ℝ) :
    ∀ (w : List (Fin 3)), ∀ x ∈ ages, pds w (fun y => a * f y) x = a * pds w f x
  | [] => fun _ _ => rfl
  | i :: w => fun x hx => by
    simp only [pds]
    rw [pd_congr (pds_const_mul hf a w) i x hx, pd_const_mul (hf.pds w) a i hx]

/-- A function that does not depend on `q` has no `q` derivative, in any order. -/
theorem pd_shift {f : Pt → ℝ} {a : ℝ} (h : ∀ x : Pt, f (x.1 + a, x.2) = f x) (i : Fin 3) (x : Pt) :
    pd i f (x.1 + a, x.2) = pd i f x := by
  have e : (fun y : Pt => f (y + (a, 0, 0))) = f := by
    funext y
    have e0 : y + (a, 0, 0) = (y.1 + a, y.2) := by ext <;> simp
    rw [e0, h y]
  have : fderiv ℝ f (x + (a, 0, 0)) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right (f := f) (x := x) (a, 0, 0), e]
  have e2 : ((x.1 + a, x.2) : Pt) = x + (a, 0, 0) := by ext <;> simp
  rw [pd, pd, e2, this]

/-- The derivatives of a function that is periodic at positive ages are periodic there. -/
theorem pds_shift_ages {f : Pt → ℝ} {a : ℝ} (h : ∀ x ∈ ages, f (x.1 + a, x.2) = f x) :
    ∀ (w : List (Fin 3)), ∀ x ∈ ages, pds w f (x.1 + a, x.2) = pds w f x
  | [] => h
  | i :: w => by
    intro x hx
    have e : ∀ y ∈ ages, (fun z : Pt => pds w f (z + (a, 0, 0))) y = pds w f y := fun y hy => by
      have e0 : y + (a, 0, 0) = (y.1 + a, y.2) := by ext <;> simp
      simp only [e0]; exact pds_shift_ages h w y hy
    have e2 : ((x.1 + a, x.2) : Pt) = x + (a, 0, 0) := by ext <;> simp
    rw [pds, ← pd_congr e i x hx, pd, pd, e2, fderiv_comp_add_right]

theorem pds_shift {f : Pt → ℝ} {a : ℝ} (h : ∀ x : Pt, f (x.1 + a, x.2) = f x) :
    ∀ (w : List (Fin 3)) (x : Pt), pds w f (x.1 + a, x.2) = pds w f x
  | [] => h
  | i :: w => pd_shift (pds_shift h w) i

theorem pds_eq_zero {f : Pt → ℝ} (h : ∀ (a : ℝ) (x : Pt), f (x.1 + a, x.2) = f x) :
    ∀ w : List (Fin 3), 0 ∈ w → ∀ x, pds w f x = 0 := by
  have key : ∀ g : Pt → ℝ, (∀ (a : ℝ) (x : Pt), g (x.1 + a, x.2) = g x) → ∀ x, pd 0 g x = 0 := by
    intro g hg x
    by_cases hd : DifferentiableAt ℝ g x
    · have h1 := hd.hasFDerivAt.hasLineDerivAt (dir 0)
      have h2 : HasLineDerivAt ℝ g 0 x (dir 0) := by
        have : (fun t : ℝ => g (x + t • dir 0)) = fun _ => g x := by
          funext t
          rw [← hg t x]; congr 1; ext <;> simp [dir]
        simpa [HasLineDerivAt, this] using hasDerivAt_const (0 : ℝ) (g x)
      exact h1.unique h2
    · simp [pd, fderiv_zero_of_not_differentiableAt hd]
  intro w
  induction w with
  | nil => simp
  | cons i w ih =>
    intro hw x
    by_cases h0 : 0 ∈ w
    · have : pds w f = fun _ => 0 := funext (ih h0)
      simp [pds, this, pd]
    · have hi : i = 0 := by
        rcases List.mem_cons.1 hw with h' | h'
        · exact h'.symm
        · exact absurd h' h0
      subst hi
      exact key _ (fun a x => pds_shift (h a) w x) x

end NoFeller
