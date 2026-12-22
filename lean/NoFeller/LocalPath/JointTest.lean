-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Moving
public import NoFeller.LocalPath.DeRham
import Mathlib

@[expose] public section

/-!
# Tests that are jointly smooth in time and space
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A field that is jointly smooth for times in the open set `J`, with support in the compact set `K`. -/
structure JT (J : Set ℝ) (K : Set E3) (Z : ℝ × E3 → W) : Prop where
  isOpen : IsOpen J
  compact : IsCompact K
  smooth : ContDiffOn ℝ ∞ Z (J ×ˢ univ)
  zero : ∀ q ∈ J, ∀ y ∉ K, Z (q, y) = 0

theorem JT.open_prod {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) : IsOpen (J ×ˢ (univ : Set E3)) :=
  h.isOpen.prod isOpen_univ

theorem JT.contDiffAt {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y : E3) :
    ContDiffAt ℝ ∞ Z (q, y) :=
  h.smooth.contDiffAt (h.open_prod.mem_nhds ⟨hq, mem_univ _⟩)

theorem JT.diffAt {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y : E3) :
    DifferentiableAt ℝ Z (q, y) := (h.contDiffAt hq y).differentiableAt (by simp)

/-- Joint derivatives of joint tests are joint tests. -/
theorem JT.dir {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) (v : ℝ × E3) :
    JT J K fun p => fderiv ℝ Z p v where
  isOpen := h.isOpen
  compact := h.compact
  smooth := (h.smooth.fderiv_of_isOpen h.open_prod (m := ∞) (by simp)).clm_apply contDiffOn_const
  zero := fun q hq y hy => by
    have h1 : Z =ᶠ[𝓝 (q, y)] fun _ => 0 := by
      have h2 : J ×ˢ (Kᶜ : Set E3) ∈ 𝓝 (q, y) :=
        (h.isOpen.prod h.compact.isClosed.isOpen_compl).mem_nhds ⟨hq, hy⟩
      filter_upwards [h2] with p hp using h.zero p.1 hp.1 p.2 hp.2
    simp only [h1.fderiv_eq]
    simp

theorem JT.slice {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) :
    ContDiff ℝ ∞ (fun y => Z (q, y)) ∧ HasCompactSupport fun y => Z (q, y) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y => (h.contDiffAt hq y).comp y (contDiffAt_const.prodMk contDiffAt_id),
    HasCompactSupport.intro h.compact fun y hy => h.zero q hq y hy⟩

theorem JT.fderiv_slice {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y v : E3) :
    fderiv ℝ (fun x => Z (q, x)) y v = fderiv ℝ Z (q, y) (0, v) := by
  have h1 : HasFDerivAt (fun x : E3 => (q, x)) (ContinuousLinearMap.inr ℝ ℝ E3) y := hasFDerivAt_prodMk_right q y
  have h2 := (h.diffAt hq y).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun x => Z (q, x)) y = _ := h2.fderiv
  rw [h3]
  simp

theorem JT.hasDeriv {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y : E3) :
    HasDerivAt (fun q => Z (q, y)) (fderiv ℝ Z (q, y) (1, 0)) q := by
  have h1 : HasDerivAt (fun q : ℝ => (q, y)) ((1 : ℝ), (0 : E3)) q := (hasDerivAt_id q).prodMk (hasDerivAt_const q y)
  exact (h.diffAt hq y).hasFDerivAt.comp_hasDerivAt q h1

/-- Joint derivatives commute. -/
theorem JT.comm {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y : E3) (v w : ℝ × E3) :
    fderiv ℝ (fun p => fderiv ℝ Z p v) (q, y) w = fderiv ℝ (fun p => fderiv ℝ Z p w) (q, y) v := by
  have h1 : ContDiffAt ℝ 2 Z (q, y) := (h.contDiffAt hq y).of_le (by norm_cast)
  have h2 : DifferentiableAt ℝ (fderiv ℝ Z) (q, y) :=
    ((h.contDiffAt hq y).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 : ∀ v : ℝ × E3, fderiv ℝ (fun p => fderiv ℝ Z p v) (q, y) = (fderiv ℝ (fderiv ℝ Z) (q, y)).flip v := fun v => by
    have := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const v (q, y))).fderiv
    rw [this]
    refine ContinuousLinearMap.ext fun w => ?_
    simp
  rw [h3, h3]
  exact ((h1.isSymmSndFDerivAt (by simp)) v w).symm

/-- The Laplacian of the slices, as a joint test. -/
noncomputable def lapJ (Z : ℝ × E3 → W) (p : ℝ × E3) : W :=
  ∑ i : Fin 3, fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) p (0, ej i)

theorem JT.sum {ι : Type*} (s : Finset ι) {J : Set ℝ} {K : Set E3} (hJ : IsOpen J) (hK : IsCompact K) {Z : ι → ℝ × E3 → W}
    (h : ∀ i ∈ s, JT J K (Z i)) : JT J K fun p => ∑ i ∈ s, Z i p where
  isOpen := hJ
  compact := hK
  smooth := ContDiffOn.sum fun i hi => (h i hi).smooth
  zero := fun q hq y hy => Finset.sum_eq_zero fun i hi => (h i hi).zero q hq y hy

theorem JT.lapJ {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) : JT J K (lapJ Z) :=
  JT.sum _ h.isOpen h.compact fun i _ => (h.dir (0, ej i)).dir (0, ej i)

theorem JT.lapJ_slice {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y : E3) :
    lapG (fun x => Z (q, x)) y = Pth.lapJ Z (q, y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => fderiv ℝ (fun x => Z (q, x)) z (ej i)) = fun z => fderiv ℝ Z (q, z) (0, ej i) :=
    funext fun z => h.fderiv_slice hq z _
  rw [h1]
  exact (h.dir (0, ej i)).fderiv_slice hq y (ej i)

/-- The time derivative of the Laplacian. -/
theorem JT.lapJ_time {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → W} (h : JT J K Z) {q : ℝ} (hq : q ∈ J) (y : E3) :
    fderiv ℝ (Pth.lapJ Z) (q, y) (1, 0) = Pth.lapJ (fun p => fderiv ℝ Z p (1, 0)) (q, y) := by
  have h1 : ∀ i : Fin 3, DifferentiableAt ℝ (fun p => fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) p (0, ej i)) (q, y) :=
    fun i => ((h.dir (0, ej i)).dir (0, ej i)).diffAt hq y
  have h2 : fderiv ℝ (Pth.lapJ Z) (q, y) (1, 0)
      = ∑ i : Fin 3, fderiv ℝ (fun p => fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) p (0, ej i)) (q, y) (1, 0) := by
    have h3 : Pth.lapJ Z = fun p => ∑ i : Fin 3, fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) p (0, ej i) := rfl
    rw [h3, fderiv_fun_sum fun i _ => h1 i, sum_apply]
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.dir (0, ej i)).comm hq y (0, ej i) (1, 0)]
  have h4 : (fun p => fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) p (1, 0)) =ᶠ[𝓝 (q, y)]
      fun p => fderiv ℝ (fun p => fderiv ℝ Z p (1, 0)) p (0, ej i) := by
    filter_upwards [h.open_prod.mem_nhds ⟨hq, mem_univ y⟩] with p hp
    exact h.comm hp.1 p.2 _ _
  rw [h4.fderiv_eq]

/-- A joint test is a moving test. -/
theorem JT.movTest {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → V}
    (h : JT J K Z) {a b : ℝ} (hab : Icc a b ⊆ J) :
    MovTest a b K (fun q y => Z (q, y)) fun q y => fderiv ℝ Z (q, y) (1, 0) where
  compact := h.compact
  cont := by
    have h1 : ContinuousOn (fun p => fderiv ℝ Z p (1, 0)) (J ×ˢ univ) := (h.dir (1, 0)).smooth.continuousOn
    exact h1.mono (prod_mono hab le_rfl)
  slice := fun q hq => (h.slice (hab hq)).1.continuous
  deriv := fun q hq y => (h.hasDeriv (hab hq) y).hasDerivWithinAt
  zero := fun q hq y hy => h.zero q (hab hq) y hy
  zero' := fun q hq y hy => (h.dir (1, 0)).zero q (hab hq) y hy

/-- The time derivative of a joint field without divergence has no divergence. -/
theorem JT.div_time {J : Set ℝ} {K : Set E3} {Z : ℝ × E3 → E3} (h : JT J K Z)
    (hd : ∀ q ∈ J, ∀ y, div3 (fun x => Z (q, x)) y = 0) {q : ℝ} (hq : q ∈ J) (y : E3) :
    div3 (fun x => fderiv ℝ Z (q, x) (1, 0)) y = 0 := by
  have h1 : ∀ i : Fin 3, HasDerivAt (fun q => fderiv ℝ Z (q, y) (0, ej i) i)
      (fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) (q, y) (1, 0) i) q := fun i =>
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt q ((h.dir (0, ej i)).hasDeriv hq y))
  have h2 : HasDerivAt (fun q => ∑ i : Fin 3, fderiv ℝ Z (q, y) (0, ej i) i)
      (∑ i : Fin 3, fderiv ℝ (fun p => fderiv ℝ Z p (0, ej i)) (q, y) (1, 0) i) q := HasDerivAt.fun_sum fun i _ => h1 i
  have h3 : (fun q => ∑ i : Fin 3, fderiv ℝ Z (q, y) (0, ej i) i) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds hq] with q' hq'
    have := hd q' hq' y
    rw [div3] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.fderiv_slice hq' y]
  have h4 := h2.unique ((hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq h3)
  rw [div3, ← h4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.dir (1, 0)).fderiv_slice hq y, h.comm hq]

end NoFeller.Pth
