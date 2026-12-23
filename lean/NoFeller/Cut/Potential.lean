-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Similar

@[expose] public section

/-!
# An antisymmetric potential of a solenoidal field

`pot R u i j` is antisymmetric and `∑_j ∂_j (pot R u i j) = u i`. It is the truncated Newton
potential of the field plus the radial homotopy of a smooth average of the field.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

variable {R : ℝ} {I : Set ℝ} {u : Fin 3 → ℝ → E3 → ℝ}

/-- Convolution with a kernel supported in the ball of radius `R`. -/
noncomputable def cv (R : ℝ) (k : E3 → ℝ) (F : ℝ → E3 → ℝ) (t : ℝ) (x : E3) : ℝ :=
  ∫ z in closedBall 0 R, k z * F t (x - z)

theorem js_cv (hI : IsOpen I) {k : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) {F : ℝ → E3 → ℝ}
    (hF : JS I F) : JS I (cv R k F) := hF.conv hI (isCompact_closedBall 0 R) hk

theorem dd_cv (hI : IsOpen I) {k : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) {F : ℝ → E3 → ℝ}
    (hF : JS I F) {t : ℝ} (ht : t ∈ I) (i : Fin 3) (x : E3) :
    dd i (cv R k F t) x = cv R k (fun t => dd i (F t)) t x :=
  dd_conv hI (isCompact_closedBall 0 R) hk hF ht i x

theorem dt_cv (hI : IsOpen I) {k : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) {F : ℝ → E3 → ℝ}
    (hF : JS I F) {t : ℝ} (ht : t ∈ I) (x : E3) : dt (cv R k F) t x = cv R k (dt F) t x :=
  dt_conv hI (isCompact_closedBall 0 R) hk hF ht x

theorem int_cv {k : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) {F : ℝ → E3 → ℝ}
    (hF : JS I F) {t : ℝ} (ht : t ∈ I) (x : E3) :
    IntegrableOn (fun z => k z * F t (x - z)) (closedBall 0 R) :=
  hk.mul_continuousOn ((hF.slice ht).continuous.comp (by fun_prop)).continuousOn
    (isCompact_closedBall 0 R)

/-- The truncated Newton potential. -/
noncomputable def pot1 (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  cv R (dnk R i) (u j) t x - cv R (dnk R j) (u i) t x

/-- The smooth average. -/
noncomputable def avg (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i : Fin 3) : ℝ → E3 → ℝ :=
  cv R (kapI R) (u i)

/-- The integrand of the radial homotopy. -/
noncomputable def homI (g : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) (s : ℝ) : ℝ :=
  g i t (s • x) * x j - g j t (s • x) * x i

/-- The radial homotopy. -/
noncomputable def hom (g : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, s * homI g i j t x s

/-- The potential. -/
noncomputable def pot (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  pot1 R u i j t x + hom (avg R u) i j t x

theorem pot1_anti (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) :
    pot1 R u i j t x = -pot1 R u j i t x := by rw [pot1, pot1]; ring

theorem hom_anti (g : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) :
    hom g i j t x = -hom g j i t x := by
  rw [hom, hom, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp only [homI]; ring)

theorem pot_anti (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i j : Fin 3) (t : ℝ) (x : E3) :
    pot R u i j t x = -pot R u j i t x := by
  rw [pot, pot, pot1_anti, hom_anti]; ring

/-! ### Smoothness -/

theorem js_pot1 (hI : IsOpen I) (hR : 0 < R) (hu : ∀ i, JS I (u i)) (i j : Fin 3) :
    JS I (pot1 R u i j) :=
  (js_cv hI (intOn_dnk hR i) (hu j)).sub (js_cv hI (intOn_dnk hR j) (hu i))

theorem js_avg (hI : IsOpen I) (hR : 0 < R) (hu : ∀ i, JS I (u i)) (i : Fin 3) :
    JS I (avg R u i) := js_cv hI (intOn_kapI hR) (hu i)

theorem intOn_id : IntegrableOn (fun s : ℝ => s) (Icc 0 1) :=
  continuous_id.continuousOn.integrableOn_compact isCompact_Icc

variable {g : Fin 3 → ℝ → E3 → ℝ}

theorem smooth_homI (hg : ∀ i, JS I (g i)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × ℝ => homI g i j p.1.1 p.1.2 p.2)
      ((I ×ˢ univ) ×ˢ univ) := by
  have h1 : ∀ i, ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × ℝ => g i p.1.1 (p.2 • p.1.2))
      ((I ×ˢ univ) ×ˢ univ) := fun i =>
    ContDiffOn.comp (g := uncurry (g i)) (hg i)
      (f := fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2))
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))).contDiffOn
      fun _ hp => ⟨hp.1.1, mem_univ _⟩
  have h2 : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun p : (ℝ × E3) × ℝ => p.1.2 i)
      ((I ×ˢ univ) ×ˢ univ) := fun i =>
    ((smooth_coord i).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  exact ((h1 i).mul (h2 j)).sub ((h1 j).mul (h2 i))

theorem js_hom (hI : IsOpen I) (hg : ∀ i, JS I (g i)) (i j : Fin 3) : JS I (hom g i j) :=
  JS.integral hI isCompact_Icc intOn_id (smooth_homI hg i j)

theorem js_pot (hI : IsOpen I) (hR : 0 < R) (hu : ∀ i, JS I (u i)) (i j : Fin 3) :
    JS I (pot R u i j) :=
  (js_pot1 hI hR hu i j).add (js_hom hI (js_avg hI hR hu) i j)

/-! ### The divergence of the potential -/

theorem dd_homI (hg : ∀ i, JS I (g i)) {t : ℝ} (ht : t ∈ I) (i j l : Fin 3) (x : E3) (s : ℝ) :
    dd l (fun x => homI g i j t x s) x
      = s * dd l (g i t) (s • x) * x j + g i t (s • x) * (if l = j then 1 else 0)
        - (s * dd l (g j t) (s • x) * x i + g j t (s • x) * (if l = i then 1 else 0)) := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun x : E3 => g i t (s • x) := fun i =>
    ((hg i).slice ht).comp (contDiff_const_smul s)
  have h2 : dd l (fun x => homI g i j t x s) x = _ :=
    congrFun (dd_sub ((h1 i).mul (smooth_coord j)) ((h1 j).mul (smooth_coord i)) l) x
  rw [h2, dd_mul (h1 i) (smooth_coord j), dd_mul (h1 j) (smooth_coord i)]
  simp only [dd_smul, dd_coord]

theorem dd_hom (hI : IsOpen I) (hg : ∀ i, JS I (g i)) {t : ℝ} (ht : t ∈ I) (i j l : Fin 3)
    (x : E3) : dd l (hom g i j t) x = ∫ s in Icc (0 : ℝ) 1, s * dd l (fun x => homI g i j t x s) x :=
  dd_integral hI isCompact_Icc intOn_id (smooth_homI hg i j) ht l x

/-- The radial homotopy inverts the divergence on solenoidal fields. -/
theorem div_hom (hI : IsOpen I) (hg : ∀ i, JS I (g i)) {t : ℝ} (ht : t ∈ I)
    (hd : ∀ x, ∑ i, dd i (g i t) x = 0) (i : Fin 3) (x : E3) :
    ∑ j, dd j (hom g i j t) x = g i t x := by
  have hs : ∀ i, ContDiff ℝ ∞ (g i t) := fun i => (hg i).slice ht
  have c1 : ∀ i, Continuous fun s : ℝ => g i t (s • x) := fun i =>
    (hs i).continuous.comp (by fun_prop)
  have c2 : ∀ i l, Continuous fun s : ℝ => dd l (g i t) (s • x) := fun i l =>
    (smooth_dd (hs i) l).continuous.comp (by fun_prop)
  have e0 : ∀ j, dd j (hom g i j t) x = ∫ s in Icc (0 : ℝ) 1, s * (s * dd j (g i t) (s • x) * x j
      + g i t (s • x)
      - (s * dd j (g j t) (s • x) * x i + g j t (s • x) * (if j = i then 1 else 0))) := fun j => by
    rw [dd_hom hI hg ht]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [dd_homI hg ht, ite_true, mul_one]
  simp only [e0]
  rw [← integral_finsetSum _ fun j _ => ?_]
  · have e : ∀ s : ℝ, ∑ j, s * (s * dd j (g i t) (s • x) * x j
        + g i t (s • x)
        - (s * dd j (g j t) (s • x) * x i + g j t (s • x) * (if j = i then 1 else 0)))
        = 2 * s * g i t (s • x) + s ^ 2 * ∑ j, x j * dd j (g i t) (s • x) := by
      intro s
      have h1 := hd (s • x)
      have h2 : ∑ j, g j t (s • x) * (if j = i then (1 : ℝ) else 0) = g i t (s • x) := by simp
      have h3 : ∑ j, s * dd j (g j t) (s • x) * x i = 0 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, h1]; ring
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, h2, h3]
      have h4 : ∑ j, s * dd j (g i t) (s • x) * x j = s * ∑ j, x j * dd j (g i t) (s • x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4]; simp; ring
    simp only [e]
    have hder : ∀ s : ℝ, HasDerivAt (fun s => s ^ 2 * g i t (s • x))
        (2 * s * g i t (s • x) + s ^ 2 * ∑ j, x j * dd j (g i t) (s • x)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => s • x) x s := by
        simpa using (hasDerivAt_id s).smul_const x
      have h2 := ((diff_of_smooth (hs i) (s • x)).hasFDerivAt).comp_hasDerivAt s h1
      rw [fderiv_eq_sum] at h2
      have h3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact h3.mul h2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt fun s _ => hder s]
    · simp
    · refine Continuous.intervalIntegrable ?_ _ _
      have := c1 i
      have := continuous_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
        (continuous_const (y := x j)).mul (c2 i j)
      fun_prop
  · refine Continuous.integrableOn_Icc ?_
    have := c1 i; have := c1 j; have := c2 i j; have := c2 j j
    fun_prop

theorem avg_div (hI : IsOpen I) (hR : 0 < R) (hu : ∀ i, JS I (u i)) {t : ℝ} (ht : t ∈ I)
    (hd : ∀ x, ∑ i, dd i (u i t) x = 0) (x : E3) : ∑ i, dd i (avg R u i t) x = 0 := by
  have hk := intOn_kapI hR
  simp only [avg, dd_cv hI hk (hu _) ht, cv]
  rw [← integral_finsetSum _ fun i _ => int_cv hk ((hu i).dd hI i) ht x]
  simp only [← Finset.mul_sum, hd, mul_zero, integral_zero]

theorem div_pot1 (hI : IsOpen I) (hR : 0 < R) (hu : ∀ i, JS I (u i)) {t : ℝ} (ht : t ∈ I)
    (hd : ∀ x, ∑ i, dd i (u i t) x = 0) (i : Fin 3) (x : E3) :
    ∑ j, dd j (pot1 R u i j t) x = u i t x - avg R u i t x := by
  have hk := fun i => intOn_dnk hR i
  have e : ∀ j, dd j (pot1 R u i j t) x
      = cv R (dnk R i) (fun t => dd j (u j t)) t x - cv R (dnk R j) (fun t => dd j (u i t)) t x := by
    intro j
    have h1 : dd j (pot1 R u i j t) x = _ := congrFun (dd_sub ((js_cv hI (hk i) (hu j)).slice ht)
      ((js_cv hI (hk j) (hu i)).slice ht) j) x
    rw [h1, dd_cv hI (hk i) (hu j) ht, dd_cv hI (hk j) (hu i) ht]
  have z : ∑ j, cv R (dnk R i) (fun t => dd j (u j t)) t x = 0 := by
    simp only [cv]
    rw [← integral_finsetSum _ fun j _ => int_cv (hk i) ((hu j).dd hI j) ht x]
    simp only [← Finset.mul_sum, hd, mul_zero, integral_zero]
  have hF : ContDiff ℝ ∞ fun z => u i t (x - z) :=
    ((hu i).slice ht).comp (contDiff_const.sub contDiff_id)
  have p := parametrix hR hF
  simp only [dd_sub_left ((hu i).slice ht), mul_neg, integral_neg, Finset.sum_neg_distrib,
    sub_zero] at p
  simp only [e, Finset.sum_sub_distrib, z, zero_sub]
  exact p

/-- **The potential inverts the divergence.** -/
theorem div_pot (hI : IsOpen I) (hR : 0 < R) (hu : ∀ i, JS I (u i)) {t : ℝ} (ht : t ∈ I)
    (hd : ∀ x, ∑ i, dd i (u i t) x = 0) (i : Fin 3) (x : E3) :
    ∑ j, dd j (pot R u i j t) x = u i t x := by
  have ha := js_avg hI hR hu
  have e : ∀ j, dd j (pot R u i j t) x = dd j (pot1 R u i j t) x + dd j (hom (avg R u) i j t) x :=
    fun j => congrFun (dd_add ((js_pot1 hI hR hu i j).slice ht) ((js_hom hI ha i j).slice ht) j) x
  simp only [e, Finset.sum_add_distrib, div_pot1 hI hR hu ht hd,
    div_hom hI ha ht (avg_div hI hR hu ht hd)]
  ring

end NoFeller.Cut
