-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Conv
public import NoFeller.Cut.Drift

@[expose] public section

/-!
# The time derivative of the potential, tested

The truncated Newton potential of `∂_t u` is paired with `χ ∇φ`. The pairing equals the pairing of
the equation with `χ φ`, up to an error that is bounded by the `H¹` norm of `φ` on the ball.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

/-- The right side of the equation, tested with `Ψ`. -/
noncomputable def Fn (v : Fin 3 → E3 → ℝ) (p : Fin 3 → Fin 3 → E3 → ℝ) (Ψ : Fin 3 → E3 → ℝ) : ℝ :=
  (∑ i, ∫ x, v i x * lap (Ψ i) x) + ∑ i, ∑ l, ∫ x, p i l x * dd l (Ψ i) x

variable {v : Fin 3 → E3 → ℝ} {p : Fin 3 → Fin 3 → E3 → ℝ} {Ψ Ψ' : Fin 3 → E3 → ℝ}

theorem Fn_add (hv : ∀ i, Continuous (v i)) (hp : ∀ i l, Continuous (p i l)) (h : ∀ i, Cc (Ψ i))
    (h' : ∀ i, Cc (Ψ' i)) : Fn v p (fun i x => Ψ i x + Ψ' i x) = Fn v p Ψ + Fn v p Ψ' := by
  have e1 : ∀ i, ∫ x, v i x * lap (fun x => Ψ i x + Ψ' i x) x
      = (∫ x, v i x * lap (Ψ i) x) + ∫ x, v i x * lap (Ψ' i) x := fun i => by
    rw [lap_add (h i).smooth (h' i).smooth, ← integral_add (integrable_mul_cc (hv i) (h i).lap)
      (integrable_mul_cc (hv i) (h' i).lap)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e2 : ∀ i l, ∫ x, p i l x * dd l (fun x => Ψ i x + Ψ' i x) x
      = (∫ x, p i l x * dd l (Ψ i) x) + ∫ x, p i l x * dd l (Ψ' i) x := fun i l => by
    rw [dd_add (h i).smooth (h' i).smooth, ← integral_add (integrable_mul_cc (hp i l) ((h i).dd l))
      (integrable_mul_cc (hp i l) ((h' i).dd l))]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [Fn, e1, e2, Finset.sum_add_distrib]; ring

theorem Fn_neg : Fn v p (fun i x => -Ψ i x) = -Fn v p Ψ := by
  have e1 : ∀ i, lap (fun x => -Ψ i x) = fun x => -lap (Ψ i) x := fun i => by
    funext x; simp only [lap, dd_neg, Finset.sum_neg_distrib]
  simp only [Fn, e1, dd_neg, mul_neg, integral_neg, Finset.sum_neg_distrib]; ring

/-- The bounds of a test field on the ball of radius `R`. -/
structure TestB (R : ℝ) (φ : Fin 3 → E3 → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  div : ∀ x, ∑ i, dd i (φ i) x = 0
  L2 : ∀ i, eLpNorm (φ i) 2 (volume.restrict (closedBall 0 R)) ≤ ENNReal.ofReal H
  grad : ∀ i j, eLpNorm (dd j (φ i)) 2 (volume.restrict (closedBall 0 R)) ≤ ENNReal.ofReal H

/-- A product with a function that vanishes off the ball. -/
theorem eL_cut {R c H : ℝ} {m f : E3 → ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hm : Continuous m)
    (hf : Continuous f) (hoff : ∀ x, R < ‖x‖ → m x = 0) (hb : ∀ x, |m x| ≤ c)
    (h : eLpNorm f 2 (volume.restrict (closedBall 0 R)) ≤ ENNReal.ofReal H) :
    eLpNorm (fun x => m x * f x) 2 volume ≤ ENNReal.ofReal (c * H) := by
  refine eLpNorm_of_lintegral (hm.mul hf).aestronglyMeasurable (by positivity) ?_
  have e : ∫⁻ x, ‖m x * f x‖ₑ ^ 2 = ∫⁻ x in closedBall (0 : E3) R, ‖m x * f x‖ₑ ^ 2 := by
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro x hx
    by_contra h'
    refine hx ?_
    simp only
    rw [hoff x (by simpa using h')]; simp
  change ∫⁻ x, ‖m x * f x‖ₑ ^ 2 ≤ _
  rw [e]
  calc ∫⁻ x in closedBall (0 : E3) R, ‖m x * f x‖ₑ ^ 2
      ≤ ∫⁻ x in closedBall (0 : E3) R, ENNReal.ofReal (c ^ 2) * ‖f x‖ₑ ^ 2 := by
        refine lintegral_mono fun x => ?_
        rw [enorm_mul, mul_pow, ENNReal.ofReal_pow hc]
        gcongr
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hb x)
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ x in closedBall (0 : E3) R, ‖f x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (H ^ 2) := by
        gcongr; exact lintegral_sq_le hH h
    _ = ENNReal.ofReal ((c * H) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow]

/-- Linearity of the convolution in the function. -/
theorem cvs_sub {R : ℝ} {k f g : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) (hf : Continuous f)
    (hg : Continuous g) (x : E3) :
    cvs R k (fun x => f x - g x) x = cvs R k f x - cvs R k g x := by
  simp only [cvs]
  rw [← integral_sub (int_cvs hk hf x) (int_cvs hk hg x)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem cvs_add {R : ℝ} {k f g : E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R)) (hf : Continuous f)
    (hg : Continuous g) (x : E3) :
    cvs R k (fun x => f x + g x) x = cvs R k f x + cvs R k g x := by
  simp only [cvs]
  rw [← integral_add (int_cvs hk hf x) (int_cvs hk hg x)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem cvs_sum {R : ℝ} {k : E3 → ℝ} {f : Fin 3 → E3 → ℝ} (hk : IntegrableOn k (closedBall 0 R))
    (hf : ∀ j, Continuous (f j)) (x : E3) :
    cvs R k (fun x => ∑ j, f j x) x = ∑ j, cvs R k (f j) x := by
  simp only [cvs, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ => int_cvs hk (hf j) x

/-! ### The algebra of the test -/

section Algebra

variable {R T : ℝ} {φ : Fin 3 → E3 → ℝ}

/-- `χ ∂_j φ_i`. -/
noncomputable def thet (R : ℝ) (φ : Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  cutR R x * dd j (φ i) x

/-- `χ φ_i`. -/
noncomputable def Yc (R : ℝ) (φ : Fin 3 → E3 → ℝ) (i : Fin 3) (x : E3) : ℝ := cutR R x * φ i x

/-- `∂_j χ φ_i - ∂_i χ φ_j`. -/
noncomputable def kc (R : ℝ) (φ : Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  dd j (cutR R) x * φ i x - dd i (cutR R) x * φ j x

/-- `∇χ · φ`. -/
noncomputable def hc (R : ℝ) (φ : Fin 3 → E3 → ℝ) (x : E3) : ℝ := ∑ j, dd j (cutR R) x * φ j x

/-- The solenoidal test. -/
noncomputable def Ph (R T : ℝ) (φ : Fin 3 → E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  ∑ j, (dd j (cvs R (nk R T) (thet R φ j i)) x - dd j (cvs R (nk R T) (thet R φ i j)) x)

theorem cc_cutmul (hR : 0 < R) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Cc fun x => cutR R x * f x :=
  ⟨(smooth_cutR R).mul hf, compact_of_ball (R := R) fun x hx => by rw [cutR_off hR x hx, zero_mul]⟩

theorem cc_ddcutmul (hR : 0 < R) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    Cc fun x => dd j (cutR R) x * f x :=
  ⟨(smooth_dd (smooth_cutR R) j).mul hf, compact_of_ball (R := R) fun x hx => by
    rw [dd_zero_off (cutR_off hR) j x hx, zero_mul]⟩

theorem thet_off (hR : 0 < R) (i j : Fin 3) : ∀ x, R < ‖x‖ → thet R φ i j x = 0 := fun x hx => by
  rw [thet, cutR_off hR x hx, zero_mul]

theorem Yc_off (hR : 0 < R) (i : Fin 3) : ∀ x, R < ‖x‖ → Yc R φ i x = 0 := fun x hx => by
  rw [Yc, cutR_off hR x hx, zero_mul]

theorem kc_off (hR : 0 < R) (i j : Fin 3) : ∀ x, R < ‖x‖ → kc R φ i j x = 0 := fun x hx => by
  rw [kc, dd_zero_off (cutR_off hR) j x hx, dd_zero_off (cutR_off hR) i x hx]; ring

theorem kc_in (hR : 0 < R) (i j : Fin 3) : ∀ x, ‖x‖ < R / 2 → kc R φ i j x = 0 := fun x hx => by
  rw [kc, dd_zero_in (cutR_in hR) j x hx, dd_zero_in (cutR_in hR) i x hx]; ring

theorem hc_off (hR : 0 < R) : ∀ x, R < ‖x‖ → hc R φ x = 0 := fun x hx => by
  simp [hc, dd_zero_off (cutR_off hR) _ x hx]

theorem hc_in (hR : 0 < R) : ∀ x, ‖x‖ < R / 2 → hc R φ x = 0 := fun x hx => by
  simp [hc, dd_zero_in (cutR_in hR) _ x hx]

variable (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
include hφ

theorem cc_thet (hR : 0 < R) (i j : Fin 3) : Cc (thet R φ i j) := cc_cutmul hR (smooth_dd (hφ i) j)

theorem cc_Yc (hR : 0 < R) (i : Fin 3) : Cc (Yc R φ i) := cc_cutmul hR (hφ i)

theorem cc_kc (hR : 0 < R) (i j : Fin 3) : Cc (kc R φ i j) :=
  (cc_ddcutmul hR (hφ i) j).sub (cc_ddcutmul hR (hφ j) i)

theorem cc_hc (hR : 0 < R) : Cc (hc R φ) := Cc.sum _ fun j => cc_ddcutmul hR (hφ j) j

omit hφ in
theorem cc_conv (hR : 0 < R) (T : ℝ) {f : E3 → ℝ} (hf : Cc f) (hoff : ∀ x, R < ‖x‖ → f x = 0) :
    Cc (cvs R (nk R T) f) := cc_cvs (cc_nk hR T) hf.smooth hoff

theorem cc_Ph (hR : 0 < R) (T : ℝ) (i : Fin 3) : Cc (Ph R T φ i) :=
  Cc.sum _ fun j => ((cc_conv hR T (cc_thet hφ hR j i) (thet_off hR j i)).dd j).sub
    ((cc_conv hR T (cc_thet hφ hR i j) (thet_off hR i j)).dd j)

theorem div_Ph (hR : 0 < R) (T : ℝ) (x : E3) : ∑ i, dd i (Ph R T φ i) x = 0 := by
  set A : Fin 3 → Fin 3 → E3 → ℝ := fun i j => cvs R (nk R T) (thet R φ i j) with hA
  have cA : ∀ i j, ContDiff ℝ ∞ (A i j) := fun i j =>
    (cc_conv hR T (cc_thet hφ hR i j) (thet_off hR i j)).smooth
  have e : ∀ i, dd i (Ph R T φ i) x = ∑ j, (dd i (dd j (A j i)) x - dd i (dd j (A i j)) x) := by
    intro i
    have h1 : Ph R T φ i = fun x => ∑ j, (dd j (A j i) x - dd j (A i j) x) := rfl
    rw [h1, dd_sum _ fun j => (smooth_dd (cA j i) j).sub (smooth_dd (cA i j) j)]
    exact Finset.sum_congr rfl fun j _ =>
      congrFun (dd_sub (smooth_dd (cA j i) j) (smooth_dd (cA i j) j) i) x
  simp only [e, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact dd_comm (cA j i) i j x

/-- The test in terms of the cutoff. -/
theorem Ph_eq (hR : 0 < R) (T : ℝ) (hd : ∀ x, ∑ i, dd i (φ i) x = 0) (i : Fin 3) (x : E3) :
    Ph R T φ i x = -cvs R (lap (nk R T)) (Yc R φ i) x + (dd i (cvs R (nk R T) (hc R φ)) x
      + ∑ j, dd j (cvs R (nk R T) (kc R φ i j)) x) := by
  have hn := cc_nk hR T
  have hk := intOn_cc (R := R) hn
  have cY := fun i => cc_Yc hφ hR (R := R) i
  have hs : ∀ {f : E3 → ℝ}, Cc f → Continuous f := fun h => h.smooth.continuous
  have ct : ∀ i j x, thet R φ j i x - thet R φ i j x
      = (dd i (Yc R φ j) x - dd j (Yc R φ i) x) + kc R φ i j x := by
    intro i j x
    have h1 : ∀ i j, dd i (Yc R φ j) x = dd i (cutR R) x * φ j x + cutR R x * dd i (φ j) x :=
      fun i j => congrFun (dd_mul (smooth_cutR R) (hφ j) i) x
    rw [h1, h1, thet, thet, kc]; ring
  have t1 : ∀ j, dd j (cvs R (nk R T) (thet R φ j i)) x - dd j (cvs R (nk R T) (thet R φ i j)) x
      = dd i (cvs R (nk R T) (dd j (Yc R φ j))) x - cvs R (nk R T) (dd j (dd j (Yc R φ i))) x
        + dd j (cvs R (nk R T) (kc R φ i j)) x := by
    intro j
    have ci := cc_thet hφ hR (R := R)
    have ck := cc_kc hφ hR (R := R) i j
    have e1 : dd j (cvs R (nk R T) (thet R φ j i)) x - dd j (cvs R (nk R T) (thet R φ i j)) x
        = dd j (cvs R (nk R T) fun x => (dd i (Yc R φ j) x - dd j (Yc R φ i) x)
          + kc R φ i j x) x := by
      rw [← congrFun (dd_sub (smooth_cvs hk (ci j i).smooth) (smooth_cvs hk (ci i j).smooth) j) x]
      congr 1
      funext y
      rw [← cvs_sub hk (hs (ci j i)) (hs (ci i j))]
      simp only [ct]
    have e2 : (cvs R (nk R T) fun x => (dd i (Yc R φ j) x - dd j (Yc R φ i) x) + kc R φ i j x)
        = fun x => (cvs R (nk R T) (dd i (Yc R φ j)) x - cvs R (nk R T) (dd j (Yc R φ i)) x)
          + cvs R (nk R T) (kc R φ i j) x := by
      funext y
      have hcd : Continuous fun x => dd i (Yc R φ j) x - dd j (Yc R φ i) x :=
        (hs ((cY j).dd i)).sub (hs ((cY i).dd j))
      rw [cvs_add hk hcd (hs ck),
        cvs_sub hk (hs ((cY j).dd i)) (hs ((cY i).dd j))]
    have s1 := smooth_cvs hk ((cY j).dd i).smooth
    have s2 := smooth_cvs hk ((cY i).dd j).smooth
    rw [e1, e2, dd_add (s1.sub s2) (smooth_cvs hk ck.smooth), dd_sub s1 s2]
    simp only
    rw [dd_cvs hk ((cY j).dd i).smooth, dd_cvs hk ((cY i).dd j).smooth,
      dd_cvs hk ((cY j).dd j).smooth, dd_comm_fun (cY j).smooth j i]
  have t2 : ∑ j, cvs R (nk R T) (dd j (dd j (Yc R φ i))) x = cvs R (lap (nk R T)) (Yc R φ i) x := by
    rw [← lap_cvs hn (nk_off hR T) (cY i).smooth]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : dd j (cvs R (nk R T) (Yc R φ i)) = cvs R (nk R T) (dd j (Yc R φ i)) :=
      funext (dd_cvs hk (cY i).smooth j)
    rw [e1, dd_cvs hk ((cY i).dd j).smooth]
  have t3 : ∑ j, dd i (cvs R (nk R T) (dd j (Yc R φ j))) x = dd i (cvs R (nk R T) (hc R φ)) x := by
    have e1 : hc R φ = fun x => ∑ j, dd j (Yc R φ j) x := by
      funext y
      have h1 : ∀ j, dd j (Yc R φ j) y = dd j (cutR R) y * φ j y + cutR R y * dd j (φ j) y :=
        fun j => congrFun (dd_mul (smooth_cutR R) (hφ j) j) y
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, add_zero, hc]
    have e2 : cvs R (nk R T) (hc R φ) = fun x => ∑ j, cvs R (nk R T) (dd j (Yc R φ j)) x := by
      funext y; rw [e1]; exact cvs_sum hk (fun j => hs ((cY j).dd j)) y
    rw [e2, dd_sum _ fun j => smooth_cvs hk ((cY j).dd j).smooth]
  simp only [Ph, t1, Finset.sum_add_distrib, Finset.sum_sub_distrib, t2, t3]
  ring

end Algebra

/-! ### The transposition -/

/-- The pairing of the potential at a finite scale. -/
noncomputable def ST (R T : ℝ) (w φ : Fin 3 → E3 → ℝ) : ℝ :=
  -∑ i, ∑ j, ∫ x, thet R φ i j x
    * (cvs R (dd i (nk R T)) (w j) x - cvs R (dd j (nk R T)) (w i) x)

theorem ST_eq {R : ℝ} (hR : 0 < R) (T : ℝ) {w φ : Fin 3 → E3 → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : ST R T w φ = ∑ i, ∫ x, w i x * Ph R T φ i x := by
  have hn := cc_nk hR T
  have ct := cc_thet hφ hR (R := R)
  set A : Fin 3 → Fin 3 → E3 → ℝ := fun i j => cvs R (nk R T) (thet R φ i j) with hA
  have cA : ∀ i j, Cc (A i j) := fun i j => cc_conv hR T (ct i j) (thet_off hR i j)
  have hwc : ∀ i, Continuous (w i) := fun i => (hw i).continuous
  have tr : ∀ i j a b, ∫ x, thet R φ i j x * cvs R (dd a (nk R T)) (w b) x
      = -∫ y, w b y * dd a (A i j) y := fun i j a b =>
    cvs_dd_transpose hn (nk_off hR T) (nk_neg R T) (ct i j) (hw b) a
  have e1 : ∀ i j, ∫ x, thet R φ i j x
      * (cvs R (dd i (nk R T)) (w j) x - cvs R (dd j (nk R T)) (w i) x)
      = -(∫ y, w j y * dd i (A i j) y) + ∫ y, w i y * dd j (A i j) y := by
    intro i j
    have i1 : ∀ a b, Integrable fun x => thet R φ i j x * cvs R (dd a (nk R T)) (w b) x :=
      fun a b => by
        simpa only [mul_comm] using integrable_mul_cc
          (smooth_cvs (intOn_cc (hn.dd a)) (hw b)).continuous (ct i j)
    simp only [mul_sub]
    rw [integral_sub (i1 i j) (i1 j i), tr, tr]; ring
  have e2 : ∀ i, ∫ x, w i x * Ph R T φ i x
      = ∑ j, ((∫ y, w i y * dd j (A j i) y) - ∫ y, w i y * dd j (A i j) y) := by
    intro i
    have i1 : ∀ j a b, Integrable fun x => w i x * dd j (A a b) x := fun j a b =>
      integrable_mul_cc (hwc i) ((cA a b).dd j)
    have e3 : ∀ x, w i x * Ph R T φ i x
        = ∑ j, (w i x * dd j (A j i) x - w i x * dd j (A i j) x) := fun x => by
      rw [Ph, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    simp only [e3]
    rw [integral_finsetSum _ fun j _ => integrable_sub2 (i1 j j i) (i1 j i j)]
    exact Finset.sum_congr rfl fun j _ => integral_sub (i1 j j i) (i1 j i j)
  simp only [ST, e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => ∫ y, w j y * dd i (A i j) y)]
  ring

end NoFeller.Cut
