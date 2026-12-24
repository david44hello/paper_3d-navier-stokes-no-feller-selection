-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Similar
public import NoFeller.Defs.Profile

@[expose] public section

/-!
# The background and the mode as similarity solutions
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

/-- The components of the background. -/
noncomputable def Uc (Q : Profile lam) (i : Fin 3) (τ : ℝ) (y : E3) : ℝ := Q.U τ y i

/-- The components of the growing mode `e^{λτ} B`. -/
noncomputable def Bc (Q : Profile lam) (i : Fin 3) (τ : ℝ) (y : E3) : ℝ :=
  Real.exp (lam * τ) * Q.B τ y i

theorem js_Uc (Q : Profile lam) (i : Fin 3) : JS univ (Uc Q i) :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp Q.U_smooth).contDiffOn

theorem js_Bc (Q : Profile lam) (i : Fin 3) : JS univ (Bc Q i) :=
  (JS.of_time (contDiff_const.mul contDiff_id).exp.contDiffOn).mul
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp Q.B_smooth).contDiffOn

theorem slice_smooth {W : ℝ → E3 → E3} (hW : ContDiff ℝ ∞ (uncurry W)) (τ : ℝ) :
    ContDiff ℝ ∞ (W τ) := hW.comp (contDiff_const.prodMk contDiff_id)

/-- A field with given components. -/
noncomputable def vec (Φ : Fin 3 → E3 → ℝ) (x : E3) : E3 := WithLp.toLp 2 fun i => Φ i x

theorem vec_apply (Φ : Fin 3 → E3 → ℝ) (x : E3) (i : Fin 3) : vec Φ x i = Φ i x := rfl

theorem smooth_vec {Φ : Fin 3 → E3 → ℝ} (h : ∀ i, ContDiff ℝ ∞ (Φ i)) : ContDiff ℝ ∞ (vec Φ) :=
  contDiffOn_univ.1 (smooth_toLp fun i => (h i).contDiffOn)

theorem compact_vec {Φ : Fin 3 → E3 → ℝ} (h : ∀ i, Cc (Φ i)) : HasCompactSupport (vec Φ) := by
  have h1 : IsCompact (⋃ i, tsupport (Φ i)) := isCompact_iUnion fun i => (h i).compact
  refine HasCompactSupport.intro h1 fun x hx => ?_
  ext i
  rw [vec_apply]
  exact image_eq_zero_of_notMem_tsupport fun h' => hx (mem_iUnion.2 ⟨i, h'⟩)

theorem isSolTest_vec {Φ : Fin 3 → E3 → ℝ} (h : ∀ i, Cc (Φ i))
    (hd : ∀ x, ∑ i, dd i (Φ i) x = 0) : Dom.space.IsSolTest (vec Φ) :=
  ⟨⟨smooth_vec fun i => (h i).smooth, fun _ => compact_vec h, fun h' => absurd rfl h'⟩,
    fun x => by rw [div3_eq (smooth_vec fun i => (h i).smooth)]; exact hd x⟩

theorem fderiv_vec {W : E3 → E3} (hW : ContDiff ℝ ∞ W) (x w : E3) (i : Fin 3) :
    fderiv ℝ W x w i = ∑ j, w j * dd j (fun y => W y i) x := by
  rw [fderiv_apply_coord (diff_of_smooth hW x), fderiv_eq_sum]

theorem integral_sum {ι : Type*} (S : Finset ι) {f : ι → E3 → ℝ} (h : ∀ i, Integrable (f i)) :
    ∫ x, ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x, f i x := integral_finsetSum _ fun i _ => h i

/-- Integration by parts for the dilation. -/
theorem ibp_dil {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Cc g) :
    ∫ y, (∑ j, y j * dd j f y) * g y
      = -(∫ y, f y * ∑ j, y j * dd j g y) - 3 * ∫ y, f y * g y := by
  have e1 : ∀ j, ∫ y, dd j f y * (y j * g y)
      = -(∫ y, f y * (y j * dd j g y)) - ∫ y, f y * g y := fun j => by
    have hm : Cc fun y : E3 => y j * g y := Cc.mul_left (smooth_coord j) hg
    have e2 := ibp hf hm j
    rw [dd_mul (smooth_coord j) hg.smooth] at e2
    simp only [dd_coord, ite_true, one_mul, mul_add] at e2
    rw [integral_add (integrable_mul_cc hf.continuous hg)
      (integrable_mul_cc hf.continuous (Cc.mul_left (smooth_coord j) (hg.dd j)))] at e2
    linarith
  have e3 : ∀ y : E3, (∑ j, y j * dd j f y) * g y
      = ∑ j, dd j f y * (y j * g y) := fun y => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e3, Finset.mul_sum]
  rw [integral_sum _ fun j => integrable_mul_cc (smooth_dd hf j).continuous
    (Cc.mul_left (smooth_coord j) hg), integral_sum _ fun j => integrable_mul_cc
    hf.continuous (Cc.mul_left (smooth_coord j) (hg.dd j))]
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp

/-- The background is a similarity solution. -/
theorem simSol_U (Q : Profile lam) : SimSol (Uc Q) fun i l τ y => Uc Q i τ y * Uc Q l τ y where
  smooth := js_Uc Q
  psmooth i l := (js_Uc Q i).mul (js_Uc Q l)
  div τ x := by
    have := Q.U_div τ x
    rwa [div3_eq (slice_smooth Q.U_smooth τ)] at this
  eq τ Φ hΦ hd := by
    have h := Q.U_equation τ (vec Φ) (isSolTest_vec hΦ hd)
    have hU := slice_smooth Q.U_smooth τ
    have hs : ∀ i, ContDiff ℝ ∞ (Uc Q i τ) := fun i => (js_Uc Q i).slice (mem_univ τ)
    have hdt : ∀ i, Continuous (dt (Uc Q i) τ) := fun i =>
      (((js_Uc Q i).dt isOpen_univ).slice (mem_univ τ)).continuous
    have hv := smooth_vec fun i => (hΦ i).smooth
    have e1 : ∀ y, inner ℝ (deriv (fun r => Q.U r y) τ - lap3 (Q.U τ) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (Q.U τ) y y + Q.U τ y)) (vec Φ y)
        = ∑ i, ((dt (Uc Q i) τ y * Φ i y - lap (Uc Q i τ) y * Φ i y)
          - 2⁻¹ * ((∑ j, y j * dd j (Uc Q i τ) y) * Φ i y) - 2⁻¹ * (Uc Q i τ y * Φ i y)) := by
      intro y
      have hd1 : DifferentiableAt ℝ (fun r => Q.U r y) τ :=
        (diff_of_smooth (Q.U_smooth.comp (contDiff_id.prodMk contDiff_const))) τ
      rw [inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (deriv (fun r => Q.U r y) τ) i = dt (Uc Q i) τ y :=
        (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
          hd1.hasDerivAt).deriv).symm
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h1, lap3_apply hU,
        fderiv_vec hU, vec_apply]
      change _ = (dt (Uc Q i) τ y * Φ i y - lap (Uc Q i τ) y * Φ i y)
        - 2⁻¹ * ((∑ j, y j * dd j (Uc Q i τ) y) * Φ i y) - 2⁻¹ * (Uc Q i τ y * Φ i y)
      rw [show (fun y => Q.U τ y i) = Uc Q i τ from rfl, show Q.U τ y i = Uc Q i τ y from rfl]
      ring
    have e2 : ∀ y, inner ℝ (Q.U τ y) (fderiv ℝ (vec Φ) y (Q.U τ y))
        = ∑ i, ∑ l, Uc Q i τ y * Uc Q l τ y * dd l (Φ i) y := by
      intro y
      rw [inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_vec hv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [vec_apply, Uc]; ring
    simp only [e1, e2] at h
    have i0 : ∀ i, Integrable fun y => dt (Uc Q i) τ y * Φ i y := fun i =>
      integrable_mul_cc (hdt i) (hΦ i)
    have i1 : ∀ i, Integrable fun y => lap (Uc Q i τ) y * Φ i y := fun i =>
      integrable_mul_cc (smooth_lap (hs i)).continuous (hΦ i)
    have i2 : ∀ i, Integrable fun y => (∑ j, y j * dd j (Uc Q i τ) y) * Φ i y := fun i => by
      refine integrable_mul_cc ?_ (hΦ i)
      exact continuous_finsetSum _ fun j _ =>
        (smooth_coord j).continuous.mul (smooth_dd (hs i) j).continuous
    have i3 : ∀ i, Integrable fun y => Uc Q i τ y * Φ i y := fun i =>
      integrable_mul_cc (hs i).continuous (hΦ i)
    have i4 : ∀ i l, Integrable fun y => Uc Q i τ y * Uc Q l τ y * dd l (Φ i) y := fun i l =>
      integrable_mul_cc ((hs i).continuous.mul (hs l).continuous) ((hΦ i).dd l)
    have i5 : ∀ i, Integrable fun y => dt (Uc Q i) τ y * Φ i y - lap (Uc Q i τ) y * Φ i y := fun i =>
      integrable_sub2 (i0 i) (i1 i)
    have e3 : ∀ i, ∫ y, ((dt (Uc Q i) τ y * Φ i y - lap (Uc Q i τ) y * Φ i y)
          - 2⁻¹ * ((∑ j, y j * dd j (Uc Q i τ) y) * Φ i y) - 2⁻¹ * (Uc Q i τ y * Φ i y))
        = (∫ y, dt (Uc Q i) τ y * Φ i y)
          - ∫ y, Uc Q i τ y * (lap (Φ i) y - 2⁻¹ * ∑ j, y j * dd j (Φ i) y - Φ i y) := by
      intro i
      rw [int_sub3 _ _ (i5 i) (i2 i) (i3 i), ibp_dil (hs i) (hΦ i)]
      have a1 : ∫ y, (dt (Uc Q i) τ y * Φ i y - lap (Uc Q i τ) y * Φ i y)
          = (∫ y, dt (Uc Q i) τ y * Φ i y) - ∫ y, Uc Q i τ y * lap (Φ i) y := by
        rw [ibp_lap (hs i) (hΦ i), ← integral_sub (i0 i) (i1 i)]
      have a2 := int_sub3 2⁻¹ 1 (integrable_mul_cc (hs i).continuous (hΦ i).lap)
        (integrable_mul_cc (hs i).continuous (Cc.sum Finset.univ fun j =>
          Cc.mul_left (smooth_coord j) ((hΦ i).dd j))) (i3 i)
      have a3 : ∫ y, Uc Q i τ y * (lap (Φ i) y - 2⁻¹ * ∑ j, y j * dd j (Φ i) y - Φ i y)
          = ∫ y, (Uc Q i τ y * lap (Φ i) y - 2⁻¹ * (Uc Q i τ y * ∑ j, y j * dd j (Φ i) y)
            - 1 * (Uc Q i τ y * Φ i y)) :=
        integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [a1, a3, a2]
      ring
    rw [integral_sum _ fun i => integrable_sub3 _ _ (i5 i) (i2 i) (i3 i),
      integral_sum _ fun i => integrable_finsetSum _ fun l _ => i4 i l] at h
    simp only [e3, integral_sum _ (i4 _), Finset.sum_sub_distrib] at h
    linarith

/-- The flux of the linearized equation. -/
noncomputable def Lc (Q : Profile lam) (i l : Fin 3) (τ : ℝ) (y : E3) : ℝ :=
  Uc Q i τ y * Bc Q l τ y + Bc Q i τ y * Uc Q l τ y

theorem js_Lc (Q : Profile lam) (i l : Fin 3) : JS univ (Lc Q i l) :=
  ((js_Uc Q i).mul (js_Bc Q l)).add ((js_Bc Q i).mul (js_Uc Q l))

/-- The integrand of the linearized equation. -/
noncomputable def Gc (Q : Profile lam) (Φ : Fin 3 → E3 → ℝ) (τ : ℝ) (y : E3) : ℝ :=
  (∑ i, Bc Q i τ y * (lap (Φ i) y - 2⁻¹ * ∑ j, y j * dd j (Φ i) y - Φ i y))
    + ∑ i, ∑ l, Lc Q i l τ y * dd l (Φ i) y

theorem cc_dil {f : E3 → ℝ} (hf : Cc f) :
    Cc fun y => lap f y - 2⁻¹ * ∑ j, y j * dd j f y - f y :=
  (hf.lap.sub ((Cc.sum Finset.univ fun j =>
    Cc.mul_left (smooth_coord j) (hf.dd j)).const_mul _)).sub hf

theorem js_Gc (Q : Profile lam) {Φ : Fin 3 → E3 → ℝ} (hΦ : ∀ i, Cc (Φ i)) :
    JS univ (Gc Q Φ) :=
  (JS.sum _ fun i => (js_Bc Q i).mul (JS.of_space (cc_dil (hΦ i)).smooth)).add
    (JS.sum _ fun i => JS.sum _ fun l => (js_Lc Q i l).mul (JS.of_space ((hΦ i).dd l).smooth))

theorem exists_common_compact {Φ : Fin 3 → E3 → ℝ} (hΦ : ∀ i, Cc (Φ i)) :
    ∃ K : Set E3, IsCompact K ∧ ∀ x ∉ K, ∀ i, x ∉ tsupport (Φ i) :=
  ⟨⋃ i, tsupport (Φ i), isCompact_iUnion fun i => (hΦ i).compact,
    fun _ hx i h => hx (mem_iUnion.2 ⟨i, h⟩)⟩

/-- The growing mode is a similarity solution of the linearized equation. -/
theorem simSol_B (Q : Profile lam) : SimSol (Bc Q) (Lc Q) where
  smooth := js_Bc Q
  psmooth := js_Lc Q
  div τ x := by
    have h := Q.B_div τ x
    have hB := slice_smooth Q.B_smooth τ
    rw [div3_eq hB] at h
    have e : ∀ i, dd i (Bc Q i τ) x = Real.exp (lam * τ) * dd i (fun y => Q.B τ y i) x := fun i =>
      congrFun (dd_const_mul (smooth_comp hB i) (Real.exp (lam * τ)) i) x
    simp only [e, ← Finset.mul_sum, h, mul_zero]
  eq τ Φ hΦ hd := by
    choose f0 hf0 using Q.B_mem
    set f : ℝ → Dom.space.H := fun τ => Real.exp (lam * τ) • f0 τ with hf
    have hfae : ∀ τ, (f τ).1 =ᵐ[volume] fun y => Real.exp (lam * τ) • Q.B τ y := fun τ => by
      have h1 : (f τ).1 = Real.exp (lam * τ) • (f0 τ).1 := rfl
      rw [h1]
      filter_upwards [Lp.coeFn_smul (Real.exp (lam * τ)) (f0 τ).1, hf0 τ] with y hy1 hy2
      rw [hy1, Pi.smul_apply, hy2]
    have hcomp : ∀ τ, ∀ᵐ y : E3, ∀ i, (f τ).1 y i = Bc Q i τ y := fun τ => by
      filter_upwards [hfae τ] with y hy i
      rw [hy]; rfl
    have hsol := Q.B_equation f hfae (τ - 1) (τ + 1) (by linarith)
    have hφ := isSolTest_vec hΦ hd
    have hv := smooth_vec fun i => (hΦ i).smooth
    obtain ⟨K, hK, hKs⟩ := exists_common_compact hΦ
    have hpair : ∀ r, Dom.space.pair (f r) (vec Φ) = ∫ y, ∑ i, Bc Q i r y * Φ i y := fun r => by
      refine integral_congr_ae ?_
      filter_upwards [hcomp r] with y hy
      rw [inner_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hy i, vec_apply]
    have hint : ∀ r, ∫ y, (inner ℝ ((f r).1 y) (lap3 (vec Φ) y - (2⁻¹ : ℝ) • fderiv ℝ (vec Φ) y y
          - vec Φ y) + inner ℝ (Q.U r y) (fderiv ℝ (vec Φ) y ((f r).1 y))
          + inner ℝ ((f r).1 y) (fderiv ℝ (vec Φ) y (Q.U r y))) = ∫ y, Gc Q Φ r y := fun r => by
      refine integral_congr_ae ?_
      filter_upwards [hcomp r] with y hy
      simp only [inner_eq_sum, fderiv_vec hv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        lap3_apply hv, hy, vec_apply, Gc]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Lc, show Q.U r y i = Uc Q i r y from rfl, show Q.U r y l = Uc Q l r y from rfl]
      ring
    have jP : JS univ fun r y => ∑ i, Bc Q i r y * Φ i y :=
      JS.sum _ fun i => (js_Bc Q i).mul (JS.of_space (hΦ i).smooth)
    have hP0 : ∀ r ∈ (univ : Set ℝ), ∀ x ∉ K, ∑ i, Bc Q i r x * Φ i x = 0 := fun r _ x hx =>
      Finset.sum_eq_zero fun i _ => by
        rw [image_eq_zero_of_notMem_tsupport (hKs x hx i), mul_zero]
    have hG0 : ∀ r ∈ (univ : Set ℝ), ∀ x ∉ K, Gc Q Φ r x = 0 := fun r _ x hx => by
      have h0 : ∀ i, Φ i x = 0 := fun i => image_eq_zero_of_notMem_tsupport (hKs x hx i)
      have h1 : ∀ i, lap (Φ i) x = 0 := fun i => lap_eq_zero (hKs x hx i)
      have h2 : ∀ i l, dd l (Φ i) x = 0 := fun i l => dd_eq_zero (hKs x hx i) l
      simp [Gc, h0, h1, h2]
    have d1 := jP.hasDerivAt_integral isOpen_univ hK hP0 (mem_univ τ)
    have cG : Continuous fun r => ∫ y, Gc Q Φ r y :=
      continuousOn_univ.1 ((js_Gc Q hΦ).continuousOn_integral isOpen_univ hK hG0)
    have d2 : HasDerivAt (fun r => ∫ y, ∑ i, Bc Q i r y * Φ i y) (∫ y, Gc Q Φ τ y) τ := by
      have h1 := (cG.integral_hasStrictDerivAt (τ - 1) τ).hasDerivAt.const_add
        (∫ y, ∑ i, Bc Q i (τ - 1) y * Φ i y)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show τ - 1 < τ by linarith) (show τ < τ + 1 by linarith)]
        with r hr
      have h2 := hsol.equation (vec Φ) hφ r hr
      rw [hpair, hpair] at h2
      rw [h2]
      congr 1
      exact intervalIntegral.integral_congr fun s _ => hint s
    have key := d1.unique d2
    have e1 : ∀ y, dt (fun r y => ∑ i, Bc Q i r y * Φ i y) τ y = ∑ i, dt (Bc Q i) τ y * Φ i y :=
      fun y => (HasDerivAt.fun_sum fun i _ =>
        ((js_Bc Q i).hasDerivAt isOpen_univ (mem_univ τ) y).mul_const (Φ i y)).deriv
    have hs : ∀ i, Continuous (Bc Q i τ) := fun i => ((js_Bc Q i).slice (mem_univ τ)).continuous
    have hdt : ∀ i, Continuous (dt (Bc Q i) τ) := fun i =>
      (((js_Bc Q i).dt isOpen_univ).slice (mem_univ τ)).continuous
    have hL : ∀ i l, Continuous (Lc Q i l τ) := fun i l =>
      ((js_Lc Q i l).slice (mem_univ τ)).continuous
    have j1 : ∀ i, Integrable fun y => Bc Q i τ y
        * (lap (Φ i) y - 2⁻¹ * ∑ j, y j * dd j (Φ i) y - Φ i y) := fun i =>
      integrable_mul_cc (hs i) (cc_dil (hΦ i))
    have j2 : ∀ i l, Integrable fun y => Lc Q i l τ y * dd l (Φ i) y := fun i l =>
      integrable_mul_cc (hL i l) ((hΦ i).dd l)
    simp only [e1] at key
    rw [integral_sum _ fun i => integrable_mul_cc (hdt i) (hΦ i)] at key
    rw [key]
    have e2 : ∫ y, Gc Q Φ τ y = (∫ y, ∑ i, Bc Q i τ y
        * (lap (Φ i) y - 2⁻¹ * ∑ j, y j * dd j (Φ i) y - Φ i y))
        + ∫ y, ∑ i, ∑ l, Lc Q i l τ y * dd l (Φ i) y :=
      integral_add (integrable_finsetSum _ fun i _ => j1 i)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => j2 i l)
    rw [e2, integral_sum _ j1, integral_sum _ fun i => integrable_finsetSum _ fun l _ => j2 i l]
    simp only [integral_sum _ (j2 _)]

end NoFeller.Cut
