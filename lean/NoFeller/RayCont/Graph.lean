-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Pair

@[expose] public section

/-!
# Weak derivatives in the chart are weak derivatives in space
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε P : ℝ} {Φ : ℝ → E3 → E3}

/-! ### The two derivatives -/

/-- The unit vectors of space. -/
noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem slice_smooth (hΦ : IsPhysTest P Φ) (τ : ℝ) : ContDiff ℝ ∞ (Φ τ) :=
  hΦ.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem slice_fderiv (hΦ : IsPhysTest P Φ) (τ : ℝ) (y v : E3) :
    fderiv ℝ (Φ τ) y v = fderiv ℝ (Function.uncurry Φ) (τ, y) (0, v) := by
  have h1 : HasFDerivAt (Function.uncurry Φ) (fderiv ℝ (Function.uncurry Φ) (τ, y)) (τ, y) :=
    (hΦ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 := h1.comp y ((hasFDerivAt_const τ y).prodMk (hasFDerivAt_id y))
  rw [show Φ τ = Function.uncurry Φ ∘ fun y => (τ, y) from rfl, h2.fderiv]
  rfl

theorem nice_fderiv (hΦ : OffAxis P Φ) (v : E3) : Nice P fun τ y => fderiv ℝ (Φ τ) y v := by
  obtain ⟨R, hR⟩ := hΦ.test.support
  obtain ⟨r, hr, h1⟩ := hΦ.off
  have zero : ∀ τ y, (∀ᶠ z in 𝓝 y, Φ τ z = 0) → fderiv ℝ (Φ τ) y v = 0 := fun τ y h => by
    have : Φ τ =ᶠ[𝓝 y] fun _ => 0 := h
    rw [this.fderiv_eq]; simp
  refine ⟨?_, fun τ => ?_, ⟨R, fun τ y hne => ?_⟩, ⟨r, hr, fun τ y hne => ?_⟩⟩
  · have : (Function.uncurry fun τ y => fderiv ℝ (Φ τ) y v)
        = fun z => fderiv ℝ (Function.uncurry Φ) z (0, v) := by
      funext z; exact slice_fderiv hΦ.test z.1 z.2 v
    rw [this]
    exact (hΦ.test.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  · funext y; simp only [hΦ.test.periodic τ]
  · by_contra hc
    push Not at hc
    refine hne (zero τ y ?_)
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hc] with z hz
    by_contra h0
    exact absurd (hR τ z h0) (not_le.2 hz)
  · by_contra hc
    push Not at hc
    refine hne (zero τ y ?_)
    filter_upwards [continuous_cylRad.continuousAt.eventually_lt_const hc] with z hz
    by_contra h0
    exact absurd (h1 τ z h0) (not_le.2 hz)

theorem offAxis_coord (hΦ : OffAxis P Φ) (i : Fin 3) : OffAxis P fun τ y => y i • Φ τ y := by
  obtain ⟨R, hR⟩ := hΦ.test.support
  obtain ⟨r, hr, h1⟩ := hΦ.off
  refine ⟨⟨?_, fun τ => ?_, R, fun τ y hne => hR τ y (right_ne_zero_of_smul hne)⟩,
    r, hr, fun τ y hne => h1 τ y (right_ne_zero_of_smul hne)⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × E3 => z.2 i).smul hΦ.test.smooth
  · funext y; simp only [hΦ.test.periodic τ]

theorem line_ax (hν : 0 < ν) (hε : 0 < ε) (hΦ : OffAxis (period ν ε) Φ) (ϕ : ℝ) (x : Pt) (i : Fin 2) :
    pd 1 (tst ε 0 ϕ Φ i) x
      = ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (fderiv ℝ (Φ (pnt ε ϕ x).1) (pnt ε ϕ x).2 (ee 2)) := by
  have hψ : HasFDerivAt (tst ε 0 ϕ Φ i) (fderiv ℝ (tst ε 0 ϕ Φ i) x) x :=
    ((isTest_tst hν hε hΦ 0 ϕ i).smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => x + t • dir 1) (dir 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir 1)).const_add x
  have d1 := hψ.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hf : HasFDerivAt (Φ (pnt ε ϕ x).1) (fderiv ℝ (Φ (pnt ε ϕ x).1) (pnt ε ϕ x).2) (pnt ε ϕ x).2 :=
    ((slice_smooth hΦ.test _).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (pnt ε ϕ x).2 + t • ((√x.2.2)⁻¹ • ee 2)) ((√x.2.2)⁻¹ • ee 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((√x.2.2)⁻¹ • ee 2)).const_add (pnt ε ϕ x).2
  have d2 := (((cmp ϕ i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)))).const_mul (ε⁻¹ * (√x.2.2)⁻¹ ^ 3)
  have e : (tst ε 0 ϕ Φ i ∘ fun t : ℝ => x + t • dir 1)
      = fun t => ε⁻¹ * (√x.2.2)⁻¹ ^ 3 * (cmp ϕ i ∘ Φ (pnt ε ϕ x).1 ∘ fun t : ℝ =>
        (pnt ε ϕ x).2 + t • ((√x.2.2)⁻¹ • ee 2)) t := by
    funext t
    have h1 : x + t • dir 1 = (x.1, x.2.1 + t, x.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [dir]
    have h2 : pnt ε ϕ (x.1, x.2.1 + t, x.2.2)
        = ((pnt ε ϕ x).1, (pnt ε ϕ x).2 + t • ((√x.2.2)⁻¹ • ee 2)) := by
      refine Prod.ext rfl ?_
      ext j
      fin_cases j
      · simp [pnt]
      · simp [pnt]
      · simp [pnt]; ring
    simp only [Function.comp, h1, tst, h2, pow_zero, mul_one]
  rw [e] at d1
  have h := d1.unique d2
  rw [pd, h, map_smul, map_smul, smul_eq_mul]
  ring

/-- The expression in the definition of the weak radial derivative. -/
noncomputable def Qrad (ε : ℝ) (ψ : Pt → ℝ) (x : Pt) : ℝ :=
  pd 0 ψ x - ε * (2 * pd 2 (fun y => y.2.2 * ψ y) x + pd 1 (fun y => y.2.1 * ψ y) x - ψ x)

/-- The horizontal divergence of `y ⊗ Φ`. -/
noncomputable def hdiv (Φ : ℝ → E3 → E3) (τ : ℝ) (y : E3) : E3 :=
  fderiv ℝ (fun z => z 0 • Φ τ z) y (ee 0) + fderiv ℝ (fun z => z 1 • Φ τ z) y (ee 1)

theorem hdiv_eq (hΦ : IsPhysTest P Φ) (τ : ℝ) (y : E3) :
    hdiv Φ τ y = (2 : ℝ) • Φ τ y + fderiv ℝ (Φ τ) y (y 0 • ee 0 + y 1 • ee 1) := by
  have hf : HasFDerivAt (Φ τ) (fderiv ℝ (Φ τ) y) y :=
    ((slice_smooth hΦ τ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h : ∀ i : Fin 3, fderiv ℝ (fun z : E3 => z i • Φ τ z) y (ee i) = y i • fderiv ℝ (Φ τ) y (ee i) + Φ τ y := by
    intro i
    have hp : HasFDerivAt (fun z : E3 => z i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    show fderiv ℝ ((fun z : E3 => z i) • Φ τ) y (ee i) = _
    rw [(hp.smul hf).fderiv]
    simp
  rw [hdiv, h 0, h 1, map_add, map_smul, map_smul, two_smul]
  abel

theorem line_rad (hν : 0 < ν) (hε : 0 < ε) (hΦ : OffAxis (period ν ε) Φ) (ϕ : ℝ) {x : Pt} (hs : 0 < x.2.2)
    (i : Fin 2) : Qrad ε (tst ε 1 ϕ Φ i) x
      = ε⁻¹ * (√x.2.2)⁻¹ ^ 4 * cmp ϕ i (hdiv Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2) := by
  have hu : 0 < √x.2.2 := Real.sqrt_pos.2 hs
  set ψ := tst ε 1 ϕ Φ i with hψd
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    ((isTest_tst hν hε hΦ 1 ϕ i).smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  -- the curve on which only the radius moves
  have he : ∀ a : ℝ, HasDerivAt (fun t : ℝ => Real.exp (a * t)) a 0 := fun a => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  have hγ : HasDerivAt (fun t : ℝ => ((x.1 + t, x.2.1 * Real.exp (-ε * t), x.2.2 * Real.exp (-(2 * ε) * t)) : Pt))
      (1, x.2.1 * -ε, x.2.2 * -(2 * ε)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add x.1).prodMk
      (((he (-ε)).const_mul x.2.1).prodMk ((he (-(2 * ε))).const_mul x.2.2))
  have d1 := hψ.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hf : HasFDerivAt (Φ (pnt ε ϕ x).1) (fderiv ℝ (Φ (pnt ε ϕ x).1) (pnt ε ϕ x).2) (pnt ε ϕ x).2 :=
    ((slice_smooth hΦ.test _).differentiable (by simp)).differentiableAt.hasFDerivAt
  set yh : E3 := (pnt ε ϕ x).2 0 • ee 0 + (pnt ε ϕ x).2 1 • ee 1 with hyh
  have hl : HasDerivAt (fun t : ℝ => (pnt ε ϕ x).2 + (Real.exp (ε * t) - 1) • yh) (ε • yh) 0 :=
    (((he ε).sub_const 1).smul_const yh).const_add (pnt ε ϕ x).2
  have d2 := (((he ε).pow 4).mul ((cmp ϕ i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)))).const_mul (ε⁻¹ * (ε * √x.2.2)⁻¹ * (√x.2.2)⁻¹ ^ 3)
  have e : (ψ ∘ fun t : ℝ => ((x.1 + t, x.2.1 * Real.exp (-ε * t), x.2.2 * Real.exp (-(2 * ε) * t)) : Pt))
      = fun t => ε⁻¹ * (ε * √x.2.2)⁻¹ * (√x.2.2)⁻¹ ^ 3 * (((fun t => Real.exp (ε * t)) ^ 4)
        * (cmp ϕ i ∘ Φ (pnt ε ϕ x).1 ∘ fun t : ℝ => (pnt ε ϕ x).2 + (Real.exp (ε * t) - 1) • yh)) t := by
    funext t
    have h0 : √(x.2.2 * Real.exp (-(2 * ε) * t)) = √x.2.2 * (Real.exp (ε * t))⁻¹ := by
      rw [Real.sqrt_mul hs.le, ← Real.exp_neg, show -(2 * ε) * t = -(ε * t) + -(ε * t) by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    have hE := Real.exp_pos (ε * t)
    have h2 : pnt ε ϕ (x.1 + t, x.2.1 * Real.exp (-ε * t), x.2.2 * Real.exp (-(2 * ε) * t))
        = ((pnt ε ϕ x).1, (pnt ε ϕ x).2 + (Real.exp (ε * t) - 1) • yh) := by
      refine Prod.ext ?_ ?_
      · show 2 * ε * (x.1 + t) + Real.log (x.2.2 * Real.exp (-(2 * ε) * t)) = 2 * ε * x.1 + Real.log x.2.2
        rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      · ext j
        rw [hyh]
        fin_cases j
        · simp only [pnt, h0]
          simp
          field_simp
          ring
        · simp only [pnt, h0]
          simp
          field_simp
          ring
        · simp only [pnt, h0]
          simp
          rw [Real.exp_neg]
          field_simp
    simp only [Function.comp, hψd, tst, h2, h0, pow_one, Pi.mul_apply, Pi.pow_apply]
    field_simp
  rw [e] at d1
  have h := d1.unique d2
  -- linear algebra
  have hv : ((1, x.2.1 * -ε, x.2.2 * -(2 * ε)) : Pt)
      = dir 0 + (x.2.1 * -ε) • dir 1 + (x.2.2 * -(2 * ε)) • dir 2 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [dir]
  rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have p2 : pd 2 (fun y : Pt => y.2.2 * ψ y) x = x.2.2 * pd 2 ψ x + ψ x := by
    have hp : HasFDerivAt (fun y : Pt => y.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    show fderiv ℝ ((fun y : Pt => y.2.2) * ψ) x (dir 2) = _
    rw [(hp.mul hψ).fderiv]
    simp [pd, dir]
  have p1 : pd 1 (fun y : Pt => y.2.1 * ψ y) x = x.2.1 * pd 1 ψ x + ψ x := by
    have hp : HasFDerivAt (fun y : Pt => y.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    show fderiv ℝ ((fun y : Pt => y.2.1) * ψ) x (dir 1) = _
    rw [(hp.mul hψ).fderiv]
    simp [pd, dir]
  have hψx : ψ x = ε⁻¹ * (ε * √x.2.2)⁻¹ * (√x.2.2)⁻¹ ^ 3 * cmp ϕ i (Φ (pnt ε ϕ x).1 (pnt ε ϕ x).2) := by
    rw [hψd, tst, pow_one]
  rw [Qrad, p1, p2, hdiv_eq hΦ.test, map_add, map_smul, smul_eq_mul]
  have goal : pd 0 ψ x - ε * (2 * (x.2.2 * pd 2 ψ x + ψ x) + (x.2.1 * pd 1 ψ x + ψ x) - ψ x)
      = (fderiv ℝ ψ x (dir 0) + x.2.1 * -ε * fderiv ℝ ψ x (dir 1) + x.2.2 * -(2 * ε) * fderiv ℝ ψ x (dir 2))
        - 2 * ε * ψ x := by simp only [pd]; ring
  rw [goal, h, hψx]
  simp only [Function.comp, mul_zero, Real.exp_zero, sub_self, zero_smul, add_zero, one_pow, Pi.pow_apply, mul_one, one_mul,
    map_smul, smul_eq_mul, ← hyh]
  field_simp
  push_cast
  ring

/-! ### The weak derivatives of a lift -/

variable {b bS bR bA : Src ν}

/-- The axial derivative of the lift of `b` is the lift of `√s ∂_η b`. -/
theorem graph_ax (hν : 0 < ν) (hε : 0 < ε) (h : IsGraph ν ε b bS bR bA) {g : ℝ → E3 → E3}
    (hg : IsPhysDeriv (period ν ε) 2 (lift ν ε b) g) (hi : LocallyIntegrable (Function.uncurry g) (phase (period ν ε))) :
    ∀ᵐ z ∂phase (period ν ε), g z.1 z.2 = lift ν ε bA z.1 z.2 := by
  have hP := period_pos hν hε
  have key : (fun z => Function.uncurry g z - Function.uncurry (lift ν ε bA) z) =ᵐ[phase (period ν ε)] 0 := by
    refine ae_zero_of_tests hP (hi.sub (lift_locInt hν hε bA)) fun Φ hΦ => ?_
    have t := transfer hν hε 0 (fun ψ => pd 1 ψ) (a := bA) (b := b) (fun ψ hψ i => h.ax ψ hψ i) hΦ
      (nice_fderiv hΦ (ee 2)) fun ϕ x _ i => line_ax hν hε hΦ ϕ x i
    simp only [pow_zero, one_smul] at t
    have w := hg Φ hΦ.test
    rw [pair_iter hi hP hΦ.nice, pair_iter (lift_locInt hν hε b) hP (nice_fderiv hΦ (ee 2)), ← t] at w
    simp only [inner_sub_left]
    rw [integral_sub (pair_int hi hP hΦ.nice) (pair_int (lift_locInt hν hε bA) hP hΦ.nice), sub_eq_zero]
    exact w
  filter_upwards [key] with z hz using sub_eq_zero.1 hz

/-- The radial derivative of the lift of `b` is the lift of `√s Q_ε b`. -/
theorem graph_rad (hν : 0 < ν) (hε : 0 < ε) (h : IsGraph ν ε b bS bR bA) {g : Fin 3 → ℝ → E3 → E3}
    (hg : ∀ i, IsPhysDeriv (period ν ε) i (lift ν ε b) (g i))
    (hi : ∀ i, LocallyIntegrable (Function.uncurry (g i)) (phase (period ν ε))) :
    ∀ᵐ z ∂phase (period ν ε), z.2 0 • g 0 z.1 z.2 + z.2 1 • g 1 z.1 z.2 = cylRad z.2 • lift ν ε bR z.1 z.2 := by
  have hP := period_pos hν hε
  have c0 : ∀ i : Fin 3, Continuous fun z : ℝ × E3 => z.2 i := fun i => by fun_prop
  have c1 : Continuous fun z : ℝ × E3 => cylRad z.2 := continuous_cylRad.comp continuous_snd
  have l0 := locInt_smul (hi 0) (c0 0)
  have l1 := locInt_smul (hi 1) (c0 1)
  have l2 := locInt_smul (lift_locInt hν hε bR) c1
  have key : (fun z => (z.2 0 • Function.uncurry (g 0) z + z.2 1 • Function.uncurry (g 1) z)
      - cylRad z.2 • Function.uncurry (lift ν ε bR) z) =ᵐ[phase (period ν ε)] 0 := by
    refine ae_zero_of_tests hP ((l0.add l1).sub l2) fun Φ hΦ => ?_
    have n0 := nice_fderiv (offAxis_coord hΦ 0) (ee 0)
    have n1 := nice_fderiv (offAxis_coord hΦ 1) (ee 1)
    have t := transfer hν hε 1 (Qrad ε) (a := bR) (b := b) (fun ψ hψ i => h.rad ψ hψ i) hΦ
      (Φ' := hdiv Φ) (n0.add n1) fun ϕ x hs i => line_rad hν hε hΦ ϕ hs i
    have w : ∀ i : Fin 3, ∫ z, inner ℝ (z.2 i • Function.uncurry (g i) z) (Φ z.1 z.2) ∂phase (period ν ε)
        = -∫ z, inner ℝ (lift ν ε b z.1 z.2) (fderiv ℝ (fun y => y i • Φ z.1 y) z.2 (ee i)) ∂phase (period ν ε) := by
      intro i
      have := hg i _ (offAxis_coord hΦ i).test
      rw [pair_iter (hi i) hP (offAxis_coord hΦ i).nice,
        pair_iter (lift_locInt hν hε b) hP (nice_fderiv (offAxis_coord hΦ i) (ee i))] at this
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right, Function.uncurry]
    simp only [inner_sub_left, inner_add_left]
    have s1 := integral_sub ((pair_int l0 hP hΦ.nice).add (pair_int l1 hP hΦ.nice)) (pair_int l2 hP hΦ.nice)
    simp only [Pi.add_apply] at s1
    rw [s1, integral_add (pair_int l0 hP hΦ.nice) (pair_int l1 hP hΦ.nice), w 0, w 1, sub_eq_zero]
    have t' : ∫ z, inner ℝ (cylRad z.2 • Function.uncurry (lift ν ε bR) z) (Φ z.1 z.2) ∂phase (period ν ε)
        = ∫ z, inner ℝ (lift ν ε bR z.1 z.2) (cylRad z.2 ^ 1 • Φ z.1 z.2) ∂phase (period ν ε) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right, Function.uncurry, pow_one]
    rw [t', t]
    simp only [hdiv, inner_add_right]
    have s2 := integral_add (pair_int (lift_locInt hν hε b) hP n0) (pair_int (lift_locInt hν hε b) hP n1)
    exact (neg_add _ _).symm.trans (congrArg Neg.neg s2.symm)
  filter_upwards [key] with z hz using sub_eq_zero.1 hz

end NoFeller.RayC
