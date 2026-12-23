-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.ApproxTests
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

/-!
# Section 6: Fourier series on the cube

A square integrable field on the torus that is orthogonal to all plane waves is zero; a solenoidal
field with `w = Δw` tested on solenoidal fields is zero.
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology Real

/-! ## Plane waves -/

/-- The plane wave `cos (a · x + b)`. -/
noncomputable def wave (a : E3) (b : ℝ) (x : E3) : ℝ := Real.cos (inner ℝ a x + b)

/-- The frequency `2πk`. -/
noncomputable def freq (k : Fin 3 → ℤ) : E3 := (2 * π) • latt k

theorem hasFDerivAt_wave (a : E3) (b : ℝ) (x : E3) :
    HasFDerivAt (wave a b) (wave a (b + π / 2) x • innerSL ℝ a) x := by
  have h1 : HasFDerivAt (fun y : E3 => inner ℝ a y + b) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt.add_const b
  have h2 : wave a (b + π / 2) x = -Real.sin (inner ℝ a x + b) := by
    rw [wave, ← add_assoc, Real.cos_add_pi_div_two]
  rw [h2]
  exact h1.cos

theorem contDiff_wave (a : E3) (b : ℝ) : ContDiff ℝ ∞ (wave a b) :=
  Real.contDiff_cos.comp ((innerSL ℝ a).contDiff.add contDiff_const)

theorem wave_periodic (k : Fin 3 → ℤ) (b : ℝ) (m : Fin 3 → ℤ) (x : E3) :
    wave (freq k) b (x + latt m) = wave (freq k) b x := by
  have h : (inner ℝ (freq k) (latt m) : ℝ) = ((∑ i, k i * m i : ℤ) : ℝ) * (2 * π) := by
    rw [freq, real_inner_smul_left, PiLp.inner_apply]
    push_cast
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [latt, mul_comm]
  rw [wave, inner_add_right, h, add_right_comm, Real.cos_add_int_mul_two_pi, wave]

theorem fderiv_wave_smul (a : E3) (b : ℝ) (v x u : E3) :
    fderiv ℝ (fun y => wave a b y • v) x u
      = wave a (b + π / 2) x • ((inner ℝ a u : ℝ) • v) := by
  rw [((hasFDerivAt_wave a b x).smul_const v).fderiv]
  simp [smul_smul]

theorem lap3_wave_smul (a : E3) (b : ℝ) (v x : E3) :
    lap3 (fun y => wave a b y • v) x = (-‖a‖ ^ 2) • (wave a b x • v) := by
  have h2 : wave a (b + π / 2 + π / 2) x = -wave a b x := by
    rw [wave, wave, ← Real.cos_add_pi]
    congr 1
    ring
  have h3 : ∀ i : Fin 3, (inner ℝ a (EuclideanSpace.single i (1 : ℝ)) : ℝ) = a i := fun i => by
    simp [EuclideanSpace.inner_single_right]
  simp only [lap3, fderiv_wave_smul]
  simp only [h2, h3, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  ring

theorem div3_wave_smul (a : E3) (b : ℝ) (v x : E3) :
    div3 (fun y => wave a b y • v) x = wave a (b + π / 2) x * inner ℝ a v := by
  have h3 : ∀ i : Fin 3, (inner ℝ a (EuclideanSpace.single i (1 : ℝ)) : ℝ) = a i := fun i => by
    simp [EuclideanSpace.inner_single_right]
  simp only [div3, fderiv_wave_smul, h3, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem gradient_wave (a : E3) (b : ℝ) (x : E3) :
    gradient (wave a b) x = wave a (b + π / 2) x • a := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, (hasFDerivAt_wave a b x).fderiv, real_inner_smul_left]
  simp

section Torus

variable {D : Dom} (hD : D ≠ .space)

include hD

theorem isFiniteMeasure_vol : IsFiniteMeasure D.vol := by
  have h : IsFiniteMeasure ((volume : Measure E3).restrict cube) :=
    ⟨by simpa using volume_cube_lt_top⟩
  cases D
  · exact absurd rfl hD
  · exact h
  · exact h

theorem isTest_wave (k : Fin 3 → ℤ) (b : ℝ) : D.IsTest (wave (freq k) b) :=
  ⟨contDiff_wave _ _, fun h => absurd h hD, fun _ m x => wave_periodic k b m x⟩

theorem isTest_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G) :
    D.IsTest fun _ => v :=
  ⟨contDiff_const, fun h => absurd h hD, fun _ _ _ => rfl⟩

theorem isTest_wave_smul (k : Fin 3 → ℤ) (b : ℝ) (v : E3) :
    D.IsTest fun x => wave (freq k) b x • v :=
  isTest_smul (isTest_wave hD k b) (isTest_const hD v)

/-- All plane waves are orthogonal to a solenoidal field with `w = Δw`. -/
theorem integral_wave (w : D.L2)
    (hw : ∀ q : E3 → ℝ, D.IsTest q → ∫ x, inner ℝ (w x) (gradient q x) ∂D.vol = 0)
    (h : ∀ φ : E3 → E3, D.IsSolTest φ →
      ∫ x, (inner ℝ (w x) (lap3 φ x) : ℝ) ∂D.vol = ∫ x, (inner ℝ (w x) (φ x) : ℝ) ∂D.vol)
    (k : Fin 3 → ℤ) (b : ℝ) (v : E3) :
    ∫ x, inner ℝ (w x) (wave (freq k) b x • v) ∂D.vol = 0 := by
  -- the part orthogonal to the frequency
  have h1 : ∀ v : E3, inner ℝ (freq k) v = 0 →
      ∫ x, (inner ℝ (w x) (wave (freq k) b x • v) : ℝ) ∂D.vol = 0 := by
    intro v hv
    have h2 := h (fun x => wave (freq k) b x • v)
      ⟨isTest_wave_smul hD k b v, fun x => by rw [div3_wave_smul, hv, mul_zero]⟩
    simp only [lap3_wave_smul] at h2
    simp only [real_inner_smul_right (w _) (wave (freq k) b _ • v), integral_const_mul] at h2
    have h3 : 0 < 1 + ‖freq k‖ ^ 2 := by positivity
    refine (mul_eq_zero.1 (?_ : (1 + ‖freq k‖ ^ 2) *
      ∫ x, (inner ℝ (w x) (wave (freq k) b x • v) : ℝ) ∂D.vol = 0)).resolve_left h3.ne'
    linarith
  -- the part along the frequency
  have h4 : ∫ x, (inner ℝ (w x) (wave (freq k) b x • freq k) : ℝ) ∂D.vol = 0 := by
    have h5 := hw _ (isTest_wave hD k (b - π / 2))
    simpa only [gradient_wave, sub_add_cancel] using h5
  by_cases ha : freq k = 0
  · exact h1 v (by rw [ha, inner_zero_left])
  · set c : ℝ := inner ℝ (freq k) v / ‖freq k‖ ^ 2 with hc
    have ha' : ‖freq k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
    have h6 := h1 (v - c • freq k) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc,
        div_mul_cancel₀ _ ha', sub_self])
    have h7 : ∀ x, (inner ℝ (w x) (wave (freq k) b x • v) : ℝ)
        = inner ℝ (w x) (wave (freq k) b x • (v - c • freq k))
          + c * inner ℝ (w x) (wave (freq k) b x • freq k) := fun x => by
      simp only [inner_sub_right, real_inner_smul_right]
      ring
    simp only [h7]
    rw [integral_add (integrable_inner_test w (isTest_wave_smul hD k b _))
      ((integrable_inner_test w (isTest_wave_smul hD k b _)).const_mul c), h6,
      integral_const_mul, h4, mul_zero, add_zero]

end Torus

/-! ## Completeness of the plane waves -/

/-- The projection to the torus. -/
noncomputable def toT (x : E3) : UnitAddTorus (Fin 3) := fun i => (x i : UnitAddCircle)

theorem isQuotientMap_toT : Topology.IsQuotientMap toT := by
  have h1 : IsOpenQuotientMap (Pi.map fun _ : Fin 3 => ((↑) : ℝ → UnitAddCircle)) :=
    .piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h1.isQuotientMap.comp (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isQuotientMap

theorem toT_eq {x y : E3} (h : toT x = toT y) : ∃ k, x = y + latt k := by
  have h1 : ∀ i, ∃ n : ℤ, (n : ℝ) = x i - y i := fun i => by
    have h2 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h i
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
  choose k hk using h1
  refine ⟨k, ?_⟩
  ext i
  simp [latt, hk]

/-- A continuous periodic function descends to the torus. -/
theorem exists_descend {f : E3 → ℝ} (hf : Continuous f)
    (hp : ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x) :
    ∃ F : C(UnitAddTorus (Fin 3), ℂ), ∀ x, F (toT x) = f x := by
  have h1 : Continuous fun x => (f x : ℂ) := Complex.continuous_ofReal.comp hf
  have h2 : Function.FactorsThrough (⟨_, h1⟩ : C(E3, ℂ)) (⟨toT, isQuotientMap_toT.continuous⟩ :
      C(E3, UnitAddTorus (Fin 3))) := fun x y hxy => by
    obtain ⟨k, rfl⟩ := toT_eq hxy
    exact congrArg ((↑) : ℝ → ℂ) (hp k y)
  refine ⟨Topology.IsQuotientMap.lift (f := ⟨toT, isQuotientMap_toT.continuous⟩)
    isQuotientMap_toT ⟨_, h1⟩ h2, fun x => ?_⟩
  exact congrArg (fun g : C(E3, ℂ) => g x)
    (Topology.IsQuotientMap.lift_comp (f := ⟨toT, isQuotientMap_toT.continuous⟩)
      isQuotientMap_toT ⟨_, h1⟩ h2)

theorem mFourier_toT (k : Fin 3 → ℤ) (x : E3) :
    UnitAddTorus.mFourier k (toT x)
      = (wave (freq k) 0 x : ℂ) + (wave (freq k) (-(π / 2)) x : ℂ) * Complex.I := by
  have h1 : (inner ℝ (freq k) x : ℝ) = ∑ i, 2 * π * k i * x i := by
    rw [freq, real_inner_smul_left, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [latt]
    ring
  have h2 : UnitAddTorus.mFourier k (toT x) = Complex.exp ((inner ℝ (freq k) x : ℝ) * Complex.I) := by
    change ∏ i, fourier (k i) ((x i : ℝ) : UnitAddCircle) = _
    simp only [fourier_coe_apply]
    rw [← Complex.exp_sum, h1]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  rw [h2, Complex.exp_mul_I, wave, wave, add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  push_cast
  rfl

/-- Integrable functions on the torus that are orthogonal to the plane waves are orthogonal to
the continuous periodic functions. -/
theorem integral_mul_periodic {μ : Measure E3} {u : E3 → ℝ} (hu : Integrable u μ)
    (h : ∀ k b, ∫ x, u x * wave (freq k) b x ∂μ = 0) {f : E3 → ℝ} (hf : Continuous f)
    (hp : ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x) : ∫ x, u x * f x ∂μ = 0 := by
  have hm : Continuous toT := isQuotientMap_toT.continuous
  have huc : Integrable (fun x => (u x : ℂ)) μ := hu.ofReal
  have hi : ∀ F : C(UnitAddTorus (Fin 3), ℂ), Integrable (fun x => (u x : ℂ) * F (toT x)) μ :=
    fun F => huc.mul_bdd (c := ‖F‖) (F.continuous.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun x => F.norm_coe_le_norm _)
  let L : C(UnitAddTorus (Fin 3), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ x, (u x : ℂ) * F (toT x) ∂μ
      map_add' := fun F G => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hi F) (hi G)
      map_smul' := fun c F => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring) }
  let L' : C(UnitAddTorus (Fin 3), ℂ) →L[ℂ] ℂ := L.mkContinuous (∫ x, ‖(u x : ℂ)‖ ∂μ) fun F => by
    change ‖∫ x, (u x : ℂ) * F (toT x) ∂μ‖ ≤ _
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (huc.norm.mul_const _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)
  have hL : L' = 0 := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
      (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 3))) ?_
    rintro _ ⟨k, rfl⟩
    change ∫ x, (u x : ℂ) * UnitAddTorus.mFourier k (toT x) ∂μ = 0
    have h1 : ∀ b, Integrable (fun x => u x * wave (freq k) b x) μ := fun b =>
      hu.mul_bdd (c := 1) (contDiff_wave _ _).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => Real.abs_cos_le_one _)
    have h2 : ∀ x, (u x : ℂ) * UnitAddTorus.mFourier k (toT x)
        = ((u x * wave (freq k) 0 x : ℝ) : ℂ)
          + ((u x * wave (freq k) (-(π / 2)) x : ℝ) : ℂ) * Complex.I := fun x => by
      rw [mFourier_toT]
      push_cast
      ring
    simp only [h2]
    rw [integral_add (h1 _).ofReal ((h1 _).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, h, h]
    simp
  obtain ⟨F, hF⟩ := exists_descend hf hp
  have h3 : ∫ x, (u x : ℂ) * F (toT x) ∂μ = 0 := congrArg (fun T => T F) hL
  have h4 : ∀ x, (u x : ℂ) * F (toT x) = ((u x * f x : ℝ) : ℂ) := fun x => by
    rw [hF]
    push_cast
    rfl
  simp only [h4, integral_complex_ofReal] at h3
  exact_mod_cast h3

/-- A solenoidal field on the torus with `w = Δw` is zero. -/
theorem helmholtz_torus {D : Dom} (hD : D ≠ .space) (w : D.L2)
    (hw : ∀ q : E3 → ℝ, D.IsTest q → ∫ x, inner ℝ (w x) (gradient q x) ∂D.vol = 0)
    (h : ∀ φ : E3 → E3, D.IsSolTest φ →
      ∫ x, (inner ℝ (w x) (lap3 φ x) : ℝ) ∂D.vol = ∫ x, (inner ℝ (w x) (φ x) : ℝ) ∂D.vol) :
    w = 0 := by
  have hfin := isFiniteMeasure_vol hD
  have hwi : Integrable w D.vol := (Lp.memLp w).integrable (by norm_num)
  have hu : ∀ j : Fin 3, Integrable (fun x => w x j) D.vol := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).integrable_comp hwi
  have h0 : ∀ᵐ x ∂D.vol, w x = 0 := by
    refine ae_eq_zero_of_tests D (hwi.locallyIntegrable) fun φ hφ => ?_
    have h1 : ∀ j : Fin 3, ∫ x, w x j * φ x j ∂D.vol = 0 := fun j => by
      refine integral_mul_periodic (hu j) (fun k b => ?_) (isTest_coord hφ j).smooth.continuous
        ((isTest_coord hφ j).periodic hD)
      have h2 := integral_wave hD w hw h k b (EuclideanSpace.single j 1)
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h2
      simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    have h3 : ∀ x, (inner ℝ (w x) (φ x) : ℝ) = ∑ j, w x j * φ x j := fun x => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    simp only [h3]
    have h4 : ∀ j : Fin 3, Integrable (fun x => w x j * φ x j) D.vol := fun j => by
      refine (integrable_inner_test w
        (isTest_smul (isTest_coord hφ j) (isTest_const hD (EuclideanSpace.single j 1)))).congr
        (Eventually.of_forall fun x => ?_)
      simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    rw [integral_finsetSum _ fun j _ => h4 j]
    exact Finset.sum_eq_zero fun j _ => h1 j
  refine Lp.ext ?_
  filter_upwards [h0, Lp.coeFn_zero E3 2 D.vol] with x h1 h2
  rw [h1, h2, Pi.zero_apply]

end NoFeller.Stp
