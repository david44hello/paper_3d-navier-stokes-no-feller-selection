-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Poly
public import NoFeller.RayCont.LiftNorm
public import NoFeller.RawSobolev.ChartClass

@[expose] public section

/-!
# The lift as a function of the radius alone

At a fixed point `y` off the axis and a fixed normalized phase, the function `ε ↦ √s g(q, η, s)` is
Lipschitz in `ε`, with a constant that depends only on three supremum norms of the chart function `g`.
-/

namespace NoFeller.RawC

open Set Filter RayC
open scoped ContDiff Topology

/-- The bounds of a chart function that make `√s g` Lipschitz in the radius. -/
structure Tame (A : ℝ) (g : Pt → ℝ) : Prop where
  sm : Sm g
  size : ∀ x ∈ ages, √x.2.2 * |g x| ≤ A
  scale : ∀ x ∈ ages, √x.2.2 * |g x + dil g x| ≤ A
  shift : ∀ x ∈ ages, √x.2.2 * (1 + |Real.log x.2.2|) * |pd 0 g x| ≤ A

theorem Tame.nonneg {A : ℝ} {g : Pt → ℝ} (h : Tame A g) : 0 ≤ A :=
  (by positivity : (0 : ℝ) ≤ √(1 : ℝ) * |g (0, 0, 1)|).trans (h.size (0, 0, 1) (by simp [ages]))

theorem Tame.mono {A B : ℝ} {g : Pt → ℝ} (h : Tame A g) (hAB : A ≤ B) : Tame B g :=
  ⟨h.sm, fun x hx => (h.size x hx).trans hAB, fun x hx => (h.scale x hx).trans hAB,
    fun x hx => (h.shift x hx).trans hAB⟩

/-- The chart point as a function of the radius, without the reduction of `q`. -/
noncomputable def pt (ρ t q₀ ε : ℝ) : Pt :=
  (Real.log (ε * ρ) / ε + q₀, t / (ε * ρ), ((ε * ρ) ^ 2)⁻¹)

/-- `√s g` as a function of the radius. -/
noncomputable def prof (g : Pt → ℝ) (ρ t q₀ ε : ℝ) : ℝ := (ε * ρ)⁻¹ * g (pt ρ t q₀ ε)

variable {ρ ε : ℝ}

theorem pt_ages (hρ : 0 < ρ) (hε : 0 < ε) (t q₀ : ℝ) : pt ρ t q₀ ε ∈ ages := by
  show 0 < ((ε * ρ) ^ 2)⁻¹
  positivity

theorem hasDerivAt_pt (hρ : 0 < ρ) (hε : 0 < ε) (t q₀ : ℝ) :
    HasDerivAt (pt ρ t q₀) (((1 - Real.log (ε * ρ)) / ε ^ 2, -(t / (ε * ρ)) / ε,
      -(2 * ((ε * ρ) ^ 2)⁻¹) / ε) : Pt) ε := by
  have hp : 0 < ε * ρ := mul_pos hε hρ
  have h1 : HasDerivAt (fun e : ℝ => e * ρ) ρ ε := by simpa using (hasDerivAt_id ε).mul_const ρ
  have a : HasDerivAt (fun e : ℝ => Real.log (e * ρ) / e + q₀) ((1 - Real.log (ε * ρ)) / ε ^ 2) ε := by
    refine (((h1.log hp.ne').div (hasDerivAt_id ε) hε.ne').add_const q₀).congr_deriv ?_
    simp only [id]
    field_simp
  have b : HasDerivAt (fun e : ℝ => t / (e * ρ)) (-(t / (ε * ρ)) / ε) ε := by
    refine ((hasDerivAt_const ε t).div h1 hp.ne').congr_deriv ?_
    field_simp
    ring
  have c : HasDerivAt (fun e : ℝ => ((e * ρ) ^ 2)⁻¹) (-(2 * ((ε * ρ) ^ 2)⁻¹) / ε) ε := by
    refine ((h1.pow 2).inv (pow_pos hp 2).ne').congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact a.prodMk (b.prodMk c)

theorem fderiv_split (g : Pt → ℝ) (x : Pt) (a b c : ℝ) :
    fderiv ℝ g x (a, b, c) = a * pd 0 g x + b * pd 1 g x + c * pd 2 g x := by
  have e : ((a, b, c) : Pt) = a • dir 0 + b • dir 1 + c • dir 2 := by
    ext <;> simp [dir]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

theorem hasDerivAt_prof {g : Pt → ℝ} (hg : Sm g) (hρ : 0 < ρ) (hε : 0 < ε) (t q₀ : ℝ) :
    HasDerivAt (prof g ρ t q₀) (-(ε⁻¹ * ((ε * ρ)⁻¹ * (g (pt ρ t q₀ ε) + dil g (pt ρ t q₀ ε))))
      + (ε * ρ)⁻¹ * pd 0 g (pt ρ t q₀ ε) * ((1 - Real.log (ε * ρ)) / ε ^ 2)) ε := by
  have hp : 0 < ε * ρ := mul_pos hε hρ
  have h1 : HasDerivAt (fun e : ℝ => e * ρ) ρ ε := by simpa using (hasDerivAt_id ε).mul_const ρ
  have h2 := (hg.diffAt (pt_ages hρ hε t q₀)).hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_pt hρ hε t q₀)
  rw [fderiv_split] at h2
  refine ((h1.inv hp.ne').mul h2).congr_deriv ?_
  have e1 : (pt ρ t q₀ ε).2.1 = t / (ε * ρ) := rfl
  have e2 : (pt ρ t q₀ ε).2.2 = ((ε * ρ) ^ 2)⁻¹ := rfl
  simp only [Function.comp_apply, dil, e1, e2, Pi.inv_apply]
  field_simp
  ring

theorem sqrt_age (hρ : 0 < ρ) (hε : 0 < ε) : √(((ε * ρ) ^ 2)⁻¹) = (ε * ρ)⁻¹ := by
  rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]

/-- The derivative in the radius is bounded uniformly in the point and the phase. -/
theorem Tame.deriv_le {A : ℝ} {g : Pt → ℝ} (h : Tame A g) (hρ : 0 < ρ) (t q₀ : ℝ) {a : ℝ} (ha : 0 < a)
    (h1 : a ≤ ε) (h2 : ε ≤ 1) : ‖-(ε⁻¹ * ((ε * ρ)⁻¹ * (g (pt ρ t q₀ ε) + dil g (pt ρ t q₀ ε))))
      + (ε * ρ)⁻¹ * pd 0 g (pt ρ t q₀ ε) * ((1 - Real.log (ε * ρ)) / ε ^ 2)‖ ≤ 2 * A / a ^ 2 := by
  have hε : 0 < ε := ha.trans_le h1
  have hp : 0 < ε * ρ := mul_pos hε hρ
  have hx := pt_ages hρ hε t q₀
  have s1 := h.scale _ hx
  have s2 := h.shift _ hx
  have e2 : (pt ρ t q₀ ε).2.2 = ((ε * ρ) ^ 2)⁻¹ := rfl
  rw [e2, sqrt_age hρ hε] at s1 s2
  have A0 := h.nonneg
  have l1 : |1 - Real.log (ε * ρ)| ≤ 1 + |Real.log (((ε * ρ) ^ 2)⁻¹)| := by
    rw [Real.log_inv, Real.log_pow, abs_neg, abs_mul]
    refine (abs_sub _ _).trans ?_
    have := abs_nonneg (Real.log (ε * ρ))
    norm_num
    linarith
  have a1 : ε⁻¹ ≤ (ε ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    nlinarith
  have a2 : (ε ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le h1 2)
  have p1 : |ε⁻¹ * ((ε * ρ)⁻¹ * (g (pt ρ t q₀ ε) + dil g (pt ρ t q₀ ε)))| ≤ (a ^ 2)⁻¹ * A := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε), abs_of_pos (inv_pos.2 hp)]
    exact mul_le_mul (a1.trans a2) s1 (by positivity) (by positivity)
  have p2 : |(ε * ρ)⁻¹ * pd 0 g (pt ρ t q₀ ε) * ((1 - Real.log (ε * ρ)) / ε ^ 2)| ≤ (a ^ 2)⁻¹ * A := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (inv_pos.2 hp), abs_of_pos (pow_pos hε 2)]
    calc _ = (ε ^ 2)⁻¹ * ((ε * ρ)⁻¹ * |1 - Real.log (ε * ρ)| * |pd 0 g (pt ρ t q₀ ε)|) := by ring
      _ ≤ (a ^ 2)⁻¹ * ((ε * ρ)⁻¹ * (1 + |Real.log (((ε * ρ) ^ 2)⁻¹)|) * |pd 0 g (pt ρ t q₀ ε)|) := by
        gcongr
      _ ≤ _ := by gcongr
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add p1 p2).trans (le_of_eq ?_)
  ring

/-- **Lipschitz in the radius**, uniformly in the point and the phase. -/
theorem Tame.lip {A : ℝ} {g : Pt → ℝ} (h : Tame A g) (hρ : 0 < ρ) (t q₀ : ℝ) {a ε' : ℝ} (ha : 0 < a)
    (hε : ε ∈ Icc a 1) (hε' : ε' ∈ Icc a 1) :
    |prof g ρ t q₀ ε' - prof g ρ t q₀ ε| ≤ 2 * A / a ^ 2 * |ε' - ε| :=
  (convex_Icc a 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ he => (hasDerivAt_prof h.sm hρ (ha.trans_le he.1) t q₀).hasDerivWithinAt)
    (fun _ he => h.deriv_le hρ t q₀ ha he.1 he.2) hε hε'

theorem Tame.prof_le {A : ℝ} {g : Pt → ℝ} (h : Tame A g) (hρ : 0 < ρ) (hε : 0 < ε) (t q₀ : ℝ) :
    |prof g ρ t q₀ ε| ≤ A := by
  have s := h.size _ (pt_ages hρ hε t q₀)
  have e2 : (pt ρ t q₀ ε).2.2 = ((ε * ρ) ^ 2)⁻¹ := rfl
  rw [e2, sqrt_age hρ hε] at s
  rw [prof, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hε hρ))]
  exact s

/-! ### Streams -/

/-- The bounds of a stream that make the lift of its velocity Lipschitz in the radius. -/
structure TameS (A c : ℝ) (φ : Pt → ℝ) : Prop where
  sm : Sm φ
  per : RawSob.PerA c φ
  eta : Tame A (pd 1 φ)
  phase : Tame A (pd 0 φ)
  axial : Tame A (axial φ)

/-- The frame is linear and keeps lengths. -/
theorem fr_smul (ϕ a : ℝ) (v : V2) : a • fr ϕ v = fr ϕ (a • v) := by
  ext i
  fin_cases i <;> simp [fr, mul_assoc]

theorem norm_fr_sub (ϕ : ℝ) (v w : V2) : ‖fr ϕ v - fr ϕ w‖ = ‖v - w‖ := by
  rw [← norm_fr ϕ (v - w)]
  congr 1
  ext i
  fin_cases i <;> simp [fr, sub_mul]

theorem norm_V2_le (v : V2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]

/-- The lift at a normalized phase in terms of the profiles. -/
theorem lift_eq_prof {ν : ℝ} (hν : 0 < ν) (hε : 0 < ε) {b : Fin 2 → Pt → ℝ}
    (hb : ∀ i, RawSob.PerA (cell ν) (b i)) (θ : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    lift ν ε (vec b) (period ν ε * θ) y
      = fr (ang y) (WithLp.toLp 2 fun i => prof (b i) (cylRad y) (y 2) (cell ν * θ) ε) := by
  have hρ : 0 < cylRad y := (RayC.cylRad_nonneg y).lt_of_ne' hy
  have hc := cell_pos hν
  rw [lift_eq hε _ _ hy, fr_smul]
  congr 1
  ext i
  have e0 : Real.log (ε * cylRad y) / ε + period ν ε * θ / (2 * ε)
      = Real.log (ε * cylRad y) / ε + cell ν * θ := by
    unfold period; field_simp
  have e1 : b i (chartOf ν ε (period ν ε * θ) y) = b i (pt (cylRad y) (y 2) (cell ν * θ) ε) := by
    have := (hb i).wrap hc.ne' (pt_ages hρ hε (y 2) (cell ν * θ))
    rw [← this, chartOf, e0]
    rfl
  show √(((ε * cylRad y) ^ 2)⁻¹) * b i (chartOf ν ε (period ν ε * θ) y) = _
  rw [e1, sqrt_age hρ hε]
  rfl

/-- **The lift of the velocity of a tame stream is Lipschitz in the radius.** -/
theorem TameS.lift_lip {ν A : ℝ} {φ : Pt → ℝ} (h : TameS A (cell ν) φ) (hν : 0 < ν) {a ε' : ℝ}
    (ha : 0 < a) (hε : ε ∈ Icc a 1) (hε' : ε' ∈ Icc a 1) (θ : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    ‖lift ν ε' (vec (vel ε' φ)) (period ν ε' * θ) y - lift ν ε (vec (vel ε φ)) (period ν ε * θ) y‖
      ≤ (3 * (2 * A / a ^ 2) + A) * |ε' - ε| := by
  have hρ : 0 < cylRad y := (RayC.cylRad_nonneg y).lt_of_ne' hy
  have p : 0 < ε := ha.trans_le hε.1
  have p' : 0 < ε' := ha.trans_le hε'.1
  rw [lift_eq_prof hν p (fun i => h.per.vel ε i) θ hy, lift_eq_prof hν p' (fun i => h.per.vel ε' i) θ hy,
    norm_fr_sub]
  refine (norm_V2_le _).trans ?_
  set t := y 2
  set q₀ := cell ν * θ
  have A0 := h.eta.nonneg
  have u0 := h.eta.lip hρ t q₀ ha hε hε'
  have u1 := h.phase.lip hρ t q₀ ha hε hε'
  have u2 := h.axial.lip hρ t q₀ ha hε hε'
  have u3 := h.axial.prof_le hρ p t q₀
  set K := 2 * A / a ^ 2 with hK
  set d := |ε' - ε| with hd
  have K0 : 0 ≤ K := by positivity
  have d0 : 0 ≤ d := abs_nonneg _
  have z0 : prof (vel ε' φ 0) (cylRad y) t q₀ ε' - prof (vel ε φ 0) (cylRad y) t q₀ ε
      = -(prof (pd 1 φ) (cylRad y) t q₀ ε' - prof (pd 1 φ) (cylRad y) t q₀ ε) := by
    simp only [prof, vel_zero]; ring
  have z1 : prof (vel ε' φ 1) (cylRad y) t q₀ ε' - prof (vel ε φ 1) (cylRad y) t q₀ ε
      = (prof (pd 0 φ) (cylRad y) t q₀ ε' - prof (pd 0 φ) (cylRad y) t q₀ ε)
        + (ε' * (prof (NoFeller.axial φ) (cylRad y) t q₀ ε' - prof (NoFeller.axial φ) (cylRad y) t q₀ ε)
          + (ε' - ε) * prof (NoFeller.axial φ) (cylRad y) t q₀ ε) := by
    simp only [prof, vel_one]; ring
  show |prof (vel ε' φ 0) (cylRad y) t q₀ ε' - prof (vel ε φ 0) (cylRad y) t q₀ ε|
    + |prof (vel ε' φ 1) (cylRad y) t q₀ ε' - prof (vel ε φ 1) (cylRad y) t q₀ ε| ≤ _
  rw [z0, z1, abs_neg]
  have w1 : |ε' * (prof (NoFeller.axial φ) (cylRad y) t q₀ ε' - prof (NoFeller.axial φ) (cylRad y) t q₀ ε)|
      ≤ K * d := by
    rw [abs_mul, abs_of_pos p']
    exact (mul_le_of_le_one_left (abs_nonneg _) hε'.2).trans u2
  have w2 : |(ε' - ε) * prof (NoFeller.axial φ) (cylRad y) t q₀ ε| ≤ d * A := by
    rw [abs_mul]; gcongr
  have w3 := abs_add_le (prof (pd 0 φ) (cylRad y) t q₀ ε' - prof (pd 0 φ) (cylRad y) t q₀ ε)
    (ε' * (prof (NoFeller.axial φ) (cylRad y) t q₀ ε' - prof (NoFeller.axial φ) (cylRad y) t q₀ ε)
          + (ε' - ε) * prof (NoFeller.axial φ) (cylRad y) t q₀ ε)
  have w4 := abs_add_le
    (ε' * (prof (NoFeller.axial φ) (cylRad y) t q₀ ε' - prof (NoFeller.axial φ) (cylRad y) t q₀ ε))
    ((ε' - ε) * prof (NoFeller.axial φ) (cylRad y) t q₀ ε)
  calc _ ≤ K * d + (K * d + (K * d + d * A)) := by linarith
    _ = _ := by ring

end NoFeller.RawC
