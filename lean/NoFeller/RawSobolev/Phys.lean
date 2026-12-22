-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.ChartClass

@[expose] public section

/-!
# The chart as a map from space-time

`σ = 1/(ε ρ)` (`sg`), the horizontal unit vector `u = (y₀, y₁, 0)/ρ` (`un`) and the chart point with
the variable `q` not reduced to one period (`ch`), as functions of `(τ, y)` off the axis, with their
derivatives.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

/-- Space-time. -/
abbrev TY := ℝ × E3

/-- The points off the axis. -/
def off : Set TY := {x | cylRad x.2 ≠ 0}

/-- The spatial directions. -/
noncomputable def ey (i : Fin 3) : TY := (0, EuclideanSpace.single i 1)

/-- The direction of time. -/
noncomputable def et : TY := (1, 0)

/-- `σ = 1/(ε ρ)`. -/
noncomputable def sg (ε : ℝ) (x : TY) : ℝ := (ε * cylRad x.2)⁻¹

/-- The horizontal unit vector; its third component is `0`. -/
noncomputable def un (i : Fin 3) (x : TY) : ℝ := if i = 2 then 0 else x.2 i / cylRad x.2

/-- The chart point, without the reduction of `q`. -/
noncomputable def ch (ε : ℝ) (x : TY) : Pt :=
  (Real.log (ε * cylRad x.2) / ε + x.1 / (2 * ε), x.2 2 / (ε * cylRad x.2),
    ((ε * cylRad x.2) ^ 2)⁻¹)

theorem cylRad_nonneg (y : E3) : 0 ≤ cylRad y := Real.sqrt_nonneg _

theorem cylRad_pos {x : TY} (hx : x ∈ off) : 0 < cylRad x.2 :=
  lt_of_le_of_ne (cylRad_nonneg _) (Ne.symm hx)

theorem cylRad_sq (y : E3) : cylRad y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)

theorem continuous_cylRad : Continuous cylRad := by
  unfold cylRad; fun_prop

theorem isOpen_off : IsOpen off :=
  isOpen_ne_fun (continuous_cylRad.comp continuous_snd) continuous_const

theorem sum_sq_pos {x : TY} (hx : x ∈ off) : 0 < x.2 0 ^ 2 + x.2 1 ^ 2 := by
  rw [← cylRad_sq]; exact pow_pos (cylRad_pos hx) 2

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : TY => x.2 i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd

theorem smooth_cylRad : ContDiffOn ℝ ∞ (fun x : TY => cylRad x.2) off :=
  ContDiffOn.sqrt ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).contDiffOn)
    fun _ hx => (sum_sq_pos hx).ne'

variable {ε : ℝ}

theorem smooth_sg (hε : 0 < ε) : ContDiffOn ℝ ∞ (sg ε) off :=
  (contDiffOn_const.mul smooth_cylRad).inv fun _ hx => (mul_pos hε (cylRad_pos hx)).ne'

theorem smooth_un (i : Fin 3) : ContDiffOn ℝ ∞ (un i) off := by
  by_cases hi : i = 2
  · have : un i = fun _ => 0 := by funext x; simp [un, hi]
    rw [this]; exact contDiffOn_const
  · have : un i = fun x => x.2 i / cylRad x.2 := by funext x; simp [un, hi]
    rw [this]
    exact (contDiff_coord i).contDiffOn.div smooth_cylRad fun _ hx => hx

theorem smooth_ch (hε : 0 < ε) : ContDiffOn ℝ ∞ (ch ε) off := by
  have h1 : ContDiffOn ℝ ∞ (fun x : TY => ε * cylRad x.2) off := contDiffOn_const.mul smooth_cylRad
  have h2 : ∀ x ∈ off, ε * cylRad x.2 ≠ 0 := fun _ hx => (mul_pos hε (cylRad_pos hx)).ne'
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact ((h1.log h2).div_const ε).add (contDiff_fst.contDiffOn.div_const _)
  · exact (contDiff_coord 2).contDiffOn.div h1 h2
  · exact (h1.pow 2).inv fun x hx => pow_ne_zero 2 (h2 x hx)

theorem ch_mem (hε : 0 < ε) {x : TY} (hx : x ∈ off) : ch ε x ∈ ages :=
  inv_pos.2 (pow_pos (mul_pos hε (cylRad_pos hx)) 2)

theorem sg_pos (hε : 0 < ε) {x : TY} (hx : x ∈ off) : 0 < sg ε x :=
  inv_pos.2 (mul_pos hε (cylRad_pos hx))

theorem ch_age (x : TY) : (ch ε x).2.2 = sg ε x ^ 2 := (inv_pow _ _).symm

theorem ch_eta (x : TY) : (ch ε x).2.1 = x.2 2 * sg ε x := by simp [ch, sg, div_eq_mul_inv]

theorem un_two (x : TY) : un 2 x = 0 := by simp [un]

theorem un_sq {x : TY} (hx : x ∈ off) : un 0 x ^ 2 + un 1 x ^ 2 = 1 := by
  have h := cylRad_pos hx
  have h2 := cylRad_sq x.2
  simp only [un, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false]
  field_simp
  exact h2.symm

theorem abs_un_le {x : TY} (hx : x ∈ off) (i : Fin 3) : |un i x| ≤ 1 := by
  have h := un_sq hx
  rw [← sq_le_one_iff_abs_le_one]
  fin_cases i
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (un 1 x)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (un 0 x)]
  · simp [un]

/-! ### First derivatives -/

theorem dd_eq {F : TY → ℝ} (hF : ContDiffOn ℝ ∞ F off) {x : TY} (hx : x ∈ off) {v : TY} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (x + t • v)) d 0) : dd v F x = d := by
  have h1 := (smooth_diffAt isOpen_off hF hx).hasFDerivAt.hasLineDerivAt v
  exact HasDerivAt.unique h1 h

theorem line_dd {F : TY → ℝ} (hF : ContDiffOn ℝ ∞ F off) {x : TY} (hx : x ∈ off) (v : TY) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (dd v F x) 0 :=
  (smooth_diffAt isOpen_off hF hx).hasFDerivAt.hasLineDerivAt v

theorem dd_coord (i j : Fin 3) (x : TY) :
    dd (ey j) (fun x : TY => x.2 i) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun x : TY => x.2 i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E3)) x :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E3)).hasFDerivAt
  rw [dd, h.fderiv]
  simp [ey, PiLp.single_apply]

theorem dd_coord_time (i : Fin 3) (x : TY) : dd et (fun x : TY => x.2 i) x = 0 := by
  have h : HasFDerivAt (fun x : TY => x.2 i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E3)) x :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E3)).hasFDerivAt
  rw [dd, h.fderiv]
  simp [et]

theorem dd_cylRad (j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (fun x : TY => cylRad x.2) x = un j x := by
  refine dd_eq smooth_cylRad hx ?_
  have a0 := line_dd (contDiff_coord 0).contDiffOn hx (ey j)
  have a1 := line_dd (contDiff_coord 1).contDiffOn hx (ey j)
  rw [dd_coord] at a0 a1
  have h := ((a0.pow 2).add (a1.pow 2)).sqrt (by simpa using (sum_sq_pos hx).ne')
  refine h.congr_deriv ?_
  have hr : √(x.2 0 ^ 2 + x.2 1 ^ 2) = cylRad x.2 := rfl
  have := cylRad_pos hx
  fin_cases j <;> simp [un, hr] <;> field_simp

theorem dd_cylRad_time {x : TY} (hx : x ∈ off) : dd et (fun x : TY => cylRad x.2) x = 0 := by
  refine dd_eq smooth_cylRad hx ?_
  have : (fun t : ℝ => cylRad (x + t • et).2) = fun _ => cylRad x.2 := by
    funext t; simp [et]
  rw [this]; exact hasDerivAt_const _ _

theorem dd_sg_aux (hε : 0 < ε) {v : TY} {x : TY} (hx : x ∈ off) :
    dd v (sg ε) x = -(ε * dd v (fun x : TY => cylRad x.2) x) * sg ε x ^ 2 := by
  refine dd_eq (smooth_sg hε) hx ?_
  have a := ((line_dd smooth_cylRad hx v).const_mul ε).inv
    (by simpa using (mul_pos hε (cylRad_pos hx)).ne')
  refine a.congr_deriv ?_
  rw [zero_smul, add_zero, sg, inv_pow, div_eq_mul_inv]

theorem dd_sg (hε : 0 < ε) (j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (sg ε) x = -ε * sg ε x ^ 2 * un j x := by
  rw [dd_sg_aux hε hx, dd_cylRad j hx]; ring

theorem dd_sg_time (hε : 0 < ε) {x : TY} (hx : x ∈ off) : dd et (sg ε) x = 0 := by
  rw [dd_sg_aux hε hx, dd_cylRad_time hx]; ring

theorem inv_cylRad (hε : 0 < ε) (x : TY) : (cylRad x.2)⁻¹ = ε * sg ε x := by
  rw [sg, mul_inv, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

theorem dd_un (hε : 0 < ε) (i j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (un i) x
      = ε * sg ε x * ((if i = j ∧ i ≠ 2 then 1 else 0) - un i x * un j x) := by
  by_cases hi : i = 2
  · have : un i = fun _ => 0 := by funext x; simp [un, hi]
    rw [this, dd_const]; simp [hi]
  · have e : un i = fun x => x.2 i * (cylRad x.2)⁻¹ := by
      funext x; simp [un, hi, div_eq_mul_inv]
    have e2 : un i = fun x => ε * (x.2 i * sg ε x) := by
      rw [e]; funext x; rw [inv_cylRad hε]; ring
    have h1 := (contDiff_coord i).contDiffOn (s := off)
    have h2 := h1.mul (smooth_sg hε)
    have e3 : dd (ey j) (un i) x = ε * dd (ey j) (fun x => x.2 i * sg ε x) x := by
      rw [e2, dd, fderiv_const_mul (smooth_diffAt isOpen_off h2 hx)]; rfl
    rw [e3, dd_mul isOpen_off h1 (smooth_sg hε) (ey j) hx]
    simp only [dd_coord, dd_sg hε j hx, hi, ne_eq, not_false_eq_true, and_true]
    rw [e2]
    ring

theorem dd_un_time (i : Fin 3) {x : TY} (hx : x ∈ off) : dd et (un i) x = 0 := by
  refine dd_eq (smooth_un i) hx ?_
  have : (fun t : ℝ => un i (x + t • et)) = fun _ => un i x := by
    funext t; simp [et, un]
  rw [this]; exact hasDerivAt_const _ _

/-- The chain rule for a map into the chart. -/
theorem dd_comp_chart {f : Pt → ℝ} {c : TY → Pt} {x : TY} (hf : DifferentiableAt ℝ f (c x))
    (hc : DifferentiableAt ℝ c x) (v : TY) :
    dd v (fun y => f (c y)) x = dd v (fun y => (c y).1) x * pd 0 f (c x)
      + dd v (fun y => (c y).2.1) x * pd 1 f (c x) + dd v (fun y => (c y).2.2) x * pd 2 f (c x) := by
  have h := hc.hasFDerivAt
  have e := (hf.hasFDerivAt.comp x h).fderiv
  have e' : fderiv ℝ (fun y => f (c y)) x = (fderiv ℝ f (c x)).comp (fderiv ℝ c x) := e
  have h1 : dd v (fun y => (c y).1) x = (fderiv ℝ c x v).1 := by
    rw [dd, h.fst.fderiv]; rfl
  have h2 : dd v (fun y => (c y).2.1) x = (fderiv ℝ c x v).2.1 := by
    rw [dd, h.snd.fst.fderiv]; rfl
  have h3 : dd v (fun y => (c y).2.2) x = (fderiv ℝ c x v).2.2 := by
    rw [dd, h.snd.snd.fderiv]; rfl
  rw [h1, h2, h3, dd, e', ContinuousLinearMap.comp_apply]
  set z := fderiv ℝ c x v
  have ez : z = z.1 • dir 0 + z.2.1 • dir 1 + z.2.2 • dir 2 := by
    ext <;> simp [dir]
  conv_lhs => rw [ez]
  simp [pd]

theorem dd_ch_one (hε : 0 < ε) (j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (fun x => (ch ε x).1) x = sg ε x * un j x := by
  refine dd_eq (smooth_ch hε).fst hx ?_
  have hp := cylRad_pos hx
  have a := (((line_dd smooth_cylRad hx (ey j)).const_mul ε).log
    (by simpa using (mul_pos hε hp).ne')).div_const ε
  have b : HasDerivAt (fun t : ℝ => (x + t • ey j).1 / (2 * ε)) 0 0 := by
    have : (fun t : ℝ => (x + t • ey j).1 / (2 * ε)) = fun _ => x.1 / (2 * ε) := by
      funext t; simp [ey]
    rw [this]; exact hasDerivAt_const _ _
  refine (a.add b).congr_deriv ?_
  rw [dd_cylRad j hx]
  simp [sg]
  field_simp

theorem dd_ch_one_time (hε : 0 < ε) {x : TY} (hx : x ∈ off) :
    dd et (fun x => (ch ε x).1) x = (2 * ε)⁻¹ := by
  refine dd_eq (smooth_ch hε).fst hx ?_
  have e : (fun t : ℝ => (ch ε (x + t • et)).1)
      = fun t => Real.log (ε * cylRad x.2) / ε + (x.1 + t) / (2 * ε) := by
    funext t; simp [ch, et]
  rw [e]
  have := (((hasDerivAt_id (0 : ℝ)).const_add x.1).div_const (2 * ε)).const_add
    (Real.log (ε * cylRad x.2) / ε)
  simpa using this

theorem dd_ch_eta (hε : 0 < ε) (j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (fun x => (ch ε x).2.1) x
      = (if j = 2 then sg ε x else 0) - ε * sg ε x * un j x * (ch ε x).2.1 := by
  have e : (fun x => (ch ε x).2.1) = fun x : TY => x.2 2 * sg ε x := funext ch_eta
  rw [e, dd_mul isOpen_off (contDiff_coord 2).contDiffOn (smooth_sg hε) (ey j) hx]
  simp only [dd_coord, dd_sg hε j hx, ch_eta]
  by_cases hj : j = 2
  · subst hj; simp [un_two]
  · simp [hj, Ne.symm hj]; ring

theorem dd_ch_eta_time (hε : 0 < ε) {x : TY} (hx : x ∈ off) :
    dd et (fun x => (ch ε x).2.1) x = 0 := by
  have e : (fun x => (ch ε x).2.1) = fun x : TY => x.2 2 * sg ε x := funext ch_eta
  rw [e, dd_mul isOpen_off (contDiff_coord 2).contDiffOn (smooth_sg hε) et hx]
  simp only [dd_coord_time, dd_sg_time hε hx]; ring

theorem dd_ch_age_aux (hε : 0 < ε) (v : TY) {x : TY} (hx : x ∈ off) :
    dd v (fun x => (ch ε x).2.2) x = 2 * sg ε x * dd v (sg ε) x := by
  have e : (fun x => (ch ε x).2.2) = fun x : TY => sg ε x * sg ε x := by
    funext x; rw [ch_age]; ring
  rw [e, dd_mul isOpen_off (smooth_sg hε) (smooth_sg hε) v hx]; ring

/-- The radial derivative in the chart, without the zero-order term. -/
noncomputable def drad (ε : ℝ) (f : Pt → ℝ) (x : Pt) : ℝ := pd 0 f x - ε * dil f x

theorem dd_lift (hε : 0 < ε) {f : Pt → ℝ} (hf : Sm f) (j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (fun y => f (ch ε y)) x = sg ε x * un j x * drad ε f (ch ε x)
      + (if j = 2 then sg ε x else 0) * pd 1 f (ch ε x) := by
  rw [dd_comp_chart (hf.diffAt (ch_mem hε hx)) (((smooth_ch hε).contDiffAt
    (isOpen_off.mem_nhds hx)).differentiableAt (by simp)), dd_ch_one hε j hx, dd_ch_eta hε j hx,
    dd_ch_age_aux hε _ hx, dd_sg hε j hx, drad, dil, ch_age]
  ring

theorem dd_lift_time (hε : 0 < ε) {f : Pt → ℝ} (hf : Sm f) {x : TY} (hx : x ∈ off) :
    dd et (fun y => f (ch ε y)) x = (2 * ε)⁻¹ * pd 0 f (ch ε x) := by
  rw [dd_comp_chart (hf.diffAt (ch_mem hε hx)) (((smooth_ch hε).contDiffAt
    (isOpen_off.mem_nhds hx)).differentiableAt (by simp)), dd_ch_one_time hε hx,
    dd_ch_eta_time hε hx, dd_ch_age_aux hε _ hx, dd_sg_time hε hx]
  ring

end NoFeller.RawSob
