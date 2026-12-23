-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawCont.Bounds
public import NoFeller.RawSobolev.Near

@[expose] public section

/-!
# The raw field is small outside the rings, and so is its gradient
-/

namespace NoFeller.RawC

open Set Filter RayC
open scoped ContDiff Topology

/-! ### The cylindrical radius -/

/-- The horizontal part of a point. -/
noncomputable def hor (y : E3) : V2 := WithLp.toLp 2 ![y 0, y 1]

theorem norm_hor (y : E3) : ‖hor y‖ = cylRad y := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, cylRad]
  simp [hor]

theorem norm_hor_le (y : E3) : ‖hor y‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  have := sq_nonneg ‖y 2‖
  simp only [hor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

theorem hor_add (y w : E3) : hor (y + w) = hor y + hor w := by
  ext i; fin_cases i <;> simp [hor]

theorem cylRad_add_le (y w : E3) : cylRad (y + w) ≤ cylRad y + ‖w‖ := by
  rw [← norm_hor, ← norm_hor, hor_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_hor_le w))

theorem le_cylRad_add (y w : E3) : cylRad y - ‖w‖ ≤ cylRad (y + w) := by
  have h := cylRad_add_le (y + w) (-w)
  rw [add_neg_cancel_right, norm_neg] at h
  linarith

/-! ### The size of the lift -/

/-- `u / (1 + u²)` is at most `u` and at most `1/u`. -/
theorem weight_le {u g C : ℝ} (hu : 0 < u) (hg : (1 + u ^ 2) * |g| ≤ C) : u * |g| ≤ C * u ∧ u * |g| ≤ C * u⁻¹ := by
  have g0 := abs_nonneg g
  constructor
  · have : |g| ≤ C := by nlinarith [mul_nonneg (sq_nonneg u) g0]
    nlinarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hu]
    nlinarith

/-- The lift of the velocity of a stream is small near the axis and far from it, up to `ε`. -/
theorem Size.lift_le {ν ε A : ℝ} {φ : Pt → ℝ} (h : Size A φ) (hε : 0 < ε) (τ : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    ‖lift ν ε (vec (vel ε φ)) τ y‖ ≤ 2 * A * (ε * cylRad y) + A * ε ∧
    ‖lift ν ε (vec (vel ε φ)) τ y‖ ≤ 2 * A * (ε * cylRad y)⁻¹ + A * ε := by
  have hρ : 0 < cylRad y := (RayC.cylRad_nonneg y).lt_of_ne' hy
  have hp : 0 < ε * cylRad y := mul_pos hε hρ
  set x := chartOf ν ε τ y with hxd
  have e2 : x.2.2 = ((ε * cylRad y) ^ 2)⁻¹ := rfl
  have hx : x ∈ ages := by show 0 < x.2.2; rw [e2]; positivity
  have a0 := h.eta x hx
  have a1 := h.phase x hx
  have a2 := h.axial x hx
  rw [e2, sqrt_age hρ hε] at a2
  rw [e2, ← inv_pow] at a0 a1
  obtain ⟨b0, b0'⟩ := weight_le (inv_pos.2 hp) a0
  obtain ⟨b1, b1'⟩ := weight_le (inv_pos.2 hp) a1
  rw [inv_inv] at b0' b1'
  have key : ‖lift ν ε (vec (vel ε φ)) τ y‖ ≤ (ε * cylRad y)⁻¹ * |pd 1 φ x| + (ε * cylRad y)⁻¹ * |pd 0 φ x| + A * ε := by
    rw [lift_eq hε _ _ hy, norm_smul, norm_fr, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    show √(((ε * cylRad y) ^ 2)⁻¹) * ‖vec (vel ε φ) x‖ ≤ _
    rw [sqrt_age hρ hε]
    have n := norm_V2_le (vec (vel ε φ) x)
    have n0 : |vec (vel ε φ) x 0| = |pd 1 φ x| := by
      show |vel ε φ 0 x| = _
      rw [vel_zero, abs_neg]
    have n1 : |vec (vel ε φ) x 1| ≤ |pd 0 φ x| + ε * |NoFeller.axial φ x| := by
      show |vel ε φ 1 x| ≤ _
      rw [vel_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul ε, abs_of_pos hε]
    have i0 : 0 ≤ (ε * cylRad y)⁻¹ := (inv_pos.2 hp).le
    calc _ ≤ (ε * cylRad y)⁻¹ * (|pd 1 φ x| + (|pd 0 φ x| + ε * |NoFeller.axial φ x|)) := by
          refine mul_le_mul_of_nonneg_left (n.trans ?_) i0
          rw [n0]; linarith
      _ = (ε * cylRad y)⁻¹ * |pd 1 φ x| + (ε * cylRad y)⁻¹ * |pd 0 φ x|
          + ((ε * cylRad y)⁻¹ * |NoFeller.axial φ x|) * ε := by ring
      _ ≤ _ := by gcongr
  constructor <;> linarith

/-- An inequality of continuous functions off the axis holds everywhere. -/
theorem le_of_off {f g : ℝ × E3 → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ RawSob.off, f x ≤ g x)
    (x : ℝ × E3) : f x ≤ g x :=
  closure_minimal (t := {x | f x ≤ g x}) (fun x hx => h x hx) (isClosed_le hf hg) (RawSob.dense_off x)

/-- The raw field near the axis: the bound holds on the axis as well. -/
theorem raw_near {D : Train} {Y : TrainPressure D} (W : RawLift D Y) {ν ε A : ℝ} (h : Size A (D.ψ ν)) (hν : 0 < ν)
    (hν' : ν < W.νR) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (τ : ℝ) (y : E3) :
    ‖W.raw ν ε τ y‖ ≤ 2 * A * (ε * cylRad y) + A * ε := by
  have c1 : Continuous fun x : ℝ × E3 => ‖W.raw ν ε x.1 x.2‖ := (W.raw_smooth ν ε hν hν' hε hε').continuous.norm
  have c2 : Continuous fun x : ℝ × E3 => 2 * A * (ε * cylRad x.2) + A * ε := by
    have h0 : Continuous fun x : ℝ × E3 => cylRad x.2 := RawSob.continuous_cylRad.comp continuous_snd
    fun_prop
  have hs : ∀ x ∈ RawSob.off, ‖W.raw ν ε x.1 x.2‖ ≤ 2 * A * (ε * cylRad x.2) + A * ε := by
    intro x hx
    have e := W.raw_eq ν ε hν hν' hε hε' x.1 x.2 hx
    have l := (h.lift_le (ν := ν) hε x.1 hx).1
    rw [e]
    exact l
  exact le_of_off c1 c2 hs (τ, y)

/-- The raw field far from the axis. -/
theorem raw_far {D : Train} {Y : TrainPressure D} (W : RawLift D Y) {ν ε A : ℝ} (h : Size A (D.ψ ν)) (hν : 0 < ν)
    (hν' : ν < W.νR) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (τ : ℝ) {y : E3} (hy : cylRad y ≠ 0) :
    ‖W.raw ν ε τ y‖ ≤ 2 * A * (ε * cylRad y)⁻¹ + A * ε := by
  rw [W.raw_eq ν ε hν hν' hε hε' τ y hy]
  exact (h.lift_le hε τ hy).2

/-! ### Interpolation -/

/-- A field that is small at distance at most one and has a bounded second derivative has a small gradient. -/
theorem grad_interp {f : E3 → E3} (hf : ContDiff ℝ ∞ f) {M κ h : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M)
    (h0 : 0 < h) (y : E3) (hκ : ∀ w, ‖w‖ ≤ h → ‖f (y + w)‖ ≤ κ) : ‖fderiv ℝ f y‖ ≤ 2 * κ / h + M * h := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ 0 (by simpa using h0.le))
  have d1 : Differentiable ℝ f := hf.differentiable (by simp)
  have d2 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have b2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := fun z => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM z
  have l2 : ∀ z, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ M * ‖z - y‖ := fun z =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun u _ => d2 u) (fun u _ => b2 u) (mem_univ y) (mem_univ z)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hw : ‖h • v‖ = h := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg h0.le]
  have t : ‖f (y + h • v) - f y - fderiv ℝ f y (y + h • v - y)‖ ≤ M * h * ‖y + h • v - y‖ := by
    refine (convex_closedBall y h).norm_image_sub_le_of_norm_fderiv_le' (fun u _ => d1 u) (fun u hu => ?_)
      (Metric.mem_closedBall_self h0.le) (by rw [mem_closedBall_iff_norm]; simp [hw])
    refine (l2 u).trans ?_
    gcongr
    exact mem_closedBall_iff_norm.1 hu
  rw [add_sub_cancel_left, hw, map_smul] at t
  have k1 := hκ (h • v) hw.le
  have k2 := hκ 0 (by simpa using h0.le)
  rw [add_zero] at k2
  have t2 : ‖h • fderiv ℝ f y v‖ ≤ 2 * κ + M * h * h := by
    have e : h • fderiv ℝ f y v = f (y + h • v) - f y - (f (y + h • v) - f y - h • fderiv ℝ f y v) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (f (y + h • v)) (f y)
    linarith
  rw [norm_smul, Real.norm_of_nonneg h0.le] at t2
  have e : 2 * κ / h + M * h = (2 * κ + M * h * h) / h := by field_simp
  rw [e, le_div_iff₀ h0, mul_comm]
  exact t2

/-- **Outside the rings the gradient of the raw field is small.** -/
theorem rings_of {D : Train} {Y : TrainPressure D} (W : RawLift D Y) {ν A : ℝ} (hA : 0 ≤ A) (h : Size A (D.ψ ν))
    (hν : 0 < ν) (hν' : ν < W.νR) {r : ℝ} (hr : 0 < r) : ∃ L ≥ 1, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ τ y,
      (ε * cylRad y < 1 / L ∨ L < ε * cylRad y) → ‖fderiv ℝ (W.raw ν ε τ) y‖ ≤ r := by
  obtain ⟨M, hM⟩ := W.raw_bounded_fixed ν hν hν' 2
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (1 / 2) (by norm_num) le_rfl 0 0)
  -- the step
  set s := min 1 (r / (2 * (M + 1))) with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := min_le_left _ _
  have s2 : M * s ≤ r / 2 := by
    calc M * s ≤ (M + 1) * (r / (2 * (M + 1))) := by gcongr; linarith; exact min_le_right _ _
      _ = _ := by field_simp
  -- the size that is needed
  set L := max 2 (20 * (A + 1) / (r * s)) with hL
  have L2 : 2 ≤ L := le_max_left _ _
  have L0 : 0 < L := by linarith
  have L3 : 5 * A * L⁻¹ ≤ r * s / 4 := by
    have q : 20 * (A + 1) ≤ L * (r * s) := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
    rw [← div_eq_mul_inv, div_le_iff₀ L0]
    nlinarith
  refine ⟨L, by linarith, L⁻¹, inv_pos.2 L0, fun ε hε hε1 τ y hy => ?_⟩
  have hε2 : ε ≤ 1 / 2 := hε1.trans (by rw [one_div]; exact inv_anti₀ two_pos L2)
  have hεL : ε * L ≤ 1 := by
    calc ε * L ≤ L⁻¹ * L := by gcongr
      _ = 1 := inv_mul_cancel₀ L0.ne'
  have small : ∀ w, ‖w‖ ≤ s → ‖W.raw ν ε τ (y + w)‖ ≤ r * s / 4 := fun w hw => by
    refine le_trans ?_ L3
    have hw1 := hw.trans s1
    rcases hy with hy | hy
    · refine (raw_near W h hν hν' hε hε2 τ (y + w)).trans ?_
      have c : ε * cylRad (y + w) ≤ 2 * L⁻¹ := by
        calc _ ≤ ε * (cylRad y + 1) := by gcongr; exact (cylRad_add_le y w).trans (by linarith)
          _ = ε * cylRad y + ε := by ring
          _ ≤ L⁻¹ + L⁻¹ := add_le_add (by rw [← one_div]; exact hy.le) hε1
          _ = _ := by ring
      calc _ ≤ 2 * A * (2 * L⁻¹) + A * L⁻¹ := by gcongr
        _ = _ := by ring
    · have c : L / 2 ≤ ε * cylRad (y + w) := by
        calc L / 2 ≤ ε * cylRad y - ε := by linarith
          _ = ε * (cylRad y - 1) := by ring
          _ ≤ _ := by gcongr; exact (by linarith : cylRad y - 1 ≤ cylRad y - ‖w‖).trans (le_cylRad_add y w)
      have c0 : 0 < ε * cylRad (y + w) := by linarith
      have hy' : cylRad (y + w) ≠ 0 := fun h0 => by rw [h0, mul_zero] at c0; exact lt_irrefl _ c0
      refine (raw_far W h hν hν' hε hε2 τ hy').trans ?_
      have c' : (ε * cylRad (y + w))⁻¹ ≤ 2 * L⁻¹ := by
        calc _ ≤ (L / 2)⁻¹ := inv_anti₀ (by linarith) c
          _ = _ := by rw [inv_div]; ring
      calc _ ≤ 2 * A * (2 * L⁻¹) + A * L⁻¹ := by gcongr
        _ = _ := by ring
  have sm : ContDiff ℝ ∞ (W.raw ν ε τ) :=
    (W.raw_smooth ν ε hν hν' hε hε2).comp (contDiff_const.prodMk contDiff_id)
  refine (grad_interp sm (fun z => hM ε hε hε2 τ z) s0 y small).trans ?_
  have e : 2 * (r * s / 4) / s = r / 2 := by field_simp; norm_num
  rw [e]; linarith

end NoFeller.RawC
