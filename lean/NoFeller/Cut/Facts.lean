-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.HeatOne
public import NoFeller.Cut.LTwo
public import NoFeller.Cut.FromProfile

@[expose] public section

/-!
# Uniform bounds for the background and the mode
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

theorem cast_pow_one (x : ℝ) (hx : 0 ≤ x) : x ^ (-(1 + ((0 : ℕ) : ℝ)) : ℝ) = x⁻¹ := by
  rw [Nat.cast_zero, add_zero, Real.rpow_neg hx, Real.rpow_one]

theorem cast_pow_two (x : ℝ) (hx : 0 ≤ x) : x ^ (-(1 + ((1 : ℕ) : ℝ)) : ℝ) = x⁻¹ ^ 2 := by
  rw [Nat.cast_one, Real.rpow_neg hx, inv_pow]; norm_num

/-- The rescaled data have uniform bounds. -/
theorem exists_hom (Q : Profile lam) : ∃ C₀ C₁, ∀ τ, Hom1 (zoom Q.A τ) C₀ C₁ := by
  obtain ⟨C, hC⟩ := Q.A_bound 0
  obtain ⟨C', hC'⟩ := Q.A_bound 1
  have ha : ∀ x, x ≠ 0 → ‖Q.A x‖ ≤ |C| * ‖x‖⁻¹ := fun x hx => by
    have := hC x hx
    rw [norm_iteratedFDeriv_zero, cast_pow_one _ (norm_nonneg x)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hb : ∀ x, x ≠ 0 → ‖fderiv ℝ Q.A x‖ ≤ |C'| * ‖x‖⁻¹ ^ 2 := fun x hx => by
    have := hC' x hx
    rw [norm_iteratedFDeriv_one, cast_pow_two _ (norm_nonneg x)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
  refine ⟨|C|, |C'|, fun τ => ?_⟩
  set c := Real.exp (τ / 2) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hne : ∀ {x : E3}, x ≠ 0 → c • x ≠ 0 := fun hx => smul_ne_zero hc0.ne' hx
  refine ⟨abs_nonneg _, abs_nonneg _, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ContDiffOn ℝ 1 Q.A {0}ᶜ := Q.A_smooth.of_le (by simp)
    have h2 : ContDiffOn ℝ 1 (fun y : E3 => Q.A (c • y)) {0}ᶜ :=
      h1.comp (contDiff_const_smul (𝕜 := ℝ) c).contDiffOn fun x hx => hne hx
    exact (contDiffOn_const (c := c)).smul h2
  · rw [zoom, ← hc, norm_smul, Real.norm_of_nonneg hc0.le]
    refine (mul_le_mul_of_nonneg_left (ha _ (hne hx)) hc0.le).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_inv]; field_simp
  · have h1 : fderiv ℝ (zoom Q.A τ) x = c • c • fderiv ℝ Q.A (c • x) := by
      have h2 : zoom Q.A τ = fun y => c • Q.A (c • y) := rfl
      have h3 : DifferentiableAt ℝ (fun y => Q.A (c • y)) x := by
        have := (Q.A_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hne hx))).differentiableAt
          (by simp)
        exact this.comp x (differentiableAt_id.const_smul c)
      rw [h2, fderiv_fun_const_smul h3, fderiv_comp_smul]
    rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg hc0.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ (hne hx)) hc0.le)
      hc0.le).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_inv]; field_simp

/-- The remainder of the background. -/
noncomputable def Wr (Q : Profile lam) (τ : ℝ) (y : E3) : E3 := Q.U τ y - heatOne (zoom Q.A τ) y

theorem zoom_periodic (Q : Profile lam) (τ : ℝ) : zoom Q.A (τ + Q.per) = zoom Q.A τ := by
  funext y
  have e1 : Real.exp ((τ + Q.per) / 2) = Real.exp (Q.per / 2) * Real.exp (τ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [zoom, zoom, e1, ← smul_smul (Real.exp (Q.per / 2)) (Real.exp (τ / 2)) y, Q.A_homogeneous,
    smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (Real.exp (τ / 2)), ← mul_assoc, ← Real.exp_add]
  rw [show Q.per / 2 + -Q.per / 2 = 0 by ring, Real.exp_zero, one_mul]

theorem Wr_periodic (Q : Profile lam) (τ : ℝ) : Wr Q (τ + Q.per) = Wr Q τ := by
  funext y; rw [Wr, Wr, Q.U_periodic, zoom_periodic]

/-- The bounds that are used of the background. -/
structure BgBounds (Q : Profile lam) (M : ℝ) : Prop where
  pos : 0 < M
  hom : ∀ τ, Hom1 (zoom Q.A τ) M M
  sup : ∀ τ y, ‖Q.U τ y‖ ≤ M
  heat : ∀ τ y, ‖heatOne (zoom Q.A τ) y‖ ≤ M * (1 + ‖y‖)⁻¹
  rem_sup : ∀ τ y, ‖Wr Q τ y‖ ≤ M
  rem_L2 : ∀ τ, eLpNorm (Wr Q τ) 2 volume ≤ ENNReal.ofReal M
  diff_L2 : ∀ τ, eLpNorm (fun y => Q.U τ y - zoom Q.A τ y) 2 volume ≤ ENNReal.ofReal M
  grad_L2 : ∀ τ, eLpNorm (fderiv ℝ (Q.U τ)) 2 volume ≤ ENNReal.ofReal M

theorem Hom1.mono {a : E3 → E3} {C₀ C₁ D₀ D₁ : ℝ} (h : Hom1 a C₀ C₁) (h0 : C₀ ≤ D₀)
    (h1 : C₁ ≤ D₁) : Hom1 a D₀ D₁ where
  C₀_nonneg := h.C₀_nonneg.trans h0
  C₁_nonneg := h.C₁_nonneg.trans h1
  smooth := h.smooth
  size x hx := (h.size x hx).trans (mul_le_mul_of_nonneg_right h0 (by positivity))
  grad x hx := (h.grad x hx).trans (mul_le_mul_of_nonneg_right h1 (by positivity))

theorem tail_Wr (Q : Profile lam) :
    (∃ N, 0 ≤ N ∧ ∀ τ, eLpNorm (Wr Q τ) 2 volume ≤ ENNReal.ofReal N) ∧
      ∀ ε, 0 < ε → ∃ r, 0 < r ∧ ∀ τ,
        eLpNorm (Wr Q τ) 2 (volume.restrict {y : E3 | r ≤ ‖y‖}) ≤ ENNReal.ofReal ε := by
  obtain ⟨h1, h2⟩ := Q.remainder 0 (by norm_num)
  have e : ∀ (g h : E3 → E3) y, ‖iteratedFDeriv ℝ 0 g y - iteratedFDeriv ℝ 0 h y‖
      = ‖g y - h y‖ := fun g h y => by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, comp_apply, comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map]
  have hmeas : ∀ τ, AEStronglyMeasurable (Wr Q τ) volume := fun τ => by
    have h3 := (h1 τ).aestronglyMeasurable
    rw [iteratedFDeriv_zero_eq_comp] at h3
    have := (continuousMultilinearCurryFin0 ℝ E3 E3).continuous.comp_aestronglyMeasurable h3
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Wr]
  refine periodic_L2 Q.per_pos (Wr_periodic Q) (fun τ => ?_) (fun τ₀ => ?_)
  · refine memLp_iff.2 ((eLpNorm_mono (hmeas τ) fun y => ?_).trans_lt (memLp_iff.1 (h1 τ)))
    rw [norm_iteratedFDeriv_zero]; exact le_rfl
  · refine (h2 τ₀).congr fun τ => ?_
    have m1 := ((h1 τ).sub (h1 τ₀)).aestronglyMeasurable
    exact eLpNorm_congr_norm_ae m1 ((hmeas τ).sub (hmeas τ₀)) (Eventually.of_forall fun y => e _ _ y)

theorem exists_bgBounds (Q : Profile lam) : ∃ M, BgBounds Q M := by
  obtain ⟨C₀, C₁, hom⟩ := exists_hom Q
  obtain ⟨MU, hMU⟩ := Q.U_bounded 0
  obtain ⟨Ch, hCh, hh⟩ := heat_size
  obtain ⟨Cd, hCd, hd⟩ := heat_L2
  obtain ⟨⟨NW, hNW, hW⟩, -⟩ := tail_Wr Q
  obtain ⟨h1, h2⟩ := Q.remainder 1 (by norm_num)
  have per1 : ∀ τ, (iteratedFDeriv ℝ 1 fun y => Q.U (τ + Q.per) y - heatOne (zoom Q.A (τ + Q.per)) y)
      = iteratedFDeriv ℝ 1 fun y => Q.U τ y - heatOne (zoom Q.A τ) y := fun τ => by
    rw [Q.U_periodic, zoom_periodic]
  obtain ⟨⟨NG, hNG, hG⟩, -⟩ := periodic_L2 Q.per_pos per1 h1 h2
  have h0 := (hom 0).C₀_nonneg
  have h1' := (hom 0).C₁_nonneg
  have sup0 : ∀ τ y, ‖Q.U τ y‖ ≤ |MU| := fun τ y => by
    have := hMU τ y; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have heat0 : ∀ τ y, ‖heatOne (zoom Q.A τ) y‖ ≤ Ch * C₀ * (1 + ‖y‖)⁻¹ := fun τ y => hh (hom τ) y
  have inv1 : ∀ y : E3, (1 + ‖y‖)⁻¹ ≤ 1 := fun y =>
    inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])
  have dU : ∀ τ, Differentiable ℝ (Q.U τ) := fun τ => diff_of_smooth (slice_smooth Q.U_smooth τ)
  set M := 1 + C₀ + C₁ + |MU| + Ch * C₀ + NW + (NW + Cd * (C₀ + C₁)) + (NG + Cd * (C₀ + C₁))
  have p1 : 0 ≤ Cd * (C₀ + C₁) := by positivity
  have p2 : 0 ≤ Ch * C₀ := by positivity
  have p3 := abs_nonneg MU
  refine ⟨M, by positivity, fun τ => (hom τ).mono (by linarith) (by linarith),
    fun τ y => (sup0 τ y).trans (by linarith), fun τ y => (heat0 τ y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun τ y => ?_,
    fun τ => (hW τ).trans (ENNReal.ofReal_le_ofReal (by linarith)), fun τ => ?_, fun τ => ?_⟩
  · have a1 : Ch * C₀ * (1 + ‖y‖)⁻¹ ≤ Ch * C₀ := mul_le_of_le_one_right p2 (inv1 y)
    refine (norm_sub_le _ _).trans ((add_le_add (sup0 τ y) ((heat0 τ y).trans a1)).trans ?_)
    linarith
  · have a1 := eLpNorm_add_ofReal hNW p1 (hW τ) (hd (hom τ)).1
    refine le_trans (le_of_eq ?_) (a1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    congr 1; funext y; simp only [Wr]; abel
  · have a0 : eLpNorm (fderiv ℝ (Wr Q τ)) 2 volume ≤ ENNReal.ofReal NG := by
      refine (eLpNorm_mono (measurable_fderiv ℝ _).aestronglyMeasurable fun y => ?_).trans (hG τ)
      rw [norm_iteratedFDeriv_one]; exact le_rfl
    have a1 := eLpNorm_add_ofReal hNG p1 a0 (hd (hom τ)).2
    refine le_trans (le_of_eq ?_) (a1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    congr 1; funext y
    have d1 := (heat_hasFDerivAt (hom τ) y).differentiableAt
    have : fderiv ℝ (Wr Q τ) y = fderiv ℝ (Q.U τ) y - fderiv ℝ (heatOne (zoom Q.A τ)) y :=
      fderiv_fun_sub (dU τ y) d1
    rw [this, sub_add_cancel]

/-- The bounds that are used of the mode. -/
structure ModeBounds (Q : Profile lam) (M : ℝ) : Prop where
  pos : 0 < M
  sup : ∀ τ y, ‖Q.B τ y‖ ≤ M
  L2 : ∀ τ, eLpNorm (Q.B τ) 2 volume ≤ ENNReal.ofReal M
  grad_L2 : ∀ τ, eLpNorm (fderiv ℝ (Q.B τ)) 2 volume ≤ ENNReal.ofReal M

theorem compactRange_bound {f : ℝ → E3 → E3} (h : CompactRange f) (k : ℕ) :
    ∃ N, 0 ≤ N ∧ ∀ τ, eLpNorm (iteratedFDeriv ℝ k (f τ)) 2 volume ≤ ENNReal.ofReal N := by
  obtain ⟨h1, h2⟩ := h k
  obtain ⟨N, hN⟩ := h2.isBounded.exists_norm_le
  refine ⟨|N|, abs_nonneg _, fun τ => ?_⟩
  have h3 := hN ((h1 τ).toLp _) ⟨τ, (h1 τ).coeFn_toLp⟩
  rw [Lp.norm_toLp] at h3
  rw [← ENNReal.ofReal_toReal (memLp_iff.1 (h1 τ)).ne]
  exact ENNReal.ofReal_le_ofReal (h3.trans (le_abs_self N))

theorem abs_dd_dd_le {f : E3 → E3} (hf : ContDiff ℝ ∞ f) (i j k : Fin 3) (x : E3) :
    |dd i (dd j fun y => f y k) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have e : dd i (dd j fun y => f y k) x = iteratedFDeriv ℝ 2 f x ![ee i, ee j] k := by
    rw [iteratedFDeriv_two_apply]
    have h1 : ContDiff ℝ ∞ fun y => fderiv ℝ f y (ee j) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h2 : (dd j fun y => f y k) = fun y => fderiv ℝ f y (ee j) k :=
      funext fun y => (fderiv_apply_coord (diff_of_smooth hf y) _ k).symm
    have h3 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      diff_of_smooth (hf.fderiv_right (m := ∞) (by simp)) x
    rw [h2, dd, ← fderiv_apply_coord (diff_of_smooth h1 x),
      fderiv_clm_apply h3 (differentiableAt_const _)]
    simp
  rw [e]
  refine (abs_coord_le _ k).trans ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
  simp [Fin.prod_univ_two]

theorem exists_modeBounds (Q : Profile lam) : ∃ M, ModeBounds Q M := by
  obtain ⟨N0, hN0, h0⟩ := compactRange_bound Q.B_compact 0
  obtain ⟨N1, hN1, h1⟩ := compactRange_bound Q.B_compact 1
  obtain ⟨N2, hN2, h2⟩ := compactRange_bound Q.B_compact 2
  obtain ⟨C, hC, hs⟩ := sup_bound
  have hB : ∀ τ, ContDiff ℝ ∞ (Q.B τ) := fun τ => slice_smooth Q.B_smooth τ
  have b0 : ∀ τ, eLpNorm (Q.B τ) 2 volume ≤ ENNReal.ofReal N0 := fun τ =>
    (eLpNorm_mono (hB τ).continuous.aestronglyMeasurable fun y => by
      rw [norm_iteratedFDeriv_zero]).trans (h0 τ)
  have b1 : ∀ τ, eLpNorm (fderiv ℝ (Q.B τ)) 2 volume ≤ ENNReal.ofReal N1 := fun τ =>
    (eLpNorm_mono (measurable_fderiv ℝ _).aestronglyMeasurable fun y => by
      rw [norm_iteratedFDeriv_one]).trans (h1 τ)
  have b2 : ∀ τ k, eLpNorm (lap fun y => Q.B τ y k) 2 volume ≤ ENNReal.ofReal (3 * N2) := by
    intro τ k
    rw [ENNReal.ofReal_mul (by norm_num)]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (smooth_lap (smooth_comp (hB τ) k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) 2).trans (mul_le_mul_right (h2 τ) _)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |dd i (dd i fun y => Q.B τ y k) x| ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 (Q.B τ) x‖ :=
          Finset.sum_le_sum fun i _ => abs_dd_dd_le (hB τ) i i k x
      _ = 3 * ‖iteratedFDeriv ℝ 2 (Q.B τ) x‖ := by simp
  have b3 : ∀ τ k, eLpNorm (fun y => Q.B τ y k) 2 volume ≤ ENNReal.ofReal N0 := fun τ k =>
    (eLpNorm_mono (smooth_comp (hB τ) k).continuous.aestronglyMeasurable
      fun y => abs_coord_le _ k).trans (b0 τ)
  refine ⟨1 + N0 + N1 + 3 * (C * (N0 + 3 * N2)), by positivity, fun τ y => ?_,
    fun τ => (b0 τ).trans (ENNReal.ofReal_le_ofReal ?_),
    fun τ => (b1 τ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine (norm_le_sum _).trans ((Finset.sum_le_sum fun k _ => hs (smooth_comp (hB τ) k) hN0
      (by positivity) (b3 τ k) (b2 τ k) y).trans ?_)
    simp; positivity
  · have : 0 ≤ 3 * (C * (N0 + 3 * N2)) := by positivity
    linarith
  · have : 0 ≤ 3 * (C * (N0 + 3 * N2)) := by positivity
    linarith

end NoFeller.Cut
