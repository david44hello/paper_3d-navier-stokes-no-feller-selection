-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.DatumClass

@[expose] public section

/-!
# Functions of the class are smooth away from zero, with homogeneous bounds

The decay in `η` makes the functions vanish to second order at the axis, away from zero.
-/

namespace NoFeller.Ray.Dat

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {e : ℝ} {a : ℕ} {G1 G2 : ℝ × E3 → ℝ}

theorem cylRad_nonneg3 (y : E3) : 0 ≤ cylRad y := Real.sqrt_nonneg _

theorem norm_le_cyl (y : E3) : ‖y‖ ≤ cylRad y + |y 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 := cylRad_nonneg3 y
  have h1 := cylRad_sq y
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (y 2), sq_abs (y 2)]

theorem cylRad_le_norm (y : E3) : cylRad y ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (y 2)]

/-- The third coordinate in the chart. -/
theorem third_coord (he : 0 < e) {p : ℝ × E3} (hp : p ∈ OffAx) : |p.2 2| = e * cylRad p.2 * |(chU e p).2.1| := by
  have h0 := cylRad_pos hp
  have h1 : p.2 2 = e * cylRad p.2 * (chU e p).2.1 := by simp only [chU]; field_simp
  conv_lhs => rw [h1]
  rw [abs_mul, abs_of_pos (by positivity)]

theorem zero_on_axis {x0 : E3} (h : cylRad x0 = 0) : x0 0 = 0 ∧ x0 1 = 0 := by
  have := cylRad_sq x0
  rw [h] at this
  constructor <;> nlinarith [sq_nonneg (x0 0), sq_nonneg (x0 1)]

/-- The homogeneous bound. -/
theorem HC.norm_bound (he : 0 < e) (h : HC e a G1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, x ≠ 0 → |G1 (0, x)| ≤ C * ‖x‖⁻¹ ^ (a + 1) := by
  obtain ⟨C, c0, hC⟩ := h.bound he 0
  obtain ⟨C', c0', hC'⟩ := h.bound he (a + 1)
  refine ⟨2 ^ (a + 1) * (C + e ^ (a + 1) * C'), by positivity, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  by_cases hp : ((0, x) : ℝ × E3) ∈ OffAx
  · have h0 : 0 < cylRad x := cylRad_pos hp
    have h1 := hC _ hp
    have h2 := hC' _ hp
    simp only [pow_zero, one_mul] at h1
    have h3 := third_coord he hp
    simp only at h1 h2 h3
    set et := |(chU e (0, x)).2.1|
    have hz : 0 ≤ et := abs_nonneg _
    have k1 : cylRad x ^ (a + 1) * |G1 (0, x)| ≤ C := by
      calc _ ≤ cylRad x ^ (a + 1) * (C * (cylRad x)⁻¹ ^ (a + 1)) := by gcongr
        _ = C := by rw [inv_pow]; field_simp
    have k2 : |x 2| ^ (a + 1) * |G1 (0, x)| ≤ e ^ (a + 1) * C' := by
      rw [h3]
      calc _ = (e * cylRad x) ^ (a + 1) * (et ^ (a + 1) * |G1 (0, x)|) := by ring
        _ ≤ (e * cylRad x) ^ (a + 1) * (C' * (cylRad x)⁻¹ ^ (a + 1)) := by gcongr
        _ = _ := by rw [inv_pow, mul_pow]; field_simp
    have k3 : ‖x‖ ^ (a + 1) ≤ 2 ^ (a + 1) * (cylRad x ^ (a + 1) + |x 2| ^ (a + 1)) := by
      have := pow_le_pow_left₀ hn.le (norm_le_cyl x) (a + 1)
      refine this.trans ((add_pow_le h0.le (abs_nonneg _) (a + 1)).trans ?_)
      gcongr
      · norm_num
      · omega
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = ‖x‖ ^ (a + 1) * |G1 (0, x)| := by ring
      _ ≤ 2 ^ (a + 1) * (cylRad x ^ (a + 1) + |x 2| ^ (a + 1)) * |G1 (0, x)| := by gcongr
      _ = 2 ^ (a + 1) * (cylRad x ^ (a + 1) * |G1 (0, x)| + |x 2| ^ (a + 1) * |G1 (0, x)|) := by ring
      _ ≤ _ := by gcongr
  · rw [h.axis hp, abs_zero]; positivity

/-- At the axis, away from zero, a function of the class has derivative zero. -/
theorem HC.deriv_axis (he : 0 < e) (h : HC e a G1) {x0 : E3} (hx : x0 ≠ 0) (h0 : cylRad x0 = 0) :
    HasFDerivAt (fun x : E3 => G1 (0, x)) (0 : E3 →L[ℝ] ℝ) x0 := by
  obtain ⟨C, c0, hC⟩ := h.bound he (a + 3)
  obtain ⟨z0, z1⟩ := zero_on_axis h0
  have hz : x0 2 ≠ 0 := fun h2 => hx (by ext i; fin_cases i <;> assumption)
  have hz' : 0 < |x0 2| := abs_pos.2 hz
  refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound (C * (2 * e / |x0 2|) ^ (a + 3)) ?_) one_lt_two
  have hv : ∀ᶠ x : E3 in 𝓝 x0, |x0 2| / 2 < |x 2| := by
    have hc : Continuous fun x : E3 => |x 2| := (contDiff_coord3 2).continuous.abs
    exact hc.continuousAt.eventually_const_lt (by linarith)
  filter_upwards [hv] with x h2
  have hsq : ‖‖x - x0‖ ^ 2‖ = ‖x - x0‖ ^ 2 := Real.norm_of_nonneg (by positivity)
  rw [hsq, Real.norm_eq_abs]
  by_cases hp : ((0, x) : ℝ × E3) ∈ OffAx
  · have r0 : 0 < cylRad x := cylRad_pos hp
    have h1 := hC _ hp
    have h3 := third_coord he hp
    simp only at h1 h3
    set et := |(chU e (0, x)).2.1|
    have hc : cylRad x ≤ ‖x - x0‖ := by
      have : cylRad x = cylRad (x - x0) := by simp [cylRad, z0, z1]
      rw [this]; exact cylRad_le_norm _
    have p2 : 0 < |x 2| := by linarith
    have k1 : |x 2| ^ (a + 3) * |G1 (0, x)| ≤ e ^ (a + 3) * C * cylRad x ^ 2 := by
      rw [h3]
      calc _ = (e * cylRad x) ^ (a + 3) * (et ^ (a + 3) * |G1 (0, x)|) := by ring
        _ ≤ (e * cylRad x) ^ (a + 3) * (C * (cylRad x)⁻¹ ^ (a + 1)) := by gcongr
        _ = _ := by
          rw [inv_pow, mul_pow, show a + 3 = (a + 1) + 2 from rfl, pow_add (cylRad x)]
          field_simp
    have k2 : (|x0 2| / 2) ^ (a + 3) * |G1 (0, x)| ≤ e ^ (a + 3) * C * cylRad x ^ 2 :=
      le_trans (by gcongr) k1
    have k3 : |G1 (0, x)| ≤ e ^ (a + 3) * C * cylRad x ^ 2 / (|x0 2| / 2) ^ (a + 3) := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact k2
    calc _ ≤ _ := k3
      _ = C * (2 * e / |x0 2|) ^ (a + 3) * cylRad x ^ 2 := by
        rw [div_pow, div_pow, mul_pow]; field_simp
      _ ≤ _ := by gcongr
  · rw [h.axis hp, abs_zero]; positivity

/-- The coordinate functional. -/
noncomputable def prj (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

theorem vec_sum (v : E3) : v = ∑ k, v k • ue k := by
  ext i; fin_cases i <;> simp [ue, Fin.sum_univ_three]

/-- **The derivative of a function of the class**, at every point except zero. -/
theorem HC.hasFDerivAt (he : 0 < e) (h : HC e a G1) : ∃ G2 : Fin 3 → ℝ × E3 → ℝ, (∀ k, HC e (a + 1) (G2 k)) ∧
    ∀ x : E3, x ≠ 0 → HasFDerivAt (fun x : E3 => G1 (0, x)) (∑ k, G2 k (0, x) • prj k) x := by
  choose G2 h2 e2 using h.deriv he
  refine ⟨G2, h2, fun x hx => ?_⟩
  by_cases hp : ((0, x) : ℝ × E3) ∈ OffAx
  · have h1 := ((h.smooth he hp).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun x : E3 => ((0, x) : ℝ × E3)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
      (ContinuousLinearMap.inr ℝ ℝ E3).hasFDerivAt
    refine (h1.comp x h3).congr_fderiv ?_
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have e3 : ((0, v) : ℝ × E3) = ∑ k, v k • ((0, ue k) : ℝ × E3) := by
      conv_lhs => rw [vec_sum v]
      simp [Fin.sum_univ_three]
    rw [e3, map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ContinuousLinearMap.smul_apply, ← e2 k _ hp]
    simp [dX, prj, mul_comm]
  · refine (h.deriv_axis he hx (not_not.1 hp)).congr_fderiv ?_
    simp [(h2 _).axis hp]

/-- **Smooth away from zero.** -/
theorem HC.contDiffOn (he : 0 < e) (n : ℕ) : ∀ {a : ℕ} {G1 : ℝ × E3 → ℝ}, HC e a G1 →
    ContDiffOn ℝ n (fun x : E3 => G1 (0, x)) {0}ᶜ := by
  induction n with
  | zero =>
    intro a G1 h
    obtain ⟨G2, -, hd⟩ := h.hasFDerivAt he
    exact contDiffOn_zero.2 fun x hx => (hd x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro a G1 h
    obtain ⟨G2, h2, hd⟩ := h.hasFDerivAt he
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
    have h3 : ContDiffOn ℝ n (fun x : E3 => ∑ k, G2 k (0, x) • prj k) {0}ᶜ :=
      ContDiffOn.sum fun k _ => (ih (h2 k)).smul contDiffOn_const
    exact h3.congr fun x hx => (hd x hx).fderiv

/-- **The homogeneous bounds of all derivatives.** -/
theorem HC.iter_bound (he : 0 < e) (n : ℕ) : ∀ {a : ℕ} {G1 : ℝ × E3 → ℝ}, HC e a G1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : E3, x ≠ 0 → ‖iteratedFDeriv ℝ n (fun x : E3 => G1 (0, x)) x‖ ≤ C * ‖x‖⁻¹ ^ (a + 1 + n) := by
  induction n with
  | zero =>
    intro a G1 h
    obtain ⟨C, c0, hC⟩ := h.norm_bound he
    exact ⟨C, c0, fun x hx => by rw [norm_iteratedFDeriv_zero, add_zero]; exact hC x hx⟩
  | succ n ih =>
    intro a G1 h
    obtain ⟨G2, h2, hd⟩ := h.hasFDerivAt he
    choose C c0 hC using fun k => ih (h2 k)
    refine ⟨∑ k, ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (prj k)‖ * C k,
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (c0 k), fun x hx => ?_⟩
    have ho : {(0 : E3)}ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
    have e1 : fderiv ℝ (fun x : E3 => G1 (0, x)) =ᶠ[𝓝 x]
        ∑ k, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (prj k)) ∘ fun x : E3 => G2 k (0, x) := by
      filter_upwards [ho] with y hy
      rw [(hd y hy).fderiv, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp
    have sm : ∀ k, ContDiffAt ℝ n (fun x : E3 => G2 k (0, x)) x := fun k => ((h2 k).contDiffOn he n).contDiffAt ho
    rw [← norm_iteratedFDeriv_fderiv, (e1.iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_sum_apply fun k _ => (ContinuousLinearMap.contDiff _).contDiffAt.comp x (sm k), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (sm k) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (hC k x hx).trans (le_of_eq ?_)
    congr 2; ring

end NoFeller.Ray.Dat
