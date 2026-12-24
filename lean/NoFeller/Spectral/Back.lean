-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Words
import Mathlib

@[expose] public section

/-!
# One background at viscosity one

`Back P U A` collects the properties of a single background `U` of period `P` with datum `A`. The datum is cut off near
the origin; the result `cutA A` does not depend on time.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- A smooth periodic background at viscosity one with its datum. -/
structure Back (P : ℝ) (U : ℝ → E3 → E3) (A : E3 → E3) : Prop where
  per_pos : 0 < P
  smooth : ContDiff ℝ ∞ (Function.uncurry U)
  periodic : ∀ τ, U (τ + P) = U τ
  div_free : ∀ τ y, div3 (U τ) y = 0
  bounded : ∀ k : ℕ, ∃ C, ∀ τ y, ‖iteratedFDeriv ℝ k (U τ) y‖ ≤ C
  vanishing : ∀ r > 0, ∃ L, ∀ τ y, L ≤ ‖y‖ → ‖U τ y‖ ≤ r
  equation : ∀ τ φ, Dom.space.IsSolTest φ →
    ∫ y, inner ℝ (deriv (fun r => U r y) τ - lap3 (U τ) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (U τ) y y + U τ y)) (φ y)
      = ∫ y, inner ℝ (U τ y) (fderiv ℝ φ y (U τ y))
  A_smooth : ContDiffOn ℝ ∞ A {0}ᶜ
  A_bound : ∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ j A x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ)
  A_homogeneous : ∀ x, A (Real.exp (P / 2) • x) = Real.exp (-P / 2) • A x
  A_ne_zero : ∃ x, x ≠ 0 ∧ A x ≠ 0
  remainder : ∀ k ≤ 2, (∀ τ, MemLp (iteratedFDeriv ℝ k fun y => U τ y - heatOne (zoom A τ) y) 2
      (volume : Measure E3)) ∧ ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y =>
        iteratedFDeriv ℝ k (fun z => U τ z - heatOne (zoom A τ) z) y
          - iteratedFDeriv ℝ k (fun z => U τ₀ z - heatOne (zoom A τ₀) z) y) 2
        (volume : Measure E3)) (𝓝 τ₀) (𝓝 0)

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

theorem Back.smooth_slice (h : Back P U A) (τ : ℝ) : ContDiff ℝ ∞ (U τ) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- The background has the properties that the linear theory needs. -/
theorem Back.bg (h : Back P U A) : ∃ C, Bg U C := by
  obtain ⟨C, hC⟩ := h.bounded 0
  have hb : ∀ τ y, ‖U τ y‖ ≤ C := fun τ y => by have := hC τ y; rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨|C| + 1, by positivity, fun τ => ⟨(h.smooth_slice τ).continuous.measurable, fun y => (hb τ y).trans (by linarith [le_abs_self C])⟩,
    fun τ ε hε => ?_, fun τ₀ ε hε => ?_⟩
  · obtain ⟨L, hL⟩ := h.vanishing ε hε
    exact ⟨L, hL τ⟩
  · obtain ⟨L, hL⟩ := h.vanishing (ε / 2) (by positivity)
    have hK : IsCompact (Icc (τ₀ - 1) (τ₀ + 1) ×ˢ Metric.closedBall (0 : E3) L) := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hu := hK.uniformContinuousOn_of_continuous h.smooth.continuous.continuousOn
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    filter_upwards [Metric.ball_mem_nhds τ₀ (lt_min hδ one_pos)] with τ hτ y
    rw [Metric.mem_ball, lt_min_iff] at hτ
    rcases le_total L ‖y‖ with hy | hy
    · exact (norm_sub_le _ _).trans (by linarith [hL τ y hy, hL τ₀ y hy])
    · have hy' : y ∈ Metric.closedBall (0 : E3) L := by simpa using hy
      have h1 : τ ∈ Icc (τ₀ - 1) (τ₀ + 1) := by
        have := hτ.2; rw [Real.dist_eq, abs_lt] at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have h2 := hd (τ, y) ⟨h1, hy'⟩ (τ₀, y) ⟨⟨by linarith, by linarith⟩, hy'⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hτ.1)
      rw [dist_eq_norm] at h2
      exact h2.le

/-! ### The background as a smooth coefficient -/

theorem continuous_pdw_uncurry {V : ℝ → Space3 → Space3} (hV : ContDiff ℝ ∞ (Function.uncurry V)) (i : Fin 3) (w : List (Fin 3)) :
    ContDiff ℝ ∞ fun q : ℝ × Space3 => pdw w (fun y => V q.1 y i) q.2 := by
  induction w with
  | nil => exact (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp hV
  | cons k w ih =>
    have h1 : ContDiff ℝ ∞ fun q : ℝ × Space3 => fderiv ℝ (fun q : ℝ × Space3 => pdw w (fun y => V q.1 y i) q.2) q (0, basis3 k) :=
      (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have e : (fun q : ℝ × Space3 => pdw (k :: w) (fun y => V q.1 y i) q.2) =
        fun q => fderiv ℝ (fun q : ℝ × Space3 => pdw w (fun y => V q.1 y i) q.2) q (0, basis3 k) := ?_
    · rw [e]; exact h1
    funext q
    change fderiv ℝ (pdw w fun y => V q.1 y i) q.2 (basis3 k) = _
    have h2a : HasFDerivAt (fun q : ℝ × Space3 => pdw w (fun y => V q.1 y i) q.2)
        (fderiv ℝ (fun q : ℝ × Space3 => pdw w (fun y => V q.1 y i) q.2) q) (q.1, q.2) := (ih.differentiable (by simp) q).hasFDerivAt
    have h2 := h2a.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    have h3 : fderiv ℝ (pdw w fun y => V q.1 y i) q.2 = _ := h2.fderiv
    rw [h3]; rfl

theorem Back.sc (h : Back P U A) (I : Set ℝ) : SCV U I := fun i => by
  refine ⟨fun t _ => contDiff_comp_i (h.smooth_slice t) i, fun w => (continuous_pdw_uncurry h.smooth i w).continuous.continuousOn, fun w => ?_⟩
  obtain ⟨C, hC⟩ := h.bounded w.length
  exact ⟨C, fun t _ x => (abs_pdw_le (h.smooth_slice t) i w x).trans (hC t x)⟩

theorem pdw_scale {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (c d : ℝ) (w : List (Fin 3)) (x : Space3) :
    pdw w (fun x => d * f (c • x)) x = d * c ^ w.length * pdw w f (c • x) := by
  induction w generalizing x with
  | nil => simp [pdw]
  | cons k w ih =>
    have e : pdw w (fun x => d * f (c • x)) = fun x => d * c ^ w.length * pdw w f (c • x) := funext ih
    simp only [pdw]
    rw [e]
    unfold partialDerivScalar
    have h1 : HasFDerivAt (fun x : Space3 => c • x) (c • ContinuousLinearMap.id ℝ Space3) x := (c • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
    have h2 := (((contDiff_pdw hf w).differentiable (by simp) (c • x)).hasFDerivAt.comp x h1).const_mul (d * c ^ w.length)
    have h3 : fderiv ℝ (fun x => d * c ^ w.length * pdw w f (c • x)) x = _ := h2.fderiv
    rw [h3]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, List.length_cons]
    ring

/-- The background in physical variables is a smooth coefficient on compact intervals of positive times. -/
theorem Back.sc_ph (h : Back P U A) {a b : ℝ} (ha : 0 < a) : SCV (uPh U) (Icc a b) := fun i => by
  have hs := h.sc univ i
  have hce : ContinuousOn (fun t => ce (Real.log t)) (Icc a b) :=
    continuous_ce.comp_continuousOn (Real.continuousOn_log.mono fun t ht => (ha.trans_le ht.1).ne')
  have e : ∀ t w x, pdw w (fun y => uPh U t y i) x = ce (Real.log t) * ce (Real.log t) ^ w.length * pdw w (fun y => U (Real.log t) y i) (ce (Real.log t) • x) :=
    fun t w x => pdw_scale (contDiff_comp_i (h.smooth_slice _) i) _ _ w x
  refine ⟨fun t _ => ?_, fun w => ?_, fun w => ?_⟩
  · have h1 := h.smooth_slice (Real.log t)
    unfold uPh
    generalize ce (Real.log t) = c
    fun_prop
  · simp only [e]
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (ContinuousOn.pow ?_ _)) ?_
    · exact hce.comp continuousOn_fst fun q hq => hq.1
    · exact hce.comp continuousOn_fst fun q hq => hq.1
    · refine (continuous_pdw_uncurry h.smooth i w).continuous.comp_continuousOn (f := fun q : ℝ × Space3 => (Real.log q.1, ce (Real.log q.1) • q.2)) ?_
      refine ContinuousOn.prodMk ?_ (ContinuousOn.smul (hce.comp continuousOn_fst fun q hq => hq.1) continuousOn_snd)
      exact (Real.continuousOn_log.mono fun t ht => (ha.trans_le ht.1).ne').comp continuousOn_fst fun q (hq : q ∈ Icc a b ×ˢ univ) => hq.1
  · obtain ⟨C, hC⟩ := hs.bdd w
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hce
    refine ⟨|B| * |B| ^ w.length * |C|, fun t ht x => ?_⟩
    rw [e, abs_mul, abs_mul, abs_pow]
    have h1 : |ce (Real.log t)| ≤ |B| := (hB t ht).trans (le_abs_self B)
    have h2 := (hC (Real.log t) (mem_univ _) (ce (Real.log t) • x)).trans (le_abs_self C)
    gcongr

/-! ### The datum, cut off near the origin -/

/-- The cutoff that is one on the unit ball. -/
noncomputable def bumpA : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The part of the datum away from the origin. -/
noncomputable def cutA (A : E3 → E3) (x : E3) : E3 := (1 - bumpA x) • A x

/-- The part of the datum near the origin. -/
noncomputable def nearA (A : E3 → E3) (x : E3) : E3 := bumpA x • A x

theorem nearA_add_cutA (A : E3 → E3) (x : E3) : nearA A x + cutA A x = A x := by
  unfold nearA cutA; rw [← add_smul, add_sub_cancel, one_smul]

theorem cutA_eq_zero {x : E3} (hx : ‖x‖ < 1) : cutA A x = 0 := by
  have : bumpA x = 1 := bumpA.one_of_mem_closedBall (by simpa [bumpA] using hx.le)
  rw [cutA, this, sub_self, zero_smul]

theorem cutA_eq {x : E3} (hx : 2 < ‖x‖) : cutA A x = A x := by
  have : bumpA x = 0 := bumpA.zero_of_le_dist (by simpa [bumpA] using hx.le)
  rw [cutA, this, sub_zero, one_smul]

theorem Back.contDiff_cutA (h : Back P U A) : ContDiff ℝ ∞ (cutA A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1
  · have h1 : cutA A =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact cutA_eq_zero hy
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0, norm_zero]; exact one_pos)
    have h1 : ContDiffAt ℝ ∞ A x := h.A_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
    exact (contDiffAt_const.sub bumpA.contDiff.contDiffAt).smul h1

theorem inv_pow_compare {x : E3} (hx : 1 ≤ ‖x‖) (n : ℕ) : (‖x‖ ^ n)⁻¹ ≤ 2 ^ n * ((1 + ‖x‖) ^ n)⁻¹ := by
  have h1 : 0 < ‖x‖ := by linarith
  rw [← div_eq_mul_inv, ← div_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [inv_eq_one_div, div_le_div_iff₀ h1 (by positivity)]; linarith

/-- The derivatives of the cut off datum of order `n` decay like `|x|^{-1-n}`. -/
theorem Back.cutA_decay (h : Back P U A) (i : Fin 3) (w : List (Fin 3)) :
    ∃ C, 0 ≤ C ∧ ∀ x, |pdw w (fun y => cutA A y i) x| ≤ C * ((1 + ‖x‖) ^ (1 + w.length))⁻¹ := by
  have hs := h.contDiff_cutA
  obtain ⟨C, hC⟩ := h.A_bound w.length
  have hcont := (contDiff_pdw (contDiff_comp_i hs i) w).continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|C| * 2 ^ (1 + w.length) + |B| * 3 ^ (1 + w.length), by positivity, fun x => ?_⟩
  have hpos : 0 < ((1 + ‖x‖) ^ (1 + w.length))⁻¹ := by positivity
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · have h1 : |pdw w (fun y => cutA A y i) x| ≤ |B| := (hB x (by simpa using hx)).trans (le_abs_self B)
    have h2 : (1 : ℝ) ≤ 3 ^ (1 + w.length) * ((1 + ‖x‖) ^ (1 + w.length))⁻¹ := by
      rw [← div_eq_mul_inv, ← div_pow]
      exact one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith))
    calc _ ≤ |B| * 1 := by rw [mul_one]; exact h1
      _ ≤ |B| * (3 ^ (1 + w.length) * ((1 + ‖x‖) ^ (1 + w.length))⁻¹) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ _ := by
        have : 0 ≤ |C| * 2 ^ (1 + w.length) * ((1 + ‖x‖) ^ (1 + w.length))⁻¹ := by positivity
        linarith
  · have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; linarith
    have h1 : cutA A =ᶠ[𝓝 x] A := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact cutA_eq hy
    have h2 : iteratedFDeriv ℝ w.length (cutA A) x = iteratedFDeriv ℝ w.length A x := (h1.iteratedFDeriv ℝ w.length).eq_of_nhds
    have h3 := abs_pdw_le hs i w x
    rw [h2] at h3
    have h4 := h3.trans (hC x hx0)
    have h5 : ‖x‖ ^ (-(1 + (w.length : ℝ))) = (‖x‖ ^ (1 + w.length))⁻¹ := by
      rw [show -(1 + (w.length : ℝ)) = -((1 + w.length : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
    rw [h5] at h4
    have h6 := inv_pow_compare (x := x) (by linarith) (1 + w.length)
    calc _ ≤ |C| * (‖x‖ ^ (1 + w.length))⁻¹ := h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ ≤ |C| * (2 ^ (1 + w.length) * ((1 + ‖x‖) ^ (1 + w.length))⁻¹) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ ≤ _ := by
        have : 0 ≤ |B| * 3 ^ (1 + w.length) * ((1 + ‖x‖) ^ (1 + w.length))⁻¹ := by positivity
        linarith

theorem inv_pow_anti (x : E3) {n m : ℕ} (h : n ≤ m) : ((1 + ‖x‖) ^ m)⁻¹ ≤ ((1 + ‖x‖) ^ n)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg x]) h)

theorem Back.dec_cutA (h : Back P U A) (i : Fin 3) : Dec fun y => cutA A y i := by
  refine ⟨contDiff_comp_i h.contDiff_cutA i, fun w => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.cutA_decay i w
  refine ⟨C, fun x => (hC x).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  have := inv_pow_anti x (show 1 ≤ 1 + w.length by omega)
  rwa [pow_one] at this

/-- All derivatives of positive order of the cut off datum are square integrable. -/
theorem Back.memLp_deriv_cutA (h : Back P U A) (i k : Fin 3) (w : List (Fin 3)) :
    MemLp (pdw w (partialDerivScalar k fun y => cutA A y i)) 2 volume := by
  have e : pdw w (partialDerivScalar k fun y => cutA A y i) = pdw (w ++ [k]) fun y => cutA A y i := by rw [pdw_append]; rfl
  rw [e]
  obtain ⟨C, hC0, hC⟩ := h.cutA_decay i (w ++ [k])
  refine memLp_of_decay (contDiff_pdw (contDiff_comp_i h.contDiff_cutA i) _).continuous fun x => (hC x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  exact inv_pow_anti x (by simp; omega)

end NoFeller.Spectral
