-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PairE
public import NoFeller.LocalPath.LimitMain
public import NoFeller.Stopped.BBound
import Mathlib

@[expose] public section

/-!
# The backgrounds: measurable versions, and convergence after rescaling
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

open Classical in
/-- The field `V_b(s, x)` for `0 < s ≤ 1`, and zero for other times. -/
noncomputable def Vc (F : CutFamily Q D ρ) (b s : ℝ) (x : E3) : E3 := if s ∈ Ioc (0 : ℝ) 1 then F.V b s x else 0

theorem Vc_eq (F : CutFamily Q D ρ) (b : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Vc F b s = F.V b s := by
  funext x
  rw [Vc, ite_eq_left hs]

theorem Vc_meas (F : CutFamily Q D ρ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : Measurable (Function.uncurry (Vc F b)) := by
  have h1 : ContinuousOn (Function.uncurry (F.V b)) (Ioc 0 1 ×ˢ univ) := (F.smooth b hb).continuousOn
  have hm : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)) := measurableSet_Ioc.prod MeasurableSet.univ
  have h2 : Function.uncurry (Vc F b) = (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator (Function.uncurry (F.V b)) := by
    funext p
    by_cases hp : p.1 ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem (show p ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3) from ⟨hp, mem_univ _⟩)]
      exact ite_eq_left hp
    · rw [indicator_of_notMem (fun h => hp h.1)]
      exact ite_eq_right hp
  classical
  rw [h2, ← piecewise_eq_indicator]
  exact h1.measurable_piecewise continuousOn_const hm

/-- The backgrounds of the family. -/
def Vs (F : CutFamily Q D ρ) : Set (ℝ → E3 → E3) := {V | ∃ b ∈ Icc (0 : ℝ) 1, V = Vc F b}

/-- **Convergence of the rescaled backgrounds**, locally uniformly, along the phase `log r²`. -/
theorem VR_conv (h0 : 0 < lam) (hρ : 0 < ρ) (F : CutFamily Q D ρ) (R : ℝ) {κ₀ : ℝ} (hκ : 0 < κ₀) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > (0 : ℝ), ∀ V ∈ Vs F, ∀ r, 0 < r → r ≤ r₀ → ∀ s ∈ Icc κ₀ 1, ∀ y : E3, ‖y‖ ≤ R →
      ‖VR V r s y - ust Q.U (Real.log (r ^ 2)) s y‖ ≤ η := by
  obtain ⟨CB, hCB0, hCB⟩ := B_bounded Q
  -- the size of the mode after rescaling
  set A : ℝ := CB * (κ₀ ^ (lam - 1 / 2) + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨t, ht0, ht1, ht⟩ := exists_small_pow (p := 2 * lam) (A := A) (by positivity) hA0 hη
  refine ⟨min t (min 1 (ρ / (8 * (|R| + 1)))), by positivity, fun V hV r hr hrr s hs y hy => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hV
  have hrt : r ≤ t := hrr.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrR : r ≤ ρ / (8 * (|R| + 1)) := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs0 : 0 < s := hκ.trans_le hs.1
  have hr2 : 0 < r ^ 2 := by positivity
  have hts : r ^ 2 * s ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
    have := pow_le_one₀ hr.le hr1 (n := 2)
    nlinarith [hs.2]⟩
  have hball : r • y ∈ Metric.ball (0 : E3) (ρ / 4) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 : ‖y‖ ≤ |R| := hy.trans (le_abs_self R)
    rw [le_div_iff₀ (by positivity)] at hrR
    nlinarith [norm_nonneg y, abs_nonneg R]
  have hsq : √(r ^ 2 * s) = r * √s := by rw [Real.sqrt_mul hr2.le, Real.sqrt_sq hr.le]
  have hss : 0 < √s := Real.sqrt_pos.2 hs0
  have hlog : Real.log (r ^ 2 * s) = Real.log (r ^ 2) + Real.log s := Real.log_mul hr2.ne' hs0.ne'
  have harg : (r * √s)⁻¹ • r • y = (√s)⁻¹ • y := by
    rw [smul_smul]
    congr 1
    field_simp
  -- the background
  have e1 : r • Q.uStar (r ^ 2 * s) (r • y) = ust Q.U (Real.log (r ^ 2)) s y := by
    rw [Profile.uStar, ust, hsq, hlog, harg, smul_smul]
    congr 1
    field_simp
  -- the mode
  have e2 : ‖r • b • Q.X (r ^ 2 * s) (r • y)‖ ≤ η := by
    rw [Profile.X, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hb.1,
      Real.norm_of_nonneg (Real.rpow_nonneg hts.1.le _)]
    have h2 := hCB (Real.log (r ^ 2 * s)) ((√(r ^ 2 * s))⁻¹ • r • y)
    have h3 : (r ^ 2 * s) ^ (lam - 1 / 2) = r ^ (2 * lam - 1) * s ^ (lam - 1 / 2) := by
      rw [Real.mul_rpow hr2.le hs0.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 2
      push_cast
      ring
    have h4 : s ^ (lam - 1 / 2) ≤ κ₀ ^ (lam - 1 / 2) + 1 := by
      rcases le_total (lam - 1 / 2) 0 with h | h
      · exact (Real.rpow_le_rpow_of_nonpos hκ hs.1 h).trans (by linarith)
      · exact (Real.rpow_le_one hs0.le hs.2 h).trans (by linarith [Real.rpow_nonneg hκ.le (lam - 1 / 2)])
    have h5 : r * r ^ (2 * lam - 1) = r ^ (2 * lam) := by
      rw [← Real.rpow_one_add' hr.le (by linarith)]
      congr 1
      ring
    have h6 := ht r hr.le hrt
    have h7 : 0 ≤ r ^ (2 * lam) := Real.rpow_nonneg hr.le _
    have h8 : 0 ≤ s ^ (lam - 1 / 2) := Real.rpow_nonneg hs0.le _
    calc r * (b * ((r ^ 2 * s) ^ (lam - 1 / 2) * ‖Q.B (Real.log (r ^ 2 * s)) ((√(r ^ 2 * s))⁻¹ • r • y)‖))
        ≤ r * (1 * ((r ^ 2 * s) ^ (lam - 1 / 2) * CB)) := by
          have := Real.rpow_nonneg hts.1.le (lam - 1 / 2)
          gcongr
          exact hb.2
      _ = CB * s ^ (lam - 1 / 2) * r ^ (2 * lam) := by rw [h3, ← h5]; ring
      _ ≤ CB * (κ₀ ^ (lam - 1 / 2) + 1) * r ^ (2 * lam) := by gcongr
      _ ≤ η := h6
  have e3 : VR (Vc F b) r s y = ust Q.U (Real.log (r ^ 2)) s y + r • b • Q.X (r ^ 2 * s) (r • y) := by
    rw [VR, Vc_eq F b hts, F.core b hb _ hts _ hball, smul_add, e1]
  rw [e3, add_sub_cancel_left]
  exact e2

/-- The size of the rescaled background. -/
theorem VR_size {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T) {r : ℝ} (hr : 0 < r) {s : ℝ}
    (hs : 0 < s) (hrs : r ^ 2 * s ≤ 1) {y : E3} (hy : r * ‖y‖ < 1 / 4) : ‖VR V r s y‖ ≤ C₁ / (√s + ‖y‖) := by
  have h1 := P.V_bd (r ^ 2 * s) ⟨by positivity, hrs⟩ (r • y) (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact hy)
  have hsq : √(r ^ 2 * s) = r * √s := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have hss : 0 < √s := Real.sqrt_pos.2 hs
  rw [hsq, norm_smul, Real.norm_of_nonneg hr.le] at h1
  rw [VR, norm_smul, Real.norm_of_nonneg hr.le]
  calc r * ‖V (r ^ 2 * s) (r • y)‖ ≤ r * (C₁ / (r * √s + r * ‖y‖)) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = _ := by field_simp

/-! ### Duality -/

/-- A bound for the mass on a ball from the pairings with tests. -/
theorem dual_ball {f : E3 → E3} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (Metric.ball (0 : E3) R)))
    (h : ∀ η : E3 → E3, IsSmoothCompactVec η → |∫ y, inner ℝ (f y) (cutR (2 * R) y • η y)| ≤ K * √(∫ y, ‖η y‖ ^ 2)) :
    mss R f ≤ ENNReal.ofReal (K ^ 2) := by
  have h2R : 0 < 2 * R := by linarith
  -- the localized field
  set g : E3 → E3 := fun y => cutR (2 * R) y • f y with hg
  have hgm : MemLp g 2 (volume : Measure E3) := by
    have h1 : MemLp ((Metric.ball (0 : E3) (2 * R)).indicator f) 2 (volume : Measure E3) :=
      (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 (hf _ h2R)
    have h2 := smul_memLp h1 (contDiff_cutR (2 * R)).continuous (c := 1) fun x => by
      rw [Real.norm_of_nonneg (cutR_nonneg _ _)]
      exact cutR_le_one _ _
    refine (memLp_congr_ae (Eventually.of_forall fun y => ?_)).1 h2
    simp only [hg]
    by_cases hy : y ∈ Metric.ball (0 : E3) (2 * R)
    · rw [indicator_of_mem hy]
    · rw [cutR_zero h2R (by simpa using hy), zero_smul, zero_smul]
  set G : L2Field := hgm.toLp g with hG
  have key : ∀ δ > (0 : ℝ), ‖G‖ ^ 2 ≤ K * (‖G‖ + δ) + ‖G‖ * δ := by
    intro δ hδ
    have hdense := Lp.dense_hasCompactSupport_contDiff (E := E3) (F := E3) (μ := (volume : Measure E3)) (p := 2) (by simp)
    obtain ⟨w, hw, η, hη1, hη2, hη3⟩ := Metric.dense_iff.1 hdense G δ hδ
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hη : IsSmoothCompactVec η := ⟨hη3, hη2⟩
    have e1 : (inner ℝ G w : ℝ) = ∫ y, inner ℝ (f y) (cutR (2 * R) y • η y) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgm.coeFn_toLp, hη1] with y h3 h4
      rw [h3, h4, hg]
      simp only [real_inner_smul_left, real_inner_smul_right]
    have e2 : √(∫ y, ‖η y‖ ^ 2) = ‖w‖ := by
      have hηm : MemLp η 2 (volume : Measure E3) := (memLp_congr_ae hη1).1 (Lp.memLp w)
      have h3 : w = hηm.toLp η := Lp.ext (hη1.trans hηm.coeFn_toLp.symm)
      rw [h3, norm_toLp_sqrt]
    have h3 := h η hη
    rw [← e1, e2] at h3
    have h4 : ‖w‖ ≤ ‖G‖ + δ := by
      have := norm_add_le G (w - G)
      rw [add_sub_cancel] at this
      linarith
    have h5 : ‖G‖ ^ 2 = inner ℝ G w - inner ℝ G (w - G) := by
      rw [inner_sub_right, sub_sub_cancel, real_inner_self_eq_norm_sq]
    have h6 : |(inner ℝ G (w - G) : ℝ)| ≤ ‖G‖ * δ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
    rw [h5]
    have h7 := le_abs_self (inner ℝ G w : ℝ)
    have h8 := neg_abs_le (inner ℝ G (w - G) : ℝ)
    have h9 := mul_le_mul_of_nonneg_left h4 hK
    linarith
  have hGK : ‖G‖ ≤ K := by
    by_contra hlt
    push Not at hlt
    have hG0 : 0 < ‖G‖ := hK.trans_lt hlt
    have h3 := key (‖G‖ * (‖G‖ - K) / (2 * (K + ‖G‖))) (by
      have : 0 < ‖G‖ - K := by linarith
      positivity)
    have h4 : K * (‖G‖ + ‖G‖ * (‖G‖ - K) / (2 * (K + ‖G‖))) + ‖G‖ * (‖G‖ * (‖G‖ - K) / (2 * (K + ‖G‖)))
        = K * ‖G‖ + ‖G‖ * (‖G‖ - K) / 2 := by
      field_simp
      ring
    rw [h4] at h3
    nlinarith
  have h1 : mss R f ≤ ‖G‖ₑ ^ 2 := by
    have h2 : ‖G‖ₑ ^ 2 = ∫⁻ y, ‖g y‖ₑ ^ 2 := by
      rw [hG, Lp.enorm_toLp, lint_sq hgm.aestronglyMeasurable]
    rw [h2]
    refine le_trans (setLIntegral_mono' measurableSet_ball fun y hy => ?_) (setLIntegral_le_lintegral _ _)
    simp only [hg]
    rw [cutR_one h2R (by have := mem_ball_zero_iff.1 hy; linarith), one_smul]
  refine h1.trans ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hGK 2)

/-- Equicontinuity for all members from equicontinuity for the late ones. -/
theorem equi_all {f : ℕ → ℝ → ℝ} {a b : ℕ → ℝ} (hc : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hev : ∀ e > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ J, ∀ j ≥ J, ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j), |s - t| < δ → |f j s - f j t| < e) :
    ∀ e > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ j, ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j), |s - t| < δ → |f j s - f j t| < e := by
  intro e he
  obtain ⟨δ, hδ, J, hJ⟩ := hev e he
  have h1 : ∀ j, ∃ δ > (0 : ℝ), ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j), |s - t| < δ → |f j s - f j t| < e := fun j => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (hc j)) e he
    exact ⟨δ, hδ, fun s hs t ht hst => h s hs t ht hst⟩
  choose δ' hδ' h' using h1
  have h2 : ∀ N : ℕ, ∃ δ > (0 : ℝ), ∀ j < N, δ ≤ δ' j := fun N => by
    induction N with
    | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      refine ⟨min δ (δ' N), lt_min hδ (hδ' N), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h3 | rfl
      · exact (min_le_left _ _).trans (h j h3)
      · exact min_le_right _ _
  obtain ⟨δ₂, hδ₂, h3⟩ := h2 J
  refine ⟨min δ δ₂, lt_min hδ hδ₂, fun j s hs t ht hst => ?_⟩
  rcases lt_or_ge j J with hj | hj
  · exact h' j s hs t ht (hst.trans_le ((min_le_right _ _).trans (h3 j hj)))
  · exact hJ j hj s hs t ht (hst.trans_le (min_le_left _ _))

end NoFeller.Pth
