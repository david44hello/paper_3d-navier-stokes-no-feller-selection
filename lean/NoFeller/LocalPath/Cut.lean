-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DeRham
import Mathlib

@[expose] public section

/-!
# Cutoffs at a scale, and the local interpolation inequality in `L⁴`
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The cutoff at radius `R`: one on the ball of radius `R / 2`, zero outside the ball of radius `R`. -/
noncomputable def cutR (R : ℝ) (x : E3) : ℝ := unitCut (R⁻¹ • x)

theorem contDiff_cutR (R : ℝ) : ContDiff ℝ ∞ (cutR R) :=
  (unitCut.contDiff (n := ⊤)).comp (contDiff_const_smul R⁻¹)

theorem cutR_nonneg (R : ℝ) (x : E3) : 0 ≤ cutR R x := unitCut.nonneg

theorem cutR_le_one (R : ℝ) (x : E3) : cutR R x ≤ 1 := unitCut.le_one

theorem cutR_one {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ ≤ R / 2) : cutR R x = 1 := by
  refine unitCut.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
  change ‖x‖ ≤ R * (1 / 2)
  linarith

theorem cutR_zero {R : ℝ} (hR : 0 < R) {x : E3} (hx : R ≤ ‖x‖) : cutR R x = 0 := by
  refine unitCut.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
  change 1 ≤ ‖x‖ / R
  rwa [one_le_div hR]

theorem tsupport_cutR {R : ℝ} (hR : 0 < R) : tsupport (cutR R) ⊆ Metric.closedBall 0 R :=
  closure_minimal (fun x hx => by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (cutR_zero hR (not_le.1 h).le)) Metric.isClosed_closedBall

theorem compact_cutR {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutR R) :=
  compact_of_zero_far fun _ hy => cutR_zero hR hy.le

theorem fderiv_cutR (R : ℝ) (x v : E3) : fderiv ℝ (cutR R) x v = R⁻¹ * fderiv ℝ unitCut (R⁻¹ • x) v := by
  have h1 := (((unitCut.contDiff (n := ⊤)).differentiable (by simp) (R⁻¹ • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul R⁻¹)
  have h2 : fderiv ℝ (cutR R) x = _ := h1.fderiv
  rw [h2]
  simp

theorem pd2_cutR (R : ℝ) (i k : Fin 3) (x : E3) :
    fderiv ℝ (fun z => fderiv ℝ (cutR R) z (ej i)) x (ej k)
      = R⁻¹ ^ 2 * fderiv ℝ (fun z => fderiv ℝ unitCut z (ej i)) (R⁻¹ • x) (ej k) := by
  have h0 : ContDiff ℝ ∞ fun z => fderiv ℝ unitCut z (ej i) := contDiff_pd (unitCut.contDiff (n := ⊤)) _
  have h1 := ((h0.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul R⁻¹)
  have h2 : (fun z => fderiv ℝ (cutR R) z (ej i)) = fun z => R⁻¹ * fderiv ℝ unitCut (R⁻¹ • z) (ej i) :=
    funext fun z => fderiv_cutR R z _
  have h3 := (h1.const_mul R⁻¹).fderiv
  rw [h2]
  have h4 : fderiv ℝ (fun z => R⁻¹ * fderiv ℝ unitCut (R⁻¹ • z) (ej i)) x = _ := h3
  rw [h4]
  simp
  ring

/-- The derivatives of the cutoffs. -/
theorem exists_cutR_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ x : E3,
    (∀ v, |fderiv ℝ (cutR R) x v| ≤ K / R * ‖v‖) ∧ |lapS (cutR R) x| ≤ K / R ^ 2 := by
  have hc := unitCut.hasCompactSupport
  have hs := unitCut.contDiff (n := ⊤)
  obtain ⟨K₁, hK₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  have h2 : ∀ i : Fin 3, ∃ K, ∀ x, ‖fderiv ℝ (fun z => fderiv ℝ unitCut z (ej i)) x (ej i)‖ ≤ K := fun i =>
    ((hc.fderiv_apply ℝ (ej i)).fderiv_apply ℝ (ej i)).exists_bound_of_continuous
      (contDiff_pd (contDiff_pd hs _) _).continuous
  choose K₂ hK₂ using h2
  have h0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  have h1 : 0 ≤ ∑ i, K₂ i := Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hK₂ i 0)
  refine ⟨1 + K₁ + ∑ i, K₂ i, by linarith, fun R hR x => ⟨fun v => ?_, ?_⟩⟩
  · rw [fderiv_cutR, abs_mul, abs_of_pos (inv_pos.2 hR)]
    have h3 : |fderiv ℝ unitCut (R⁻¹ • x) v| ≤ K₁ * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hK₁ _) (norm_nonneg _))
    calc R⁻¹ * |fderiv ℝ unitCut (R⁻¹ • x) v| ≤ R⁻¹ * (K₁ * ‖v‖) := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hR).le
      _ = K₁ / R * ‖v‖ := by ring
      _ ≤ _ := by gcongr; linarith
  · have h3 : lapS (cutR R) x = R⁻¹ ^ 2 * ∑ i, fderiv ℝ (fun z => fderiv ℝ unitCut z (ej i)) (R⁻¹ • x) (ej i) := by
      rw [lapS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pd2_cutR R i i x
    rw [h3, abs_mul, abs_of_nonneg (by positivity)]
    calc R⁻¹ ^ 2 * |∑ i, fderiv ℝ (fun z => fderiv ℝ unitCut z (ej i)) (R⁻¹ • x) (ej i)| ≤ R⁻¹ ^ 2 * ∑ i, K₂ i :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hK₂ i _))
            (by positivity)
      _ = (∑ i, K₂ i) / R ^ 2 := by rw [inv_pow]; ring
      _ ≤ _ := by gcongr; linarith

theorem fderiv_cutR_zero {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) : fderiv ℝ (cutR R) x = 0 := by
  have : cutR R =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz using cutR_zero hR (le_of_lt hz)
  rw [this.fderiv_eq]
  simp

theorem lapS_cutR_zero {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) : lapS (cutR R) x = 0 := by
  have : ∀ i : Fin 3, (fun z => fderiv ℝ (cutR R) z (ej i)) =ᶠ[𝓝 x] fun _ => 0 := fun i => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    rw [fderiv_cutR_zero hR hz]
    rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(this i).fderiv_eq]
  simp

/-! ### Weak gradients on a ball -/

/-- `g` is the weak gradient of `u` in the ball of radius `R`. -/
def WG (R : ℝ) (u : E3 → E3) (g : Fin 3 → E3 → E3) : Prop :=
  ∀ i, ∀ η : E3 → E3, IsSmoothCompactVec η → tsupport η ⊆ Metric.ball 0 R →
    ∫ x, inner ℝ (g i x) (η x) = -∫ x, inner ℝ (u x) (fderiv ℝ η x (ej i))

theorem int_inner {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => (inner ℝ (f x) (g x) : ℝ)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem integrable_inner_test' {u : E3 → E3} (hu : MemLp u 2 (volume : Measure E3)) {η : E3 → E3}
    (hη : Continuous η) (hc : HasCompactSupport η) : Integrable fun x => (inner ℝ (u x) (η x) : ℝ) :=
  int_inner hu (hη.memLp_of_hasCompactSupport hc)

theorem fderiv_smul_app {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E3 → ℝ} {η : E3 → F}
    (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η) (x v : E3) :
    fderiv ℝ (fun x => χ x • η x) x v = χ x • fderiv ℝ η x v + fderiv ℝ χ x v • η x := by
  rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hη.differentiable (by simp) x)]
  rfl

theorem cpt_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : E3 → ℝ) {η : E3 → F}
    (h : HasCompactSupport η) : HasCompactSupport fun x => χ x • η x :=
  h.mono fun x hx h0 => hx (by simp only [h0, smul_zero])

theorem cpt_smul' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E3 → ℝ} (η : E3 → F)
    (h : HasCompactSupport χ) : HasCompactSupport fun x => χ x • η x :=
  h.mono fun x hx h0 => hx (by simp only [h0, zero_smul])

theorem supp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : E3 → ℝ) (η : E3 → F) :
    tsupport (fun x => χ x • η x) ⊆ tsupport χ :=
  closure_mono fun x hx h0 => hx (by simp only [h0, zero_smul])

theorem test_smul {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {η : E3 → E3} (hη : IsSmoothCompactVec η) :
    IsSmoothCompactVec fun x => χ x • η x := ⟨hχ.smul hη.1, cpt_smul χ hη.2⟩

/-- The weak gradient of a localized field. -/
theorem WG.cut {R : ℝ} {u : E3 → E3} {g : Fin 3 → E3 → E3} (h : WG R u g)
    (hu : MemLp u 2 (volume : Measure E3)) (hg : ∀ i, MemLp (g i) 2 (volume : Measure E3))
    {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Metric.ball 0 R) (i : Fin 3) (η : E3 → E3)
    (hη : IsSmoothCompactVec η) :
    ∫ x, inner ℝ (χ x • g i x + fderiv ℝ χ x (ej i) • u x) (η x) = -∫ x, inner ℝ (χ x • u x) (fderiv ℝ η x (ej i)) := by
  have h1 : IsSmoothCompactVec fun x => χ x • η x := test_smul hχ hη
  have h2 : tsupport (fun x => χ x • η x) ⊆ Metric.ball 0 R := (supp_smul χ η).trans hs
  have h3 := h i _ h1 h2
  have h4 := fun x => fderiv_smul_app hχ hη.1 x (ej i)
  have hd : Continuous fun x => fderiv ℝ η x (ej i) := (contDiff_pd hη.1 _).continuous
  have hdc : HasCompactSupport fun x => fderiv ℝ η x (ej i) := hη.2.fderiv_apply ℝ _
  have hdχ : Continuous fun x => fderiv ℝ χ x (ej i) := (contDiff_pd hχ _).continuous
  have i1 : Integrable fun x => (inner ℝ (u x) (χ x • fderiv ℝ η x (ej i)) : ℝ) :=
    integrable_inner_test' hu (hχ.continuous.smul hd) (cpt_smul _ hdc)
  have i2 : Integrable fun x => (inner ℝ (u x) (fderiv ℝ χ x (ej i) • η x) : ℝ) :=
    integrable_inner_test' hu (hdχ.smul hη.1.continuous) (cpt_smul _ hη.2)
  have i3 : Integrable fun x => (inner ℝ (g i x) (χ x • η x) : ℝ) :=
    integrable_inner_test' (hg i) (hχ.continuous.smul hη.1.continuous) (cpt_smul _ hη.2)
  simp only [h4, inner_add_right] at h3
  rw [integral_add i1 i2] at h3
  have e1 : ∀ x, (inner ℝ (χ x • g i x + fderiv ℝ χ x (ej i) • u x) (η x) : ℝ)
      = inner ℝ (g i x) (χ x • η x) + inner ℝ (u x) (fderiv ℝ χ x (ej i) • η x) := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have e2 : ∀ x, (inner ℝ (χ x • u x) (fderiv ℝ η x (ej i)) : ℝ) = inner ℝ (u x) (χ x • fderiv ℝ η x (ej i)) := fun x => by
    rw [real_inner_smul_left, real_inner_smul_right]
  simp only [e1, e2]
  rw [integral_add i3 i2, h3, neg_add, neg_add_cancel_right]

/-- The square integral over a ball. -/
noncomputable def mss {F : Type*} [NormedAddCommGroup F] (R : ℝ) (f : E3 → F) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : E3) R, ‖f x‖ₑ ^ 2

theorem sum_sq_le3 (x : Fin 3 → ℝ≥0∞) : (∑ i, x i) ^ 2 ≤ 3 * ∑ i, x i ^ 2 := by
  have h := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 3)) (fun _ => 1) x
    (p := 2) (q := 2) (by constructor <;> norm_num)
  simp only [one_mul, ENNReal.one_rpow] at h
  have h2 := pow_le_pow_left₀ zero_le h 2
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at h2
  norm_num at h2
  exact h2

end NoFeller.Pth
