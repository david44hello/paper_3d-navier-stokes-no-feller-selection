-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowStrong
import Mathlib

@[expose] public section

/-!
# Section 6: the estimates behind `no_blow`
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### Elementary bounds -/

/-- Powers of `s` are bounded on `(1/e, 1)`. -/
theorem rpow_le_exp_abs {s : ℝ} (hs : s ∈ Ioo (Real.exp (-1)) 1) (p : ℝ) : s ^ p ≤ Real.exp |p| := by
  have h0 : 0 < s := (Real.exp_pos _).trans hs.1
  rw [Real.rpow_def_of_pos h0]
  refine Real.exp_le_exp.2 ?_
  have h1 : -1 < Real.log s := by
    rw [← Real.log_exp (-1)]
    exact Real.log_lt_log (Real.exp_pos _) hs.1
  have h2 : Real.log s < 0 := Real.log_neg h0 hs.2
  have h3 : |Real.log s| ≤ 1 := abs_le.2 ⟨h1.le, by linarith⟩
  calc Real.log s * p ≤ |Real.log s * p| := le_abs_self _
    _ = |Real.log s| * |p| := abs_mul _ _
    _ ≤ 1 * |p| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    _ = |p| := one_mul _

/-- A weak limit obeys the limit of the bounds. -/
theorem WTo.norm_le_lim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℕ → E} {v : E}
    (h : WTo u v) {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hu : ∀ j, ‖u j‖ ≤ c j) : ‖v‖ ≤ c0 := by
  have h0 : 0 ≤ c0 := ge_of_tendsto' hc fun j => (norm_nonneg _).trans (hu j)
  have h1 : (inner ℝ v v : ℝ) ≤ c0 * ‖v‖ :=
    le_of_tendsto_of_tendsto' (h v) (hc.mul_const _) fun j =>
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq] at h1
  by_contra hlt
  push Not at hlt
  nlinarith [h0.trans_lt hlt]

/-- The exponential beats the linear factor. -/
theorem exists_large {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (K : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → K * Real.exp ((1 - N) * γ) < c / (N + 1) := by
  have h1 : Real.exp (-γ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have h2 := tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos (-γ)).le h1
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-γ)).le h1
  have h4 := ((h2.add h3).const_mul (K * Real.exp γ))
  rw [add_zero, mul_zero] at h4
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (h4.eventually_lt_const hc)
  refine ⟨max N₀ 1, le_max_right _ _, fun N h => ?_⟩
  have h5 := hN N ((le_max_left _ _).trans h)
  have h6 : (0 : ℝ) < N + 1 := by positivity
  rw [lt_div_iff₀ h6]
  refine lt_of_eq_of_lt ?_ h5
  have h7 : Real.exp ((1 - N) * γ) = Real.exp γ * Real.exp (-γ) ^ N := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [h7]
  ring

/-! ### The growth bound for the limit -/

/-- The value of the growth bound at the entry size of the initial datum. -/
theorem growth_value {C a lam s σ x : ℝ} (hs : s ∈ Ioo (Real.exp (-1)) 1) (hσ : 0 < σ) {N : ℕ}
    (hσN : σ ≤ Real.exp (1 - N)) (hal : lam < a) {y : ℝ} (hy : 0 ≤ y) (hy2 : y ^ 2 ≤ 2 * σ ^ (1 / 2 + 2 * a))
    (hx0 : 0 ≤ x) (hx : x ≤ C * (s / σ) ^ (1 / 4 + (lam + a) / 2) * y) :
    x ^ 2 ≤ 2 * C ^ 2 * Real.exp |1 / 2 + (lam + a)| * Real.exp ((1 - N) * (a - lam)) := by
  have h0 : 0 < s := (Real.exp_pos _).trans hs.1
  have h1 : 0 < s / σ := div_pos h0 hσ
  have h2 : ((s / σ) ^ (1 / 4 + (lam + a) / 2)) ^ 2 = s ^ (1 / 2 + (lam + a)) / σ ^ (1 / 2 + (lam + a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.div_rpow h0.le hσ.le]
    congr 1
    push_cast
    ring
  have h3 : σ ^ (1 / 2 + 2 * a) / σ ^ (1 / 2 + (lam + a)) = σ ^ (a - lam) := by
    rw [← Real.rpow_sub hσ]
    congr 1
    ring
  have h4 : σ ^ (a - lam) ≤ Real.exp ((1 - N) * (a - lam)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hσ.le hσN (by linarith)
  have h5 := rpow_le_exp_abs hs (1 / 2 + (lam + a))
  have h6 : 0 < σ ^ (1 / 2 + (lam + a)) := Real.rpow_pos_of_pos hσ _
  have h7 : 0 < s ^ (1 / 2 + (lam + a)) := Real.rpow_pos_of_pos h0 _
  calc x ^ 2 ≤ (C * (s / σ) ^ (1 / 4 + (lam + a) / 2) * y) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    _ = C ^ 2 * (s ^ (1 / 2 + (lam + a)) / σ ^ (1 / 2 + (lam + a))) * y ^ 2 := by rw [mul_pow, mul_pow, h2]
    _ ≤ C ^ 2 * (s ^ (1 / 2 + (lam + a)) / σ ^ (1 / 2 + (lam + a))) * (2 * σ ^ (1 / 2 + 2 * a)) := by gcongr
    _ = 2 * C ^ 2 * s ^ (1 / 2 + (lam + a)) * (σ ^ (1 / 2 + 2 * a) / σ ^ (1 / 2 + (lam + a))) := by ring
    _ = 2 * C ^ 2 * s ^ (1 / 2 + (lam + a)) * σ ^ (a - lam) := by rw [h3]
    _ ≤ _ := by gcongr

/-- The limit is small on `(1/e, 1)`. -/
theorem limit_small {lam : ℝ} {Q : Profile lam} {a C : ℝ} (hal : lam < a)
    (hG : ∀ (θ σ h : ℝ) (z0 : L2Field) (z : ℝ → L2Field), 0 < σ → σ < h → h ≤ 1 → LimSol Q.U θ σ h z0 z →
      ∀ᵐ s ∂(volume.restrict (Ioo σ h)), ‖z s‖ ≤ C * (s / σ) ^ (1 / 4 + (lam + a) / 2) * ‖z0‖)
    {N : ℕ} {σ : ℕ → ℝ} {zs : ℕ → L2Field} (hσκ : ∀ j, Real.exp (-N) ≤ σ j)
    (h1 : ∀ j, ‖zs j‖ ^ 2 ≤ 2 * σ j ^ (1 / 2 + 2 * a)) (h2 : ∀ j, Real.exp (1 - N) < σ j → zs j = 0)
    {θ0 σ0 h0 : ℝ} {z0 : L2Field} {z : ℝ → L2Field} (hσ : Tendsto σ atTop (𝓝 σ0)) (hz0 : WTo zs z0)
    (hh : h0 ≤ 1) (hoff : ∀ s, s ∉ Ioo σ0 h0 → z s = 0) (hL : LimSol Q.U θ0 σ0 h0 z0 z) :
    ∀ᵐ s ∂(volume.restrict (Ioo (Real.exp (-1)) 1)),
      ‖z s‖ ^ 2 ≤ 2 * C ^ 2 * Real.exp |1 / 2 + (lam + a)| * Real.exp ((1 - N) * (a - lam)) := by
  have hσ0 : 0 < σ0 := (Real.exp_pos _).trans_le (ge_of_tendsto' hσ hσκ)
  have hP : 0 ≤ 2 * C ^ 2 * Real.exp |1 / 2 + (lam + a)| * Real.exp ((1 - N) * (a - lam)) := by positivity
  rcases lt_or_ge σ0 h0 with hlt | hge
  swap
  · refine Eventually.of_forall fun s => ?_
    rw [hoff s fun h => absurd (h.1.trans h.2) (not_lt.2 hge), norm_zero]
    simpa using hP
  have hg := (ae_restrict_iff' measurableSet_Ioo).1 (hG θ0 σ0 h0 z0 z hσ0 hlt hh hL)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hg] with s hs hs2
  by_cases hsI : s ∈ Ioo σ0 h0
  swap
  · rw [hoff s hsI, norm_zero]
    simpa using hP
  have hx := hs2 hsI
  rcases le_or_gt σ0 (Real.exp (1 - N)) with hc | hc
  · have h3 : ‖z0‖ ≤ √(2 * σ0 ^ (1 / 2 + 2 * a)) := by
      refine hz0.norm_le_lim (c := fun j => √(2 * σ j ^ (1 / 2 + 2 * a))) ?_ fun j => Real.le_sqrt_of_sq_le (h1 j)
      exact ((hσ.rpow_const (Or.inl hσ0.ne')).const_mul 2).sqrt
    have h4 : ‖z0‖ ^ 2 ≤ 2 * σ0 ^ (1 / 2 + 2 * a) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rwa [Real.sq_sqrt (by positivity)] at this
    exact growth_value hs hσ0 hc hal (norm_nonneg _) h4 (norm_nonneg _) hx
  · have h3 : z0 = 0 := by
      have h4 : (inner ℝ z0 z0 : ℝ) = 0 := by
        refine tendsto_nhds_unique (hz0 z0) (tendsto_const_nhds.congr' ?_)
        filter_upwards [hσ.eventually_const_lt hc] with j hj
        rw [h2 j hj, inner_zero_left]
      exact inner_self_eq_zero.1 h4
    rw [h3, norm_zero, mul_zero] at hx
    have h5 : ‖z s‖ = 0 := le_antisymm hx (norm_nonneg _)
    rw [h5]
    simpa using hP

/-! ### The upper bound for the integral -/

theorem enorm_sq_le_ofReal {F : Type*} [NormedAddCommGroup F] {x : F} {b : ℝ} (h : ‖x‖ ≤ b) :
    ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal b ^ 2 := by
  rw [← ofReal_norm]
  gcongr

/-- The bound at one time. -/
theorem slice_left_le {V : E3 → E3} {u v : L2Field} {B b η R : ℝ} (hB : ∀ y, ‖V y‖ ≤ B)
    (hb : ∀ y, ‖y‖ ≤ R → ‖V y‖ ≤ b) (hη : ∀ y, R ≤ ‖y‖ → ‖V y‖ ≤ η) :
    ∫⁻ y, ‖V y‖ₑ ^ 2 * ‖u y‖ₑ ^ 2 ≤
      ENNReal.ofReal B ^ 2 * 2 * (∫⁻ y in Metric.ball (0 : E3) R, ‖u y - v y‖ₑ ^ 2)
        + ENNReal.ofReal b ^ 2 * 2 * ‖v‖ₑ ^ 2 + ENNReal.ofReal η ^ 2 * ‖u‖ₑ ^ 2 := by
  have m1 : AEMeasurable (fun y => ‖u y - v y‖ₑ ^ 2) (volume.restrict (Metric.ball (0 : E3) R)) :=
    ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v)).restrict.enorm.pow_const 2
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : E3)) (ε := R))]
  refine add_le_add ?_ ?_
  · calc ∫⁻ y in Metric.ball (0 : E3) R, ‖V y‖ₑ ^ 2 * ‖u y‖ₑ ^ 2
        ≤ ∫⁻ y in Metric.ball (0 : E3) R, (ENNReal.ofReal B ^ 2 * 2 * ‖u y - v y‖ₑ ^ 2
            + ENNReal.ofReal b ^ 2 * 2 * ‖v y‖ₑ ^ 2) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          have h1 : ‖u y‖ₑ ^ 2 ≤ 2 * (‖u y - v y‖ₑ ^ 2 + ‖v y‖ₑ ^ 2) := by
            have := enorm_add_sq_le (u y - v y) (v y)
            rwa [sub_add_cancel] at this
          have h2 := enorm_sq_le_ofReal (hB y)
          have h3 := enorm_sq_le_ofReal (hb y (by simpa using (mem_ball_zero_iff.1 hy).le))
          calc _ ≤ ‖V y‖ₑ ^ 2 * (2 * (‖u y - v y‖ₑ ^ 2 + ‖v y‖ₑ ^ 2)) := mul_le_mul' le_rfl h1
            _ = ‖V y‖ₑ ^ 2 * 2 * ‖u y - v y‖ₑ ^ 2 + ‖V y‖ₑ ^ 2 * 2 * ‖v y‖ₑ ^ 2 := by ring
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal B ^ 2 * 2 * (∫⁻ y in Metric.ball (0 : E3) R, ‖u y - v y‖ₑ ^ 2)
            + ENNReal.ofReal b ^ 2 * 2 * ∫⁻ y in Metric.ball (0 : E3) R, ‖v y‖ₑ ^ 2 := by
          rw [lintegral_add_left' (m1.const_mul _), lintegral_const_mul' _ _ (by finiteness),
            lintegral_const_mul' _ _ (by finiteness)]
      _ ≤ _ := by
          rw [enorm_sq_Lp v]
          gcongr
          exact Measure.restrict_le_self
  · calc ∫⁻ y in (Metric.ball (0 : E3) R)ᶜ, ‖V y‖ₑ ^ 2 * ‖u y‖ₑ ^ 2
        ≤ ∫⁻ y in (Metric.ball (0 : E3) R)ᶜ, ENNReal.ofReal η ^ 2 * ‖u y‖ₑ ^ 2 := by
          refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
          have h1 : R ≤ ‖y‖ := by simpa using hy
          exact mul_le_mul' (enorm_sq_le_ofReal (hη y h1)) le_rfl
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (by finiteness), enorm_sq_Lp u]
          gcongr
          exact Measure.restrict_le_self

/-- The bound for the weighted integral over `(1/e, 1)`. -/
theorem blow_left_le {V : ℝ → E3 → E3} {u z : ℝ → L2Field} {d B b η R T : ℝ} {M : ℝ≥0∞}
    (hB : ∀ s ∈ Ioo (Real.exp (-1)) 1, ∀ y, ‖V s y‖ ≤ B)
    (hb : ∀ s ∈ Ioo (Real.exp (-1)) 1, ∀ y, ‖y‖ ≤ R → ‖V s y‖ ≤ b)
    (hη : ∀ s ∈ Ioo (Real.exp (-1)) 1, ∀ y, R ≤ ‖y‖ → ‖V s y‖ ≤ η)
    (hT : ∀ᵐ s ∂(volume.restrict (Ioo (Real.exp (-1)) 1)), ‖z s‖ ^ 2 ≤ T)
    (hu : AEStronglyMeasurable u volume) (hM : ∫⁻ s, ‖u s‖ₑ ^ 2 ≤ M) :
    ∫⁻ s in Ioo (Real.exp (-1)) 1, ENNReal.ofReal (s ^ (-d)) * ∫⁻ y, ‖V s y‖ₑ ^ 2 * ‖u s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp |d|) * (ENNReal.ofReal B ^ 2 * 2 *
          (∫⁻ s, ∫⁻ y in Metric.ball (0 : E3) R, ‖u s y - z s y‖ₑ ^ 2)
        + ENNReal.ofReal b ^ 2 * 2 * ENNReal.ofReal T + ENNReal.ofReal η ^ 2 * M) := by
  have hvol : volume (Ioo (Real.exp (-1)) 1) ≤ 1 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_one.2 (by linarith [Real.exp_pos (-1)])
  have hum : AEMeasurable (fun s => ENNReal.ofReal η ^ 2 * ‖u s‖ₑ ^ 2)
      (volume.restrict (Ioo (Real.exp (-1)) 1)) := (hu.restrict.enorm.pow_const 2).const_mul _
  calc _ ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1, ENNReal.ofReal (Real.exp |d|) * (ENNReal.ofReal B ^ 2 * 2 *
          (∫⁻ y in Metric.ball (0 : E3) R, ‖u s y - z s y‖ₑ ^ 2)
        + ENNReal.ofReal b ^ 2 * 2 * ENNReal.ofReal T + ENNReal.ofReal η ^ 2 * ‖u s‖ₑ ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hT, ae_restrict_mem measurableSet_Ioo] with s h1 hs
        have h2 : ‖z s‖ₑ ^ 2 ≤ ENNReal.ofReal T := by
          rw [← ofReal_norm_sq]
          exact ENNReal.ofReal_le_ofReal h1
        have h3 := rpow_le_exp_abs hs (-d)
        rw [abs_neg] at h3
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal h3)
          ((slice_left_le (v := z s) (hB s hs) (hb s hs) (hη s hs)).trans ?_)
        gcongr
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hum,
          lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_const_mul' _ _ (by finiteness),
          lintegral_const_mul' _ _ (by finiteness)]
        have h4 : ENNReal.ofReal b ^ 2 * 2 * ENNReal.ofReal T * volume (Ioo (Real.exp (-1)) 1) ≤
            ENNReal.ofReal b ^ 2 * 2 * ENNReal.ofReal T := mul_le_of_le_one_right' hvol
        have h5 : ∫⁻ s in Ioo (Real.exp (-1)) 1, ‖u s‖ₑ ^ 2 ≤ M := (setLIntegral_le_lintegral _ _).trans hM
        have h6 := setLIntegral_le_lintegral (μ := volume) (Ioo (Real.exp (-1)) 1)
          fun s => ∫⁻ y in Metric.ball (0 : E3) R, ‖u s y - z s y‖ₑ ^ 2
        gcongr

end NoFeller.Stp
