-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockSeq
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the errors tend to zero
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c : ℝ} {K : ℕ → ℝ} {η : ℝ}

/-- Two tests are close in `L²` together with their gradients and Laplacians. -/
def Near (φ ψ : E3 → E3) (δ : ℝ≥0∞) : Prop :=
  eLpNorm (fun y => φ y - ψ y) 2 (volume : Measure E3) < δ ∧
    (∀ i : Fin 3, eLpNorm (fun y => fderiv ℝ φ y (basis3 i) - fderiv ℝ ψ y (basis3 i)) 2 (volume : Measure E3) < δ) ∧
    eLpNorm (fun y => lap3 φ y - lap3 ψ y) 2 (volume : Measure E3) < δ

theorem lb_norm_tLp_sub {φ ψ : E3 → E3} (h : IsSmoothCompactVec φ) (h' : IsSmoothCompactVec ψ) {δ : ℝ}
    (hδ : eLpNorm (fun y => φ y - ψ y) 2 (volume : Measure E3) < ENNReal.ofReal δ) : ‖tLp h - tLp h'‖ ≤ δ := by
  rw [← edist_tLp h h', edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_eq_norm] at hδ
  exact hδ.le

/-- The linear drift depends continuously on the test. -/
theorem lb_linD_near (z : L2Field) {V φ ψ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hψ : IsSmoothCompactVec ψ)
    (hV : Measurable V) {B : ℝ} (hB : ∀ y, ‖V y‖ ≤ B) {δ : ℝ} (h : Near φ ψ (ENNReal.ofReal δ)) :
    |linD z V φ - linD z V ψ| ≤ ‖z‖ * ((1 + 6 * B) * δ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 := memLp_linK hφ hV hB
  have h2 := memLp_linK hψ hV hB
  rw [linD_eq_inner_toLp z h1, linD_eq_inner_toLp z h2, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr
  refine (norm_linK_Lp_test_sub_le hφ hψ hB0 hB h1.coeFn_toLp h2.coeFn_toLp).trans ?_
  have h3 := lb_norm_tLp_sub (test_lap hφ) (test_lap hψ) h.2.2
  have h4 : ∑ i, ‖tLp (test_deriv hφ i) - tLp (test_deriv hψ i)‖ ≤ ∑ _i : Fin 3, δ :=
    Finset.sum_le_sum fun i _ => lb_norm_tLp_sub (test_deriv hφ i) (test_deriv hψ i) (h.2.1 i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * B by positivity)
  push_cast at h5
  linarith

theorem lb_pair_near (z : L2Field) {φ ψ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hψ : IsSmoothCompactVec ψ)
    {δ : ℝ} (h : eLpNorm (fun y => φ y - ψ y) 2 (volume : Measure E3) < ENNReal.ofReal δ) :
    |(∫ y, inner ℝ (z y) (φ y)) - ∫ y, inner ℝ (z y) (ψ y)| ≤ ‖z‖ * δ := by
  rw [← inner_tLp z hφ, ← inner_tLp z hψ, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr
  exact lb_norm_tLp_sub hφ hψ h

namespace Resc

variable (X : Resc F f a N c K η)

theorem sub_Icc : Ioo X.σ X.h ⊆ Icc (Real.exp (-N)) 1 := fun _ hs => ⟨X.σ_ge.trans hs.1.le, hs.2.le.trans X.h_le⟩

theorem vol_le_one : volume (Ioo X.σ X.h) ≤ 1 := by
  rw [Real.volume_Ioo, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [X.h_le, X.σ_pos]

theorem Z_lint_one : ∫⁻ s in Ioo X.σ X.h, ‖X.Z s‖ₑ ≤ 2 := by
  calc ∫⁻ s in Ioo X.σ X.h, ‖X.Z s‖ₑ ≤ ∫⁻ s in Ioo X.σ X.h, (1 + ‖X.Z s‖ₑ ^ 2) := by
        refine lintegral_mono fun s => ?_
        rcases le_total ‖X.Z s‖ₑ 1 with h | h
        · exact h.trans le_self_add
        · refine le_trans ?_ le_add_self
          rw [sq]
          exact le_mul_of_one_le_left bot_le h
    _ = volume (Ioo X.σ X.h) + ∫⁻ s in Ioo X.σ X.h, ‖X.Z s‖ₑ ^ 2 := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ 1 + 1 := add_le_add X.vol_le_one ((setLIntegral_le_lintegral _ _).trans X.Z_sq)
    _ = 2 := by norm_num

/-- The error of the equation depends continuously on the test. -/
theorem dfc_near (ha : 0 < a) (hf : NiceRep D g f C₀) {n k : ℕ} (hn : tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2))
    (hk : tsupport (rtest X.T k) ⊆ Metric.ball 0 (1 / 2)) {δ : ℝ} (hδ : 0 < δ)
    (h : Near (testSeq n) (testSeq k) (ENNReal.ofReal δ)) {s : ℝ} (hs : s ∈ Ioo X.σ X.h) :
    ‖X.dfc (fun _ => 1) 1 n s - X.dfc (fun _ => 1) 1 k s‖
      ≤ ‖X.Z s‖ * δ + (4 + 12 * (F.C * Real.exp (N / 2) + C₀)) * δ := by
  set B := F.C * Real.exp (N / 2) + C₀ with hB
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (C_nonneg F) (Real.exp_pos _).le) (lb_C0_nonneg hf)
  have hT1 : X.T ≤ 1 := X.T_le.trans (by norm_num)
  have hφn := (testSeq_sol n).1
  have hφk := (testSeq_sol k).1
  have hsub : Ioc X.σ s ⊆ Ioo X.σ X.h := fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
  have h1 := lb_pair_near (X.Z s) hφn hφk h.1
  have h2 := lb_pair_near X.Z0 hφn hφk h.1
  have h3 := X.Z0_le ha
  have h4 : ‖(∫ r in X.σ..s, linD (X.Z r) (Vr F f X.b X.T r) (testSeq n))
      - ∫ r in X.σ..s, linD (X.Z r) (Vr F f X.b X.T r) (testSeq k)‖ ≤ 2 * ((1 + 6 * B) * δ) := by
    have hi : ∀ m, tsupport (rtest X.T m) ⊆ Metric.ball 0 (1 / 2) →
        IntegrableOn (fun r => linD (X.Z r) (Vr F f X.b X.T r) (testSeq m)) (Ioc X.σ s) := fun m hm =>
      (X.lin_int m hm).mono_set hsub
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
      ← integral_sub (hi n hn) (hi k hk), ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    calc _ ≤ ∫⁻ r in Ioc X.σ s, ‖linD (X.Z r) (Vr F f X.b X.T r) (testSeq n)
          - linD (X.Z r) (Vr F f X.b X.T r) (testSeq k)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ r in Ioc X.σ s, ‖X.Z r‖ₑ * ENNReal.ofReal ((1 + 6 * B) * δ) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          rw [← ofReal_norm, ← ofReal_norm (X.Z r), ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact lb_linD_near _ hφn hφk ((Vr_meas F hf X.hb X.T_pos hT1).comp measurable_prodMk_left)
            (X.V_bdd hf (X.sub_Icc (hsub hr))) h
      _ ≤ 2 * ENNReal.ofReal ((1 + 6 * B) * δ) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact (lintegral_mono_set hsub).trans X.Z_lint_one
      _ = _ := by rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  simp only [dfc, one_smul]
  rw [Real.norm_eq_abs] at h4 ⊢
  have h5 : ‖X.Z0‖ * δ ≤ 2 * δ := by gcongr
  rw [abs_le] at h1 h2 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

end Resc

end NoFeller.Stp
