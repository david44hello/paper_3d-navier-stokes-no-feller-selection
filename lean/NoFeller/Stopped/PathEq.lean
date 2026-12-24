-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBound
public import NoFeller.Stopped.PathEqFlux

@[expose] public section

/-!
# Section 6: the equation of the deviation along one path
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem dev_equation (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {ε : ℝ≥0} (hε : 0 < ε) (u : ℝ≥0 → D.H) (hu : ∀ v : D.H, Continuous fun t => (inner ℝ (u t) v : ℝ))
    {φ : E3 → E3} (hφ : D.IsSolTest φ) {q : ℝ} (hq : (ε : ℝ) ≤ q) (hq1 : q < 1) :
    D.pair (dev F g b q (u (q - ε).toNNReal)) φ
      = (∫ r in (ε : ℝ)..q, flux F f b r (dev F g b r (u (r - ε).toNNReal)) φ)
        + noise (F.VH b ε + g) u φ (q - ε).toNNReal := by
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨hi, hftc⟩ := back_ftc F hb hε' hq hq1 hφ.1
  have hd := (path_drift_integrable hφ.1 hu ((ε : ℝ) - ε) (q - ε)).comp_sub_right (ε : ℝ)
  simp only [sub_add_cancel] at hd
  have h1 : ∫ r in (ε : ℝ)..q, flux F f b r (dev F g b r (u (r - ε).toNNReal)) φ
      = (∫ r in (ε : ℝ)..q, D.drift (u (r - ε).toNNReal) φ) - ∫ r in (ε : ℝ)..q, backDot F b r φ := by
    rw [← intervalIntegral.integral_sub hd hi]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hq] at hr
    exact flux_eq F hρ' hf hb ⟨hε'.trans_le hr.1, hr.2.trans_lt hq1⟩ _ hφ
  have h2 : timeInt (q - ε).toNNReal (fun r => D.drift (u r) φ)
      = ∫ r in (ε : ℝ)..q, D.drift (u (r - ε).toNNReal) φ := by
    rw [timeInt, Real.coe_toNNReal _ (sub_nonneg.2 hq), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.2 hq),
      intervalIntegral.integral_comp_sub_right (fun r => D.drift (u r.toNNReal) φ) (ε : ℝ), sub_self]
  have hsub : ∀ v w : D.H, D.pair (v - w) φ = D.pair v φ - D.pair w φ := fun v w => by
    have h : ∀ v : D.H, D.pair v φ = inner ℝ v.1 (tL hφ.1) := fun v => (inner_tL _ hφ.1).symm
    rw [h, h, h, ← inner_sub_left]
    rfl
  have hadd : ∀ v w : D.H, D.pair (v + w) φ = D.pair v φ + D.pair w φ := fun v w => by
    have := hsub (v + w) w
    rw [add_sub_cancel_right] at this
    linarith
  rw [h1, hftc, noise, h2, dev, hsub, hsub, hadd]
  ring

end NoFeller.Stp
