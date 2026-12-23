-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped
public import NoFeller.Defs.Suitable
public import NoFeller.Romito.Build

@[expose] public section

/-!
# The estimate for Romito's heat-subtracted additive class
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The global case of Proposition 5.1 of the paper for class (c), as a bound in probability:
solutions from `V_b(ε) + g` stay close to `V_b(t) + g`, uniformly in `b`, `ε` and the solution. Here
`d/2 = (1/2 + 2a)/2`. -/
theorem romito_estimate {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (F : CutFamily Q .torusZero ρ) {a : ℝ} (ha : lam < a)
    (ha' : a < 2 * lam) {g : Dom.torusZero.H} (hg : Dom.torusZero.Nice g) {ι : Type} [Countable ι]
    (Φ : Diffusion .torusZero ι) (hΦ : Φ.IsAdditive) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε t : ℝ≥0, 0 < ε → ε ≤ t → (t : ℝ) ≤ T →
      ∀ (Ω : Type) (X : WeakSol Φ (F.VH b ε + g) Ω), X.IsHeatSubtracted →
        letI := X.mΩ
        X.P {ω | (t : ℝ) ^ ((1 / 2 + 2 * a) / 2) < ‖X.u (t - ε) ω - F.VH b t - g‖}
          ≤ ENNReal.ofReal η := by
  obtain ⟨C, T, hT0, hT1, h⟩ := prop_6_1 h0 h8 Q .torusZero hρ hρ' F ha ha' hg Φ
  -- both exponents are positive
  have p1 : 0 < 1 - (1 / 2 + 2 * a) := by linarith
  have p2 : 0 < 1 / 2 + 4 * lam - (1 / 2 + 2 * a) := by linarith
  have hlim : Tendsto (fun t : ℝ => C * (t ^ (1 - (1 / 2 + 2 * a)) + t ^ (1 / 2 + 4 * lam - (1 / 2 + 2 * a)))) (𝓝 0)
      (𝓝 0) := by
    have h1 := (((Real.continuous_rpow_const p1.le).tendsto 0).add ((Real.continuous_rpow_const p2.le).tendsto 0)).const_mul C
    rwa [Real.zero_rpow p1.ne', Real.zero_rpow p2.ne', add_zero, mul_zero] at h1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hη))
  refine ⟨min T (δ / 2), by positivity, (min_le_left _ _).trans hT1, fun b hb ε t hε hεt ht Ω X hX => ?_⟩
  refine (h b hb ε t hε hεt (ht.trans (min_le_left _ _)) Ω X (Rom.isStopped hΦ X hX)).trans ?_
  refine ENNReal.ofReal_le_ofReal (hδ' ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.coe_nonneg]
  exact (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)

end NoFeller
