-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.MeanB
import Mathlib

@[expose] public section

/-!
# The moments that the interface asks for, on almost every path
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H)
include hW hq

theorem en1_le_YY (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ k < nst q T, ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ≤ YY Φ q h W T ω := by
  filter_upwards [YY_bound hW Φ hq h T] with ω hω k hk
  exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => mul_nonneg q.pos.le (ds_nonneg _ _)))).trans (hω k hk)

/-- The velocity is bounded by `YY`. -/
theorem UU_le (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖UU Φ q h W t ω‖ₑ ≤ YY Φ q h W T ω := by
  have key : ∀ (u : D.H) (e : ℝ), 1 + ‖u‖ ^ 2 ≤ e → ‖u‖ₑ ≤ ENNReal.ofReal e := fun u e he => by
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖u‖ - 1)])
  filter_upwards [en1_le_YY hW Φ hq h T] with ω hω t ht
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0
    rw [UU_zero]
    exact (key h _ le_rfl).trans le_self_add
  · rw [UU_pos Φ q h (pos_iff_ne_zero.2 h0)]
    exact (key _ _ (one_le_en1 q _)).trans (hω _ (idx_lt_nst q ht))

/-- The time integral of a function that is small against the energy with the full gradient. -/
theorem time_le (T : ℝ≥0) {f : D.H → ℝ≥0∞} {c : ℝ≥0∞} : ∀ᵐ ω ∂P,
    (∀ k < nst q T, f (uu Φ q h W k ω) ≤ c * ENNReal.ofReal (en2 q (zz Φ q h W k ω))) →
    timeLInt T (fun r => f (UU Φ q h W r ω)) ≤ c * ((T + 3 : ℝ≥0) * YY Φ q h W T ω) := by
  filter_upwards [sum_en2 hW Φ hq h T] with ω hs hf
  rw [timeLInt_step q.hτ (c := fun k => f (uu Φ q h W k ω)) (fun r hr => by rw [UU_pos Φ q h hr]) (le_nst q T)]
  calc _ ≤ ∑ k ∈ Finset.range (nst q T), c * ENNReal.ofReal (q.τ * en2 q (zz Φ q h W k ω)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [ENNReal.ofReal_mul q.pos.le, ENNReal.ofReal_coe_nnreal]
        calc _ ≤ c * ENNReal.ofReal (en2 q (zz Φ q h W k ω)) * (q.τ : ℝ≥0∞) := by
              gcongr
              · exact hf k (Finset.mem_range.1 hk)
              · exact len_le k T
          _ = _ := by ring
    _ = c * ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (q.τ * en2 q (zz Φ q h W k ω)) := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- The dissipation is bounded by `YY`. -/
theorem dissip_le (T : ℝ≥0) : ∀ᵐ ω ∂P, timeLInt T (fun r => D.dissip (UU Φ q h W r ω)) ≤ (T + 3 : ℝ≥0) * YY Φ q h W T ω := by
  filter_upwards [time_le hW Φ hq h T (f := D.dissip) (c := 1)] with ω hω
  have := hω fun k _ => by
    rw [dissip_uu, one_mul]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (en1_nonneg q _))
  rwa [one_mul] at this

/-- The advecting velocity is close to the velocity while the cut-off is not active. -/
theorem close_adH (T : ℝ≥0) : ∀ᵐ ω ∂P, YY Φ q h W T ω ≤ ENNReal.ofReal (q.m ^ 2) →
    timeLInt T (fun r => ‖adH q (UU Φ q h W r ω) - UU Φ q h W r ω‖ₑ ^ 2)
      ≤ ENNReal.ofReal ((bump q.n).rOut ^ 2) * ((T + 3 : ℝ≥0) * YY Φ q h W T ω) := by
  filter_upwards [time_le hW Φ hq h T (f := fun u => ‖adH q u - u‖ₑ ^ 2) (c := ENNReal.ofReal ((bump q.n).rOut ^ 2)),
    en1_le_YY hW Φ hq h T] with ω hω he hY
  refine hω fun k hk => ?_
  set z := zz Φ q h W k ω with hz
  have hu : uu Φ q h W k ω = vel q z := rfl
  have h1 : en1 q z ≤ q.m ^ 2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ((he k hk).trans hY)
  have h2 : ‖vel q z‖ ≤ q.m := by
    refine le_of_sq ?_ q.hm
    have := one_le_en1 q z
    linarith
  have h3 : adH q (vel q z) = mollH D q.n (vel q z) := by
    rw [adH, cut, if_pos h2, one_smul]
  have h4 : ‖mollH D q.n (vel q z) - vel q z‖ ≤ (bump q.n).rOut * √(gsq (gr q z)) := norm_mollL_sub_le q.n (gr_weakGrad q z)
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ gsq (gr q z) from ds_nonneg q z)] at h5
  rw [hu, h3, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (h5.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  exact le_add_of_nonneg_left (en1_nonneg q z)

/-- The eighth moment of the velocity at a fixed time. -/
theorem UU_eight {t T : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖UU Φ q h W t ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal (1 + ‖h‖ ^ 2) ^ 4 + C1 Φ h T := by
  have key : ∀ (u : D.H) (e : ℝ), 1 + ‖u‖ ^ 2 ≤ e → ‖u‖ₑ ^ 8 ≤ ENNReal.ofReal e ^ 4 := fun u e he => by
    have h1 : ‖u‖ₑ ^ 2 ≤ ENNReal.ofReal e := by
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ‖u‖ₑ ^ 8 = (‖u‖ₑ ^ 2) ^ 4 := by rw [← pow_mul]
      _ ≤ _ := by gcongr
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0
    simp only [UU_zero]
    rw [lintegral_const, measure_univ, mul_one]
    exact (key h _ le_rfl).trans le_self_add
  · simp only [UU_pos Φ q h (pos_iff_ne_zero.2 h0)]
    refine (lintegral_mono fun ω => key _ _ (one_le_en1 q (zz Φ q h W (idx q.τ t) ω))).trans ?_
    exact (en1_moment hW Φ hq h T (idx_lt_nst q ht).le).trans le_add_self

end

end NoFeller.Sch
