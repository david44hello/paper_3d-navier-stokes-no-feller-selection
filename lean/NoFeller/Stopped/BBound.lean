-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BBoundSob

@[expose] public section

/-!
# Section 6: the mode is bounded
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A family with relatively compact range in `H^k` is bounded in `H^k`. -/
theorem compactRange_bound {f : ℝ → E3 → E3} (hf : CompactRange f) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ τ, ∫⁻ y, ‖iteratedFDeriv ℝ k (f τ) y‖ₑ ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := (hf k).2.isBounded.exists_norm_le
  refine ⟨C.toNNReal ^ 2, fun τ => ?_⟩
  have hm := (hf k).1 τ
  have h1 : ‖hm.toLp _‖ ≤ C := hC _ ⟨τ, hm.coeFn_toLp⟩
  have h2 : eLpNorm (iteratedFDeriv ℝ k (f τ)) 2 volume ≤ C.toNNReal := by
    rw [Lp.norm_toLp] at h1
    exact (ENNReal.le_ofReal_iff_toReal_le hm.eLpNorm_ne_top ((ENNReal.toReal_nonneg).trans h1)).2 h1
  have h3 : ∫⁻ y, ‖iteratedFDeriv ℝ k (f τ) y‖ₑ ^ 2
      = eLpNorm (iteratedFDeriv ℝ k (f τ)) 2 volume ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      hm.aestronglyMeasurable, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    simp
  rw [h3]
  push_cast
  gcongr

/-- A family that is bounded in every `H^k` is uniformly bounded (Sobolev embedding). -/
theorem B_bounded {lam : ℝ} (Q : Profile lam) : ∃ C, 0 ≤ C ∧ ∀ τ y, ‖Q.B τ y‖ ≤ C := by
  choose C hC using compactRange_bound Q.B_compact
  set K : ℝ≥0 := 64 * ∑ j ∈ Finset.range 4, C j with hK
  refine ⟨√K, Real.sqrt_nonneg _, fun τ y => Real.le_sqrt_of_sq_le ?_⟩
  have hs : ContDiff ℝ ∞ (Q.B τ) := Q.B_smooth.comp (contDiff_prodMk_right τ)
  have h : ‖Q.B τ y‖ₑ ^ 2 ≤ (K : ℝ≥0∞) := by
    refine (sob_bound hs y).trans ?_
    rw [hK]
    push_cast
    gcongr with j
    exact hC j τ
  rw [← enorm_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h

end NoFeller.Stp
