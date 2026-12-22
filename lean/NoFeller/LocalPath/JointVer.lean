-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Compact
import Mathlib

@[expose] public section

/-!
# Jointly measurable versions of measurable curves in `L²`
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A curve in `L²` whose distances to all fixed elements are measurable has a jointly measurable version. -/
theorem joint_version {α X F : Type*} [MeasurableSpace α] [MeasurableSpace X] [NormedAddCommGroup F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure X} [SecondCountableTopology (Lp F 2 μ)] {U : α → Lp F 2 μ} (hU : ∀ v, Measurable fun s => dist (U s) v) :
    ∃ v : α → X → F, Measurable (Function.uncurry v) ∧ ∀ s, v s =ᵐ[μ] U s := by
  classical
  have : Nonempty (Lp F 2 μ) := ⟨0⟩
  set d : ℕ → Lp F 2 μ := TopologicalSpace.denseSeq (Lp F 2 μ) with hd
  have hex : ∀ (k : ℕ) (s : α), ∃ n, dist (U s) (d n) < (1 / 2) ^ k := fun k s => by
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Lp F 2 μ)).exists_dist_lt (U s) (ε := (1 / 2) ^ k) (by positivity)
    exact ⟨n, hn⟩
  set N : ℕ → α → ℕ := fun k s => Nat.find (hex k s) with hN
  have hNm : ∀ k, Measurable (N k) := fun k => by
    refine measurable_find (hex k) fun n => ?_
    exact measurableSet_lt (hU (d n)) measurable_const
  -- measurable representatives of the dense sequence
  have hrep : ∀ n, ∃ f : X → F, Measurable f ∧ d n =ᵐ[μ] f := fun n =>
    ⟨(Lp.aestronglyMeasurable (d n)).mk _, (Lp.aestronglyMeasurable (d n)).stronglyMeasurable_mk.measurable, (Lp.aestronglyMeasurable (d n)).ae_eq_mk⟩
  choose f hf hfd using hrep
  set G : ℕ → α × X → F := fun k p => f (N k p.1) p.2 with hG
  have hGm : ∀ k, Measurable (G k) := fun k => by
    have h1 : Measurable fun p : ℕ × X => f p.1 p.2 := measurable_from_prod_countable_right fun n => hf n
    exact h1.comp (((hNm k).comp measurable_fst).prodMk measurable_snd)
  have : Nonempty F := ⟨0⟩
  refine ⟨fun s x => limUnder atTop fun k => G k (s, x), ?_, fun s => ?_⟩
  · exact (StronglyMeasurable.limUnder fun k => (hGm k).stronglyMeasurable).measurable
  · have h1 : ∀ k, eLpNorm (fun x => G k (s, x) - U s x) 2 μ ≤ ENNReal.ofReal ((1 / 2) ^ k) := fun k => by
      have h2 := (Nat.find_spec (hex k s)).le
      rw [dist_comm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist, Lp.edist_def] at h2
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h2
      filter_upwards [hfd (N k s)] with x hx
      simp only [hG, Pi.sub_apply]
      rw [← hx]
    have h3 : ∀ᵐ x ∂μ, Tendsto (fun k => G k (s, x) - U s x) atTop (𝓝 0) := by
      have hm : ∀ k, AEMeasurable (fun x => ‖G k (s, x) - U s x‖ₑ ^ 2) μ := fun k =>
        (((hGm k).comp measurable_prodMk_left).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (U s))).enorm.pow_const 2
      have h4 : ∀ k, ∫⁻ x, ‖G k (s, x) - U s x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((1 / 4) ^ k) := fun k => by
        have h5 := pow_le_pow_left₀ (zero_le) (h1 k) 2
        rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm k 2, pow_mul] at h5
        norm_num at h5
        refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq (by norm_num)))
        have hsm : AEStronglyMeasurable (fun x => G k (s, x) - U s x) μ :=
          ((hGm k).comp measurable_prodMk_left).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (U s))
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      have h6 : ∫⁻ x, ∑' k, ‖G k (s, x) - U s x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
        rw [lintegral_tsum hm]
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h4)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_ne_top
      filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) h6] with x hx
      have h7 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h8 : Tendsto (fun k => (‖G k (s, x) - U s x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have := h7.ennrpow_const (1 / 2 : ℝ)
        rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      simp only [sqrt_sq'] at h8
      have h9 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h8
      simpa [Function.comp_def] using h9
    filter_upwards [h3] with x hx
    have h4 : Tendsto (fun k => G k (s, x)) atTop (𝓝 (U s x)) := by
      have := hx.add_const (U s x)
      simpa using this
    exact h4.limUnder_eq

end NoFeller.Pth
