-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Continuity

@[expose] public section

/-!
# The periodic extension of a smooth field with small support is smooth
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

theorem abs_coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem wrap3_of_close {x : E3} {k : Fin 3 → ℤ} (h : ‖x + latt k‖ < 1 / 2) :
    wrap3 x = x + latt k := by
  rw [← wrap3_add_latt x k]
  refine wrap3_of_mem fun i => ?_
  have := (abs_lt.1 ((abs_coord_le (x + latt k) i).trans_lt h))
  exact ⟨by linarith [this.1], this.2⟩

theorem contDiff_wrap {f : E3 → E3} (hf : ContDiff ℝ ∞ f) {ρ : ℝ} (hρ : ρ < 1 / 8)
    (hs : tsupport f ⊆ Metric.ball 0 ρ) : ContDiff ℝ ∞ fun x => f (wrap3 x) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  by_cases h : ∃ k, ‖x₀ + latt k‖ < 1 / 4
  · obtain ⟨k, hk⟩ := h
    have e : (fun x => f (wrap3 x)) =ᶠ[𝓝 x₀] fun x => f (x + latt k) := by
      filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      rw [wrap3_of_close (k := k)]
      have : x + latt k = (x - x₀) + (x₀ + latt k) := by abel
      rw [this]
      have h2 : ‖x - x₀‖ < 1 / 4 := by rwa [← dist_eq_norm]
      linarith [norm_add_le (x - x₀) (x₀ + latt k)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt
  · push Not at h
    have e : (fun x => f (wrap3 x)) =ᶠ[𝓝 x₀] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 8)] with x hx
      by_contra hne
      have h1 : wrap3 x ∈ Metric.ball (0 : E3) ρ := hs (subset_tsupport f hne)
      obtain ⟨k, hk⟩ := wrap3_eq x
      rw [hk, mem_ball_zero_iff] at h1
      have h2 : ‖x₀ - x‖ < 1 / 8 := by rw [← dist_eq_norm, dist_comm]; exact hx
      have h3 := h k
      have : x₀ + latt k = (x₀ - x) + (x + latt k) := by abel
      rw [this] at h3
      linarith [norm_add_le (x₀ - x) (x + latt k)]
    exact contDiffAt_const.congr_of_eventuallyEq e

/-- A smooth field with support in a small ball has a smooth representative on every domain. -/
theorem Dom.hasSmoothRep_of_support (D : Dom) {h : D.H} {f : E3 → E3} (hf : ContDiff ℝ ∞ f) {ρ : ℝ}
    (hρ : ρ < 1 / 8) (hs : tsupport f ⊆ Metric.ball 0 ρ) (hh : h.1 =ᵐ[D.vol] f) :
    D.HasSmoothRep h := by
  refine ⟨D.ext f, ?_, ?_, ?_⟩
  · cases D
    · exact hf
    · exact contDiff_wrap hf hρ hs
    · exact contDiff_wrap hf hρ hs
  · intro hD k x
    cases D
    · exact absurd rfl hD
    · exact congrArg f (wrap3_add_latt x k)
    · exact congrArg f (wrap3_add_latt x k)
  · filter_upwards [hh, D.ext_ae f] with x h1 h2
    rw [h1, h2]

theorem Dom.HasSmoothRep.add {D : Dom} {h g : D.H} (hh : D.HasSmoothRep h) (hg : D.HasSmoothRep g) :
    D.HasSmoothRep (h + g) := by
  obtain ⟨f1, a1, b1, c1⟩ := hh
  obtain ⟨f2, a2, b2, c2⟩ := hg
  refine ⟨f1 + f2, a1.add a2, fun hD k x => ?_, ?_⟩
  · simp only [Pi.add_apply, b1 hD k x, b2 hD k x]
  · filter_upwards [c1, c2, Lp.coeFn_add h.1 g.1] with x h1 h2 h3
    rw [Submodule.coe_add, h3, Pi.add_apply, Pi.add_apply, h1, h2]

end NoFeller
