-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.QuadForm

@[expose] public section

/-!
# The contraction, in the abstract and for the correction at one `ε`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {XX ZZ : Type*} [NormedAddCommGroup XX] [NormedSpace ℝ XX] [NormedAddCommGroup ZZ] [NormedSpace ℝ ZZ]
  {JJ : XX →L[ℝ] ZZ} {QQ : ZZ → ZZ → XX} {RR : XX} {Kj Kq r : ℝ}

theorem contr_lip (hJ : ‖JJ‖ ≤ Kj) (hK : 0 ≤ Kq) (hQ : ∀ z w, ‖QQ z w‖ ≤ Kq * ‖z‖ * ‖w‖)
    (h1 : ∀ z w u, QQ z (w - u) = QQ z w - QQ z u) (h2 : ∀ z w u, QQ (z - w) u = QQ z u - QQ w u)
    (c1 : 8 * Kj * Kq * r ≤ 1) {z w : ZZ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖JJ (-(RR + QQ z z)) - JJ (-(RR + QQ w w))‖ ≤ 1 / 2 * ‖z - w‖ := by
  have hKj : 0 ≤ Kj := (norm_nonneg _).trans hJ
  have e : -(RR + QQ z z) - -(RR + QQ w w) = -(QQ z (z - w) + QQ (z - w) w) := by rw [h1, h2]; abel
  rw [← map_sub, e, map_neg, norm_neg]
  have b : ‖QQ z (z - w) + QQ (z - w) w‖ ≤ 2 * Kq * r * ‖z - w‖ := by
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖QQ z (z - w)‖ ≤ Kq * r * ‖z - w‖ := (hQ _ _).trans (by gcongr)
    have a2 : ‖QQ (z - w) w‖ ≤ Kq * r * ‖z - w‖ := by
      refine (hQ _ _).trans ?_
      calc Kq * ‖z - w‖ * ‖w‖ ≤ Kq * ‖z - w‖ * r := by gcongr
        _ = _ := by ring
    linarith
  refine (JJ.le_of_opNorm_le hJ _).trans ?_
  calc Kj * ‖QQ z (z - w) + QQ (z - w) w‖ ≤ Kj * (2 * Kq * r * ‖z - w‖) := by gcongr
    _ = (8 * Kj * Kq * r) * (1 / 4 * ‖z - w‖) := by ring
    _ ≤ 1 * (1 / 4 * ‖z - w‖) := mul_le_mul_of_nonneg_right c1 (by positivity)
    _ ≤ 1 / 2 * ‖z - w‖ := by linarith [norm_nonneg (z - w)]

theorem contr_exists [CompleteSpace ZZ] (hJ : ‖JJ‖ ≤ Kj) (hK : 0 ≤ Kq) (hQ : ∀ z w, ‖QQ z w‖ ≤ Kq * ‖z‖ * ‖w‖)
    (h1 : ∀ z w u, QQ z (w - u) = QQ z w - QQ z u) (h2 : ∀ z w u, QQ (z - w) u = QQ z u - QQ w u) (hr : 0 ≤ r)
    (c1 : 8 * Kj * Kq * r ≤ 1) (c2 : 2 * Kj * ‖RR‖ ≤ r) : ∃ z, ‖z‖ ≤ r ∧ JJ (-(RR + QQ z z)) = z := by
  have hKj : 0 ≤ Kj := (norm_nonneg _).trans hJ
  set Ph : ZZ → ZZ := fun z => JJ (-(RR + QQ z z))
  have maps : MapsTo Ph (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    have b : ‖-(RR + QQ z z)‖ ≤ ‖RR‖ + Kq * r * r := by
      rw [norm_neg]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((hQ z z).trans (by gcongr)))
    refine (JJ.le_of_opNorm_le hJ _).trans ?_
    calc Kj * ‖-(RR + QQ z z)‖ ≤ Kj * (‖RR‖ + Kq * r * r) := by gcongr
      _ = (2 * Kj * ‖RR‖) / 2 + (8 * Kj * Kq * r) * (r / 8) := by ring
      _ ≤ r / 2 + 1 * (r / 8) := by
          have := mul_le_mul_of_nonneg_right c1 (show 0 ≤ r / 8 by positivity)
          linarith
      _ ≤ r := by linarith
  have lip : ContractingWith (1 / 2 : NNReal) (maps.restrict Ph (Metric.closedBall 0 r) (Metric.closedBall 0 r)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hz := mem_closedBall_zero_iff.1 z.2
    have hw := mem_closedBall_zero_iff.1 w.2
    refine (contr_lip (RR := RR) hJ hK hQ h1 h2 c1 hz hw).trans (le_of_eq ?_)
    norm_num
  obtain ⟨z, hz, hf, _⟩ := lip.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps
    (x := 0) (by simp [hr]) (edist_ne_top _ _)
  exact ⟨z, mem_closedBall_zero_iff.1 hz, hf⟩

end

end NoFeller.Ray
