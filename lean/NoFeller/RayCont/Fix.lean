-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# A family of quadratic fixed point equations

`z = J ε (r ε - B ε z z)` for `0 < ε ≤ ε₀` with `‖J ε‖ ≤ j`, `‖r ε‖ ≤ a ε` and `‖B ε‖ ≤ b ε^{-8/11}`.
-/

namespace NoFeller.RayC

open Set Filter Metric
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-! ### The corrected inverse is strongly continuous -/

theorem neumann_bound {S : X →L[ℝ] X} (hS : ‖S‖ ≤ 1 / 2) :
    (ContinuousLinearMap.id ℝ X + S) ∘L Ring.inverse (ContinuousLinearMap.id ℝ X + S) = ContinuousLinearMap.id ℝ X ∧
    Ring.inverse (ContinuousLinearMap.id ℝ X + S) ∘L (ContinuousLinearMap.id ℝ X + S) = ContinuousLinearMap.id ℝ X ∧
    ‖Ring.inverse (ContinuousLinearMap.id ℝ X + S)‖ ≤ 2 := by
  have hu : IsUnit (ContinuousLinearMap.id ℝ X + S) := by
    have h1 : ‖-S‖ < 1 := by rw [norm_neg]; linarith
    have := isUnit_one_sub_of_norm_lt_one h1
    rwa [sub_neg_eq_add] at this
  set I₁ := Ring.inverse (ContinuousLinearMap.id ℝ X + S) with hI₁
  have i1 : (ContinuousLinearMap.id ℝ X + S) ∘L I₁ = ContinuousLinearMap.id ℝ X := Ring.mul_inverse_cancel _ hu
  have i2 : I₁ ∘L (ContinuousLinearMap.id ℝ X + S) = ContinuousLinearMap.id ℝ X := Ring.inverse_mul_cancel _ hu
  refine ⟨i1, i2, ?_⟩
  have e : I₁ = ContinuousLinearMap.id ℝ X - S ∘L I₁ := by
    rw [← i1, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp, add_sub_cancel_right]
  have b : ‖I₁‖ ≤ 1 + 1 / 2 * ‖I₁‖ := by
    conv_lhs => rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  linarith

theorem neumann_tendsto {ι : Type*} {l : Filter ι} {S : ι → X →L[ℝ] X} {S₀ : X →L[ℝ] X}
    (hS : ∀ᶠ i in l, ‖S i‖ ≤ 1 / 2) (hS₀ : ‖S₀‖ ≤ 1 / 2) (h : ∀ g, Tendsto (fun i => S i g) l (𝓝 (S₀ g)))
    {g : ι → X} {g₀ : X} (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i => Ring.inverse (ContinuousLinearMap.id ℝ X + S i) (g i)) l
      (𝓝 (Ring.inverse (ContinuousLinearMap.id ℝ X + S₀) g₀)) := by
  obtain ⟨i1, -, -⟩ := neumann_bound hS₀
  set u := Ring.inverse (ContinuousLinearMap.id ℝ X + S₀) g₀ with hu
  have e0 : u + S₀ u = g₀ := by
    have := congrArg (fun L : X →L[ℝ] X => L g₀) i1
    simpa using this
  have t : Tendsto (fun i => 2 * ‖g i - (u + S i u)‖) l (𝓝 0) := by
    have := ((hg.sub ((h u).const_add u)).norm).const_mul 2
    simpa [e0] using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ t)
  filter_upwards [hS] with i hi
  obtain ⟨-, i2, n⟩ := neumann_bound hi
  have e : Ring.inverse (ContinuousLinearMap.id ℝ X + S i) (g i) - u
      = Ring.inverse (ContinuousLinearMap.id ℝ X + S i) (g i - (u + S i u)) := by
    have := congrArg (fun L : X →L[ℝ] X => L u) i2
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply] at this
    rw [map_sub, this]
  rw [norm_norm, e]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

/-! ### The fixed points -/

/-- The data of the family. -/
structure Fam (J : ℝ → X →L[ℝ] Y) (r : ℝ → X) (B : ℝ → Y → Y → X) (ε₀ c j a b : ℝ) : Prop where
  pos : 0 < ε₀
  c_pos : 0 < c
  j_nonneg : 0 ≤ j
  b_nonneg : 0 ≤ b
  hJ : ∀ ε ∈ Ioc 0 ε₀, ‖J ε‖ ≤ j
  hr : ∀ ε ∈ Ioc 0 ε₀, ‖r ε‖ ≤ a * ε
  hB : ∀ ε ∈ Ioc 0 ε₀, ∀ z w, ‖B ε z w‖ ≤ b * ε ^ (-(8 / 11) : ℝ) * ‖z‖ * ‖w‖
  hsub : ∀ ε ∈ Ioc 0 ε₀, ∀ z w, B ε z z - B ε w w = B ε (z - w) z + B ε w (z - w)
  small : 8 * j * b * c * ε₀ ^ (3 / 11 : ℝ) ≤ 1
  large : 2 * j * a ≤ c

variable {J : ℝ → X →L[ℝ] Y} {r : ℝ → X} {B : ℝ → Y → Y → X} {ε₀ c j a b : ℝ}

theorem Fam.pow_le (h : Fam J r B ε₀ c j a b) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    j * (b * ε ^ (-(8 / 11) : ℝ)) * (c * ε) ≤ 1 / 8 := by
  have e : ε ^ (-(8 / 11) : ℝ) * ε = ε ^ (3 / 11 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one ε]
    rw [← Real.rpow_add hε.1]; norm_num
  have m : ε ^ (3 / 11 : ℝ) ≤ ε₀ ^ (3 / 11 : ℝ) := Real.rpow_le_rpow hε.1.le hε.2 (by norm_num)
  have h1 := h.small
  have h2 : j * b * c * ε ^ (3 / 11 : ℝ) ≤ j * b * c * ε₀ ^ (3 / 11 : ℝ) := by
    have := mul_nonneg (mul_nonneg h.j_nonneg h.b_nonneg) h.c_pos.le
    gcongr
  calc _ = j * b * c * (ε ^ (-(8 / 11) : ℝ) * ε) := by ring
    _ ≤ 1 / 8 := by rw [e]; linarith

theorem Fam.lip (h : Fam J r B ε₀ c j a b) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) {z w : Y} (hz : ‖z‖ ≤ 2 * (c * ε))
    (hw : ‖w‖ ≤ 2 * (c * ε)) : ‖J ε (r ε - B ε z z) - J ε (r ε - B ε w w)‖ ≤ 1 / 2 * ‖z - w‖ := by
  have e : J ε (r ε - B ε z z) - J ε (r ε - B ε w w) = -J ε (B ε (z - w) z + B ε w (z - w)) := by
    rw [← map_sub, ← h.hsub ε hε, ← map_neg]; congr 1; abel
  have hp : 0 ≤ b * ε ^ (-(8 / 11) : ℝ) := mul_nonneg h.b_nonneg (Real.rpow_nonneg hε.1.le _)
  have n1 : ‖B ε (z - w) z + B ε w (z - w)‖ ≤ b * ε ^ (-(8 / 11) : ℝ) * (4 * (c * ε)) * ‖z - w‖ := by
    refine (norm_add_le _ _).trans ((add_le_add (h.hB ε hε _ _) (h.hB ε hε _ _)).trans ?_)
    have s1 : b * ε ^ (-(8 / 11) : ℝ) * ‖z - w‖ * ‖z‖ ≤ b * ε ^ (-(8 / 11) : ℝ) * ‖z - w‖ * (2 * (c * ε)) := by gcongr
    have s2 : b * ε ^ (-(8 / 11) : ℝ) * ‖w‖ * ‖z - w‖ ≤ b * ε ^ (-(8 / 11) : ℝ) * (2 * (c * ε)) * ‖z - w‖ := by gcongr
    linarith
  rw [e, norm_neg]
  calc _ ≤ ‖J ε‖ * ‖B ε (z - w) z + B ε w (z - w)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ j * (b * ε ^ (-(8 / 11) : ℝ) * (4 * (c * ε)) * ‖z - w‖) :=
        mul_le_mul (h.hJ ε hε) n1 (norm_nonneg _) h.j_nonneg
    _ = 4 * (j * (b * ε ^ (-(8 / 11) : ℝ)) * (c * ε)) * ‖z - w‖ := by ring
    _ ≤ 1 / 2 * ‖z - w‖ := by gcongr; linarith [h.pow_le hε]

theorem Fam.maps (h : Fam J r B ε₀ c j a b) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) {z : Y} (hz : ‖z‖ ≤ c * ε) :
    ‖J ε (r ε - B ε z z)‖ ≤ c * ε := by
  have hce : 0 ≤ c * ε := mul_nonneg h.c_pos.le hε.1.le
  have hp : 0 ≤ b * ε ^ (-(8 / 11) : ℝ) := mul_nonneg h.b_nonneg (Real.rpow_nonneg hε.1.le _)
  have n1 : ‖r ε - B ε z z‖ ≤ a * ε + b * ε ^ (-(8 / 11) : ℝ) * (c * ε) * (c * ε) := by
    refine (norm_sub_le _ _).trans (add_le_add (h.hr ε hε) ((h.hB ε hε z z).trans ?_))
    gcongr
  calc _ ≤ ‖J ε‖ * ‖r ε - B ε z z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ j * (a * ε + b * ε ^ (-(8 / 11) : ℝ) * (c * ε) * (c * ε)) :=
        mul_le_mul (h.hJ ε hε) n1 (norm_nonneg _) h.j_nonneg
    _ = j * a * ε + j * (b * ε ^ (-(8 / 11) : ℝ)) * (c * ε) * (c * ε) := by ring
    _ ≤ c / 2 * ε + 1 / 8 * (c * ε) := by
        have l := h.large
        have s1 : j * a * ε ≤ c / 2 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
        have s2 := mul_le_mul_of_nonneg_right (h.pow_le hε) hce
        linarith
    _ ≤ c * ε := by linarith

theorem Fam.exists_fix (h : Fam J r B ε₀ c j a b) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    ∃ z : Y, J ε (r ε - B ε z z) = z ∧ ‖z‖ ≤ c * ε := by
  have hce : 0 ≤ c * ε := mul_nonneg h.c_pos.le hε.1.le
  have mt : MapsTo (fun z => J ε (r ε - B ε z z)) (closedBall 0 (c * ε)) (closedBall 0 (c * ε)) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    exact h.maps hε hz
  have ct : ContractingWith (1 / 2) (mt.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    have hz := mem_closedBall_zero_iff.1 z.2
    have hw := mem_closedBall_zero_iff.1 w.2
    have := h.lip hε (hz.trans (by linarith)) (hw.trans (by linarith))
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨z, hz, hf, -⟩ := ct.exists_fixedPoint' isClosed_closedBall.isComplete mt
    (mem_closedBall_self hce) (edist_ne_top _ _)
  exact ⟨z, hf, mem_closedBall_zero_iff.1 hz⟩

theorem Fam.unique (h : Fam J r B ε₀ c j a b) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) {z w : Y}
    (hz : J ε (r ε - B ε z z) = z) (hz' : ‖z‖ ≤ 2 * (c * ε)) (hw : J ε (r ε - B ε w w) = w)
    (hw' : ‖w‖ ≤ 2 * (c * ε)) : z = w := by
  have := h.lip hε hz' hw'
  rw [hz, hw] at this
  have h0 : ‖z - w‖ = 0 := by linarith [norm_nonneg (z - w)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **The family of fixed points**: existence, uniqueness, size and continuity. -/
theorem Fam.family (h : Fam J r B ε₀ c j a b)
    (hc : ∀ z, ∀ ε ∈ Ioc 0 ε₀, Tendsto (fun e => J e (r e - B e z z)) (𝓝[Ioc 0 ε₀] ε) (𝓝 (J ε (r ε - B ε z z)))) :
    ∃ z : ℝ → Y, (∀ ε ∈ Ioc 0 ε₀, J ε (r ε - B ε (z ε) (z ε)) = z ε ∧ ‖z ε‖ ≤ c * ε ∧
      ∀ w, J ε (r ε - B ε w w) = w → ‖w‖ ≤ 2 * (c * ε) → w = z ε) ∧ ContinuousOn z (Ioc 0 ε₀) := by
  choose! z hz hz' using fun ε (hε : ε ∈ Ioc 0 ε₀) => h.exists_fix hε
  have two : ∀ ε ∈ Ioc 0 ε₀, ‖z ε‖ ≤ 2 * (c * ε) := fun ε hε =>
    (hz' ε hε).trans (by have := mul_nonneg h.c_pos.le hε.1.le; linarith)
  refine ⟨z, fun ε hε => ⟨hz ε hε, hz' ε hε, fun w hw hw' => h.unique hε hw hw' (hz ε hε) (two ε hε)⟩, fun ε hε => ?_⟩
  have near : ∀ᶠ e in 𝓝[Ioc 0 ε₀] ε, ε ≤ 2 * e := by
    have : ∀ᶠ e in 𝓝 ε, ε < 2 * e :=
      (continuous_const.mul continuous_id).continuousAt.eventually_const_lt (by show ε < 2 * ε; linarith [hε.1])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun e he => he.le
  have t := (tendsto_iff_norm_sub_tendsto_zero.1 (hc (z ε) ε hε)).const_mul 2
  rw [mul_zero, hz ε hε] at t
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ t)
  filter_upwards [near, self_mem_nhdsWithin] with e he he'
  have hb : ‖z ε‖ ≤ 2 * (c * e) := (hz' ε hε).trans (by nlinarith [h.c_pos])
  have l := h.lip he' (two e he') hb
  rw [hz e he'] at l
  rw [norm_norm]
  have := norm_sub_le_norm_sub_add_norm_sub (z e) (J e (r e - B e (z ε) (z ε))) (z ε)
  linarith

end NoFeller.RayC
