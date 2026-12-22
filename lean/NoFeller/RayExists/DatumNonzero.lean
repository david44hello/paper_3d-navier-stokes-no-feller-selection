-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.DatumTrain

@[expose] public section

/-!
# The initial velocity of the train plus small inlets is not zero

If the radial velocity were zero at age zero, the stream would be constant in `η` and, because it decays, zero.
But the initial stream of the train is at most `-2` at the point `(0, 0)`.
-/

namespace NoFeller.Ray.Dat

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The initial stream of the train at the point `(0, 0)`. -/
theorem gauss_sum {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, -2 * Real.exp (-(((0 : ℝ) - n * c) ^ 2 + (0 : ℝ) ^ 2) / 4) ≤ -2 := by
  have hs : Summable fun n : ℤ => Real.exp (-(((0 : ℝ) - n * c) ^ 2 + (0 : ℝ) ^ 2) / 4) := by
    have h1 : Summable fun n : ℤ => 4 / c ^ 2 * (1 / (n : ℝ) ^ 2) + if n = 0 then (1 : ℝ) else 0 :=
      ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left _).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) h1
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
      have hp : 0 < (n : ℝ) ^ 2 * c ^ 2 / 4 := by positivity
      rw [if_neg hn, add_zero, show -(((0 : ℝ) - n * c) ^ 2 + (0 : ℝ) ^ 2) / 4 = -((n : ℝ) ^ 2 * c ^ 2 / 4) by ring, Real.exp_neg]
      calc _ ≤ ((n : ℝ) ^ 2 * c ^ 2 / 4)⁻¹ := inv_anti₀ hp (by linarith [Real.add_one_le_exp ((n : ℝ) ^ 2 * c ^ 2 / 4)])
        _ = _ := by field_simp
  rw [tsum_mul_left]
  have h2 := hs.le_tsum 0 fun n _ => (Real.exp_pos _).le
  have h3 : Real.exp (-(((0 : ℝ) - ((0 : ℤ) : ℝ) * c) ^ 2 + (0 : ℝ) ^ 2) / 4) = 1 := by simp
  rw [h3] at h2
  linarith

theorem line_eta {FF : Pt → ℝ} (h : Sm FF) {q s : ℝ} (hs : 0 < s) (et : ℝ) :
    HasDerivAt (fun t : ℝ => FF (q, t, s)) (pd 1 FF (q, et, s)) et := by
  have hl : HasDerivAt (fun t : ℝ => ((q, t, s) : Pt)) (dir 1) et :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have hx : ((q, et, s) : Pt) ∈ ages := hs
  exact HasFDerivAt.comp_hasDerivAt (l := FF) et (h.diffAt hx).hasFDerivAt hl

/-- A decaying stream whose `η` derivative is of size `s` tends to zero with the age. -/
theorem stream_to_zero {ph : Pt → ℝ} (h : Sm ph) {C C' : ℝ} (h1 : ∀ s et, 0 < s → s ≤ 1 → |pd 1 ph (0, et, s)| ≤ C * s)
    (h2 : ∀ s et, 0 < s → s ≤ 1 → |et * ph (0, et, s)| ≤ C') : Tendsto (fun s => ph (0, 0, s)) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ s, 0 < s → s ≤ 1 → |ph (0, 0, s)| ≤ (C' + C) * √s := by
    intro s hs hs1
    have r0 : 0 < √s := Real.sqrt_pos.2 hs
    have rs : √s * √s = s := Real.mul_self_sqrt hs.le
    have a1 := h2 s (√s)⁻¹ hs hs1
    rw [abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_le_iff₀ r0] at a1
    have a2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun t : ℝ => ph (0, t, s))
      (f' := fun t => pd 1 ph (0, t, s)) (C := C * s) (fun t _ => (line_eta h hs t).hasDerivWithinAt) (fun t _ => h1 s t hs hs1)
      (mem_univ (√s)⁻¹) (mem_univ 0)
    simp only [Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos (inv_pos.2 r0)] at a2
    have a3 : C * s * (√s)⁻¹ = C * √s := by
      calc _ = C * (√s * √s) * (√s)⁻¹ := by rw [rs]
        _ = _ := by field_simp
    rw [a3] at a2
    have a4 : ph (0, 0, s) = (ph (0, 0, s) - ph (0, (√s)⁻¹, s)) + ph (0, (√s)⁻¹, s) := by ring
    rw [a4]
    refine (abs_add_le _ _).trans ?_
    linarith
  have h3 : Tendsto (fun s : ℝ => (C' + C) * √s) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => (C' + C) * √s) (𝓝 0) (𝓝 ((C' + C) * √0)) := (continuous_const.mul Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using key s hs.1 hs.2

variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E)

/-- **Small inlets do not cancel the train at age zero.** -/
theorem no_cancel {m nu : ℝ} (hm : 0 < m) (hn : 0 < nu) (hnT : nu < D.νT) (hd : ∀ l, Dk (stm Z nu l)) (al : V2)
    (hal : ∑ l, |al l| * |Z.stream nu l (0, 0)| < 2) {C : ℝ}
    (h : ∀ s et, 0 < s → s ≤ 1 → |pd 1 (D.ψ nu) (0, et, s) + ∑ l, al l * pd 1 (Z.inlet m nu l) (0, et, s)| ≤ C * s) : False := by
  have si : ∀ l, Sm (Z.inlet m nu l) := fun l => (Z.cut_smooth.comp_contDiffOn (contDiffOn_const.mul sm_age)).mul (hd l).sm
  have sp := D.ψ_smooth nu hn hnT
  set ph : Pt → ℝ := fun x => D.ψ nu x + (al 0 * Z.inlet m nu 0 x + al 1 * Z.inlet m nu 1 x) with hph
  have s0 : Sm fun x => al 0 * Z.inlet m nu 0 x := contDiffOn_const.mul (si 0)
  have s1 : Sm fun x => al 1 * Z.inlet m nu 1 x := contDiffOn_const.mul (si 1)
  have sph : Sm ph := ContDiffOn.add sp (s0.add s1)
  have h1 : ∀ s et, 0 < s → s ≤ 1 → |pd 1 ph (0, et, s)| ≤ C * s := fun s et hs hs1 => by
    have hx : ((0, et, s) : Pt) ∈ ages := hs
    have := h s et hs hs1
    rw [Fin.sum_univ_two] at this
    rwa [hph, pd_add sp (s0.add s1) 1 hx, pd_add s0 s1 1 hx, pd_const_mul (si 0) _ 1 hx, pd_const_mul (si 1) _ 1 hx]
  -- the decay in `η`
  obtain ⟨B, b0, hB⟩ := cut_bounded Z 0
  simp only [iteratedDeriv_zero] at hB
  obtain ⟨Cp, cp, hp⟩ := psi_yng D hn hnT [] 1
  choose Ci hi using fun l => (hd l).dec [] 1
  have h2 : ∀ s et, 0 < s → s ≤ 1 → |et * ph (0, et, s)| ≤ Cp + (|al 0| * (B * Ci 0) + |al 1| * (B * Ci 1)) := fun s et hs hs1 => by
    have hx : ((0, et, s) : Pt) ∈ ages := hs
    have a1 := hp (0, et, s) ⟨hs, hs1⟩
    simp only [pow_one, pds] at a1
    have a2 : ∀ l, |et * Z.inlet m nu l (0, et, s)| ≤ B * Ci l := fun l => by
      have a3 := hi l _ hx
      simp only [pow_one, pds] at a3
      have a4 : et * Z.inlet m nu l (0, et, s) = Z.cut (nu / Z.Sig m * s) * (et * stm Z nu l (0, et, s)) := by
        simp only [FlatInverse.inlet, inletOf, stm]; ring
      rw [a4, abs_mul, abs_mul et]
      exact mul_le_mul (hB _) a3 (by positivity) b0
    have a5 : et * ph (0, et, s) = et * D.ψ nu (0, et, s) + (al 0 * (et * Z.inlet m nu 0 (0, et, s)) + al 1 * (et * Z.inlet m nu 1 (0, et, s))) := by
      simp only [hph]; ring
    rw [a5]
    refine (abs_add_le _ _).trans (add_le_add a1 ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (a2 0) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (a2 1) (abs_nonneg _)
  have h3 := stream_to_zero sph h1 h2
  -- the value at age zero
  have hs := Z.Sig_pos m hm
  have h4 : ∀ l, Tendsto (fun s : ℝ => Z.inlet m nu l (0, 0, s)) (𝓝[>] 0) (𝓝 (Z.stream nu l (0, 0))) := fun l => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Z.Sig m / (4 * nu) by positivity)] with s hs2
    exact (inlet_young Z hm hn l (x := (0, 0, s)) hs2.2).symm
  have h5 := (D.ψ_initial nu hn hnT 0 0).add (((h4 0).const_mul (al 0)).add ((h4 1).const_mul (al 1)))
  have h6 := tendsto_nhds_unique h3 h5
  have h7 := gauss_sum (cell_pos hn)
  rw [Fin.sum_univ_two, ← abs_mul, ← abs_mul] at hal
  linarith [le_abs_self (al 0 * Z.stream nu 0 (0, 0)), le_abs_self (al 1 * Z.stream nu 1 (0, 0))]

/-- The smallness that `no_cancel` needs, in terms of the norm of the amplitudes, at polynomial cost. -/
theorem stream_small : ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 < C ∧ 0 < n1 ∧ ∀ nu, 0 < nu → nu < n1 → ∀ al : V2,
    ‖al‖ * (C * nu⁻¹ ^ N) ≤ 1 → ∑ l, |al l| * |Z.stream nu l (0, 0)| < 2 := by
  obtain ⟨C0, N0, n0, a0, h0⟩ := Z.stream_decay 0 [] 0
  obtain ⟨C1, N1, n1, a1, h1⟩ := Z.stream_decay 1 [] 0
  refine ⟨|C0| + |C1| + 1, N0 + N1, min 1 (min n0 n1), by positivity, by positivity, fun nu hn h al hal => ?_⟩
  simp only [lt_min_iff] at h
  have hx : ((0, 0, 1) : Pt) ∈ ages := by simp [ages]
  have b0 := h0 nu hn h.2.1 _ hx
  have b1 := h1 nu hn h.2.2 _ hx
  simp only [pow_zero, one_mul, pds] at b0 b1
  have p1 : 1 ≤ nu⁻¹ := (one_le_inv₀ hn).2 h.1.le
  have c0 : |Z.stream nu 0 (0, 0)| ≤ |C0| * nu⁻¹ ^ (N0 + N1) := b0.trans (mul_le_mul (le_abs_self _)
    (pow_le_pow_right₀ p1 (Nat.le_add_right _ _)) (by positivity) (abs_nonneg _))
  have c1 : |Z.stream nu 1 (0, 0)| ≤ |C1| * nu⁻¹ ^ (N0 + N1) := b1.trans (mul_le_mul (le_abs_self _)
    (pow_le_pow_right₀ p1 (Nat.le_add_left _ _)) (by positivity) (abs_nonneg _))
  have d : ∀ l, |al l| ≤ ‖al‖ := fun l => PiLp.norm_apply_le al l
  have q : 0 < nu⁻¹ ^ (N0 + N1) := by positivity
  rw [Fin.sum_univ_two]
  calc _ ≤ ‖al‖ * (|C0| * nu⁻¹ ^ (N0 + N1)) + ‖al‖ * (|C1| * nu⁻¹ ^ (N0 + N1)) :=
        add_le_add (mul_le_mul (d 0) c0 (abs_nonneg _) (norm_nonneg _)) (mul_le_mul (d 1) c1 (abs_nonneg _) (norm_nonneg _))
    _ ≤ ‖al‖ * ((|C0| + |C1| + 1) * nu⁻¹ ^ (N0 + N1)) := by nlinarith [mul_nonneg (norm_nonneg al) q.le]
    _ ≤ 1 := hal
    _ < 2 := by norm_num

end NoFeller.Ray.Dat
