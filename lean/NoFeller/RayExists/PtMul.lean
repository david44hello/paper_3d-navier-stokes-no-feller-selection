-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.SqrtSrc

@[expose] public section

/-!
# Multiplication of a source by a bounded scalar function
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {nu : ℝ}

/-- `h` is measurable and at most `K` almost everywhere. -/
structure Bdd (nu : ℝ) (h : Pt → ℝ) (K : ℝ) : Prop where
  meas : AEStronglyMeasurable h (chartMeasure nu)
  le : ∀ᵐ x ∂chartMeasure nu, |h x| ≤ K

theorem Bdd.memLp {h : Pt → ℝ} {K : ℝ} (hh : Bdd nu h K) (A : Src nu) :
    MemLp (fun x => h x • A x) pX (chartMeasure nu) := by
  refine (Lp.memLp A).of_le_mul (c := K) (hh.meas.smul (Lp.memLp A).aestronglyMeasurable) ?_
  filter_upwards [hh.le] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

open Classical in
/-- The product, `0` by convention when it is not in the space. -/
noncomputable def pm (nu : ℝ) (h : Pt → ℝ) (A : Src nu) : Src nu :=
  if H : MemLp (fun x => h x • A x) pX (chartMeasure nu) then H.toLp _ else 0

theorem pm_coe {h : Pt → ℝ} {K : ℝ} (hh : Bdd nu h K) (A : Src nu) :
    ∀ᵐ x ∂chartMeasure nu, pm nu h A x = h x • A x := by
  have e : pm nu h A = (hh.memLp A).toLp _ := by unfold pm; exact dif_pos (hh.memLp A)
  rw [e]; exact (hh.memLp A).coeFn_toLp

theorem pm_norm {h : Pt → ℝ} {K : ℝ} (hh : Bdd nu h K) (A : Src nu) : ‖pm nu h A‖ ≤ K * ‖A‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [pm_coe hh A, hh.le] with x h1 h2
  rw [h1, norm_smul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem pm_sub_right {h : Pt → ℝ} {K : ℝ} (hh : Bdd nu h K) (A B : Src nu) : pm nu h (A - B) = pm nu h A - pm nu h B := by
  refine Lp.ext ?_
  filter_upwards [pm_coe hh A, pm_coe hh B, pm_coe hh (A - B), Lp.coeFn_sub A B, Lp.coeFn_sub (pm nu h A) (pm nu h B)]
    with x a1 a2 a3 a4 a5
  rw [a3, a4, a5, Pi.sub_apply, Pi.sub_apply, a1, a2, smul_sub]

theorem pm_sub_left {h1 h2 h3 : Pt → ℝ} {K1 K2 K3 : ℝ} (b1 : Bdd nu h1 K1) (b2 : Bdd nu h2 K2) (b3 : Bdd nu h3 K3)
    (e : ∀ᵐ x ∂chartMeasure nu, h3 x = h1 x - h2 x) (A : Src nu) : pm nu h3 A = pm nu h1 A - pm nu h2 A := by
  refine Lp.ext ?_
  filter_upwards [pm_coe b1 A, pm_coe b2 A, pm_coe b3 A, e, Lp.coeFn_sub (pm nu h1 A) (pm nu h2 A)] with x a1 a2 a3 a4 a5
  rw [a3, a4, a5, Pi.sub_apply, a1, a2, sub_smul]

/-- Bounded functions that converge in measure along subsequences, times convergent sources. -/
theorem pm_tendsto {e0 : ℝ} {S : Set ℝ} {hf : ℝ → Pt → ℝ} {h0 : Pt → ℝ} {K : ℝ} (hK : 0 ≤ K) (b : ∀ e ∈ S, Bdd nu (hf e) K)
    (b0 : Bdd nu h0 K) (hs : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[S] e0) → ∃ w : ℕ → ℕ, StrictMono w ∧
      ∀ᵐ x ∂chartMeasure nu, Tendsto (fun n => hf (u (w n)) x) atTop (𝓝 (h0 x)))
    {A : ℝ → Src nu} {A0 : Src nu} (hA : Tendsto A (𝓝[S] e0) (𝓝 A0)) :
    Tendsto (fun e => pm nu (hf e) (A e)) (𝓝[S] e0) (𝓝 (pm nu h0 A0)) := by
  -- the part with a fixed source
  have key : Tendsto (fun e => pm nu (hf e) A0) (𝓝[S] e0) (𝓝 (pm nu h0 A0)) := by
    refine tendsto_of_subseq_tendsto fun u hu => ?_
    obtain ⟨w, hw, hae⟩ := hs u hu
    -- eventually the sequence is in `S`
    have ev : ∀ᶠ n in atTop, u (w n) ∈ S := hw.tendsto_atTop.eventually (hu.eventually self_mem_nhdsWithin)
    refine ⟨w, ?_⟩
    rw [tendsto_iff_edist_tendsto_0]
    have L : Tendsto (fun n => ∫⁻ x, ‖pm nu (hf (u (w n))) A0 x - pm nu h0 A0 x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu) atTop
        (𝓝 (∫⁻ _, 0 ∂chartMeasure nu)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun x => (ENNReal.ofReal (2 * K) * ‖A0 x‖ₑ) ^ (11 / 4 : ℝ))
        ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun n => (((Lp.stronglyMeasurable _).measurable.sub
          (Lp.stronglyMeasurable _).measurable).enorm.pow_const _)
      · filter_upwards [ev] with n hn
        filter_upwards [pm_coe (b _ hn) A0, pm_coe b0 A0, (b _ hn).le, b0.le] with x a1 a2 a3 a4
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [a1, a2, ← sub_smul, enorm_smul]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
      · have h1 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top pX_ne_zero pX_ne_top (Lp.memLp A0).eLpNorm_lt_top
        rw [pX_toReal] at h1
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 11 / 4 by norm_num)]
        rw [lintegral_const_mul _ ((Lp.stronglyMeasurable A0).measurable.enorm.pow_const _)]
        exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) h1).ne
      · obtain ⟨N, hN⟩ := eventually_atTop.1 ev
        have a1 : ∀ᵐ x ∂chartMeasure nu, ∀ n, N ≤ n → pm nu (hf (u (w n))) A0 x = hf (u (w n)) x • A0 x := by
          refine ae_all_iff.2 fun n => ?_
          by_cases hn : N ≤ n
          · filter_upwards [pm_coe (b _ (hN n hn)) A0] with x hx _ using hx
          · exact Eventually.of_forall fun x h => absurd h hn
        filter_upwards [hae, a1, pm_coe b0 A0] with x c1 c2 c3
        have t : Tendsto (fun n => hf (u (w n)) x • A0 x - h0 x • A0 x) atTop (𝓝 0) := by
          have := (c1.smul_const (A0 x)).sub_const (h0 x • A0 x)
          rwa [sub_self] at this
        have t2 := (t.enorm).ennrpow_const (11 / 4 : ℝ)
        rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at t2
        refine t2.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [c2 n hn, c3]
    rw [lintegral_zero] at L
    have L2 := L.ennrpow_const (1 / (11 / 4) : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at L2
    refine L2.congr fun n => ?_
    rw [Lp.edist_def, eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top
      ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).aestronglyMeasurable, pX_toReal]
    rfl
  -- the part with a small source
  have small : Tendsto (fun e => K * ‖A e - A0‖) (𝓝[S] e0) (𝓝 0) := by
    have := ((hA.sub_const A0).norm).const_mul K
    simpa using this
  have t1 : Tendsto (fun e => pm nu (hf e) (A e - A0)) (𝓝[S] e0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [self_mem_nhdsWithin] with e he
    exact pm_norm (b e he) _
  have t2 := t1.add key
  rw [zero_add] at t2
  refine t2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [pm_sub_right (b e he), sub_add_cancel]

end NoFeller.Ray
