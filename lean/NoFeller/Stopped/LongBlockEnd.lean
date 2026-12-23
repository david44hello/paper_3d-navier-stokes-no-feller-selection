-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockDense
public import NoFeller.Stopped.LongBlockOsc
public import NoFeller.Stopped.LongBlockRaw
public import NoFeller.Stopped.BlowUp
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: no sequence of rescaled paths violates the bound
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- Along a subsequence every test is eventually good or eventually bad. -/
theorem lb_subseq {a : ℝ} {N : ℕ} {c : ℝ} {K ηs : ℕ → ℝ} (X : ∀ j, Resc F f a N c K (ηs j))
    (hη : Tendsto ηs atTop (𝓝 0)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n, (∀ᶠ j in atTop, (X (φ j)).Gd n) ∨ ∀ᶠ j in atTop, (X (φ j)).Bd n := by
  classical
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq fun (j n : ℕ) => decide ((X j).Gd n)
  refine ⟨φ, hφ, fun n => ?_⟩
  have h1 := ((tendsto_pi_nhds.1 hx) n).eventually (IsOpen.mem_nhds (isOpen_discrete {x n}) rfl)
  cases hn : x n with
  | true =>
    refine Or.inl (h1.mono fun j hj => ?_)
    rw [hn] at hj
    exact of_decide_eq_true hj
  | false =>
    refine Or.inr ?_
    filter_upwards [h1, hφ.tendsto_atTop.eventually (lb_supp_ev X hη n)] with j hj hs
    rw [hn] at hj
    exact ((X (φ j)).gd_or_bd hs).resolve_left (of_decide_eq_false hj)

theorem lb_no_seq (h0 : 0 < lam) (hρ : 0 < ρ) {a : ℝ} (ha : lam < a) (hf : NiceRep D g f C₀) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ K ηs : ℕ → ℝ, Tendsto ηs atTop (𝓝 0) → (∀ j, Resc F f a N c K (ηs j)) → False := by
  obtain ⟨N₀, hN₀⟩ := no_blow Q ha (half_pos hc)
  have ha0 : 0 < a := h0.trans ha
  refine ⟨N₀, fun N hN K ηs hη X => ?_⟩
  obtain ⟨φ, hφ, hgb⟩ := lb_subseq F X hη
  have hη' : Tendsto (fun j => ηs (φ j)) atTop (𝓝 0) := hη.comp hφ.tendsto_atTop
  let Y : ∀ j, Resc F f a N c K (ηs (φ j)) := fun j => X (φ j)
  by_cases hA : ∀ n, ∀ δ : ℝ, 0 < δ → ∃ k, Near (testSeq n) (testSeq k) (ENNReal.ofReal δ) ∧
      ∀ᶠ j in atTop, (Y j).Gd k
  · -- the good tests are dense
    obtain ⟨W, hz0, hσ, hV, hz⟩ := lb_blow Y h0 hρ ha0 hf hη' (m := fun _ _ => 1) (fun _ => measurable_const)
      (fun _ _ => by simp) (m₀ := 1) (by simp) fun n => lb_err_tendsto Y ha0 hf hη' n (hA n)
    refine hN₀ N hN W (fun j => ?_) (fun j hj => ?_) fun j => ?_
    · rw [hz0, hσ, one_smul, Resc.norm_Z0]
      exact (Y j).z0_sq
    · rw [hσ] at hj
      rw [hz0, one_smul, Resc.Z0, (Y j).z0_far hj]
      exact map_zero _
    · have h1 : ENNReal.ofReal (c / 2 / (N + 1)) ≤ ENNReal.ofReal (c / (N + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        linarith
      simp only [hV, hz, one_smul]
      exact h1.trans (Y j).low
  · -- the paths are almost orthogonal to all tests
    push Not at hA
    obtain ⟨n₀, δ₀, hδ₀, hbad⟩ := hA
    have hB := lb_pair_tendsto Y hη' (n₀ := n₀) hδ₀ fun k hk => (hgb k).resolve_left (not_eventually.2 (hbad k hk.symm))
    choose m hm hm1 hms hml using fun j : ℕ => (Y j).exists_osc hf hc j (e := 1 / ((j : ℝ) + 1)) (by positivity)
    have he : ∀ n, Tendsto (fun j => ∫⁻ s in Ioo (Y j).σ (Y j).h, ‖(Y j).dfc (m j) 0 n s‖ₑ ^ 2) atTop (𝓝 0) := by
      intro n
      have h2 : Tendsto (fun j : ℕ => 2 * ((∫⁻ s in Ioo (Y j).σ (Y j).h, ‖∫ y, inner ℝ ((Y j).Z s y) (testSeq n y)‖ₑ ^ 2)
          + ENNReal.ofReal (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
        have h3 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [ENNReal.ofReal_zero] at h3
        have h4 := ENNReal.Tendsto.const_mul ((hB n).add h3) (a := 2) (Or.inr (by norm_num))
        rwa [add_zero, mul_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [lb_supp_ev Y hη' n, eventually_gt_atTop n] with j hs hj
      have h5 : ∀ s, ‖(Y j).dfc (m j) 0 n s‖ₑ ^ 2 ≤ 2 * (‖∫ y, inner ℝ ((Y j).Z s y) (testSeq n y)‖ₑ ^ 2
          + ‖∫ r in (Y j).σ..s, m j r * linD ((Y j).Z r) (Vr F f (Y j).b (Y j).T r) (testSeq n)‖ₑ ^ 2) := by
        intro s
        have h6 : (Y j).dfc (m j) 0 n s = m j s * (∫ y, inner ℝ ((Y j).Z s y) (testSeq n y))
            + -(∫ r in (Y j).σ..s, m j r * linD ((Y j).Z r) (Vr F f (Y j).b (Y j).T r) (testSeq n)) := by
          simp only [Resc.dfc, lb_int_smul, lb_linD_smul]
          ring
        rw [h6]
        refine (lb_add_sq_le _ _).trans ?_
        rw [enorm_neg]
        gcongr
        rw [enorm_mul]
        refine mul_le_of_le_one_left bot_le ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hm1 j s)
      have hP : AEMeasurable (fun s => ‖∫ y, inner ℝ ((Y j).Z s y) (testSeq n y)‖ₑ ^ 2)
          (volume.restrict (Ioo (Y j).σ (Y j).h)) := by
        simp only [← inner_tLp _ (testSeq_sol n).1]
        exact (((Y j).Z_meas.inner aestronglyMeasurable_const).aemeasurable.restrict).enorm.pow_const 2
      refine (lintegral_mono h5).trans ?_
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hP]
      gcongr
      exact hms j n hj hs
    obtain ⟨W, hz0, hσ, hV, hz⟩ := lb_blow Y h0 hρ ha0 hf hη' hm hm1 (m₀ := 0) (by simp) he
    refine hN₀ N hN W (fun j => ?_) (fun j _ => ?_) fun j => ?_
    · rw [hz0, hσ, zero_smul, norm_zero, zero_pow two_ne_zero]
      have := Real.rpow_nonneg (Y j).σ_pos.le (1 / 2 + 2 * a)
      positivity
    · rw [hz0, zero_smul]
    · simp only [hV, hz]
      exact hml j

end NoFeller.Stp
