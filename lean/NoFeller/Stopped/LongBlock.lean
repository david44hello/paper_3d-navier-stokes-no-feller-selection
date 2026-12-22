-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBound
public import NoFeller.Stopped.LongBlockScale
public import NoFeller.Stopped.BlowUp
public import NoFeller.Stopped.LongBlockEnd

@[expose] public section

/-!
# Section 6: control on a long interval of logarithmic time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- (4) of Section 6: on a long interval of logarithmic time the potential term is small against the
weighted energy, up to the noise and the residual. -/
theorem long_block (h0 : 0 < lam) (h8 : lam < 1 / 8) (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) {a : ℝ}
    (ha : lam < a) (ha' : a < 2 * lam) (hf : NiceRep D g f C₀) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ C T₀ : ℝ, 0 ≤ C ∧ 0 < T₀ ∧ T₀ ≤ 1 / 2 ∧
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε T h : ℝ, 0 < ε → ε ≤ h → h ≤ T → T ≤ T₀ →
      ∀ (w : ℝ → D.H) (ν : ℕ → ℝ → ℝ), w ε = 0 →
        AEStronglyMeasurable w (volume.restrict (Ioo ε h)) →
        (∀ n, AEMeasurable (ν n) (volume.restrict (Ioo ε h))) →
        ∫⁻ q in Ioo (max ε (T * Real.exp (-N))) h, den a q (w q) ≤ 1 →
        (∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) → ∀ q ∈ Icc ε h,
          D.pair (w q) (D.ext (rtest T n))
            = (∫ r in ε..q, flux F f b r (w r) (D.ext (rtest T n))) + ν n q) →
        ∫⁻ q in Ioo (max ε (T * Real.exp (-1))) h,
            ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * pot F f b q (w q)
          ≤ ENNReal.ofReal (c / (N + 1)) * (∫⁻ q in Ioo (max ε (T * Real.exp (-N))) h, den a q (w q))
            + ENNReal.ofReal (C * T ^ (-(1 / 2 + 2 * a))) * ((∫⁻ q in Ioo ε T, res2 F f b q)
              + ENNReal.ofReal T⁻¹
                * ∫⁻ q in Ioo ε h, ∑' n, ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2) := by
  have ha0 : 0 < a := h0.trans ha
  obtain ⟨N₁, hN₁⟩ := lb_no_seq F h0 hρ ha hf hc
  refine ⟨max 3 N₁, fun N hN => ?_⟩
  by_contra hcon
  set K₀ : ℝ := 4 * Real.exp N * (F.C + C₀ + 1) ^ 2 with hK₀
  have hraw : ∀ x ∈ Ioc (0 : ℝ) 1, Nonempty (Raw F f a N c K₀ x) := by
    intro x hx
    by_contra hne
    have hx0 := hx.1
    refine hcon ⟨x⁻¹, x / 2, by positivity, by positivity, by linarith [hx.2], ?_⟩
    intro b hb ε T h hε hεh hhT hT w ν hw0 hw hν hen heq
    by_contra hlt
    exact hne (lb_raw_of_fail F hρ' hf ha0 hc ((le_max_left _ _).trans hN) hx0 hb hε hεh hhT
      (by linarith [hx.2]) (by linarith) hw0 hw hν hen heq (not_le.1 hlt))
  obtain ⟨K, -, hK⟩ := lb_resc_of_raw (F := F) (a := a) (N := N) (c := c) (K₀ := K₀) ha0 (by linarith) hρ' hf
    (by positivity)
  have hx : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := fun j =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
  have hη : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) ^ (2 * a)) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 (2 * a) (Or.inr (by positivity))).tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [Real.zero_rpow (by positivity)] at h1
  exact hN₁ N ((le_max_right _ _).trans hN) K _ hη fun j =>
    (hK _ (hx j) (hraw _ (hx j)).some).some

end NoFeller.Stp
