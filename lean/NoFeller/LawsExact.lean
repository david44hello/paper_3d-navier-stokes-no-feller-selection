-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
public import NoFeller.LawsExact.One

@[expose] public section

/-!
# Exact suitable solutions as approximate solutions without error
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Errors that vanish are small in probability. -/
theorem Exa.smallInProb_zero {Ω : ℕ → Type} {m : ∀ n, MeasurableSpace (Ω n)} (P : ∀ n, @Measure (Ω n) (m n))
    {X : ∀ n, Ω n → ℝ≥0∞} (h : ∀ n ω, X n ω = 0) : SmallInProb P X := by
  intro δ _
  have h1 : ∀ n, {ω | δ < X n ω} = ∅ := fun n => by
    ext ω
    simp [h n ω]
  simp only [h1, measure_empty]
  exact tendsto_const_nhds

/-- Suitable solutions from data that converge in `H` form a sequence of approximate solutions: the
moments are bounded uniformly, and the energy inequalities extend from compactly supported weights to
bounded weights. -/
theorem suitable_seq {D : Dom} {ι : Type} [Countable ι] (Φ : Diffusion D ι) {h : D.H} {hn : ℕ → D.H}
    (hlim : Tendsto hn atTop (𝓝 h)) {Ωn : ℕ → Type} (X : ∀ n, MartSol Φ (hn n) (Ωn n))
    (hX : ∀ n, (X n).IsSuitable) :
    ∃ Y : ∀ n, ApproxSol Φ (hn n) (Ωn n), IsApproxSeq Φ h Y ∧
      ∀ n, (Y n).mΩ = (X n).mΩ ∧ (Y n).u = (X n).u ∧
        ∀ S, MeasurableSet[(X n).mΩ] S → (Y n).P S = (X n).P S := by
  obtain ⟨A, hA⟩ := hlim.norm.bddAbove_range
  have hA' : ∀ n, ‖hn n‖ ≤ A := fun n => hA ⟨n, rfl⟩
  choose C hC using fun T => Exa.ener_four Φ A T
  choose Y h1 hF hv hb heq hen hZ using fun n => Exa.suitable_one Φ hC (hA' n) (X n) (hX n)
  have two : ∀ x : ℝ≥0∞, x ^ 2 ≤ 1 + x ^ 4 := fun x => by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  -- second moments of the majorant
  have sec : ∀ (T : ℝ≥0) (n : ℕ) (Z : Ωn n → ℝ≥0∞), ∫⁻ ω, Z ω ^ 4 ∂(Y n).P ≤ C T →
      ∫⁻ ω, Z ω ^ 2 ∂(Y n).P ≤ 1 + C T := fun T n Z h => by
    letI := (Y n).mΩ
    haveI := (Y n).prob
    refine (lintegral_mono fun ω => two (Z ω)).trans ?_
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    gcongr
  refine ⟨Y, ⟨hlim, fun k => Eventually.of_forall fun n => by rw [hF n]; exact mem_univ k, fun T => ?_, fun T => ?_,
    fun T => ?_, fun T => ?_, fun T => ?_, fun φ _ T => ?_, fun χ _ T => ?_⟩, h1⟩
  · choose Z hZm hZb hZ4 using fun n => hZ n T
    refine ⟨4 * (1 + C T), fun n ω => (2 * Z n ω) ^ (1 / 2 : ℝ), fun n => ⟨?_, ?_, ?_⟩⟩
    · letI := (Y n).mΩ
      exact ((hZm n).const_mul 2).pow_const _
    · filter_upwards [hZb n] with ω h t ht
      calc ‖(Y n).u t ω‖ₑ = (‖(Y n).u t ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ ≤ _ := ENNReal.rpow_le_rpow (h.1 t ht) (by norm_num)
    · have e : ∀ ω, ((2 * Z n ω) ^ (1 / 2 : ℝ)) ^ 4 = 4 * Z n ω ^ 2 := fun ω => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        rw [mul_pow]
        norm_num
      simp only [e]
      rw [lintegral_const_mul' _ _ (by simp)]
      push_cast
      gcongr
      exact sec T n _ (hZ4 n)
  · refine ⟨1 + C T, fun n => ?_⟩
    obtain ⟨Z, -, hZb, hZ4⟩ := hZ n T
    push_cast
    refine le_trans (lintegral_mono_ae ?_) (sec T n Z hZ4)
    filter_upwards [hZb] with ω h
    gcongr
    exact h.2
  · refine ⟨16 * C T, fun n t ht => ?_⟩
    obtain ⟨Z, -, hZb, hZ4⟩ := hZ n T
    rw [hv n]
    calc ∫⁻ ω, ‖(Y n).u t ω‖ₑ ^ 8 ∂(Y n).P ≤ ∫⁻ ω, 16 * Z ω ^ 4 ∂(Y n).P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hZb] with ω h
          calc ‖(Y n).u t ω‖ₑ ^ 8 = (‖(Y n).u t ω‖ₑ ^ 2) ^ 4 := by rw [← pow_mul]
            _ ≤ (2 * Z ω) ^ 4 := by gcongr; exact h.1 t ht
            _ = _ := by rw [mul_pow]; norm_num
      _ = 16 * ∫⁻ ω, Z ω ^ 4 ∂(Y n).P := lintegral_const_mul' _ _ (by simp)
      _ ≤ _ := by push_cast; gcongr
  · refine Exa.smallInProb_zero _ fun n ω => ?_
    simp only [hv n, timeLInt]
    refine (lintegral_congr fun r => ?_).trans lintegral_zero
    rw [Evt.enorm_sq, sub_self, norm_zero]
    simp
  · refine Exa.smallInProb_zero _ fun n ω => ?_
    simp only [hb n, timeLInt]
    refine (lintegral_congr fun r => ?_).trans lintegral_zero
    rw [Evt.enorm_sq, sub_self, norm_zero]
    simp
  · exact Exa.smallInProb_zero _ fun n ω => heq n φ T ω
  · exact Exa.smallInProb_zero _ fun n ω => hen n χ T ω

end NoFeller
