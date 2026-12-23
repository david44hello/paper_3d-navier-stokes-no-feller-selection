-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBound
public import NoFeller.Stopped.Sampling
public import NoFeller.Stopped.StopEnergyConv

@[expose] public section

/-!
# Section 6: the energy inequality of the deviation at stopping times
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {ι : Type}

/-- The tested noise is jointly measurable in time and event. -/
theorem measurable_noise {Φ : Diffusion D ι} {h : D.H} {Ω : Type} (X : WeakSol Φ h Ω)
    {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    letI := X.mΩ
    Measurable fun p : ℝ≥0 × Ω => noise h (fun r => X.u r p.2) φ p.1 :=
  letI := X.mΩ
  measurable_noise' (sol_measurable X) h hφ.1

theorem noise_sq_le {Φ : Diffusion D ι} [Countable ι] {h : D.H} {Ω : Type} (X : WeakSol Φ h Ω)
    (hX : X.IsStopped) {φ : E3 → E3} (hφ : D.IsSolTest φ) (t : ℝ≥0) :
    letI := X.mΩ
    ∫⁻ ω, ‖noise h (fun r => X.u r ω) φ t‖ₑ ^ 2 ∂X.P
      ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ∫⁻ ω, timeLInt t (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P :=
  noise_sq_aux X hX hφ t

/-- The energy inequality of `w = u - V_b - g` at stopping times, uniformly in `b`, `ε` and the solution. -/
theorem stop_energy (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) [Countable ι]
    (Φ : Diffusion D ι) :
    ∃ T₀ K : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ≥0, 0 < ε →
      ∀ (Ω : Type) (X : WeakSol Φ (F.VH b ε + g) Ω), X.IsStopped →
        letI := X.mΩ
        (∀ r : ℝ≥0, (r : ℝ) + ε ≤ T₀ → ∫⁻ ω, ‖Φ.G (X.u r ω)‖ₑ ^ 2 ∂X.P ≤ ENNReal.ofReal K) ∧
        (∀ r : ℝ≥0, (r : ℝ) + ε ≤ T₀ → ∫⁻ ω, timeLInt r (fun s => ‖Φ.G (X.u s ω)‖ₑ ^ 2
            + 2 * pot F f b (s + ε) (dev F g b (s + ε) (X.u s ω)) + 2 * res2 F f b (s + ε)) ∂X.P < ⊤) ∧
        ∀ τ : Ω → ℝ≥0, IsStoppingTime X.ℱ (fun ω => (τ ω : WithTop ℝ≥0)) →
          (∀ ω, (τ ω : ℝ) + ε ≤ T₀) →
          ∫⁻ ω, (‖dev F g b (τ ω + ε) (X.u (τ ω) ω)‖ₑ ^ 2
              + timeLInt (τ ω) fun s => D.dissip (dev F g b (s + ε) (X.u s ω))) ∂X.P
            ≤ ∫⁻ ω, timeLInt (τ ω) (fun s => ‖Φ.G (X.u s ω)‖ₑ ^ 2
              + 2 * pot F f b (s + ε) (dev F g b (s + ε) (X.u s ω)) + 2 * res2 F f b (s + ε)) ∂X.P := by
  obtain ⟨L, hL⟩ := normG_le Φ
  have hC := C_nonneg F
  -- the time and the constant
  set t₀ : ℝ≥0 := min (1 / 2) (1 / (4 * (L ^ 2 + 1))) with ht₀
  have ht1 : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht2 : 2 * L ^ 2 * t₀ ≤ 1 / 2 := by
    have h1 : t₀ ≤ 1 / (4 * (L ^ 2 + 1)) := min_le_right _ _
    calc 2 * L ^ 2 * t₀ ≤ 2 * (L ^ 2 + 1) * (1 / (4 * (L ^ 2 + 1))) := by gcongr; exact le_self_add
      _ = 1 / 2 := by field_simp; norm_num
  have ht0 : 0 < t₀ := by positivity
  set H : ℝ := ‖F.ψ‖ + F.C + ‖g‖ with hH
  set K : ℝ≥0∞ := 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2
    * (2 * ENNReal.ofReal H ^ 2 + 2 * ‖Φ.G 0‖ₑ ^ 2) with hK
  have hKt : K ≠ ⊤ := by finiteness
  have ht1' : (t₀ : ℝ) ≤ 1 / 2 := by exact_mod_cast ht1
  refine ⟨t₀, K.toReal, by exact_mod_cast ht0, ht1', ENNReal.toReal_nonneg,
    fun b hb ε hε Ω X hX => ?_⟩
  letI := X.mΩ
  haveI := X.prob
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun τ hτ hT => ?_⟩
  · have hr' : r + ε ≤ t₀ := by exact_mod_cast hr
    have hε1 : (ε : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨by exact_mod_cast hε, ?_⟩
      linarith [r.coe_nonneg]
    have h1 : ‖F.VH b ε + g‖ₑ ≤ ENNReal.ofReal H := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add (VH_norm_le F hb hε1) le_rfl))
    have h2 := moment_bound X hX hL ht1 ht2 (le_self_add.trans hr')
    rw [ENNReal.ofReal_toReal hKt]
    refine (lintegral_mono fun ω => hL _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ (by finiteness)]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (h2.trans (by gcongr)))
  · exact rhs_lt_top F hf hb hε (by linarith) X hX
  · obtain ⟨ω₀⟩ : Nonempty Ω := X.P.nonempty_of_neZero
    have hεt : ε ≤ t₀ := by
      have := hT ω₀
      have h2 : τ ω₀ + ε ≤ t₀ := by exact_mod_cast this
      exact le_add_self.trans h2
    have h3 : ∀ ω, τ ω ≤ t₀ - ε := fun ω => by
      have h2 : τ ω + ε ≤ t₀ := by exact_mod_cast hT ω
      exact le_tsub_of_add_le_right h2
    refine stop_ineq F hρ hρ' hf hb hε (T := t₀ - ε) ?_ X hX hτ h3
    rw [NNReal.coe_sub hεt]
    linarith

end NoFeller.Stp
