-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath
public import NoFeller.LocalEvent

@[expose] public section

/-!
# The uniform estimate at the singular center (Section 5 of the paper)
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **Proposition 5.1, local case**, with the removal of the noise. For `g` that satisfies the centered
condition every suitable solution from `V_b(ε) + J_ε g` is, outside an event of small probability,
close to `V_b(t)` near the center at all times `t - ε`, `ε ≤ t ≤ T`. The time `T` does not depend on
`b`, `ε`, `R` or the solution, and the constant `C` does not depend on `b`, `ε` or the solution. Here
`d = 1/2 + 2a`. The paper allows `a < 2λ`; the additional condition `a < 1/8` costs nothing, because the
exponent `λ` can be chosen arbitrarily small. -/
theorem local_estimate {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (F : CutFamily Q D ρ) {a : ℝ} (ha : lam < a)
    (ha' : a < 2 * lam) (ha8 : a < 1 / 8) {g : D.H} (hg : D.Centered g) {ι : Type} [Countable ι] (Φ : Diffusion D ι)
    {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ R ≥ (1 : ℝ), ∃ C : ℝ, ∀ b ∈ Icc (0 : ℝ) 1, ∀ (ε : ℝ≥0) (hε : 0 < ε),
      (ε : ℝ) ≤ T → ∀ (Ω : Type) (X : MartSol Φ (F.VH b ε + D.mollH ε hε g) Ω), X.IsSuitable →
        ∃ S : Set Ω, MeasurableSet[X.mΩ] S ∧ X.P S ≤ ENNReal.ofReal η ∧
          ∀ ω ∉ S, ∀ t : ℝ≥0, ε ≤ t → (t : ℝ) ≤ T →
            ∫ x in Metric.ball (0 : E3) (R * √t), ‖(X.u (t - ε) ω - F.VH b t).1 x‖ ^ 2 ∂D.vol
              ≤ C * (t : ℝ) ^ (1 / 2 + 2 * a) := by
  set κ : ℝ := (1 - 8 * a) / 8 with hκ
  obtain ⟨Λ, _, path⟩ := near_path_bound h0 h8 Q D hρ hρ' F (κ := κ) ha ha' (by rw [hκ]; linarith)
    (by rw [hκ]; linarith) hg Φ
  obtain ⟨B, ev⟩ := near_path_event h0 h8 Q D hρ hρ' F (κ := κ) ha ha' (by rw [hκ]; linarith)
    (by rw [hκ]; linarith) Φ hη (‖F.ψ‖ + |F.C| + 3 * ‖g‖) Λ
  obtain ⟨T₀, hT0, hT01, path⟩ := path B
  obtain ⟨T, hT, hTT, ev⟩ := ev T₀ hT0
  refine ⟨T, hT, hTT.trans hT01, fun R hR => ?_⟩
  obtain ⟨C, path⟩ := path R hR
  refine ⟨C, fun b hb ε hε hεT Ω X hX => ?_⟩
  have size : ‖F.VH b ε + D.mollH ε hε g‖ ≤ ‖F.ψ‖ + |F.C| + 3 * ‖g‖ := by
    have e1 : (ε : ℝ) ≤ 1 := hεT.trans (hTT.trans hT01)
    have h1 := F.trace b hb ε ⟨hε, e1⟩
    have h2 : F.C * (ε : ℝ) ^ (1 / 4 : ℝ) ≤ |F.C| := by
      have h3 : (ε : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one ε.2 e1 (by norm_num)
      have h4 : 0 ≤ (ε : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg ε.2 _
      nlinarith [le_abs_self F.C, abs_nonneg F.C]
    have h3 : ‖F.VH b ε‖ ≤ ‖F.ψ‖ + ‖F.VH b ε - F.ψ‖ := by
      have := norm_add_le F.ψ (F.VH b ε - F.ψ); rwa [add_sub_cancel] at this
    have h4 : ‖D.mollH ε hε g‖ ≤ ‖g‖ + ‖D.mollH ε hε g - g‖ := by
      have := norm_add_le g (D.mollH ε hε g - g); rwa [add_sub_cancel] at this
    have h5 : ‖D.mollH ε hε g - g‖ ≤ 2 * ‖g‖ := D.norm_moll_sub_le_two (kernelBump ε hε) g.1
    linarith [norm_add_le (F.VH b ε) (D.mollH ε hε g)]
  obtain ⟨S, hS, hPS, good⟩ := ev b hb ε hε _ size Ω X hX
  refine ⟨S, hS, hPS, fun ω hω t hεt htT => ?_⟩
  obtain ⟨M, p, N, hpath⟩ := good ω hω
  exact path b hb ε hε T hTT hεT _ M p N hpath t hεt htT

end NoFeller
