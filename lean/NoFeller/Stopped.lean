-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Profile
public import NoFeller.Defs.Stochastic
public import NoFeller.Stopped.StopEnergy
public import NoFeller.Stopped.FinalProb

@[expose] public section

/-!
# The estimate for stopped-energy solutions (Section 6 of the paper)
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- `g` has a smooth bounded representative with bounded and square integrable gradient. Smooth
fields on the torus and smooth compactly supported fields on `ℝ³` are of this kind. -/
def Dom.Nice (D : Dom) (g : D.H) : Prop :=
  ∃ f : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) f ∧ (D ≠ .space → ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x) ∧
    g.1 =ᵐ[D.vol] f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) ∧ MemLp (fderiv ℝ f) 2 D.vol

theorem Dom.Nice.exists_rep {D : Dom} {g : D.H} (hg : D.Nice g) :
    ∃ f C₀, Stp.NiceRep D g f C₀ := by
  obtain ⟨f, h1, h2, h3, ⟨C, hC⟩, h4⟩ := hg
  exact ⟨f, C, ⟨h1, h2⟩, h3, fun x => (hC x).1, fun x => (hC x).2, h4⟩

/-- **Proposition 6.1.** For `g ∈ H` with a smooth representative that is
bounded with bounded and square integrable gradient (the paper has `g` smooth with compact support), every stopped-energy
solution from `V_b(ε) + g` is close to `V_b(t) + g` at time `t - ε` with high probability,
uniformly in `b` and `ε`. Here `d = 1/2 + 2a`. -/
theorem prop_6_1 {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (F : CutFamily Q D ρ) {a : ℝ} (ha : lam < a) (ha' : a < 2 * lam)
    {g : D.H} (hg : D.Nice g) {ι : Type} [Countable ι]
    (Φ : Diffusion D ι) :
    ∃ C T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε t : ℝ≥0, 0 < ε → ε ≤ t → (t : ℝ) ≤ T →
      ∀ (Ω : Type) (X : WeakSol Φ (F.VH b ε + g) Ω), X.IsStopped →
        letI := X.mΩ
        X.P {ω | (t : ℝ) ^ ((1 / 2 + 2 * a) / 2) < ‖X.u (t - ε) ω - F.VH b t - g‖}
          ≤ ENNReal.ofReal (C * ((t : ℝ) ^ (1 - (1 / 2 + 2 * a))
              + (t : ℝ) ^ (1 / 2 + 4 * lam - (1 / 2 + 2 * a)))) := by
  obtain ⟨f, C₀, hf⟩ := hg.exists_rep
  have ha0 : 0 < a := h0.trans ha
  have ha4 : a < 1 / 4 := by linarith
  obtain ⟨T₁, K, hT₁, -, hK, hstop⟩ := Stp.stop_energy F hρ hρ' hf Φ
  obtain ⟨N₀, hN⟩ := Stp.long_block F h0 h8 hρ hρ' ha ha' hf (c := (1 / 2 + 2 * a) / 4) (by positivity)
  obtain ⟨C, T₂, hC, hT₂, hT₂', hblock⟩ := hN N₀ le_rfl
  obtain ⟨M, hM0, hM⟩ := Stp.total_const F h0 hρ' hf ha0 ha' ha4 hK hC
  refine ⟨(2 / (1 / 2 + 2 * a) + 1) * M, min T₁ T₂, lt_min hT₁ hT₂,
    (min_le_right _ _).trans (hT₂'.trans (by norm_num)), ?_⟩
  intro b hb ε t hε hεt htT Ω X hX
  letI := X.mΩ
  haveI := X.prob
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hεt' : (ε : ℝ) ≤ t := by exact_mod_cast hεt
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, S = t - ε := ⟨_, rfl⟩
  have hSt : (ε : ℝ) + S = t := by rw [hS, NNReal.coe_sub hεt]; ring
  have hSt' : (S : ℝ) + ε = t := by rw [add_comm]; exact hSt
  obtain ⟨hGK, hfin, hst⟩ := hstop b hb ε hε Ω X hX
  have htT₁ : (t : ℝ) ≤ T₁ := htT.trans (min_le_left _ _)
  have htT₂ : (t : ℝ) ≤ T₂ := htT.trans (min_le_right _ _)
  have hle : ∀ s : ℝ≥0, s ≤ S → (s : ℝ) + ε ≤ T₁ := fun s hs => by
    have : (s : ℝ) ≤ S := by exact_mod_cast hs
    linarith
  have hGm : Measurable fun v : D.H => ‖Φ.G v‖ₑ ^ 2 := by
    obtain ⟨L, hL⟩ := Φ.lipschitz
    exact ((ENNReal.continuous_pow 2).comp hL.continuous.enorm).measurable
  have key := Stp.prob_bound (P := X.P) F hρ' hf hb hε (S := S) (by linarith) (T₀ := T₂) (N := N₀)
    (C := C) (K := K) (by positivity) (by linarith) (fun ε' T h => hblock b hb ε' T h) hK (by linarith)
    X.progressive hGm (fun r hr => hGK r (hle r hr)) (fun φ hφ => Stp.measurable_noise X hφ)
    (fun φ hφ s => Stp.noise_sq_le X hX hφ s) X.weakCont X.initial (hfin S (hle S le_rfl))
    (fun τ hτ hτS => hst τ hτ fun ω => hle _ (hτS ω)) (hM b hb ε (ε + S) hε0 (by linarith) (by linarith))
  rw [hSt] at key
  rw [← hS]
  refine key.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end NoFeller
