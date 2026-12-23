-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsLimit
public import NoFeller.LawsScheme
public import NoFeller.LawsExact
public import NoFeller.Assembly.Agree

@[expose] public section

/-!
# Existence and closure of suitable solutions (Proposition 4.2 of the paper)
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- **Proposition 4.2, first sentence.** Global suitable solutions exist for every datum in `H`. -/
theorem suitable_exists {D : Dom} {ι : Type} [Countable ι] (Φ : Diffusion D ι) (h : D.H) :
    ∃ (Ω : Type) (X : MartSol Φ h Ω), X.IsSuitable := by
  obtain ⟨Ωn, X, hX⟩ := scheme_exists Φ h
  obtain ⟨φ, -, Ω, Y, hY, -⟩ := laws_limit Φ X hX
  exact ⟨Ω, Y, hY⟩

/-- Closure in law, for finitely many observations: suitable solutions from data that converge strongly
in `H` have a subsequence whose observations converge in law to those of a suitable solution from the
limiting datum. -/
theorem suitable_closure {D : Dom} {ι : Type} [Countable ι] (Φ : Diffusion D ι) {h : D.H}
    {hn : ℕ → D.H} (hlim : Tendsto hn atTop (𝓝 h)) {Ωn : ℕ → Type}
    (Xn : ∀ n, MartSol Φ (hn n) (Ωn n)) (hX : ∀ n, (Xn n).IsSuitable) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω : Type) (X : MartSol Φ h Ω), X.IsSuitable ∧
      ∀ (m : ℕ) (t : Fin m → ℝ≥0) (ℓ : Fin m → D.H) (f : (Fin m → ℝ) →ᵇ ℝ),
        Tendsto (fun n => (Xn (φ n)).toWeakSol.meanMany t ℓ f) atTop (𝓝 (X.toWeakSol.meanMany t ℓ f)) := by
  obtain ⟨Y, hY, same⟩ := suitable_seq Φ hlim Xn hX
  obtain ⟨φ, hφ, Ω, Z, hZ, conv⟩ := laws_limit Φ Y hY
  refine ⟨φ, hφ, Ω, Z, hZ, fun m t ℓ f => (conv m t ℓ f).congr fun n => ?_⟩
  obtain ⟨s1, s2, s3⟩ := same (φ n)
  have mf : Measurable[(Xn (φ n)).mΩ] fun ω => f fun j => inner ℝ (ℓ j) ((Xn (φ n)).u (t j) ω) := by
    letI := (Xn (φ n)).mΩ
    exact f.continuous.measurable.comp (measurable_pi_iff.2 fun j =>
      (continuous_const.inner continuous_id).measurable.comp
        (((Xn (φ n)).progressive.adapted (t j)).mono ((Xn (φ n)).ℱ.le (t j)) le_rfl))
  have h1 := integral_of_agree (P₁ := (Xn (φ n)).P) (P₂ := (Y (φ n)).P)
    (fun S hS => ⟨by rw [s1]; exact hS, s3 S hS⟩) mf
  unfold ApproxSol.meanMany WeakSol.meanMany
  simp only [s2]
  exact h1

end NoFeller
