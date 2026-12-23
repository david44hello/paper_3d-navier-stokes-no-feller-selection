-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LinGrowth
public import NavierStokesPrevalence.Analysis.AubinLions.Weight
import Mathlib

@[expose] public section

/-!
# Section 6: a countable dense family of solenoidal tests, and `L²` norms of tests
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### Tests and their derivatives -/

theorem test_deriv {φ : E3 → E3} (h : IsSmoothCompactVec φ) (i : Fin 3) :
    IsSmoothCompactVec fun y => fderiv ℝ φ y (basis3 i) :=
  AubinLions.isSmoothCompactVec_partialDerivVec h i

theorem test_lap {φ : E3 → E3} (h : IsSmoothCompactVec φ) : IsSmoothCompactVec (lap3 φ) := by
  have h2 : ∀ i : Fin 3, IsSmoothCompactVec fun y =>
      fderiv ℝ (fun z => fderiv ℝ φ z (basis3 i)) y (basis3 i) := fun i => test_deriv (test_deriv h i) i
  refine ⟨ContDiff.sum fun i _ => (h2 i).1, ?_⟩
  have h3 : lap3 φ = ∑ i : Fin 3, fun y => fderiv ℝ (fun z => fderiv ℝ φ z (basis3 i)) y (basis3 i) := by
    ext1 y
    rw [Finset.sum_apply]
    rfl
  rw [h3, Fin.sum_univ_three]
  exact ((h2 0).2.add (h2 1).2).add (h2 2).2

theorem test_memLp {φ : E3 → E3} (h : IsSmoothCompactVec φ) : MemLp φ 2 (volume : Measure E3) :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

/-- A test as an element of `L²`. -/
noncomputable def tLp {φ : E3 → E3} (h : IsSmoothCompactVec φ) : L2Field := (test_memLp h).toLp φ

theorem tLp_ae {φ : E3 → E3} (h : IsSmoothCompactVec φ) : tLp h =ᵐ[volume] φ := (test_memLp h).coeFn_toLp

theorem inner_tLp (u : L2Field) {φ : E3 → E3} (h : IsSmoothCompactVec φ) :
    (inner ℝ u (tLp h) : ℝ) = ∫ y, inner ℝ (u y) (φ y) :=
  AubinLions.inner_toLp_right u (test_memLp h)

theorem edist_tLp {φ ψ : E3 → E3} (h : IsSmoothCompactVec φ) (h' : IsSmoothCompactVec ψ) :
    edist (tLp h) (tLp h') = eLpNorm (fun y => φ y - ψ y) 2 volume :=
  Lp.edist_toLp_toLp _ _ _ _

/-- In a second countable space every family has a dense subsequence. -/
theorem exists_dense_seq {T X : Type*} [Nonempty T] [PseudoEMetricSpace X] [SecondCountableTopology X]
    (J : T → X) : ∃ t : ℕ → T, ∀ s, ∀ δ : ℝ≥0∞, 0 < δ → ∃ n, edist (J (t n)) (J s) < δ := by
  have : Nonempty (range J) := ⟨⟨J (Classical.arbitrary T), mem_range_self _⟩⟩
  have hs : ∀ n : ℕ, ∃ φ, J φ = (TopologicalSpace.denseSeq (range J) n : _) := fun n =>
    (TopologicalSpace.denseSeq (range J) n).2
  choose φ hφ using hs
  refine ⟨φ, fun s δ hδ => ?_⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (range J)).exists_mem_open
    (Metric.isOpen_eball (x := (⟨J s, mem_range_self _⟩ : range J)) (r := δ))
    ⟨_, Metric.mem_eball_self hδ⟩
  refine ⟨n, ?_⟩
  rw [hφ n]
  exact hn

theorem secondCountable_L2Field : SecondCountableTopology L2Field := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- A countable family of solenoidal tests that is dense for the norms of `φ`, `∇φ`, `Δφ` in `L²`. -/
theorem exists_dense_tests : ∃ φ : ℕ → E3 → E3, (∀ n, IsSmoothCompactSolenoidal (φ n)) ∧
    ∀ ψ, IsSmoothCompactSolenoidal ψ → ∀ δ : ℝ≥0∞, 0 < δ → ∃ n,
      eLpNorm (fun y => φ n y - ψ y) 2 volume < δ ∧
      (∀ i : Fin 3, eLpNorm (fun y => fderiv ℝ (φ n) y (basis3 i) - fderiv ℝ ψ y (basis3 i)) 2 volume < δ) ∧
      eLpNorm (fun y => lap3 (φ n) y - lap3 ψ y) 2 volume < δ := by
  have := secondCountable_L2Field
  let J : {φ : E3 → E3 // IsSmoothCompactSolenoidal φ} → L2Field × (Fin 3 → L2Field) × L2Field :=
    fun φ => (tLp φ.2.1, fun i => tLp (test_deriv φ.2.1 i), tLp (test_lap φ.2.1))
  have h0 : IsSmoothCompactSolenoidal (0 : E3 → E3) := by
    refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun x => ?_⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    change fderiv ℝ (fun _ : E3 => (0 : ℝ)) x (basis3 i) = 0
    simp
  have : Nonempty {φ : E3 → E3 // IsSmoothCompactSolenoidal φ} := ⟨⟨0, h0⟩⟩
  obtain ⟨φ, hφ⟩ := exists_dense_seq J
  refine ⟨fun n => (φ n).1, fun n => (φ n).2, fun ψ hψ δ hδ => ?_⟩
  obtain ⟨n, hn⟩ := hφ ⟨ψ, hψ⟩ δ hδ
  rw [Prod.edist_eq, Prod.edist_eq, max_lt_iff, max_lt_iff] at hn
  refine ⟨n, ?_, fun i => ?_, ?_⟩
  · rw [← edist_tLp (φ n).2.1 hψ.1]
    exact hn.1
  · rw [← edist_tLp (test_deriv (φ n).2.1 i) (test_deriv hψ.1 i)]
    exact (edist_le_pi_edist (fun i => tLp (test_deriv (φ n).2.1 i))
      (fun i => tLp (test_deriv hψ.1 i)) i).trans_lt hn.2.1
  · rw [← edist_tLp (test_lap (φ n).2.1) (test_lap hψ.1)]
    exact hn.2.2

/-- The family of tests. -/
noncomputable def testSeq : ℕ → E3 → E3 := exists_dense_tests.choose

theorem testSeq_sol (n : ℕ) : IsSmoothCompactSolenoidal (testSeq n) := exists_dense_tests.choose_spec.1 n

theorem testSeq_dense {ψ : E3 → E3} (hψ : IsSmoothCompactSolenoidal ψ) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ n,
    eLpNorm (fun y => testSeq n y - ψ y) 2 volume < δ ∧
    (∀ i : Fin 3, eLpNorm (fun y => fderiv ℝ (testSeq n) y (basis3 i) - fderiv ℝ ψ y (basis3 i)) 2 volume < δ) ∧
    eLpNorm (fun y => lap3 (testSeq n) y - lap3 ψ y) 2 volume < δ :=
  exists_dense_tests.choose_spec.2 ψ hψ δ hδ

/-- A sequence of rescaled paths on `ℝ³`. Path `j` lives on `(σ j, h j) ⊆ [κ, 1]`, starts at `z0 j`,
and solves the equation linearized at `V j` up to the error `e j n` for the test `testSeq n`. The
gradient, the divergence and the equation are only known for tests with support in a ball that grows
with `j`. -/
structure Blow (U : ℝ → E3 → E3) (κ : ℝ) where
  /-- the phases `log T_j` -/
  θ : ℕ → ℝ
  /-- the rescaled backgrounds -/
  V : ℕ → ℝ → E3 → E3
  /-- the initial times -/
  σ : ℕ → ℝ
  /-- the final times -/
  h : ℕ → ℝ
  /-- the paths, zero outside their intervals -/
  z : ℕ → ℝ → L2Field
  /-- the initial values -/
  z0 : ℕ → L2Field
  /-- a bound for `‖∇z‖²` -/
  G : ℕ → ℝ → ℝ≥0∞
  /-- the errors -/
  e : ℕ → ℕ → ℝ → ℝ
  /-- a bound -/
  M : ℝ≥0
  V_meas : ∀ j, Measurable (Function.uncurry (V j))
  V_tail : ∃ CV : ℝ, ∀ η > 0, ∀ᶠ j in atTop, ∀ s ∈ Icc κ 1, ∀ y, ‖V j s y‖ ≤ CV / (1 + ‖y‖) + η
  V_conv : ∀ R : ℝ, ∀ η > 0, ∀ᶠ j in atTop, ∀ s ∈ Icc κ 1, ∀ y, ‖y‖ ≤ R →
    ‖V j s y - ust U (θ j) s y‖ ≤ η
  σ_ge : ∀ j, κ ≤ σ j
  σ_le : ∀ j, σ j ≤ h j
  h_le : ∀ j, h j ≤ 1
  z_meas : ∀ j, AEStronglyMeasurable (z j) volume
  z_off : ∀ j s, s ∉ Ioo (σ j) (h j) → z j s = 0
  z_sq : ∀ j, ∫⁻ s, ‖z j s‖ₑ ^ 2 ≤ M
  z0_le : ∀ j, ‖z0 j‖ ≤ M
  G_meas : ∀ j, AEMeasurable (G j) volume
  G_int : ∀ j, ∫⁻ s, G j s ≤ M
  grad : ∀ R : ℝ, ∀ᶠ j in atTop, ∀ᵐ s, s ∈ Ioo (σ j) (h j) → ∃ g : Fin 3 → L2Field,
    ∑ i, ‖g i‖ₑ ^ 2 ≤ G j s ∧ ∀ (i : Fin 3) (η : E3 → E3), IsSmoothCompactVec η →
      tsupport η ⊆ Metric.ball 0 R →
      ∫ y, inner ℝ (g i y) (η y) = -∫ y, inner ℝ (z j s y) (partialDerivVec i η y)
  div : ∀ R : ℝ, ∀ᶠ j in atTop, ∀ᵐ s, s ∈ Ioo (σ j) (h j) → ∀ χ, IsSmoothCompactScalar χ →
    tsupport χ ⊆ Metric.ball 0 R → ∫ y, inner ℝ (z j s y) (gradScalar χ y) = 0
  div0 : ∀ R : ℝ, ∀ᶠ j in atTop, ∀ χ, IsSmoothCompactScalar χ →
    tsupport χ ⊆ Metric.ball 0 R → ∫ y, inner ℝ (z0 j y) (gradScalar χ y) = 0
  equation : ∀ n, ∀ᶠ j in atTop, ∀ᵐ s, s ∈ Ioo (σ j) (h j) →
    ∫ y, inner ℝ (z j s y) (testSeq n y) = (∫ y, inner ℝ (z0 j y) (testSeq n y))
      + (∫ r in σ j..s, linD (z j r) (V j r) (testSeq n)) + e j n s
  e_meas : ∀ j n, AEMeasurable (e j n) volume
  e_zero : ∀ n, Tendsto (fun j => ∫⁻ s in Ioo (σ j) (h j), ‖e j n s‖ₑ ^ 2) atTop (𝓝 0)

end NoFeller.Stp
