-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Evolution
public import NoFeller.Spectral.Spectrum
public import NavierStokesPrevalence.Analysis.FredholmRiesz.Complexify
import Mathlib

@[expose] public section

/-!
# The choice of the parameter

If the period map has an eigenvalue of modulus at least `e^{δ P}` at one end of a parameter interval and no eigenvalue
outside the unit disk at the other end, then at some parameter the largest modulus lies strictly between `1` and `e^{δ P}`.
-/

namespace NoFeller.Spectral

open Set Filter
open scoped Topology
open NavierStokesPrevalence.FredholmRiesz NavierStokesPrevalence.FredholmRiesz.Complexify

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : FreeSys H T}

theorem tendsto_complexify {ι : Type*} {l : Filter ι} {B : ι → H →L[ℝ] H} {B₀ : H →L[ℝ] H} (h : ∀ x, Tendsto (fun j => B j x) l (𝓝 (B₀ x)))
    (u : Complexify H) : Tendsto (fun j => complexifyCLM (B j) u) l (𝓝 (complexifyCLM B₀ u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (h u.re)).add (tendsto_iff_norm_sub_tendsto_zero.1 (h u.im))
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
  refine (norm_le_add_re_im _).trans (le_of_eq ?_)
  simp

theorem tendsto_complexifyCLM {ι : Type*} {l : Filter ι} {B : ι → H →L[ℝ] H} {B₀ : H →L[ℝ] H} (h : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun j => complexifyCLM (B j)) l (𝓝 (complexifyCLM B₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.1 h).congr fun j => ?_
  rw [← complexifyCLM_sub, norm_complexifyCLM]

theorem exists_parameter {R₀ R₁ : ℝ} (hR : R₀ ≤ R₁) {A : ℝ → ℝ → H →L[ℝ] T} {a : ℝ} {P : ℝ → ℝ}
    (hA : ∀ R ∈ Icc R₀ R₁, F.Good (A R) a) (hAc : ContinuousOn (fun q : ℝ × ℝ => A q.1 q.2) (Icc R₀ R₁ ×ˢ univ))
    (hP : ContinuousOn P (Icc R₀ R₁)) (hP0 : ∀ R ∈ Icc R₀ R₁, 0 < P R) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∃ z, Real.exp (δ * P R₀) ≤ ‖z‖ ∧ HasEig (complexifyCLM (F.evo (A R₀) 0 (P R₀))) z)
    (h1 : ∀ z, HasEig (complexifyCLM (F.evo (A R₁) 0 (P R₁))) z → ‖z‖ ≤ 1) :
    ∃ R ∈ Icc R₀ R₁, ∃ z, HasEig (complexifyCLM (F.evo (A R) 0 (P R))) z ∧ 1 < ‖z‖ ∧ ‖z‖ < Real.exp (δ * P R) ∧
      ∀ r > ‖z‖, ∃ C : ℝ, ∀ n : ℕ, ‖(F.evo (A R) 0 (P R)) ^ n‖ ≤ C * r ^ n := by
  classical
  have hne : (Icc R₀ R₁).Nonempty := nonempty_Icc.2 hR
  obtain ⟨Rm, hRm, hmin⟩ := isCompact_Icc.exists_isMinOn hne hP
  obtain ⟨RM, hRM, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hP
  set q := Real.exp (-(P Rm) / 4) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have := hP0 Rm hRm; linarith
  have ha : 0 < a := (hA R₀ ⟨le_rfl, hR⟩).pos
  obtain ⟨W, hW1, hW2, hW3, hW4⟩ := exists_param (X := Icc R₀ R₁) (F := F) (A := fun R => A R) (a := a) (l := fun R => P R) (lm := P RM)
    (fun R => hA R R.2) ha (hAc.comp_continuous (f := fun q : Icc R₀ R₁ × ℝ => ((q.1 : ℝ), q.2)) (by fun_prop) fun q => ⟨q.1.2, mem_univ _⟩)
    (continuousOn_iff_continuous_domRestrict.1 hP) (fun R => hP0 R R.2) (fun R => hmax R.2)
  have hM : ∀ R : Icc R₀ R₁, F.evo (A R) 0 (P R) = F.S (P R) + W R 1 := fun R => by
    ext1 x
    have h2 := (hA R R.2).mild_eq_evo (hW4 R x) (P R) ⟨(hP0 R R.2).le, le_rfl⟩
    simp only [zero_div, hW3, F.S_zero, ContinuousLinearMap.id_apply, zero_apply, add_zero, div_self (hP0 R R.2).ne'] at h2
    exact h2.symm
  have hMc : ∀ R : Icc R₀ R₁, complexifyCLM (F.evo (A R) 0 (P R)) = complexifyCLM (F.S (P R)) + complexifyCLM (W R 1) := fun R => by
    rw [hM, complexifyCLM_add]
  have hSq : ∀ R : Icc R₀ R₁, ‖complexifyCLM (F.S (P R))‖ ≤ q := fun R => by
    rw [norm_complexifyCLM]
    refine (F.S_norm _ (hP0 R R.2).le).trans (Real.exp_le_exp.2 ?_)
    have h2 : P Rm ≤ P R := hmin R.2
    linarith
  have hconv : ∀ (Rj : ℕ → Icc R₀ R₁) (R : Icc R₀ R₁), Tendsto Rj atTop (𝓝 R) →
      ConvSys q (fun j => complexifyCLM (F.S (P (Rj j)))) (fun j => complexifyCLM (W (Rj j) 1))
        (complexifyCLM (F.S (P R))) (complexifyCLM (W R 1)) := by
    intro Rj R hj
    have hPj : Tendsto (fun j => P (Rj j)) atTop (𝓝 (P R)) :=
      ((continuousOn_iff_continuous_domRestrict.1 hP).tendsto R).comp hj
    refine ⟨hq0, fun j => hSq _, hSq R, tendsto_complexify fun x => ?_, tendsto_complexifyCLM ?_,
      fun j => isCompactOperator_complexifyCLM (hW2 _ 1 ⟨zero_le_one, le_rfl⟩),
      isCompactOperator_complexifyCLM (hW2 _ 1 ⟨zero_le_one, le_rfl⟩)⟩
    · refine (F.S_cont x (P R) (hP0 R R.2).le).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.2 ⟨hPj, Eventually.of_forall fun j => (hP0 _ (Rj j).2).le⟩
    · have h2 : Continuous fun R : Icc R₀ R₁ => W R 1 :=
        hW1.comp_continuous (f := fun R : Icc R₀ R₁ => (R, (1 : ℝ))) (by fun_prop) fun R => ⟨mem_univ _, zero_le_one, le_rfl⟩
      exact (h2.tendsto R).comp hj
  -- the two closed sets
  set S₁ : Set (Icc R₀ R₁) := {R | ∃ z, Real.exp (δ * P R) ≤ ‖z‖ ∧ HasEig (complexifyCLM (F.evo (A R) 0 (P R))) z} with hS₁
  set S₂ : Set (Icc R₀ R₁) := {R | ∀ z, HasEig (complexifyCLM (F.evo (A R) 0 (P R))) z → ‖z‖ ≤ 1} with hS₂
  have hexp : ∀ R : Icc R₀ R₁, 1 < Real.exp (δ * P R) := fun R => Real.one_lt_exp_iff.2 (mul_pos hδ (hP0 R R.2))
  have hc1 : IsClosed S₁ := by
    refine IsSeqClosed.isClosed fun Rj R hj hl => ?_
    have h2 := hconv Rj R hl
    have hPj : Tendsto (fun j => Real.exp (δ * P (Rj j))) atTop (𝓝 (Real.exp (δ * P R))) :=
      (Real.continuous_exp.tendsto _).comp ((((continuousOn_iff_continuous_domRestrict.1 hP).tendsto R).comp hl).const_mul δ)
    obtain ⟨z, hz1, hz2⟩ := h2.closed_large hq1 (fun j => (hexp (Rj j)).le) hPj fun j => by
      obtain ⟨z, h3, h4⟩ := hj j
      exact ⟨z, h3, by rwa [← hMc]⟩
    exact ⟨z, hz1, by rwa [hMc]⟩
  have hc2 : IsClosed S₂ := by
    refine IsSeqClosed.isClosed fun Rj R hj hl => ?_
    intro z hz
    rw [hMc] at hz
    exact (hconv Rj R hl).closed_small hq1 (fun j z hz => hj j z (by rwa [hMc])) hz
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro R ⟨z, h2, h3⟩ h4
    exact absurd ((hexp R).trans_le h2) (not_lt.2 (h4 z h3))
  have hex : ∃ R : Icc R₀ R₁, R ∉ S₁ ∧ R ∉ S₂ := by
    by_contra hcon
    push Not at hcon
    have hcompl : S₂ = S₁ᶜ := by
      ext R
      exact ⟨fun h2 h3 => Set.disjoint_left.1 hdisj h3 h2, fun h2 => hcon R h2⟩
    have hclopen : IsClopen S₁ := ⟨hc1, by rw [← isClosed_compl_iff, ← hcompl]; exact hc2⟩
    have : PreconnectedSpace (Icc R₀ R₁) := Subtype.preconnectedSpace isPreconnected_Icc
    have e0 : (⟨R₀, le_rfl, hR⟩ : Icc R₀ R₁) ∈ S₁ := h0
    have e1 : (⟨R₁, hR, le_rfl⟩ : Icc R₀ R₁) ∈ S₂ := h1
    rcases isClopen_iff.1 hclopen with h2 | h2
    · rw [h2] at e0; exact e0
    · rw [hcompl, h2] at e1; exact e1 trivial
  obtain ⟨R, hR1, hR2⟩ := hex
  simp only [hS₂, mem_setOf_eq, not_forall, not_le] at hR2
  obtain ⟨z₁, hz₁, hz₁'⟩ := hR2
  rw [hMc] at hz₁
  obtain ⟨z₀, hz₀, hle, hgr⟩ := exists_max_eig hq0 (hSq R) (isCompactOperator_complexifyCLM (hW2 R 1 ⟨zero_le_one, le_rfl⟩)) hz₁
    (hq1.trans hz₁')
  rw [← hMc] at hz₀
  refine ⟨R, R.2, z₀, hz₀, hz₁'.trans_le hle, ?_, fun r hr => ?_⟩
  · by_contra h2
    exact hR1 ⟨z₀, not_lt.1 h2, hz₀⟩
  · obtain ⟨C, hC⟩ := hgr r hr
    refine ⟨C, fun n => ?_⟩
    have h2 := hC n
    rwa [← hMc, ← complexifyCLM_pow, norm_complexifyCLM] at h2

end FreeSys

end NoFeller.Spectral
