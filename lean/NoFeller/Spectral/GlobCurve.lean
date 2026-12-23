-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Growth
public import NoFeller.Spectral.Select
import Mathlib

@[expose] public section

/-!
# The solution of an eigenvector on the whole time axis
-/

namespace NoFeller.Spectral

open Set Filter
open scoped Topology
open NavierStokesPrevalence.FredholmRiesz NavierStokesPrevalence.FredholmRiesz.Complexify

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : FreeSys H T} {A : ℝ → H →L[ℝ] T} {a P : ℝ}

theorem eig_pow {M : H →L[ℝ] H} {z : ℂ} (hz : z ≠ 0) {v : Complexify H} (hv : complexifyCLM M v = z • v) (m : ℤ) (j : ℕ) :
    (M ^ j) (z ^ m • v).re = (z ^ (m + j) • v).re ∧ (M ^ j) (z ^ m • v).im = (z ^ (m + j) • v).im := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : complexifyCLM M (z ^ (m + j) • v) = z ^ (m + (j + 1 : ℕ)) • v := by
      rw [map_smul, hv, smul_smul]; congr 1
      push_cast; rw [← add_assoc, zpow_add_one₀ hz]
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih.1, ih.2, ← h1, complexifyCLM_re, complexifyCLM_im]
    exact ⟨rfl, rfl⟩

/-- A curve that starts at every multiple of the period from the multiples of the eigenvector solves the equation. -/
theorem Good.glob (hA : F.Good A a) (hP : ∀ r, A (r + P) = A r) (hP0 : 0 < P) {x : ℤ → H}
    (hx : ∀ (m : ℤ) (j : ℕ), ((F.evo A 0 P) ^ j) (x m) = x (m + j)) :
    (∀ (m : ℤ) τ, m * P ≤ τ → F.evo A (⌊τ / P⌋ * P) τ (x ⌊τ / P⌋) = F.evo A (m * P) τ (x m)) ∧
    ∀ σ τ, σ ≤ τ → F.Mild (fun r => A r (F.evo A (⌊r / P⌋ * P) r (x ⌊r / P⌋))) σ τ fun r => F.evo A (⌊r / P⌋ * P) r (x ⌊r / P⌋) := by
  have h1 : ∀ (m : ℤ) τ, m * P ≤ τ → F.evo A (⌊τ / P⌋ * P) τ (x ⌊τ / P⌋) = F.evo A (m * P) τ (x m) := fun m τ h => by
    have h2 : m ≤ ⌊τ / P⌋ := Int.le_floor.2 ((le_div_iff₀ hP0).2 h)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h2)
    have h3 : ⌊τ / P⌋ = m + j := by linarith
    have h4 : (⌊τ / P⌋ : ℝ) * P ≤ τ := (le_div_iff₀ hP0).1 (Int.floor_le _)
    rw [h3] at h4 ⊢
    rw [← hx m j, ← hA.evo_pow hP hP0 m j (x m)]
    have e : ((m + j : ℤ) : ℝ) * P = m * P + j * P := by push_cast; ring
    rw [e] at h4 ⊢
    exact (hA.evo_comp (by have : (0 : ℝ) ≤ j * P := by positivity
                           linarith) h4 (x m)).symm
  refine ⟨h1, fun σ τ hστ => ?_⟩
  have h2 : (⌊σ / P⌋ : ℝ) * P ≤ σ := (le_div_iff₀ hP0).1 (Int.floor_le _)
  have h3 := hA.mild_evo (⌊σ / P⌋ * P) (x ⌊σ / P⌋) (h2.trans hστ)
  have h4 := h3.congr (f' := fun r => F.evo A (⌊r / P⌋ * P) r (x ⌊r / P⌋)) (G' := fun r => A r (F.evo A (⌊r / P⌋ * P) r (x ⌊r / P⌋)))
    (fun t ht => h1 _ t ht.1) (fun t ht => by simp only [h1 _ t ht.1.le]) (h2.trans hστ)
  exact h4.restrictLeft (hA.continuousOn_source h4.cont) h2

/-- The two real curves of an eigenvector. -/
theorem Good.exists_glob (hA : F.Good A a) (hP : ∀ r, A (r + P) = A r) (hP0 : 0 < P) {z : ℂ} (hz : z ≠ 0) {v : Complexify H}
    (hv : complexifyCLM (F.evo A 0 P) v = z • v) : ∃ f₁ f₂ : ℝ → H, (∀ σ τ, σ ≤ τ → F.Mild (fun r => A r (f₁ r)) σ τ f₁) ∧
      (∀ σ τ, σ ≤ τ → F.Mild (fun r => A r (f₂ r)) σ τ f₂) ∧
      ∀ (n : ℤ), ∀ t, 0 ≤ t → f₁ (t + n * P) = F.evo A 0 t (z ^ n • v).re ∧ f₂ (t + n * P) = F.evo A 0 t (z ^ n • v).im := by
  obtain ⟨a1, a2⟩ := hA.glob hP hP0 (x := fun m => (z ^ m • v).re) fun m j => (eig_pow hz hv m j).1
  obtain ⟨b1, b2⟩ := hA.glob hP hP0 (x := fun m => (z ^ m • v).im) fun m j => (eig_pow hz hv m j).2
  have key : ∀ (n : ℤ) t, 0 ≤ t → ∀ x, F.evo A (n * P) (t + n * P) x = F.evo A 0 t x := fun n t ht x => by
    have := hA.evo_int hP n ht x
    rwa [zero_add] at this
  refine ⟨_, _, a2, b2, fun n t ht => ⟨?_, ?_⟩⟩
  · rw [a1 n (t + n * P) (by linarith), key n t ht]
  · rw [b1 n (t + n * P) (by linarith), key n t ht]

/-- No unit multiple of the solution has a zero real part. -/
theorem Good.re_ne_zero (hA : F.Good A a) {z : ℂ} (hz : z ≠ 0) {v : Complexify H} (hv0 : v ≠ 0)
    (hv : complexifyCLM (F.evo A 0 P) v = z • v) (hreal : z.im = 0 → v.im = 0) {c : ℂ} (hc : c ≠ 0) (hcr : z.im = 0 → c.im = 0)
    {t : ℝ} (ht : t ∈ Icc 0 P) : F.evo A 0 t (c • v).re ≠ 0 := by
  intro h0
  set M := F.evo A 0 P with hM
  have h1 : M (c • v).re = 0 := by rw [hM, hA.evo_comp ht.1 ht.2, h0, map_zero]
  have h2 : ∀ u : Complexify H, M u.re = (complexifyCLM M u).re := fun u => (complexifyCLM_re M u).symm
  set q := (z * c) • v with hq
  have h3 : complexifyCLM M (c • v) = q := by rw [map_smul, hv, smul_smul, mul_comm]
  have h4 : q.re = 0 := by rw [← h3, ← h2, h1]
  have h5 : complexifyCLM M q = z • q := by rw [hq, map_smul, hv, smul_smul, smul_smul, mul_comm]
  have h6 : (z • q).re = 0 := by rw [← h5, ← h2, h4, map_zero]
  rw [complex_smul_re, h4, smul_zero, zero_sub, neg_eq_zero] at h6
  have hzc : z * c ≠ 0 := mul_ne_zero hz hc
  rcases smul_eq_zero.1 h6 with h7 | h7
  · have a1 := hreal h7
    have a2 := hcr h7
    rw [hq, complex_smul_re, a1, smul_zero, sub_zero] at h4
    have a3 : (z * c).im = 0 := by rw [Complex.mul_im, h7, a2]; ring
    have a4 : (z * c).re ≠ 0 := fun h => hzc (Complex.ext h a3)
    exact hv0 (Complexify.ext ((smul_eq_zero.1 h4).resolve_left a4) a1)
  · have a1 : q = 0 := Complexify.ext h4 h7
    exact hv0 ((smul_eq_zero.1 a1).resolve_left hzc)

/-- An eigenvector can be taken real for a real eigenvalue. -/
theorem exists_eigenvector_real {M : H →L[ℝ] H} {z : ℂ} (h : HasEig (complexifyCLM M) z) :
    ∃ v : Complexify H, v ≠ 0 ∧ complexifyCLM M v = z • v ∧ (z.im = 0 → v.im = 0) := by
  obtain ⟨v, hv0, hv⟩ := h
  by_cases hz : z.im = 0
  · have e1 : M v.re = z.re • v.re := by
      have := congrArg Complexify.re hv; rwa [complexifyCLM_re, complex_smul_re, hz, zero_smul, sub_zero] at this
    have e2 : M v.im = z.re • v.im := by
      have := congrArg Complexify.im hv; rwa [complexifyCLM_im, complex_smul_im, hz, zero_smul, add_zero] at this
    obtain ⟨x, hx0, hx⟩ : ∃ x : H, x ≠ 0 ∧ M x = z.re • x := by
      by_cases h1 : v.re = 0
      · exact ⟨v.im, fun h2 => hv0 (Complexify.ext h1 h2), e2⟩
      · exact ⟨v.re, h1, e1⟩
    refine ⟨Complexify.inl x, fun h1 => hx0 (congrArg Complexify.re h1), ?_, fun _ => rfl⟩
    rw [complexifyCLM_inl, hx]
    refine Complexify.ext ?_ ?_
    · rw [complex_smul_re, inl_re, inl_re, inl_im, smul_zero, sub_zero]
    · rw [complex_smul_im, inl_re, inl_im, inl_im, smul_zero, hz, zero_smul, add_zero]
  · exact ⟨v, hv0, hv, fun h => absurd h hz⟩

end FreeSys

end NoFeller.Spectral
