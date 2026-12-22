-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.FreeSys
public import NoFeller.Spectral.VolterraP
import Mathlib

@[expose] public section

/-!
# Mild solutions

`f` is a mild solution on `[σ, τ]` with the tensor source `G` if `f t = S (t - σ) (f σ) - ∫_σ^t K (t - s) (G s) ds`.
The linearized equation is the case `G s = A s (f s)`.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence.HeatDrift
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (F : FreeSys H T)

/-- Mild solutions with a tensor source. -/
structure Mild (G : ℝ → T) (σ τ : ℝ) (f : ℝ → H) : Prop where
  cont : ContinuousOn f (Icc σ τ)
  eq : ∀ t ∈ Icc σ τ, f t = F.S (t - σ) (f σ) - ∫ s in Ioo σ t, F.K (t - s) (G s)

/-- Admissible coefficients of the linearized equation. -/
structure Good (A : ℝ → H →L[ℝ] T) (a : ℝ) : Prop where
  cont : Continuous A
  pos : 0 < a
  bound : ∀ r, ‖A r‖ ≤ a
  compact : ∀ r, ∀ h > 0, IsCompactOperator ((F.K h).comp (A r))

variable {F}

theorem Good.compact' {A : ℝ → H →L[ℝ] T} {a : ℝ} (hA : F.Good A a) (r h : ℝ) :
    IsCompactOperator ((F.K h).comp (A r)) := by
  rcases le_or_gt h 0 with hh | hh
  · rw [F.K_zero h hh, ContinuousLinearMap.zero_comp]; exact isCompactOperator_zero
  · exact hA.compact r h hh

theorem Good.shift {A : ℝ → H →L[ℝ] T} {a : ℝ} (hA : F.Good A a) (c : ℝ) : F.Good (fun r => A (r + c)) a :=
  ⟨hA.cont.comp (continuous_id.add continuous_const), hA.pos, fun r => hA.bound _, fun r => hA.compact _⟩

variable (F)

/-- The Duhamel integrand is integrable. -/
theorem integrableOn_K {G : ℝ → T} {σ t : ℝ} (hG : ContinuousOn G (Icc σ t)) :
    IntegrableOn (fun s => F.K (t - s) (G s)) (Ioo σ t) := by
  rcases le_or_gt t σ with h | h
  · rw [Ioo_eq_empty (not_lt.2 h)]; exact integrableOn_empty
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine Integrable.mono' ((integrableOn_sing h.le F.C).mul_const M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioo
    refine F.tendsto_K_apply ((hG s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self) (sub_pos.2 hs.2) ?_
    exact ((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ((F.K _).le_opNorm _).trans (mul_le_mul (F.K_norm _) (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
      (F.K_rpow_nonneg _))

/-- Splitting of the Duhamel integral. -/
theorem integral_K_split {G : ℝ → T} {σ c t : ℝ} (hG : ContinuousOn G (Icc σ t)) (h1 : σ ≤ c) (h2 : c ≤ t) :
    ∫ s in Ioo σ t, F.K (t - s) (G s) = F.S (t - c) (∫ s in Ioo σ c, F.K (c - s) (G s)) + ∫ s in Ioo c t, F.K (t - s) (G s) := by
  have hi := F.integrableOn_K hG
  have hi1 := F.integrableOn_K (hG.mono (Icc_subset_Icc_right h2))
  have e1 : F.S (t - c) (∫ s in Ioo σ c, F.K (c - s) (G s)) = ∫ s in Ioo σ c, F.K (t - s) (G s) := by
    rw [← (F.S (t - c)).integral_comp_comm hi1]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [← ContinuousLinearMap.comp_apply, ← F.K_add _ _ (sub_nonneg.2 h2) (sub_pos.2 hs.2)]
    congr 2; ring
  rw [e1]
  have i1 : IntervalIntegrable (fun s => F.K (t - s) (G s)) volume σ c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h1).2 (hi.mono_set (Ioo_subset_Ioo_right h2))
  have i2 : IntervalIntegrable (fun s => F.K (t - s) (G s)) volume c t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h2).2 (hi.mono_set (Ioo_subset_Ioo_left h1))
  have h3 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le (h1.trans h2),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h3
  exact h3.symm

variable {F}

theorem Mild.restrictRight {G : ℝ → T} {σ τ c : ℝ} {f : ℝ → H} (h : F.Mild G σ τ f) (hc : c ≤ τ) : F.Mild G σ c f :=
  ⟨h.cont.mono (Icc_subset_Icc_right hc), fun t ht => h.eq t ⟨ht.1, ht.2.trans hc⟩⟩

theorem Mild.restrictLeft {G : ℝ → T} {σ τ c : ℝ} {f : ℝ → H} (h : F.Mild G σ τ f) (hG : ContinuousOn G (Icc σ τ))
    (hc : σ ≤ c) : F.Mild G c τ f := by
  refine ⟨h.cont.mono (Icc_subset_Icc_left hc), fun t ht => ?_⟩
  have h1 := h.eq t ⟨hc.trans ht.1, ht.2⟩
  have h2 := h.eq c ⟨hc, ht.1.trans ht.2⟩
  rw [F.integral_K_split (hG.mono (Icc_subset_Icc_right ht.2)) hc ht.1] at h1
  rw [h1, h2, map_sub, ← ContinuousLinearMap.comp_apply, ← F.S_add _ _ (sub_nonneg.2 ht.1) (sub_nonneg.2 hc),
    show t - c + (c - σ) = t - σ by ring]
  abel

theorem Mild.concat {G : ℝ → T} {σ τ c : ℝ} {f : ℝ → H} (h1 : F.Mild G σ c f) (h2 : F.Mild G c τ f)
    (hG : ContinuousOn G (Icc σ τ)) (hσ : σ ≤ c) (hτ : c ≤ τ) : F.Mild G σ τ f := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hσ hτ]
    exact h1.cont.union_of_isClosed h2.cont isClosed_Icc isClosed_Icc
  · rcases le_total t c with htc | htc
    · exact h1.eq t ⟨ht.1, htc⟩
    · rw [h2.eq t ⟨htc, ht.2⟩, h1.eq c ⟨hσ, le_rfl⟩, F.integral_K_split (hG.mono (Icc_subset_Icc_right ht.2)) hσ htc,
        map_sub, ← ContinuousLinearMap.comp_apply, ← F.S_add _ _ (sub_nonneg.2 htc) (sub_nonneg.2 hσ),
        show t - c + (c - σ) = t - σ by ring]
      abel

theorem Mild.congr {G G' : ℝ → T} {σ τ : ℝ} {f f' : ℝ → H} (h : F.Mild G σ τ f) (hf : ∀ t ∈ Icc σ τ, f' t = f t)
    (hG : ∀ t ∈ Ioo σ τ, G' t = G t) (hστ : σ ≤ τ) : F.Mild G' σ τ f' := by
  refine ⟨h.cont.congr hf, fun t ht => ?_⟩
  rw [hf t ht, hf σ ⟨le_rfl, hστ⟩, h.eq t ht]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp only [hG s ⟨hs.1, hs.2.trans_le ht.2⟩]

theorem Mild.shift {G : ℝ → T} {σ τ c : ℝ} {f : ℝ → H} (h : F.Mild G σ τ f) :
    F.Mild (fun r => G (r + c)) (σ - c) (τ - c) (fun r => f (r + c)) := by
  refine ⟨h.cont.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
  rw [h.eq (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_add_cancel, show t + c - σ = t - (σ - c) by ring]
  congr 1
  have h1 : σ ≤ t + c := by linarith [ht.1]
  have h2 := intervalIntegral.integral_comp_add_right (a := σ - c) (b := t) (fun s => F.K (t + c - s) (G s)) c
  rw [sub_add_cancel, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le h1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h2
  rw [← h2]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by rw [show t + c - (s + c) = t - s by ring]

theorem Mild.sub {G G' : ℝ → T} {σ τ : ℝ} {f f' : ℝ → H} (h : F.Mild G σ τ f) (h' : F.Mild G' σ τ f')
    (hG : ContinuousOn G (Icc σ τ)) (hG' : ContinuousOn G' (Icc σ τ)) :
    F.Mild (fun r => G r - G' r) σ τ (fun r => f r - f' r) := by
  refine ⟨h.cont.sub h'.cont, fun t ht => ?_⟩
  have i1 := F.integrableOn_K (hG.mono (Icc_subset_Icc_right ht.2))
  have i2 := F.integrableOn_K (hG'.mono (Icc_subset_Icc_right ht.2))
  simp only [map_sub]
  rw [integral_sub i1 i2, h.eq t ht, h'.eq t ht]
  abel

theorem Mild.smul {G : ℝ → T} {σ τ : ℝ} {f : ℝ → H} (h : F.Mild G σ τ f) (c : ℝ) :
    F.Mild (fun r => c • G r) σ τ (fun r => c • f r) := by
  refine ⟨h.cont.const_smul c, fun t ht => ?_⟩
  simp only [map_smul]
  rw [integral_smul, h.eq t ht, smul_sub]

/-! ### The linearized equation: bound and uniqueness -/

section Linear
variable {A : ℝ → H →L[ℝ] T} {a : ℝ} (hA : F.Good A a)
include hA

theorem Good.continuousOn_source {f : ℝ → H} {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun r => A r (f r)) s :=
  hA.cont.continuousOn.clm_apply hf

theorem Good.rate_pos : 0 < F.C * a := mul_pos F.C_pos hA.pos

/-- The bound of a mild solution with source `A f + G`. -/
theorem Good.bound_source {G : ℝ → T} {σ τ M : ℝ} {f : ℝ → H} (h : F.Mild (fun r => A r (f r) + G r) σ τ f)
    (hG : ContinuousOn G (Icc σ τ)) (hM : ∀ t ∈ Icc σ τ, ‖F.S (t - σ) (f σ) - ∫ s in Ioo σ t, F.K (t - s) (G s)‖ ≤ M) :
    ∀ t ∈ Icc σ τ, ‖f t‖ ≤ 2 * M * Real.exp (vRate (F.C * a) * (t - σ)) := by
  intro t₁ ht₁
  have hστ : σ ≤ τ := ht₁.1.trans ht₁.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ ⟨le_rfl, hστ⟩)
  refine singular_gronwall (φ := fun t => ‖f t‖) hA.rate_pos hM0 h.cont.norm (fun _ _ => norm_nonneg _) (fun t ht => ?_) t₁ ht₁
  have hAf := hA.continuousOn_source h.cont
  have i1 := F.integrableOn_K (hAf.mono (Icc_subset_Icc_right ht.2))
  have i2 := F.integrableOn_K (hG.mono (Icc_subset_Icc_right ht.2))
  have e := h.eq t ht
  simp only [map_add] at e
  rw [integral_add i1 i2] at e
  have e2 : f t = (F.S (t - σ) (f σ) - ∫ s in Ioo σ t, F.K (t - s) (G s)) - ∫ s in Ioo σ t, F.K (t - s) (A s (f s)) := by
    rw [e]; abel
  rw [e2]
  refine (norm_sub_le _ _).trans (add_le_add (hM t ht) ?_)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  refine norm_integral_le_of_norm_le ?_ ?_
  · have hs := (integrableOn_sing ht.1 (F.C * a))
    refine Integrable.mono' (hs.mul_const B) ?_ ?_
    · exact hs.aestronglyMeasurable.mul ((h.cont.norm.mono fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩).aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h3 := Real.rpow_nonneg (show 0 ≤ t - s by linarith [hs.2]) (-(1 / 2))
      have h4 := hA.rate_pos
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (by positivity)
  · filter_upwards with s
    have h3 := F.K_rpow_nonneg (t - s)
    calc ‖F.K (t - s) (A s (f s))‖ ≤ F.C * (t - s) ^ (-(1 / 2) : ℝ) * (a * ‖f s‖) :=
          (F.K _).le_of_opNorm_le_of_le (F.K_norm _) ((A s).le_of_opNorm_le (hA.bound s) _)
      _ = _ := by ring

/-- The bound of a solution of the linearized equation. -/
theorem Good.bound_mild {σ τ : ℝ} {f : ℝ → H} (h : F.Mild (fun r => A r (f r)) σ τ f) :
    ∀ t ∈ Icc σ τ, ‖f t‖ ≤ 2 * ‖f σ‖ * Real.exp (vRate (F.C * a) * (t - σ)) := by
  refine hA.bound_source (G := fun _ => 0) (by simpa using h) continuousOn_const fun t ht => ?_
  simp only [map_zero, integral_zero, sub_zero]
  exact ((F.S _).le_of_opNorm_le (F.S_norm_one (sub_nonneg.2 ht.1)) _).trans (one_mul _).le

theorem Good.mild_unique {σ τ : ℝ} {f g : ℝ → H} (h : F.Mild (fun r => A r (f r)) σ τ f)
    (h' : F.Mild (fun r => A r (g r)) σ τ g) (h0 : f σ = g σ) : ∀ t ∈ Icc σ τ, f t = g t := by
  intro t ht
  have h1 := h.sub h' (hA.continuousOn_source h.cont) (hA.continuousOn_source h'.cont)
  simp only [← map_sub] at h1
  have h2 := hA.bound_mild (f := fun r => f r - g r) h1 t ht
  simp only [h0, sub_self, norm_zero, mul_zero, zero_mul] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

end Linear

end FreeSys

end NoFeller.Spectral
