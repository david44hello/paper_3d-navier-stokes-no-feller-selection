-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Mild
import Mathlib

@[expose] public section

/-!
# The Duhamel integral of a continuous source is continuous
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence.HeatDrift
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (F : FreeSys H T)

theorem continuousOn_duhamel {G : ℝ → T} {σ τ : ℝ} (hστ : σ ≤ τ) (hG : ContinuousOn G (Icc σ τ)) :
    ContinuousOn (fun t => ∫ s in Ioo σ t, F.K (t - s) (G s)) (Icc σ τ) := by
  rcases hστ.eq_or_lt with rfl | hlt
  · rw [Icc_self]; exact continuousOn_singleton _ _
  set L := τ - σ with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ ⟨le_rfl, hστ⟩)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, σ + L * s ∈ Icc σ τ := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  set Z : Unit → ℝ → ℝ → H := fun _ t s => L • F.K (L * (t - s)) (G (σ + L * s)) with hZ
  have hsing : IntegrableOn (fun h : ℝ => (L * (F.C * L ^ (-(1 / 2) : ℝ) * M)) * h ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have h1 := (integrableOn_reflect (a := 0) (t := 1)).1 (integrableOn_sing zero_le_one (L * (F.C * L ^ (-(1 / 2) : ℝ) * M)))
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hc := continuousOn_sing_integral (X := Unit) (Z := Z) hsing (fun _ t s h1 h2 h3 => by
      have hts : 0 < t - s := sub_pos.2 h2
      simp only [hZ]
      rw [norm_smul, Real.norm_of_nonneg hL0.le, mul_assoc L]
      refine mul_le_mul_of_nonneg_left ?_ hL0.le
      calc ‖F.K (L * (t - s)) (G (σ + L * s))‖ ≤ F.C * (L * (t - s)) ^ (-(1 / 2) : ℝ) * M :=
            (F.K _).le_of_opNorm_le_of_le (F.K_norm _) (hM _ (hmem s ⟨h1, h2.le.trans h3⟩))
        _ = _ := by rw [Real.mul_rpow hL0.le hts.le]; ring) (by
      rintro ⟨u, t, s⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      refine Tendsto.const_smul (F.tendsto_K_apply ?_ (mul_pos hL0 (sub_pos.2 h2)) ?_) L
      · have h4 : ContinuousOn (fun q : Unit × ℝ × ℝ => G (σ + L * q.2.2)) (tri Unit) :=
          hG.comp (f := fun q : Unit × ℝ × ℝ => σ + L * q.2.2) (by fun_prop) fun q hq => hmem _ ⟨hq.1, hq.2.1.le.trans hq.2.2⟩
        exact h4 (u, t, s) ⟨h1, h2, h3⟩
      · exact ((by fun_prop : Continuous fun q : Unit × ℝ × ℝ => L * (q.2.1 - q.2.2)).tendsto (u, t, s)).mono_left nhdsWithin_le_nhds)
  have h1 : ContinuousOn (fun t => ∫ s in Ioo 0 ((t - σ) / L), Z () ((t - σ) / L) s) (Icc σ τ) :=
    hc.comp (f := fun t : ℝ => ((), (t - σ) / L)) (by fun_prop) fun t ht =>
      ⟨mem_univ _, div_nonneg (sub_nonneg.2 ht.1) hL0.le, (div_le_one hL0).2 (by linarith [ht.2])⟩
  refine h1.congr fun t ht => ?_
  have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (t - σ) / L) (fun s => F.K (t - s) (G s)) L σ
  have e1 : σ + L * ((t - σ) / L) = t := by field_simp; ring
  have h3 : 0 ≤ (t - σ) / L := div_nonneg (sub_nonneg.2 ht.1) hL0.le
  rw [e1, mul_zero, add_zero, intervalIntegral.integral_of_le h3, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← integral_smul] at h2
  rw [← h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  simp only [hZ]
  have e2 : t - (σ + L * s) = L * ((t - σ) / L - s) := by field_simp; ring
  rw [e2]

theorem exists_mild {G : ℝ → T} {σ τ : ℝ} (hστ : σ ≤ τ) (hG : ContinuousOn G (Icc σ τ)) (x : H) :
    ∃ f, F.Mild G σ τ f ∧ f σ = x := by
  have h0 : F.S (σ - σ) x - ∫ s in Ioo σ σ, F.K (σ - s) (G s) = x := by rw [sub_self, F.S_zero, Ioo_self]; simp
  refine ⟨fun t => F.S (t - σ) x - ∫ s in Ioo σ t, F.K (t - s) (G s), ⟨?_, fun t _ => by simp only [h0]⟩, h0⟩
  refine ContinuousOn.sub ?_ (F.continuousOn_duhamel hστ hG)
  exact (F.S_cont x).comp (f := fun t : ℝ => t - σ) (by fun_prop) fun t ht => sub_nonneg.2 ht.1

end FreeSys

end NoFeller.Spectral
