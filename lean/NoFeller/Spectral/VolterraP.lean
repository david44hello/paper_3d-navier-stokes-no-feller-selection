-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Volterra
import Mathlib

@[expose] public section

/-!
# Volterra equations with a parameter in a compact space

The parameter ranges over a compact space `X` and is part of the function space, so the solution depends on the
parameter and on time continuously at once.
-/

namespace NoFeller.Spectral

open MeasureTheory Set Filter
open scoped Topology

section
variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tendsto_clm_apply {ι E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {l : Filter ι} {f : ι → E₁ →L[ℝ] E₂} {g : ι → E₁} {f₀ : E₁ →L[ℝ] E₂} {g₀ : E₁}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) : Tendsto (fun j => f j (g j)) l (𝓝 (f₀ g₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E₁) (F := E₂)).continuous.tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)

/-- The region on which the kernel is continuous. -/
def tri (X : Type*) : Set (X × ℝ × ℝ) := {q | 0 ≤ q.2.2 ∧ q.2.2 < q.2.1 ∧ q.2.1 ≤ 1}

/-- A singular integral depends continuously on the parameter and on time. -/
theorem continuousOn_sing_integral [FirstCountableTopology X] {Z : X → ℝ → ℝ → E} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo 0 1))
    (hk : ∀ p t s, 0 ≤ s → s < t → t ≤ 1 → ‖Z p t s‖ ≤ φ (t - s))
    (hc : ContinuousOn (fun q : X × ℝ × ℝ => Z q.1 q.2.1 q.2.2) (tri X)) :
    ContinuousOn (fun q : X × ℝ => ∫ s in Ioo 0 q.2, Z q.1 q.2 s) (univ ×ˢ Icc 0 1) := by
  classical
  -- the integral over a fixed interval
  set G : X × ℝ → ℝ → E := fun q h => if h < q.2 then Z q.1 q.2 (q.2 - h) else 0 with hG
  have e : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (X × ℝ)), ∫ s in Ioo 0 q.2, Z q.1 q.2 s = ∫ h in Ioo (0 : ℝ) 1, G q h := by
    rintro ⟨p, t⟩ ⟨-, ht⟩
    simp only at ht ⊢
    rw [setIntegral_reflect ht.1, sub_zero]
    have h1 : ∀ h ∈ Ioo (0 : ℝ) 1, G (p, t) h = (Ioo 0 t).indicator (fun h => Z p t (t - h)) h := by
      intro h hh
      by_cases hht : h < t
      · rw [indicator_of_mem (show h ∈ Ioo 0 t from ⟨hh.1, hht⟩)]; exact ite_eq_left hht
      · rw [indicator_of_notMem fun h2 => hht h2.2]; exact ite_eq_right hht
    rw [setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioo_right ht.2)]
  refine ContinuousOn.congr ?_ e
  rintro ⟨p₀, t₀⟩ ⟨-, ht₀⟩
  simp only at ht₀
  have hcs : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (X × ℝ)), ContinuousOn (fun h => Z q.1 q.2 (q.2 - h)) (Ioo 0 q.2) := by
    rintro ⟨p, t⟩ ⟨-, ht⟩
    refine hc.comp (f := fun h : ℝ => (p, t, t - h)) (by fun_prop) ?_
    intro h hh; exact ⟨sub_nonneg.2 hh.2.le, by simpa using hh.1, ht.2⟩
  refine tendsto_integral_filter_of_dominated_convergence φ ?_ ?_ hφ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have h1 : AEStronglyMeasurable ((Ioo 0 q.2).indicator (fun h => Z q.1 q.2 (q.2 - h))) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 ((hcs q hq).aestronglyMeasurable measurableSet_Ioo)
    refine h1.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    by_cases hht : h < q.2
    · rw [indicator_of_mem (show h ∈ Ioo 0 q.2 from ⟨hh.1, hht⟩)]; exact (ite_eq_left hht).symm
    · rw [indicator_of_notMem fun h2 => hht h2.2]; exact (ite_eq_right hht).symm
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := hq.2
    by_cases hht : h < q.2
    · have e1 : G q h = Z q.1 q.2 (q.2 - h) := ite_eq_left hht
      rw [e1]
      have h2 := hk q.1 q.2 (q.2 - h) (by linarith) (by linarith [hh.1]) hq2.2
      rwa [sub_sub_cancel] at h2
    · have e1 : G q h = 0 := ite_eq_right hht
      have := hk q.1 1 (1 - h) (by linarith [hh.2]) (by linarith [hh.1]) le_rfl
      rw [sub_sub_cancel] at this
      rw [e1, norm_zero]; exact (norm_nonneg _).trans this
  · have hne : ∀ᵐ h ∂(volume.restrict (Ioo (0 : ℝ) 1)), h ≠ t₀ :=
      ae_restrict_of_ae (Measure.ae_ne volume t₀)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with h hh hne
    have hsnd : Tendsto (fun q : X × ℝ => q.2) (𝓝[univ ×ˢ Icc 0 1] (p₀, t₀)) (𝓝 t₀) :=
      (continuous_snd.tendsto (p₀, t₀)).mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : G (p₀, t₀) h = Z p₀ t₀ (t₀ - h) := ite_eq_left hlt
      rw [h1]
      have hev : ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 1] (p₀, t₀), h < q.2 := hsnd.eventually_const_lt hlt
      refine Tendsto.congr' (f₁ := fun q : X × ℝ => Z q.1 q.2 (q.2 - h)) ?_ ?_
      · filter_upwards [hev] with q hq
        exact (ite_eq_left hq).symm
      · have h3 := hc (p₀, t₀, t₀ - h) ⟨sub_nonneg.2 hlt.le, by simpa using hh.1, ht₀.2⟩
        refine h3.tendsto.comp (f := fun q : X × ℝ => (q.1, q.2, q.2 - h)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact ((by fun_prop : Continuous fun q : X × ℝ => (q.1, q.2, q.2 - h)).tendsto (p₀, t₀)).mono_left nhdsWithin_le_nhds
        · filter_upwards [hev, self_mem_nhdsWithin] with q hq hq2
          exact ⟨sub_nonneg.2 hq.le, by simpa using hh.1, hq2.2.2⟩
    · have h1 : G (p₀, t₀) h = 0 := ite_eq_right (not_lt.2 hgt.le)
      rw [h1]
      refine Tendsto.congr' (f₁ := fun _ : X × ℝ => (0 : E)) ?_ tendsto_const_nhds
      filter_upwards [hsnd.eventually_lt_const hgt] with q hq
      exact (ite_eq_right (not_lt.2 hq.le)).symm

/-- The Volterra integral depends continuously on the parameter and on time. -/
theorem continuousOn_volterra [FirstCountableTopology X] {k : X → ℝ → ℝ → E →L[ℝ] E} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo 0 1))
    (hk : ∀ p t s, 0 ≤ s → s < t → t ≤ 1 → ‖k p t s‖ ≤ φ (t - s))
    (hc : ContinuousOn (fun q : X × ℝ × ℝ => k q.1 q.2.1 q.2.2) (tri X))
    {y : X → ℝ → E} (hy : ContinuousOn (fun q : X × ℝ => y q.1 q.2) (univ ×ˢ Icc 0 1)) {M : ℝ}
    (hM : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ‖y p t‖ ≤ M) :
    ContinuousOn (fun q : X × ℝ => ∫ s in Ioo 0 q.2, k q.1 q.2 s (y q.1 s)) (univ ×ˢ Icc 0 1) := by
  refine continuousOn_sing_integral (Z := fun p t s => k p t s (y p s)) (φ := fun h => φ h * M) (hφ.mul_const M)
    (fun p t s h1 h2 h3 => ?_) ?_
  · have h4 := hk p t s h1 h2 h3
    exact ((k p t s).le_opNorm _).trans
      (mul_le_mul h4 (hM p s ⟨h1, h2.le.trans h3⟩) (norm_nonneg _) ((norm_nonneg _).trans h4))
  · refine ContinuousOn.clm_apply hc (hy.comp (f := fun q : X × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop) ?_)
    rintro ⟨p, t, s⟩ ⟨h1, h2, h3⟩
    exact ⟨mem_univ _, h1, h2.le.trans h3⟩

/-- The Volterra equation with a kernel of small integral. -/
theorem volterra_small [FirstCountableTopology X] [CompactSpace X] [CompleteSpace E] {k : X → ℝ → ℝ → E →L[ℝ] E} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo 0 1)) (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ∫ h in Ioo 0 t, φ h ≤ 1 / 2)
    (hk : ∀ p t s, 0 ≤ s → s < t → t ≤ 1 → ‖k p t s‖ ≤ φ (t - s))
    (hc : ContinuousOn (fun q : X × ℝ × ℝ => k q.1 q.2.1 q.2.2) (tri X))
    {g : X → ℝ → E} (hg : ContinuousOn (fun q : X × ℝ => g q.1 q.2) (univ ×ˢ Icc 0 1)) :
    ∃ w : X → ℝ → E, ContinuousOn (fun q : X × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 1) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, w p t = g p t + ∫ s in Ioo 0 t, k p t s (w p s) := by
  classical
  -- extension of functions on the compact space
  set ext : C(X × Icc (0 : ℝ) 1, E) → X → ℝ → E := fun y p t => y (p, projIcc 0 1 zero_le_one t) with hext
  have hextc : ∀ y, Continuous fun q : X × ℝ => ext y q.1 q.2 := fun y =>
    y.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hextn : ∀ y p t, ‖ext y p t‖ ≤ ‖y‖ := fun y p t => y.norm_coe_le_norm _
  have hstep : ∀ y, Continuous fun q : X × Icc (0 : ℝ) 1 => g q.1 q.2 + ∫ s in Ioo (0 : ℝ) q.2, k q.1 q.2 s (ext y q.1 s) := by
    intro y
    have h1 := hg.add (continuousOn_volterra hφ hk hc (hextc y).continuousOn fun p t _ => hextn y p t)
    exact h1.comp_continuous (f := fun q : X × Icc (0 : ℝ) 1 => (q.1, (q.2 : ℝ))) (by fun_prop) fun q => ⟨mem_univ _, q.2.2⟩
  set Φ : C(X × Icc (0 : ℝ) 1, E) → C(X × Icc (0 : ℝ) 1, E) := fun y => ⟨_, hstep y⟩ with hΦ
  have hcurve : ∀ y p, ∀ t ∈ Icc (0 : ℝ) 1, IntegrableOn (fun s => k p t s (ext y p s)) (Ioo 0 t) := by
    intro y p t ht
    have hb : IntegrableOn (fun s => φ (t - s) * ‖y‖) (Ioo 0 t) := by
      refine Integrable.mul_const ?_ _
      change IntegrableOn _ _ volume
      rw [integrableOn_reflect]
      simp only [sub_sub_cancel, sub_zero]
      exact hφ.mono_set (Ioo_subset_Ioo_right ht.2)
    refine Integrable.mono' hb ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.clm_apply ?_ ?_) measurableSet_Ioo
      · refine hc.comp (f := fun s : ℝ => (p, t, s)) (by fun_prop) fun s hs => ⟨hs.1.le, hs.2, ht.2⟩
      · exact ((hextc y).comp (by fun_prop : Continuous fun s : ℝ => (p, s))).continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h2 := hk p t s hs.1.le hs.2 ht.2
      exact ((k p t s).le_opNorm _).trans (mul_le_mul h2 (hextn y p s) (norm_nonneg _) ((norm_nonneg _).trans h2))
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    rintro ⟨p, ⟨t, ht⟩⟩
    have e1 : Φ y₁ (p, ⟨t, ht⟩) - Φ y₂ (p, ⟨t, ht⟩) = ∫ s in Ioo 0 t, k p t s (ext y₁ p s - ext y₂ p s) := by
      change (g p t + ∫ s in Ioo 0 t, k p t s (ext y₁ p s)) - (g p t + ∫ s in Ioo 0 t, k p t s (ext y₂ p s)) = _
      rw [add_sub_add_left_eq_sub, ← integral_sub (hcurve y₁ p t ht) (hcurve y₂ p t ht)]
      simp only [map_sub]
    rw [dist_eq_norm, e1]
    have hb : IntegrableOn (fun s => φ (t - s) * dist y₁ y₂) (Ioo 0 t) := by
      refine Integrable.mul_const ?_ _
      change IntegrableOn _ _ volume
      rw [integrableOn_reflect]
      simp only [sub_sub_cancel, sub_zero]
      exact hφ.mono_set (Ioo_subset_Ioo_right ht.2)
    refine (norm_integral_le_of_norm_le hb ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h2 := hk p t s hs.1.le hs.2 ht.2
      refine ((k p t s).le_opNorm _).trans (mul_le_mul h2 ?_ (norm_nonneg _) ((norm_nonneg _).trans h2))
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _
    · rw [integral_mul_const, setIntegral_reflect ht.1 (fun s => φ (t - s))]
      simp only [sub_sub_cancel, sub_zero]
      exact mul_le_mul_of_nonneg_right ((hφs t ht).trans (by norm_num)) dist_nonneg
  obtain ⟨w, hw, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨ext w, (hextc w).continuousOn, fun p t ht => ?_⟩
  have h1 := congrArg (fun y : C(X × Icc (0 : ℝ) 1, E) => y (p, ⟨t, ht⟩)) hw.symm
  have h2 : ext w p t = w (p, ⟨t, ht⟩) := by simp only [hext]; rw [projIcc_of_mem zero_le_one ht]
  rw [h2]; exact h1

/-- The Volterra equation with a kernel of size `C h^{-1/2}`. -/
theorem volterra_param [FirstCountableTopology X] [CompactSpace X] [CompleteSpace E] {k : X → ℝ → ℝ → E →L[ℝ] E} {C : ℝ}
    (hC : 0 < C) (hk : ∀ p t s, 0 ≤ s → s < t → t ≤ 1 → ‖k p t s‖ ≤ C * (t - s) ^ (-(1 / 2) : ℝ))
    (hc : ContinuousOn (fun q : X × ℝ × ℝ => k q.1 q.2.1 q.2.2) (tri X))
    {g : X → ℝ → E} (hg : ContinuousOn (fun q : X × ℝ => g q.1 q.2) (univ ×ˢ Icc 0 1)) :
    ∃ w : X → ℝ → E, ContinuousOn (fun q : X × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 1) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, w p t = g p t + ∫ s in Ioo 0 t, k p t s (w p s) := by
  set L := vRate C with hL
  obtain ⟨w, hw1, hw2⟩ := volterra_small (k := fun p t s => Real.exp (-(L * (t - s))) • k p t s)
    (φ := fun h => C * (Real.exp (-(L * h)) * h ^ (-(1 / 2) : ℝ)))
    (g := fun p t => Real.exp (-(L * t)) • g p t)
    ((integrableOn_weight hC).mono_set fun h hh => hh.1) (fun t _ => setIntegral_weight_le hC fun h hh => hh.1)
    (fun p t s h1 h2 h3 => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ Real.exp (-(L * (t - s))) * (C * (t - s) ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hk p t s h1 h2 h3) (Real.exp_pos _).le
        _ = _ := by ring)
    ((by fun_prop : Continuous fun q : X × ℝ × ℝ => Real.exp (-(L * (q.2.1 - q.2.2)))).continuousOn.smul hc)
    ((by fun_prop : Continuous fun q : X × ℝ => Real.exp (-(L * q.2))).continuousOn.smul hg)
  refine ⟨fun p t => Real.exp (L * t) • w p t,
    (by fun_prop : Continuous fun q : X × ℝ => Real.exp (L * q.2)).continuousOn.smul hw1, fun p t ht => ?_⟩
  have h1 : ∀ x : E, Real.exp (L * t) • Real.exp (-(L * t)) • x = x := fun x => by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  change Real.exp (L * t) • w p t = _
  rw [hw2 p t ht, smul_add, h1, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  simp only [smul_apply, map_smul]
  rw [smul_smul, ← Real.exp_add]
  congr 2; ring

end

end NoFeller.Spectral
