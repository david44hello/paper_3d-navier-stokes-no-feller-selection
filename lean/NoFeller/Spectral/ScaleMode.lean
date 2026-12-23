-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Scale
import Mathlib

@[expose] public section

/-!
# The growing mode at viscosity one
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P σ s : ℝ} {U b : ℝ → E3 → E3}

theorem physTest_scale {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : ℝ → E3 → G} (hφ : IsPhysTest P φ) (hs : 0 < s) :
    IsPhysTest P fun τ x => φ τ (s⁻¹ • x) := by
  obtain ⟨r, hr⟩ := hφ.support
  refine ⟨hφ.smooth.comp (contDiff_fst.prodMk (contDiff_snd.const_smul s⁻¹)), fun τ => by simp only [hφ.periodic], s * r, fun τ y h => ?_⟩
  have h1 := hr τ _ h
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs] at h1

theorem measurePreserving_prod_smul (hs : s ≠ 0) : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧
    MeasurableEmbedding (fun x : ℝ × E3 => (x.1, s • x.2)) ∧
    Measure.map (fun x : ℝ × E3 => (x.1, s • x.2)) ((volume.restrict (Ioc 0 P)).prod volume) = K • (volume.restrict (Ioc 0 P)).prod (volume : Measure E3) := by
  refine ⟨ENNReal.ofReal (abs (s ^ Module.finrank ℝ E3)⁻¹), ?_, ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  · exact ((Homeomorph.refl ℝ).prodCongr (Homeomorph.smulOfNeZero s hs)).measurableEmbedding
  · have h1 := Measure.map_prod_map (volume.restrict (Ioc (0 : ℝ) P)) (volume : Measure E3) (f := id) (g := fun y : E3 => s • y) measurable_id
      (measurable_const_smul s)
    rw [Measure.map_id, Measure.map_addHaar_smul volume hs, Measure.prod_smul_right] at h1
    exact h1.symm

/-- The change of variables under the time integral. -/
theorem time_integral_scale (hs : s ≠ 0) {F G : ℝ → E3 → ℝ} (h : ∫ τ in Ioc 0 P, ∫ x, F τ x = 0) (e : ∀ τ y, G τ y = F τ (s • y)) :
    ∫ τ in Ioc 0 P, ∫ y, G τ y = 0 := by
  simp only [e, Measure.integral_comp_smul]
  rw [integral_smul, h, smul_zero]

/-- The mode at viscosity one. -/
theorem modeW_scale (hs : 0 < s) (h : IsEnergyMode (s ^ 2) P σ U b) : ModeW P σ (fun τ => sc s (U τ)) fun τ y => b τ (s • y) := by
  have hs' := hs.ne'
  obtain ⟨K, hK0, hK, hme, hmap⟩ := measurePreserving_prod_smul (P := P) hs'
  have hφ1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : E3 → G) (y v : E3),
      fderiv ℝ (fun x => φ (s⁻¹ • x)) (s • y) v = s⁻¹ • fderiv ℝ φ y v := fun φ y v => by
    have := fderiv_scale φ 1 s⁻¹ (s • y)
    simp only [one_smul, one_mul] at this
    rw [this, smul_smul, inv_mul_cancel₀ hs', one_smul]; rfl
  refine ⟨fun τ => by simp only [h.periodic], ?_, fun h0 => h.ne_zero ?_, fun g hg => ?_, fun φ hφ hdiv => ?_⟩
  · have h1 := hme.memLp_map_measure_iff (g := Function.uncurry b) (p := 2) (μ := (volume.restrict (Ioc 0 P)).prod (volume : Measure E3))
    refine h1.1 ?_
    rw [hmap]; exact h.square_integrable.smul_measure hK
  · have h1 := (hme.ae_map_iff (p := fun x : ℝ × E3 => b x.1 x.2 = 0) (μ := (volume.restrict (Ioc 0 P)).prod (volume : Measure E3))).2 h0
    rwa [hmap, Measure.ae_ennreal_smul_measure_iff hK0] at h1
  · have h1 := h.div_free _ (physTest_scale hg hs)
    have h2 : ∫ τ in Ioc 0 P, ∫ y, s⁻¹ • fderiv ℝ (g τ) y (b τ (s • y)) = 0 := time_integral_scale hs' h1 fun τ y => (hφ1 _ _ _).symm
    simp only [smul_eq_mul, integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hs')
  · have hdiv' : ∀ τ y, div3 (fun x => φ τ (s⁻¹ • x)) y = 0 := fun τ y => by
      have h4 := div3_scale (φ τ) 1 s⁻¹ y
      simp only [one_smul] at h4
      rw [h4, hdiv, mul_zero]
    refine time_integral_scale hs' (h.equation _ (physTest_scale hφ hs) hdiv') fun τ y => ?_
    have a1 : s ^ 2 • lap3 (fun x => φ τ (s⁻¹ • x)) (s • y) = (1 : ℝ) • lap3 (φ τ) y := by
      have := lap3_scale (φ τ) 1 s⁻¹ (s • y)
      simp only [one_smul, one_mul] at this
      rw [this, smul_smul, smul_smul, inv_mul_cancel₀ hs', one_smul]
      congr 1; field_simp
    have a2 : fderiv ℝ (fun x => φ τ (s⁻¹ • x)) (s • y) (s • y) = fderiv ℝ (φ τ) y y := by
      rw [hφ1, map_smul, smul_smul, inv_mul_cancel₀ hs', one_smul]
    have a3 : ∀ v, fderiv ℝ (fun x => φ τ (s⁻¹ • x)) (s • y) v = fderiv ℝ (φ τ) y (s⁻¹ • v) := fun v => by rw [hφ1, map_smul]
    have a4 : inner ℝ (U τ (s • y)) (fderiv ℝ (fun x => φ τ (s⁻¹ • x)) (s • y) (b τ (s • y))) =
        inner ℝ (sc s (U τ) y) (fderiv ℝ (φ τ) y (b τ (s • y))) := by
      rw [hφ1, real_inner_smul_right]; unfold sc; rw [real_inner_smul_left]
    simp only [a1, a2, a4]
    rw [a3 (U τ (s • y)), smul_smul, inv_mul_cancel₀ hs']
    simp only [one_smul]; rfl

end NoFeller.Spectral
