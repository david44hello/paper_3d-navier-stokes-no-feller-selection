-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.AtTime
public import NoFeller.Defs.Ray

@[expose] public section

/-!
# One radius: the fields of `BackgroundRay` that follow from the weak equation alone
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

theorem vec_sum (v : E3) : ∑ k, v k • ue k = v := by
  ext i
  simp only [Fin.sum_univ_three, ue]
  fin_cases i <;> simp

/-- The equation of a smooth weak solution at one time, tested with a solenoidal test. -/
theorem SimWeak.at_time_vec {nu per MM : ℝ} (hP : 0 < per) {Us : ℝ → E3 → E3}
    (hs : ContDiff ℝ ∞ (Function.uncurry Us)) (h : SimWeak nu per MM fun i t y => Us t y i) (tau : ℝ) {phi : E3 → E3}
    (hp : Dom.space.IsSolTest phi) :
    ∫ y, inner ℝ (deriv (fun r => Us r y) tau - nu • lap3 (Us tau) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (Us tau) y y + Us tau y)) (phi y)
      = ∫ y, inner ℝ (Us tau y) (fderiv ℝ phi y (Us tau y)) := by
  have hps : ContDiff ℝ ∞ phi := hp.1.smooth
  have hc : ∀ i : Fin 3, Cc fun y => phi y i := fun i =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hps, (hp.1.support rfl).comp_left (g := fun v : E3 => v i) rfl⟩
  have hf : ∀ (i : Fin 3) (y v : E3), fderiv ℝ (fun y => phi y i) y v = fderiv ℝ phi y v i := fun i y v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y ((hps.differentiable (by simp)) y).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun y => phi y i) y = (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).comp (fderiv ℝ phi y) := h1
    rw [h2]; rfl
  have hcs : ∀ i, ContDiff ℝ ∞ (Function.uncurry fun t y => Us t y i) := fun i => contDiff_cmp3 hs i
  have h1 := h.at_time hP hcs hc (fun x => by
    simp only [hf]
    exact hp.2 x) tau
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (h1.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · simp only
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := bridge_dt hs tau y i
    have e2 := bridge_lap hs tau y i
    have e3 := bridge_dx hs tau y y i
    have e4 : (Function.uncurry fun t y => Us t y i) = cmp3 Us i := rfl
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e1, e2, e3, e4, Fwd]
    simp only [cmp3]
    ring
  · simp only [hf]
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : fderiv ℝ phi y (Us tau y) j = ∑ k, Us tau y k * fderiv ℝ phi y (ue k) j := by
      conv_lhs => rw [show Us tau y = ∑ k, Us tau y k • ue k from (vec_sum (Us tau y)).symm]
      simp [map_sum, map_smul, Finset.sum_apply]
    rw [e1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **One radius.** The bounds depend on the viscosity and on the bound of the field only. -/
theorem one_radius {nu MM : ℝ} (hn : 0 < nu) (hM : 0 ≤ MM) : ∃ CC : ℕ → ℝ, ∀ per, 0 < per → per ≤ 1 →
    ∀ UU, SimWeak nu per MM UU → ∃ Us : ℝ → E3 → E3, ContDiff ℝ ∞ (Function.uncurry Us) ∧
      (∀ tau, Us (tau + per) = Us tau) ∧
      (∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), ∀ i, Us p.1 p.2 i = UU i p.1 p.2) ∧
      (∀ k tau y, ‖iteratedFDeriv ℝ k (Us tau) y‖ ≤ CC k) ∧
      SimWeak nu per (CC 0) (fun i t y => Us t y i) ∧
      (∀ tau y, div3 (Us tau) y = 0) ∧
      (∀ tau phi, Dom.space.IsSolTest phi →
        ∫ y, inner ℝ (deriv (fun r => Us r y) tau - nu • lap3 (Us tau) y
            - (2⁻¹ : ℝ) • (fderiv ℝ (Us tau) y y + Us tau y)) (phi y)
          = ∫ y, inner ℝ (Us tau y) (fderiv ℝ phi y (Us tau y))) ∧
      ∀ r > 0, ∃ L, ∀ tau y, L ≤ ‖y‖ → ‖Us tau y‖ ≤ r := by
  obtain ⟨CC, h⟩ := exists_upgrade (nu := nu) (MM := MM) hn hM
  refine ⟨CC, fun per hP hP1 UU hU => ?_⟩
  obtain ⟨Us, s1, s2, s3, s4, vv, M1, s5, s6, s7, s8⟩ := h per hP hP1 UU hU
  have hcs : ∀ i, ContDiff ℝ ∞ (Function.uncurry fun t y => Us t y i) := fun i => contDiff_cmp3 s1 i
  have hw : SimWeak nu per (CC 0) (fun i t y => Us t y i) := hU.congr_ae (fun i => (hcs i).continuous.measurable)
    (fun i t y => by simp only [s2 t]) (fun i t y => by
      have := s4 0 t y
      rw [norm_iteratedFDeriv_zero] at this
      exact (PiLp.norm_apply_le (Us t y) i).trans this) s3
  refine ⟨Us, s1, s2, s3, s4, hw, fun tau y => ?_, fun tau phi hp => hw.at_time_vec hP s1 tau hp, fun r hr => ?_⟩
  · rw [bridge_div s1]
    exact hw.div_zero hP hcs (tau, y)
  · exact vanish_sim hn hP hP1 s2 (fun ep hep => vanish_of_mild (hU.physWeak hn hP) s5 s6 s7 hep) s8 hr

end NoFeller.Ray
