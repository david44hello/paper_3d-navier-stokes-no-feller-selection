-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Flux

@[expose] public section

/-!
# The energy flux at one time: bounds in terms of the energy
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {χ : E3 → ℝ} {c : ℝ≥0}

/-! ### Weights -/

theorem bddWeight_bounds (h : D.IsBddWeight χ) : ∃ c : ℝ≥0, Wt χ c ∧ WD χ c := by
  obtain ⟨C0, hC0⟩ := h.bounded 0
  obtain ⟨C1, hC1⟩ := h.bounded 1
  obtain ⟨C2, hC2⟩ := h.bounded 2
  have p0 : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  have p1 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have p2 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hs : ContDiff ℝ ∞ χ := h.smooth
  refine ⟨⟨C0 + C1 + 3 * C2, by positivity⟩, ⟨hs.continuous, h.nonneg, fun x => ?_⟩, ⟨hs, fun x => ?_, fun x => ?_⟩⟩
  · have := hC0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (h.nonneg x)] at this
    change χ x ≤ C0 + C1 + 3 * C2
    linarith
  · have := hC1 x
    rw [← norm_fderiv_iteratedFDeriv, ] at this
    have h1 : ‖fderiv ℝ χ x‖ = ‖iteratedFDeriv ℝ 1 χ x‖ := by
      rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ χ x‖ ≤ C0 + C1 + 3 * C2
    rw [h1]
    linarith [hC1 x]
  · have h1 : ∀ i : Fin 3, |fderiv ℝ (fun z => fderiv ℝ χ z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)| ≤ C2 := fun i => by
      have h2 : fderiv ℝ (fun z => fderiv ℝ χ z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
          = iteratedFDeriv ℝ 2 χ x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
        rw [iteratedFDeriv_two_apply]
        have h3 : DifferentiableAt ℝ (fderiv ℝ χ) x :=
          ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
        rw [fderiv_clm_apply h3 (differentiableAt_const _)]
        simp
      rw [h2, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 χ x).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two]
      simpa using hC2 x
    unfold lapS
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    change ∑ _i : Fin 3, C2 ≤ C0 + C1 + 3 * C2
    simp
    linarith

/-! ### The flux functionals -/

theorem fluxOn₂_eq (χ : E3 → ℝ) (u b : D.H) (p : E3 → ℝ) : D.fluxOn₂ χ u b p = ∫ x, fxI χ u.1 b.1 p x ∂D.vol := rfl

theorem fluxOn_eq (χ : E3 → ℝ) (u : D.H) (p : E3 → ℝ) : D.fluxOn χ u p = ∫ x, fxI χ u.1 u.1 p x ∂D.vol := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fxI]
  rw [← add_smul, map_smul, smul_eq_mul]

theorem fxI_congr {u b : D.L2} {p : E3 → ℝ} {P : S2 D} (h : p =ᵐ[D.vol] P) :
    ∫ x, fxI χ u b p x ∂D.vol = ∫ x, fxI χ u b P x ∂D.vol := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [fxI, hx]

theorem fxI_integrable (h : WD χ c) {u b : D.H} (hu : D.dissip u < ⊤) (P : S2 D) :
    Integrable (fxI χ u.1 b.1 P) D.vol := by
  refine ⟨fxI_aesm h u.1 b.1 P, (flux_le h u.1 b.1 P).trans_lt ?_⟩
  have := h4_lt hu
  refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top this (by simp), ENNReal.mul_lt_top (by simp) (by simp)⟩⟩)

theorem enorm_coe (u : D.H) : ‖u.1‖ₑ = ‖u‖ₑ := rfl

/-- **The size of the flux in terms of the energy.** -/
theorem fluxOn₂_le (D : Dom) : ∃ C : ℝ≥0, ∀ {χ : E3 → ℝ} {c : ℝ≥0}, WD χ c → ∀ {u b : D.H} {p : E3 → ℝ},
    ‖b‖ₑ ≤ ‖u‖ₑ → D.dissip b ≤ D.dissip u → D.dissip u < ⊤ → D.IsPressure₂ u b p →
    ‖D.fluxOn₂ χ u b p‖ₑ ≤ c * (C * (‖u‖ₑ ^ 2 + ‖u‖ₑ * (q1 D u + ‖u‖ₑ ^ 2))) := by
  obtain ⟨K, hK⟩ := h4_le D 1 one_pos
  refine ⟨19 * (1 + K), fun {χ c} h {u b p} hbu hdb hu hp => ?_⟩
  have hb := hdb.trans_lt hu
  have hq : q1 D b ≤ q1 D u := by unfold q1; gcongr
  have h1 : h4 D u.1 ≤ q1 D u + K * ‖u‖ₑ ^ 2 := by simpa using hK u
  have h2 : h4 D b.1 ≤ q1 D u + K * ‖u‖ₑ ^ 2 := by
    have := hK b
    rw [ENNReal.coe_one, one_mul] at this
    exact this.trans (by gcongr)
  rw [fluxOn₂_eq, fxI_congr (press_eq hu hb hp)]
  refine (enorm_integral_le_lintegral_enorm _).trans ((flux_le h u.1 b.1 _).trans ?_)
  gcongr
  rw [enorm_coe, enorm_coe]
  have h3 := press_le hu hb
  calc ‖u‖ₑ ^ 2 + (h4 D u.1 * ‖b‖ₑ + ‖pressD D (tens u.1 b.1)‖ₑ * ‖u‖ₑ)
      ≤ ‖u‖ₑ ^ 2 + ((q1 D u + K * ‖u‖ₑ ^ 2) * ‖u‖ₑ
        + (9 * ((q1 D u + K * ‖u‖ₑ ^ 2) + (q1 D u + K * ‖u‖ₑ ^ 2))) * ‖u‖ₑ) := by
        refine add_le_add le_rfl (add_le_add ?_ ?_)
        · gcongr
        · gcongr; exact h3.trans (by gcongr)
    _ = ‖u‖ₑ ^ 2 + 19 * (‖u‖ₑ * (q1 D u + K * ‖u‖ₑ ^ 2)) := by ring
    _ ≤ 19 * (1 + K) * ‖u‖ₑ ^ 2 + 19 * (‖u‖ₑ * ((1 + K) * (q1 D u + ‖u‖ₑ ^ 2))) := by
        refine add_le_add ?_ ?_
        · refine le_mul_of_one_le_left zero_le' ?_
          calc (1 : ℝ≥0∞) ≤ 19 * 1 := by norm_num
            _ ≤ 19 * (1 + K) := by gcongr; exact le_self_add
        · gcongr
          calc q1 D u + K * ‖u‖ₑ ^ 2 ≤ (q1 D u + K * ‖u‖ₑ ^ 2) + (K * q1 D u + ‖u‖ₑ ^ 2) := le_self_add
            _ = _ := by ring
    _ = _ := by push_cast; ring

/-- **The difference of the fluxes is small when the fields are close.** -/
theorem flux_close (D : Dom) (M : ℝ≥0) : ∃ C : ℝ≥0, ∀ t : ℝ≥0, 0 < t → ∃ K : ℝ≥0, ∀ {χ : E3 → ℝ} {c : ℝ≥0},
    WD χ c → ∀ {u b w : D.H} {p π : E3 → ℝ}, ‖u‖ₑ ≤ M → ‖b‖ₑ ≤ M → ‖w‖ₑ ≤ M → D.dissip u < ⊤ →
    D.dissip b < ⊤ → D.dissip w < ⊤ → D.IsPressure₂ u b p → D.IsPressure w π →
    ‖D.fluxOn₂ χ u b p - D.fluxOn χ w π‖ₑ ≤ c * (t * (C * (1 + (q1 D u + q1 D b + q1 D w)))
      + K * (‖u - w‖ₑ + ‖b - w‖ₑ)) := by
  obtain ⟨K₁, hK₁⟩ := h4_le D 1 one_pos
  refine ⟨100 * (1 + M) * (1 + K₁ * M ^ 2), fun t ht => ?_⟩
  obtain ⟨Kt, hKt⟩ := h4_le D t ht
  obtain ⟨Ks, hKs⟩ := h4_le D (t * t) (mul_pos ht ht)
  refine ⟨2 * M + 25 * (Kt * M ^ 2) + 18 * M * (t⁻¹ * (Ks * M)), ?_⟩
  intro χ c h u b w p π hu hb hw du db dw hp hπ
  have e1 := press_eq du db hp
  have e2 := press_eq dw dw (isPressure_iff.1 hπ)
  set P := pressD D (tens u.1 b.1)
  set Q := pressD D (tens w.1 w.1)
  rw [fluxOn₂_eq, fluxOn_eq, fxI_congr e1, fxI_congr e2,
    ← integral_sub (fxI_integrable h du P) (fxI_integrable h dw Q)]
  refine (enorm_integral_le_lintegral_enorm _).trans ((flux_sub_le h u.1 b.1 w.1 P Q).trans ?_)
  refine mul_le_mul_right ?_ _
  -- abbreviations
  have n1 : ‖u.1 - w.1‖ₑ = ‖u - w‖ₑ := rfl
  have n2 : ‖b.1 - w.1‖ₑ = ‖b - w‖ₑ := rfl
  rw [n1, n2, enorm_coe, enorm_coe]
  set d := ‖u - w‖ₑ
  set d' := ‖b - w‖ₑ
  have hd : d ≤ 2 * M := (enorm_sub_le).trans (by rw [two_mul]; exact add_le_add hu hw)
  have hd' : d' ≤ 2 * M := (enorm_sub_le).trans (by rw [two_mul]; exact add_le_add hb hw)
  have sq_le : ∀ {x : ℝ≥0∞}, x ≤ M → x ^ 2 ≤ (M : ℝ≥0∞) ^ 2 := fun h => pow_le_pow_left₀ zero_le' h 2
  have a1 : h4 D u.1 ≤ t * q1 D u + Kt * M ^ 2 := (hKt u).trans (by gcongr)
  have a2 : h4 D w.1 ≤ t * q1 D w + Kt * M ^ 2 := (hKt w).trans (by gcongr)
  have a3 : h4 D b.1 ≤ q1 D b + K₁ * M ^ 2 := by
    refine (hK₁ b).trans ?_
    rw [ENNReal.coe_one, one_mul]; gcongr
  have a4 : h4 D w.1 ≤ q1 D w + K₁ * M ^ 2 := by
    refine (hK₁ w).trans ?_
    rw [ENNReal.coe_one, one_mul]; gcongr
  have ti : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * t = 1 := by
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ ht.ne', ENNReal.coe_one]
  have a5 : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D (u - w).1 ≤ t * (2 * q1 D u + 2 * q1 D w)
      + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M) * 2 * d := by
    calc _ ≤ ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (((t * t : ℝ≥0) : ℝ≥0∞) * q1 D (u - w) + Ks * d ^ 2) := by gcongr; exact hKs _
      _ ≤ ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * ((t * t) * (2 * q1 D u + 2 * q1 D w) + Ks * (2 * M * d)) := by
          push_cast
          gcongr
          · exact q1_sub_le u w
          · rw [sq]; gcongr
      _ = (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * t) * (t * (2 * q1 D u + 2 * q1 D w))
          + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M) * 2 * d := by ring
      _ = _ := by rw [ti, one_mul]
  have a6 : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D (b - w).1 ≤ t * (2 * q1 D b + 2 * q1 D w)
      + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M) * 2 * d' := by
    calc _ ≤ ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (((t * t : ℝ≥0) : ℝ≥0∞) * q1 D (b - w) + Ks * d' ^ 2) := by gcongr; exact hKs _
      _ ≤ ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * ((t * t) * (2 * q1 D b + 2 * q1 D w) + Ks * (2 * M * d')) := by
          push_cast
          gcongr
          · exact q1_sub_le b w
          · rw [sq]; gcongr
      _ = (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * t) * (t * (2 * q1 D b + 2 * q1 D w))
          + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M) * 2 * d' := by ring
      _ = _ := by rw [ti, one_mul]
  have a7 : ‖P - Q‖ₑ ≤ 9 * (t * ((q1 D b + K₁ * M ^ 2) + (q1 D w + K₁ * M ^ 2))
      + ((t * (2 * q1 D u + 2 * q1 D w) + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M) * 2 * d)
        + (t * (2 * q1 D b + 2 * q1 D w) + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M) * 2 * d'))) := by
    refine (press_sub_le du db dw ht).trans ?_
    rw [mul_add ((t⁻¹ : ℝ≥0) : ℝ≥0∞)]
    gcongr
  have a8 : ‖Q‖ₑ ≤ 9 * ((t * q1 D w + Kt * M ^ 2) + (t * q1 D w + Kt * M ^ 2)) :=
    (press_le dw dw).trans (by gcongr)
  have b1 : d * (‖u‖ₑ + ‖w‖ₑ) ≤ 2 * M * d := by
    calc _ ≤ d * (M + M) := by gcongr
      _ = _ := by ring
  have b2 : h4 D u.1 * d' ≤ t * q1 D u * (2 * M) + Kt * M ^ 2 * d' := by
    calc _ ≤ (t * q1 D u + Kt * M ^ 2) * d' := by gcongr
      _ = t * q1 D u * d' + Kt * M ^ 2 * d' := by ring
      _ ≤ _ := by gcongr
  have b3 : d * (h4 D u.1 + 2 * h4 D w.1) ≤ t * (q1 D u + 2 * q1 D w) * (2 * M) + 3 * (Kt * M ^ 2) * d := by
    calc _ ≤ d * ((t * q1 D u + Kt * M ^ 2) + 2 * (t * q1 D w + Kt * M ^ 2)) := by gcongr
      _ = t * (q1 D u + 2 * q1 D w) * d + 3 * (Kt * M ^ 2) * d := by ring
      _ ≤ _ := by gcongr
  have b4 := mul_le_mul' a7 hu
  have b5 : ‖Q‖ₑ * d ≤ 18 * (t * q1 D w) * (2 * M) + 18 * (Kt * M ^ 2) * d := by
    calc _ ≤ 9 * ((t * q1 D w + Kt * M ^ 2) + (t * q1 D w + Kt * M ^ 2)) * d := by gcongr
      _ = 18 * (t * q1 D w) * d + 18 * (Kt * M ^ 2) * d := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add b1 (add_le_add (add_le_add b2 b3) (add_le_add b4 b5))).trans ?_
  -- collect the terms
  set a := q1 D u
  set e := q1 D b
  set g := q1 D w
  set k := (K₁ : ℝ≥0∞) * (M : ℝ≥0∞) ^ 2
  set k' := (Kt : ℝ≥0∞) * (M : ℝ≥0∞) ^ 2
  set k'' := ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (Ks * M)
  have c1 : (((100 * (1 + M) * (1 + K₁ * M ^ 2) : ℝ≥0)) : ℝ≥0∞) = 100 * (1 + M) * (1 + k) := by
    simp only [k]; push_cast; ring
  have c2 : ((2 * M + 25 * (Kt * M ^ 2) + 18 * M * (t⁻¹ * (Ks * M)) : ℝ≥0) : ℝ≥0∞)
      = 2 * M + 25 * k' + 18 * M * k'' := by simp only [k', k'']; push_cast; ring
  rw [c1, c2]
  calc _ = t * (M * (22 * a + 27 * e + 85 * g) + 18 * M * k) + ((2 * M + 21 * k' + 18 * M * k'') * d
        + (k' + 18 * M * k'') * d') := by ring
    _ ≤ t * (100 * (1 + M) * (1 + k) * (1 + (a + e + g))) + ((2 * M + 25 * k' + 18 * M * k'') * d
        + (2 * M + 25 * k' + 18 * M * k'') * d') := by
        have r1 : (M : ℝ≥0∞) * (22 * a + 27 * e + 85 * g) + 18 * M * k
            ≤ 100 * (1 + M) * (1 + k) * (1 + (a + e + g)) := by
          calc _ ≤ ((M : ℝ≥0∞) * (22 * a + 27 * e + 85 * g) + 18 * M * k)
                + (M * (78 * a + 73 * e + 15 * g) + 82 * M * k + 100 * M + 100 * M * k * (a + e + g)
                  + 100 * (1 + k) * (1 + (a + e + g))) := le_self_add
            _ = _ := by ring
        have r2 : 2 * (M : ℝ≥0∞) + 21 * k' + 18 * M * k'' ≤ 2 * M + 25 * k' + 18 * M * k'' := by
          gcongr; norm_num
        have r3 : k' + 18 * (M : ℝ≥0∞) * k'' ≤ 2 * M + 25 * k' + 18 * M * k'' := by
          calc _ ≤ (k' + 18 * (M : ℝ≥0∞) * k'') + (2 * M + 24 * k') := le_self_add
            _ = _ := by ring
        gcongr
    _ = _ := by ring

end NoFeller.Lim
