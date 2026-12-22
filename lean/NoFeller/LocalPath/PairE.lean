-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PairR
import Mathlib

@[expose] public section

/-!
# Increments of the rescaled pairings, and the approximate linear equation
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem abs_int_le {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) (h : ∫⁻ s in Ioo a b, ‖f s‖ₑ ≤ ENNReal.ofReal K) :
    |∫ s in a..b, f s| ≤ K := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  have h1 := (enorm_integral_le_lintegral_enorm (μ := (volume : Measure ℝ).restrict (Ioo a b)) f).trans h
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hK).1 h1

theorem dil_norm {η : E3 → E3} {r : ℝ} (hr : 0 < r) : √(∫ x, ‖dil r η x‖ ^ 2) = r ^ (3 / 2 : ℝ) * √(∫ y, ‖η y‖ ^ 2) := by
  have h1 := Recovery.integral_dilate (fun y => ‖η y‖ ^ 2) (inv_pos.2 hr)
  rw [smul_eq_mul, inv_pow, inv_inv] at h1
  rw [show (∫ x, ‖dil r η x‖ ^ 2) = ∫ x, ‖η (r⁻¹ • x)‖ ^ 2 from rfl, h1, Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num

namespace CPath

variable {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T)

/-- The tested right side is integrable in time. -/
theorem fluxT_int {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) (k : ℕ) {K : ℝ}
    (h : ∫⁻ s in Ioo ε T, ‖fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil (rad (k + m)) η)‖ₑ ≤ ENNReal.ofReal K) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Icc ε T) (h2 : t₂ ∈ Icc ε T) :
    IntervalIntegrable (fun s => fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil (rad (k + m)) η)) volume t₁ t₂ := by
  have h3 : IntegrableOn (fun s => fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil (rad (k + m)) η)) (Icc ε T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact ⟨(P.fluxT_meas _ (hη.scaled k).1.1).aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  rw [intervalIntegrable_iff]
  exact h3.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc h1 h2))

/-- The noise at the scale `r`. -/
theorem mm_scaled {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {k : ℕ} (hk : √T ≤ rad (k + m)) (hdκ : 0 ≤ d + κ) {t : ℝ} (ht : t ∈ Icc ε T) :
    rad (k + m) ^ (-(3 / 2 + d)) * |P.mm t (dil (rad (k + m)) η)| ≤ rad (k + m) ^ κ * √(∫ y, ‖η y‖ ^ 2) := by
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  have hT0 := P.T_pos
  have h1 := P.mm_bd _ (hη.scaled k).1 t ht
  rw [dil_norm hr0] at h1
  have hTr : T ≤ r ^ 2 := by
    calc T = √T ^ 2 := (Real.sq_sqrt hT0.le).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  have h2 : T ^ ((d + κ) / 2) ≤ r ^ (d + κ) := by
    calc T ^ ((d + κ) / 2) ≤ (r ^ 2) ^ ((d + κ) / 2) := Real.rpow_le_rpow hT0.le hTr (by linarith)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; push_cast; ring
  have hN : 0 ≤ √(∫ y, ‖η y‖ ^ 2) := Real.sqrt_nonneg _
  calc r ^ (-(3 / 2 + d)) * |P.mm t (dil r η)| ≤ r ^ (-(3 / 2 + d)) * (r ^ (d + κ) * (r ^ (3 / 2 : ℝ) * √(∫ y, ‖η y‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        gcongr
    _ = (r ^ (-(3 / 2 + d)) * r ^ (d + κ) * r ^ (3 / 2 : ℝ)) * √(∫ y, ‖η y‖ ^ 2) := by ring
    _ = _ := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 2
        ring

/-- The increment of the pairings with the tests at the scale `r`. -/
theorem pair_diff {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) {k : ℕ} {K : ℝ}
    (h : ∫⁻ s in Ioo ε T, ‖fluxT (V s) (P.w s) (P.Df s) (P.q s) (dil (rad (k + m)) η)‖ₑ ≤ ENNReal.ofReal K) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc (ε / rad (k + m) ^ 2) (T / rad (k + m) ^ 2)) (h2 : s₂ ∈ Icc (ε / rad (k + m) ^ 2) (T / rad (k + m) ^ 2)) :
    (∫ y, inner ℝ (P.zR (rad (k + m)) s₂ y) (η y)) - ∫ y, inner ℝ (P.zR (rad (k + m)) s₁ y) (η y)
      = rad (k + m) ^ (-(3 / 2 + d)) * ((∫ t in (rad (k + m) ^ 2 * s₁)..(rad (k + m) ^ 2 * s₂),
          fluxT (V t) (P.w t) (P.Df t) (P.q t) (dil (rad (k + m)) η))
        + (P.mm (rad (k + m) ^ 2 * s₂) (dil (rad (k + m)) η) - P.mm (rad (k + m) ^ 2 * s₁) (dil (rad (k + m)) η))) := by
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  have hct := (hη.scaled k).1
  have hεI : ε ∈ Icc ε T := left_mem_Icc.2 P.ε_lt.le
  have g1 := mem_scale hr0 h1
  have g2 := mem_scale hr0 h2
  rw [P.zR_pair hr0, P.zR_pair hr0, hr, locT_eq hη k, ← hr, P.eqn _ hct _ g2, P.eqn _ hct _ g1]
  have h3 := intervalIntegral.integral_interval_sub_left (P.fluxT_int hη k h hεI g2) (P.fluxT_int hη k h hεI g1)
  rw [← h3]
  ring

end CPath

/-- **Equicontinuity of the rescaled pairings.** -/
theorem equi {d d₁ κ C₁ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d ≤ d₁) (hκ : 0 ≤ κ) {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (k : ℕ), √T ≤ rad (k + m) →
      ∀ s₁ ∈ Icc (ε / rad (k + m) ^ 2) (T / rad (k + m) ^ 2), ∀ s₂ ∈ Icc (ε / rad (k + m) ^ 2) (T / rad (k + m) ^ 2), s₁ ≤ s₂ →
        |(∫ y, inner ℝ (P.zR (rad (k + m)) s₂ y) (η y)) - ∫ y, inner ℝ (P.zR (rad (k + m)) s₁ y) (η y)|
          ≤ C * (√(s₂ - s₁) + rad (k + m) ^ (d - 1 / 2) + rad (k + m) ^ (1 - d) + rad (k + m) ^ κ) := by
  obtain ⟨C, hC, h⟩ := test_time (d₁ := d₁) (κ := κ) (C₁ := C₁) hd hd1 hdd m L
  set N : ℝ := √(∫ y, ‖η y‖ ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨C + 2 * N, by positivity, fun V ε T P k hk s₁ h1 s₂ h2 h12 => ?_⟩
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  have g1 := CPath.mem_scale hr0 h1
  have g2 := CPath.mem_scale hr0 h2
  have g12 : r ^ 2 * s₁ ≤ r ^ 2 * s₂ := mul_le_mul_of_nonneg_left h12 (by positivity)
  have hall := h V ε T P η hη k hk ε T le_rfl P.ε_lt.le le_rfl
  rw [P.pair_diff hη hall h1 h2, ← hr]
  have h3 := h V ε T P η hη k hk _ _ g1.1 g12 g2.2
  have e1 : (r ^ 2 * s₂ - r ^ 2 * s₁) / r ^ 2 = s₂ - s₁ := by field_simp
  rw [← hr, e1] at h3
  have q1 : 0 ≤ r ^ (d - 1 / 2) := Real.rpow_nonneg hr0.le _
  have q2 : 0 ≤ r ^ (1 - d) := Real.rpow_nonneg hr0.le _
  have q3 : 0 ≤ r ^ κ := Real.rpow_nonneg hr0.le _
  have q0 : 0 < r ^ (3 / 2 + d) := Real.rpow_pos_of_pos hr0 _
  have q4 : r ^ (-(3 / 2 + d)) * r ^ (3 / 2 + d) = 1 := by rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  have q5 : 0 ≤ r ^ (-(3 / 2 + d)) := Real.rpow_nonneg hr0.le _
  have hs0 := Real.sqrt_nonneg (s₂ - s₁)
  have h4 := abs_int_le g12 _ (by positivity) h3
  have h5 := P.mm_scaled hη hk (by linarith) g1
  have h6 := P.mm_scaled hη hk (by linarith) g2
  rw [← hr, ← hN] at h5 h6
  rw [abs_mul, abs_of_nonneg q5]
  set I : ℝ := ∫ t in (r ^ 2 * s₁)..(r ^ 2 * s₂), fluxT (V t) (P.w t) (P.Df t) (P.q t) (dil r η) with hI
  calc r ^ (-(3 / 2 + d)) * |I + (P.mm (r ^ 2 * s₂) (dil r η) - P.mm (r ^ 2 * s₁) (dil r η))|
      ≤ r ^ (-(3 / 2 + d)) * (|I| + (|P.mm (r ^ 2 * s₂) (dil r η)| + |P.mm (r ^ 2 * s₁) (dil r η)|)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))) q5
    _ = r ^ (-(3 / 2 + d)) * |I| + (r ^ (-(3 / 2 + d)) * |P.mm (r ^ 2 * s₂) (dil r η)| + r ^ (-(3 / 2 + d)) * |P.mm (r ^ 2 * s₁) (dil r η)|) := by ring
    _ ≤ r ^ (-(3 / 2 + d)) * (C * r ^ (3 / 2 + d) * (√(s₂ - s₁) + r ^ (d - 1 / 2) + r ^ (1 - d))) + (r ^ κ * N + r ^ κ * N) :=
        add_le_add (mul_le_mul_of_nonneg_left h4 q5) (add_le_add h6 h5)
    _ = (r ^ (-(3 / 2 + d)) * r ^ (3 / 2 + d)) * (C * (√(s₂ - s₁) + r ^ (d - 1 / 2) + r ^ (1 - d))) + 2 * N * r ^ κ := by ring
    _ = C * (√(s₂ - s₁) + r ^ (d - 1 / 2) + r ^ (1 - d)) + 2 * N * r ^ κ := by rw [q4, one_mul]
    _ ≤ _ := by
        have x1 : 0 ≤ 2 * N * (√(s₂ - s₁) + r ^ (d - 1 / 2) + r ^ (1 - d)) := by positivity
        have x2 : 0 ≤ C * r ^ κ := by positivity
        nlinarith

/-- The background in rescaled variables. -/
noncomputable def VR (V : ℝ → E3 → E3) (r s : ℝ) (y : E3) : E3 := r • V (r ^ 2 * s) (r • y)

/-- The linear drift in rescaled variables. -/
theorem linD_scale {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T) {η : E3 → E3} {m : ℕ} {L : ℝ}
    (hη : TestB η m L) (k : ℕ) (s : ℝ) :
    linD (P.zR (rad (k + m)) s) (VR V (rad (k + m)) s) η
      = rad (k + m) ^ (1 / 2 - d) * linD (P.w (rad (k + m) ^ 2 * s)) (V (rad (k + m) ^ 2 * s)) (dil (rad (k + m)) η) := by
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  set f : E3 → ℝ := fun x => inner ℝ (P.w (r ^ 2 * s) x) (lap3 (dil r η) x) + inner ℝ (V (r ^ 2 * s) x) (fderiv ℝ (dil r η) x (P.w (r ^ 2 * s) x))
    + inner ℝ (P.w (r ^ 2 * s) x) (fderiv ℝ (dil r η) x (V (r ^ 2 * s) x)) with hf
  have h6 := Recovery.integral_dilate f hr0
  rw [smul_eq_mul] at h6
  have h5 : ∀ y : E3, r⁻¹ • r • y = y := fun y => inv_smul_smul₀ hr0.ne' y
  have hsc := (hη.scaled k).2
  rw [← hr] at hsc
  have e0 : r ^ (3 / 2 - d) * r ^ 2 * (r ^ 3)⁻¹ = r ^ (1 / 2 - d) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  have e1 : ∀ y, (inner ℝ (P.zR r s y) (lap3 η y) + inner ℝ (VR V r s y) (fderiv ℝ η y (P.zR r s y))
      + inner ℝ (P.zR r s y) (fderiv ℝ η y (VR V r s y)) : ℝ) = r ^ (3 / 2 - d) * r ^ 2 * f (r • y) := fun y => by
    have l1 : lap3 (dil r η) (r • y) = (r⁻¹ * r⁻¹) • lap3 η y := by rw [lap3_dil hη.test.1, h5]
    have l2 : ∀ v, fderiv ℝ (dil r η) (r • y) v = r⁻¹ • fderiv ℝ η y v := fun v => by rw [fderiv_dil hη.test.1, h5]
    by_cases hy : ‖r • y‖ ≤ 1 / 16
    · have h7 : P.zR r s y = r ^ (3 / 2 - d) • P.w (r ^ 2 * s) (r • y) := by
        rw [CPath.zR, CPath.W, cutR_one (by norm_num) (by linarith), one_smul]
      rw [h7, VR, hf]
      simp only [l1, l2, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp
    · have h8 : rad k < ‖r • y‖ := (rad_le k).trans_lt (not_le.1 hy)
      obtain ⟨z1, z2⟩ := hsc.zero h8
      have z3 : lap3 η y = 0 := by
        rw [l1] at z1
        exact (smul_eq_zero.1 z1).resolve_left (by positivity)
      have z4 : ∀ v, fderiv ℝ η y v = 0 := fun v => by
        have := l2 v
        rw [z2] at this
        exact (smul_eq_zero.1 this.symm).resolve_left (by positivity)
      rw [hf]
      simp only [z1, z2, z3, z4]
      simp
  rw [linD]
  simp only [e1]
  rw [integral_const_mul, h6, ← mul_assoc, e0]
  rfl

/-- **The approximate linear equation of the rescaled path.** -/
theorem approx_eq {d d₁ κ C₁ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d ≤ d₁) (hκ : 0 ≤ κ) {η : E3 → E3} {m : ℕ} {L : ℝ} (hη : TestB η m L)
    (hdiv : ∀ y, div3 η y = 0) : ∃ C : ℝ, 0 < C ∧ ∀ (V : ℝ → E3 → E3) (ε T : ℝ) (P : CPath d d₁ κ C₁ V ε T) (k : ℕ), √T ≤ rad (k + m) →
      ∀ s₁ ∈ Icc (ε / rad (k + m) ^ 2) (T / rad (k + m) ^ 2), ∀ s₂ ∈ Icc (ε / rad (k + m) ^ 2) (T / rad (k + m) ^ 2), s₁ ≤ s₂ →
        |(∫ y, inner ℝ (P.zR (rad (k + m)) s₂ y) (η y)) - (∫ y, inner ℝ (P.zR (rad (k + m)) s₁ y) (η y))
          - ∫ s in s₁..s₂, linD (P.zR (rad (k + m)) s) (VR V (rad (k + m)) s) η|
          ≤ C * (rad (k + m) ^ (d - 1 / 2) + rad (k + m) ^ (d₁ - d) + rad (k + m) ^ κ) := by
  obtain ⟨C, hC, h⟩ := test_time (d₁ := d₁) (κ := κ) (C₁ := C₁) hd hd1 hdd m L
  obtain ⟨C', hC', h'⟩ := rest_time (d₁ := d₁) (κ := κ) (C₁ := C₁) hd m L
  set N : ℝ := √(∫ y, ‖η y‖ ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨C' + 2 * N, by positivity, fun V ε T P k hk s₁ h1 s₂ h2 h12 => ?_⟩
  set r : ℝ := rad (k + m) with hr
  have hr0 : 0 < r := rad_pos _
  have g1 := CPath.mem_scale hr0 h1
  have g2 := CPath.mem_scale hr0 h2
  have g12 : r ^ 2 * s₁ ≤ r ^ 2 * s₂ := mul_le_mul_of_nonneg_left h12 (by positivity)
  have hall := h V ε T P η hη k hk ε T le_rfl P.ε_lt.le le_rfl
  have hrest := h' V ε T P η hη hdiv (by linarith) k hk
  rw [← hr] at hrest
  have hsub : Ioo (r ^ 2 * s₁) (r ^ 2 * s₂) ⊆ Ioo ε T := fun t ht => ⟨g1.1.trans_lt ht.1, ht.2.trans_le g2.2⟩
  -- the linear part in the original time
  set F : ℝ → ℝ := fun t => fluxT (V t) (P.w t) (P.Df t) (P.q t) (dil r η) with hF
  set G : ℝ → ℝ := fun t => linD (P.w t) (V t) (dil r η) with hG
  have iF : IntervalIntegrable F volume (r ^ 2 * s₁) (r ^ 2 * s₂) := P.fluxT_int hη k hall g1 g2
  have hGm : Measurable G := by
    have hct := (hη.scaled k).1.1
    rw [← hr] at hct
    have hDc : Continuous (fderiv ℝ (dil r η)) := hct.1.continuous_fderiv (by simp)
    have mapp : ∀ {f : ℝ × E3 → E3}, Measurable f → Measurable fun p : ℝ × E3 => fderiv ℝ (dil r η) p.2 (f p) := fun hf => by
      have h1 : Measurable fun p : ℝ × E3 => (fderiv ℝ (dil r η) p.2, _) := (hDc.measurable.comp measurable_snd).prodMk hf
      exact isBoundedBilinearMap_apply.continuous.measurable.comp h1
    have m1 : Measurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (lap3 (dil r η) p.2) : ℝ) :=
      P.w_meas.inner ((contDiff_lapG hct.1).continuous.measurable.comp measurable_snd)
    have m2 : Measurable fun p : ℝ × E3 => (inner ℝ (V p.1 p.2) (fderiv ℝ (dil r η) p.2 (P.w p.1 p.2)) : ℝ) := P.V_meas.inner (mapp P.w_meas)
    have m3 : Measurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (fderiv ℝ (dil r η) p.2 (V p.1 p.2)) : ℝ) := P.w_meas.inner (mapp P.V_meas)
    have m7 : StronglyMeasurable fun p : ℝ × E3 => (inner ℝ (P.w p.1 p.2) (lap3 (dil r η) p.2) + inner ℝ (V p.1 p.2) (fderiv ℝ (dil r η) p.2 (P.w p.1 p.2))
        + inner ℝ (P.w p.1 p.2) (fderiv ℝ (dil r η) p.2 (V p.1 p.2)) : ℝ) := ((m1.add m2).add m3).stronglyMeasurable
    exact (m7.integral_prod_right' (ν := (volume : Measure E3))).measurable
  have iFG : IntervalIntegrable (fun t => F t - G t) volume (r ^ 2 * s₁) (r ^ 2 * s₂) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le g12]
    exact ⟨((P.fluxT_meas _ (hη.scaled k).1.1).sub hGm).aestronglyMeasurable,
      ((lintegral_mono_set hsub).trans hrest).trans_lt ENNReal.ofReal_lt_top⟩
  have iG : IntervalIntegrable G volume (r ^ 2 * s₁) (r ^ 2 * s₂) := (iF.sub iFG).congr fun t _ => sub_sub_cancel (F t) (G t)
  have e1 : ∫ s in s₁..s₂, linD (P.zR r s) (VR V r s) η = r ^ (-(3 / 2 + d)) * ∫ t in (r ^ 2 * s₁)..(r ^ 2 * s₂), G t := by
    have e2 : ∀ s, linD (P.zR r s) (VR V r s) η = r ^ (1 / 2 - d) * G (r ^ 2 * s) := fun s => linD_scale P hη k s
    simp only [e2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun t => G t) (by positivity : r ^ 2 ≠ 0), smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  rw [P.pair_diff hη hall h1 h2, ← hr, e1]
  have h5 := P.mm_scaled hη hk (by linarith) g1
  have h6 := P.mm_scaled hη hk (by linarith) g2
  rw [← hr, ← hN] at h5 h6
  have q1 : 0 ≤ r ^ (d - 1 / 2) := Real.rpow_nonneg hr0.le _
  have q2 : 0 ≤ r ^ (d₁ - d) := Real.rpow_nonneg hr0.le _
  have q3 : 0 ≤ r ^ κ := Real.rpow_nonneg hr0.le _
  have q0 : 0 < r ^ (3 / 2 + d) := Real.rpow_pos_of_pos hr0 _
  have q4 : r ^ (-(3 / 2 + d)) * r ^ (3 / 2 + d) = 1 := by rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  have q5 : 0 ≤ r ^ (-(3 / 2 + d)) := Real.rpow_nonneg hr0.le _
  have h4 := abs_int_le g12 (fun t => F t - G t) (by positivity) ((lintegral_mono_set hsub).trans hrest)
  rw [intervalIntegral.integral_sub iF iG] at h4
  set I : ℝ := ∫ t in (r ^ 2 * s₁)..(r ^ 2 * s₂), F t with hI
  set I' : ℝ := ∫ t in (r ^ 2 * s₁)..(r ^ 2 * s₂), G t with hI'
  have e3 : r ^ (-(3 / 2 + d)) * (I + (P.mm (r ^ 2 * s₂) (dil r η) - P.mm (r ^ 2 * s₁) (dil r η))) - r ^ (-(3 / 2 + d)) * I'
      = r ^ (-(3 / 2 + d)) * ((I - I') + (P.mm (r ^ 2 * s₂) (dil r η) - P.mm (r ^ 2 * s₁) (dil r η))) := by ring
  rw [e3, abs_mul, abs_of_nonneg q5]
  calc r ^ (-(3 / 2 + d)) * |(I - I') + (P.mm (r ^ 2 * s₂) (dil r η) - P.mm (r ^ 2 * s₁) (dil r η))|
      ≤ r ^ (-(3 / 2 + d)) * (|I - I'| + (|P.mm (r ^ 2 * s₂) (dil r η)| + |P.mm (r ^ 2 * s₁) (dil r η)|)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))) q5
    _ = r ^ (-(3 / 2 + d)) * |I - I'| + (r ^ (-(3 / 2 + d)) * |P.mm (r ^ 2 * s₂) (dil r η)| + r ^ (-(3 / 2 + d)) * |P.mm (r ^ 2 * s₁) (dil r η)|) := by ring
    _ ≤ r ^ (-(3 / 2 + d)) * (C' * r ^ (3 / 2 + d) * (r ^ (d - 1 / 2) + r ^ (d₁ - d))) + (r ^ κ * N + r ^ κ * N) :=
        add_le_add (mul_le_mul_of_nonneg_left h4 q5) (add_le_add h6 h5)
    _ = (r ^ (-(3 / 2 + d)) * r ^ (3 / 2 + d)) * (C' * (r ^ (d - 1 / 2) + r ^ (d₁ - d))) + 2 * N * r ^ κ := by ring
    _ = C' * (r ^ (d - 1 / 2) + r ^ (d₁ - d)) + 2 * N * r ^ κ := by rw [q4, one_mul]
    _ ≤ _ := by
        have x1 : 0 ≤ 2 * N * (r ^ (d - 1 / 2) + r ^ (d₁ - d)) := by positivity
        have x2 : 0 ≤ C' * r ^ κ := by positivity
        nlinarith

end NoFeller.Pth
