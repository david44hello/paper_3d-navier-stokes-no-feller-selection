-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundForm
public import NavierStokesPrevalence.Analysis.Interpolation

@[expose] public section

/-!
# Section 6: a smooth solenoidal test replaces the smooth field in the drift
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {g : D.H} {f : E3 → E3} {C₀ : ℝ}

/-- A bounded quadratic form is integrable on `L²`. -/
theorem integrable_quad {A : E3 → E3 →L[ℝ] E3} (hA : MemLp A ⊤ D.vol) (u : D.L2) :
    Integrable (fun x => (inner ℝ (u x) (A x (u x)) : ℝ)) D.vol :=
  integrable_inner_ae u (mulL2 hA u) (Eventually.of_forall fun _ => rfl) (mulL2_ae hA u)

/-- The drift after integration by parts. -/
theorem drift_parts (u : D.H) {G : Fin 3 → D.L2} (hG : D.IsWeakGrad u.1 G) {φ : E3 → E3}
    (hφ : D.IsTest φ) : D.drift u φ = -∑ j, inner ℝ (G j) (tL (isTest_fderiv hφ (ej j)))
      + ∫ x, inner ℝ (u.1 x) (fderiv ℝ φ x (u.1 x)) ∂D.vol := by
  obtain ⟨K, -, hK⟩ := (isTest_fd hφ).bdd
  have h1 := integrable_quad (memLp_top_of_cont (isTest_fd hφ).smooth.continuous hK) u.1
  rw [Dom.drift, integral_add (integrable_inner_test u.1 (isTest_lap3 hφ)) h1]
  congr 1
  have h5 : ∫ x, (inner ℝ (u.1 x) (lap3 φ x) : ℝ) ∂D.vol
      = ∑ i, ∫ x, inner ℝ (u.1 x) (fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) ∂D.vol := by
    simp only [lap3, inner_sum]
    exact integral_finsetSum _ fun i _ =>
      integrable_inner_test u.1 (isTest_fderiv (isTest_fderiv hφ _) _)
  rw [h5, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_tL, hG _ (isTest_fderiv hφ (ej j)) j, neg_neg]

/-- Cauchy--Schwarz for the lower integral. -/
theorem lintegral_cs {μ : Measure E3} {a b : E3 → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) :
    ∫⁻ x, a x * b x ∂μ ≤ (∫⁻ x, a x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb

/-- `‖|u|²‖₂ ≤ (‖u‖₂ + ‖u‖₆)²`. -/
theorem l4_le {μ : Measure E3} {u : E3 → E3} (hu : AEStronglyMeasurable u μ) :
    (∫⁻ x, (‖u x‖ₑ ^ 2) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ (eLpNorm u 2 μ + eLpNorm u 6 μ) ^ 2 := by
  have h2 : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm u 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu, ENNReal.toReal_ofNat]
  have h6 : (∫⁻ x, (‖u x‖ₑ ^ 3) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm u 6 μ ^ 3 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : ∀ x, (‖u x‖ₑ ^ 3) ^ (2 : ℝ) = ‖u x‖ₑ ^ (6 : ℝ) := fun x => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp only [this]
    norm_num
  have h4 : ∫⁻ x, (‖u x‖ₑ ^ 2) ^ (2 : ℝ) ∂μ ≤ eLpNorm u 2 μ * eLpNorm u 6 μ ^ 3 := by
    rw [← h2, ← h6]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (lintegral_cs hu.enorm (hu.enorm.pow_const 3))
    rw [ENNReal.rpow_two]
    ring
  have h5 : eLpNorm u 2 μ * eLpNorm u 6 μ ^ 3 ≤ (eLpNorm u 2 μ + eLpNorm u 6 μ) ^ 4 := by
    calc eLpNorm u 2 μ * eLpNorm u 6 μ ^ 3
        ≤ (eLpNorm u 2 μ + eLpNorm u 6 μ) * (eLpNorm u 2 μ + eLpNorm u 6 μ) ^ 3 := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by ring
  refine (ENNReal.rpow_le_rpow (h4.trans h5) (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
  norm_num

/-- Sobolev's inequality in the words of this project. -/
theorem exists_l6 : ∃ C : ℝ, 0 < C ∧ ∀ (u : Dom.space.L2) (G : Fin 3 → Dom.space.L2),
    Dom.space.IsWeakGrad u G →
      eLpNorm u 6 Dom.space.vol ≤ ENNReal.ofReal (C * √(∑ i, ‖G i‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_sobolev_six
  refine ⟨C, hC, fun u G hG => ?_⟩
  have h1 := (h u (fun x i => G i x) (Lp.memLp u) (fun i => Lp.memLp (G i))
    (fun i η hη => (isWeakGrad_space u G).1 hG i η hη)).2
  have h2 : ∫ x : E3, ∑ i, ‖G i x‖ ^ 2 ∂Dom.space.vol = ∑ i, ‖G i‖ ^ 2 := by
    have h3 : ∀ i, HasInt Dom.space.vol (fun x => ‖G i x‖ ^ 2) (‖G i‖ ^ 2) := fun i => by
      have h4 := hasInt_inner (G i) (G i) (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
      simpa only [real_inner_self_eq_norm_sq] using h4
    exact (HasInt.sum h3).2
  rw [← h2]
  exact h1

/-- The error of the transport term. -/
theorem quad_error {A : E3 → E3 →L[ℝ] E3} (u : Dom.space.L2) {E : Fin 3 → Dom.space.L2}
    (hE : ∀ j, ∀ᵐ x ∂Dom.space.vol, E j x = A x (ej j)) :
    ‖∫ x, (inner ℝ (u x) (A x (u x)) : ℝ) ∂Dom.space.vol‖ₑ
      ≤ (eLpNorm u 2 Dom.space.vol + eLpNorm u 6 Dom.space.vol) ^ 2 * ∑ j, ‖E j‖ₑ := by
  have hum := Lp.aestronglyMeasurable u
  have hEm := fun j => Lp.aestronglyMeasurable (E j)
  calc ‖∫ x, (inner ℝ (u x) (A x (u x)) : ℝ) ∂Dom.space.vol‖ₑ
      ≤ ∫⁻ x, ‖(inner ℝ (u x) (A x (u x)) : ℝ)‖ₑ ∂Dom.space.vol := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ∑ j, ‖u x‖ₑ ^ 2 * ‖E j x‖ₑ ∂Dom.space.vol := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_all_iff.2 hE] with x hx
        rw [← sum_col]
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [enorm_mul, hx j, sq, mul_assoc]
        gcongr
        · exact enorm_le_iff_norm_le.2 (PiLp.norm_apply_le (u x) j)
        · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ = ∑ j, ∫⁻ x, ‖u x‖ₑ ^ 2 * ‖E j x‖ₑ ∂Dom.space.vol :=
        lintegral_finsetSum' _ fun j _ => (hum.enorm.pow_const 2).mul (hEm j).enorm
    _ ≤ ∑ j, (eLpNorm u 2 Dom.space.vol + eLpNorm u 6 Dom.space.vol) ^ 2 * ‖E j‖ₑ := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (lintegral_cs (hum.enorm.pow_const 2) (hEm j).enorm).trans ?_
        refine mul_le_mul' (l4_le hum) (le_of_eq ?_)
        rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hEm j),
          ENNReal.toReal_ofNat]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The drift paired with the smooth field `f`, written without second derivatives. -/
noncomputable def gam (hf : NiceRep D g f C₀) (u : D.L2) (G : Fin 3 → D.L2) : ℝ :=
  -∑ j, inner ℝ (G j) (hf.dL j) + ∫ x, inner ℝ (u x) (fderiv ℝ f x (u x)) ∂D.vol

theorem quad_error_real {A : E3 → E3 →L[ℝ] E3} (u : Dom.space.L2) {E : Fin 3 → Dom.space.L2}
    (hE : ∀ j, ∀ᵐ x ∂Dom.space.vol, E j x = A x (ej j)) {C S d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (h6 : eLpNorm u 6 Dom.space.vol ≤ ENNReal.ofReal (C * √S)) (hS : 0 ≤ S) (hEd : ∀ j, ‖E j‖ ≤ d) :
    |∫ x, (inner ℝ (u x) (A x (u x)) : ℝ) ∂Dom.space.vol| ≤ 6 * d * (‖u‖ ^ 2 + C ^ 2 * S) := by
  have h1 := quad_error u hE
  have h2 : eLpNorm u 2 Dom.space.vol = ENNReal.ofReal ‖u‖ := by
    rw [ofReal_norm, Lp.enorm_def]
  have h3 : ∑ j, ‖E j‖ₑ ≤ ENNReal.ofReal (3 * d) := by
    calc ∑ j, ‖E j‖ₑ ≤ ∑ _j : Fin 3, ENNReal.ofReal d := Finset.sum_le_sum fun j _ => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hEd j)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num)]
          simp
  have h4 : ‖∫ x, (inner ℝ (u x) (A x (u x)) : ℝ) ∂Dom.space.vol‖ₑ
      ≤ ENNReal.ofReal ((‖u‖ + C * √S) ^ 2 * (3 * d)) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), h2]
    gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs] at h4
  refine h4.trans ?_
  have h5 : (C * √S) ^ 2 = C ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS]
  have h7 : (‖u‖ + C * √S) ^ 2 ≤ 2 * (‖u‖ ^ 2 + C ^ 2 * S) := by
    rw [← h5]; nlinarith [sq_nonneg (‖u‖ - C * √S)]
  nlinarith [mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ 3 * d)]

/-- On the torus the smooth field itself is a test. -/
theorem exists_psi_torus (hD : D ≠ .space) (hf : NiceRep D g f C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ, D.IsSolTest ψ ∧ eLpNorm (fun x => g.1 x - ψ x) 2 D.vol ≤ ENNReal.ofReal δ ∧
      ∀ (u : D.H) (G : Fin 3 → D.L2), D.IsWeakGrad u.1 G →
        gam hf u.1 G ≤ D.drift u ψ + δ / 2 * (1 + ‖u‖ ^ 2 + ∑ j, ‖G j‖ ^ 2) := by
  have ht : D.IsTest f := hf.per.isTest hD
  refine ⟨f, ⟨ht, hf.div_zero⟩, ?_, fun u G hG => ?_⟩
  · have h1 : (fun x => g.1 x - f x) =ᵐ[D.vol] 0 := by
      filter_upwards [hf.ae] with x hx
      rw [hx, sub_self]; rfl
    rw [eLpNorm_congr_ae h1, eLpNorm_zero]
    exact bot_le
  · have h1 : ∀ j, hf.dL j = tL (isTest_fderiv ht (ej j)) := fun j => rfl
    rw [drift_parts u hG ht, gam]
    simp only [h1]
    have : 0 ≤ ∑ j, ‖G j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have : 0 ≤ δ / 2 * (1 + ‖u‖ ^ 2 + ∑ j, ‖G j‖ ^ 2) := by positivity
    linarith

theorem exists_psi_space {g : Dom.space.H} (hf : NiceRep Dom.space g f C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ, Dom.space.IsSolTest ψ ∧
      eLpNorm (fun x => g.1 x - ψ x) 2 Dom.space.vol ≤ ENNReal.ofReal δ ∧
      ∀ (u : Dom.space.H) (G : Fin 3 → Dom.space.L2), Dom.space.IsWeakGrad u.1 G →
        gam hf u.1 G ≤ Dom.space.drift u ψ + δ / 2 * (1 + ‖u‖ ^ 2 + ∑ j, ‖G j‖ ^ 2) := by
  obtain ⟨C, hC, h6⟩ := exists_l6
  set K : ℝ := 8 + 6 * C ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set d : ℝ := min δ (δ / (2 * K)) with hd
  have hd0 : 0 < d := lt_min hδ (by positivity)
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_sol_approx Dom.space g hf.dL hf.weakGrad
    (ENNReal.ofReal_pos.2 hd0)
  refine ⟨ψ, hψ, h1.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)), fun u G hG => ?_⟩
  set E : Fin 3 → Dom.space.L2 := fun j => hf.dL j - tL (isTest_fderiv hψ.1 (ej j)) with hE
  have hEa : ∀ j, ∀ᵐ x ∂Dom.space.vol, E j x = hf.dL j x - fderiv ℝ ψ x (ej j) := fun j => by
    filter_upwards [Lp.coeFn_sub (hf.dL j) (tL (isTest_fderiv hψ.1 (ej j))),
      tL_ae (isTest_fderiv hψ.1 (ej j))] with x h3 h4
    rw [h3, Pi.sub_apply, h4]
  have hEd : ∀ j, ‖E j‖ ≤ d := fun j => by
    rw [← ENNReal.ofReal_le_ofReal_iff hd0.le, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (hEa j)]
    exact (h2 j).le
  have hEA : ∀ j, ∀ᵐ x ∂Dom.space.vol, E j x = (fderiv ℝ f x - fderiv ℝ ψ x) (ej j) := fun j => by
    filter_upwards [hEa j, hf.dL_ae j] with x h3 h4
    rw [h3, h4, sub_apply]
  set S : ℝ := ∑ j, ‖G j‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq := quad_error_real u.1 hEA hC.le hd0.le (h6 u.1 G hG) hS0 hEd
  obtain ⟨K₂, -, hK₂⟩ := (isTest_fd hψ.1).bdd
  have hsub : ∫ x, (inner ℝ (u.1 x) ((fderiv ℝ f x - fderiv ℝ ψ x) (u.1 x)) : ℝ) ∂Dom.space.vol
      = ∫ x, (inner ℝ (u.1 x) (fderiv ℝ f x (u.1 x)) : ℝ) ∂Dom.space.vol
        - ∫ x, (inner ℝ (u.1 x) (fderiv ℝ ψ x (u.1 x)) : ℝ) ∂Dom.space.vol := by
    rw [← integral_sub (integrable_quad (memLp_top_of_cont hf.cont_fderiv hf.dbound) u.1)
      (integrable_quad (memLp_top_of_cont (isTest_fd hψ.1).smooth.continuous hK₂) u.1)]
    simp only [sub_apply, inner_sub_right]
  have hsum : |∑ j, (inner ℝ (G j) (E j) : ℝ)| ≤ d * (3 + S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∀ j, |(inner ℝ (G j) (E j) : ℝ)| ≤ d * (1 + ‖G j‖ ^ 2) := fun j => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖G j‖ * ‖E j‖ ≤ ‖G j‖ * d := by gcongr; exact hEd j
        _ ≤ _ := by nlinarith [sq_nonneg (‖G j‖ - 1), sq_nonneg ‖G j‖]
    refine (Finset.sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [hS]
  have hEs : ∑ j, (inner ℝ (G j) (E j) : ℝ) = ∑ j, inner ℝ (G j) (hf.dL j)
      - ∑ j, inner ℝ (G j) (tL (isTest_fderiv hψ.1 (ej j))) := by
    simp only [hE, inner_sub_right, Finset.sum_sub_distrib]
  rw [drift_parts u hG hψ.1, gam]
  rw [hsub] at hq
  rw [hEs] at hsum
  have hu : ‖u‖ = ‖u.1‖ := rfl
  have h7 : d * K ≤ δ / 2 := by
    calc d * K ≤ δ / (2 * K) * K := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
  have h8 : d * (3 + S) + 6 * d * (‖u.1‖ ^ 2 + C ^ 2 * S) ≤ d * K * (1 + ‖u.1‖ ^ 2 + S) := by
    have h9 : (3 + S) + 6 * (‖u.1‖ ^ 2 + C ^ 2 * S) ≤ K * (1 + ‖u.1‖ ^ 2 + S) := by
      rw [hK]
      nlinarith [sq_nonneg ‖u.1‖, sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg ‖u.1‖)]
    nlinarith [mul_le_mul_of_nonneg_left h9 hd0.le]
  have h10 : d * K * (1 + ‖u.1‖ ^ 2 + S) ≤ δ / 2 * (1 + ‖u.1‖ ^ 2 + S) := by gcongr
  rw [hu]
  linarith [(abs_le.1 hsum).1, (abs_le.1 hq).2]

/-- The smooth field `f` may be replaced by a smooth solenoidal test in the drift. -/
theorem exists_psi (hf : NiceRep D g f C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ, D.IsSolTest ψ ∧ eLpNorm (fun x => g.1 x - ψ x) 2 D.vol ≤ ENNReal.ofReal δ ∧
      ∀ (u : D.H) (G : Fin 3 → D.L2), D.IsWeakGrad u.1 G →
        gam hf u.1 G ≤ D.drift u ψ + δ / 2 * (1 + ‖u‖ ^ 2 + ∑ j, ‖G j‖ ^ 2) := by
  by_cases hD : D ≠ .space
  · exact exists_psi_torus hD hf hδ
  · rw [not_not] at hD
    subst hD
    exact exists_psi_space hf hδ

end NoFeller.Stp
