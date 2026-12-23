-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RawSrc

@[expose] public section

/-!
# Sources of size `√s` near age zero
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The profile `√s (1+s)^{-2} (1+|η|)^{-2}` is in the source space, with a norm that does not depend
on the cell. The proof is the one of `srcOf_bound`. -/
theorem srcOf_sqrt_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ν, 0 < ν → ∀ (f : Fin 2 → Pt → ℝ) (A : ℝ), 0 ≤ A →
    (∀ i, ContinuousOn (f i) ages) →
    (∀ i, ∀ x ∈ ages, |f i x| ≤ A * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) →
    MemLp (fun x => (WithLp.toLp 2 fun i => f i x : V2)) pX (chartMeasure ν) ∧
      ‖srcOf ν f‖ ≤ C₀ * A := by
  -- the integrable majorant
  have I1 : Integrable (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  set I : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  set p : ℝ := 11 / 4 with hp
  refine ⟨2 * (I * I) ^ (1 / p), by positivity, fun ν hν f A hA hc hf => ?_⟩
  have c0 : 0 < cell ν := by rw [cell]; positivity
  set F : Pt → V2 := fun x => WithLp.toLp 2 fun i => f i x with hF
  have mF : AEStronglyMeasurable F (chartMeasure ν) := by
    refine aesm_of_continuousOn ?_ ν
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hc)
  have nF : ∀ x ∈ ages,
      ‖F x‖ ≤ 2 * A * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
    intro x hx
    have hs : 0 < x.2.2 := hx
    set B := A * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) with hB
    have hB0 : 0 ≤ B := by positivity
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have e : 2 * A * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) = 2 * B := by
      rw [hB]; ring
    rw [e]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h0 : ‖F x 0‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf 0 x hx) 2
    have h1 : ‖F x 1‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf 1 x hx) 2
    nlinarith
  have hp0 : pX ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : (1 : ℝ≥0∞) ≤ pX)).ne'
  have hpt : pX ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : pX.toReal = p := ENNReal.toReal_ofReal (by norm_num)
  -- the integral
  have key : ∫⁻ x, ‖F x‖ₑ ^ p ∂chartMeasure ν ≤ ENNReal.ofReal ((2 * A) ^ p * (I * I)) := by
    have m0 : Measurable fun x : Pt => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell ν) := by
      fun_prop
    rw [chartMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ m0
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    set G : Pt → ℝ := fun x => (Ico 0 (cell ν)).indicator (fun _ => (cell ν)⁻¹) x.1
      * (((1 + |x.2.1|) ^ 2)⁻¹ * ((1 + |x.2.2|) ^ 2)⁻¹) with hG
    have iq : Integrable ((Ico 0 (cell ν)).indicator fun _ : ℝ => (cell ν)⁻¹) :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have iG : Integrable G := iq.mul_prod (I1.mul_prod I1)
    have vG : ∫ x, G x = I * I := by
      have e1 : ∫ x, G x = (∫ q, (Ico 0 (cell ν)).indicator (fun _ : ℝ => (cell ν)⁻¹) q)
          * ∫ z : ℝ × ℝ, ((1 + |z.1|) ^ 2)⁻¹ * ((1 + |z.2|) ^ 2)⁻¹ :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
          ((Ico 0 (cell ν)).indicator fun _ : ℝ => (cell ν)⁻¹)
          (fun z : ℝ × ℝ => ((1 + |z.1|) ^ 2)⁻¹ * ((1 + |z.2|) ^ 2)⁻¹)
      have e2 : ∫ z : ℝ × ℝ, ((1 + |z.1|) ^ 2)⁻¹ * ((1 + |z.2|) ^ 2)⁻¹ = I * I :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹)
      rw [e1, e2, integral_indicator measurableSet_Ico]
      simp [c0.le, c0.ne']
    calc ∫⁻ x in chartDomain ν, ((fun x : Pt => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell ν))
            * fun x => ‖F x‖ₑ ^ p) x
        ≤ ∫⁻ x in chartDomain ν, ENNReal.ofReal ((2 * A) ^ p * G x) := by
          refine setLIntegral_mono' (measurableSet_chartDomain ν) fun x hx => ?_
          have hs : 0 < x.2.2 := hx.2
          have n := nF x hx.2
          rw [Pi.mul_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hG, indicator_of_mem hx.1, abs_of_pos hs]
          set u := 1 + x.2.2 with hu
          set v := 1 + |x.2.1| with hv
          have u1 : 1 ≤ u := by rw [hu]; linarith
          have v1 : 1 ≤ v := by rw [hv]; linarith [abs_nonneg x.2.1]
          have n2 : ‖F x‖ ^ p ≤ (2 * A) ^ p * (√x.2.2 ^ p * (u ^ 2)⁻¹ ^ p * (v ^ 2)⁻¹ ^ p) := by
            calc ‖F x‖ ^ p ≤ (2 * A * (√x.2.2 * (u ^ 2)⁻¹ * (v ^ 2)⁻¹)) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) n (by positivity)
              _ = _ := by
                rw [Real.mul_rpow (x := 2 * A) (by positivity) (by positivity),
                  Real.mul_rpow (x := √x.2.2 * (u ^ 2)⁻¹) (by positivity) (by positivity),
                  Real.mul_rpow (x := √x.2.2) (by positivity) (by positivity)]
          have w1 : x.2.2 ^ (-(9 / 8) : ℝ) * (√x.2.2 ^ p * (u ^ 2)⁻¹ ^ p) ≤ (u ^ 2)⁻¹ := by
            have q1 : x.2.2 ^ (-(9 / 8) : ℝ) * √x.2.2 ^ p = x.2.2 ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; norm_num [hp]
            have q2 : x.2.2 ^ (1 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hs.le (by rw [hu]; linarith) (by norm_num)
            have q3 : (u ^ 2)⁻¹ ^ p = u ^ (-(11 / 2) : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
              norm_num [hp]
            have q4 : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
              rw [Real.rpow_neg (by positivity)]; norm_cast
            rw [← mul_assoc, q1, q3, q4]
            calc _ ≤ u ^ (1 / 4 : ℝ) * u ^ (-(11 / 2) : ℝ) := by gcongr
              _ = u ^ (1 / 4 + -(11 / 2) : ℝ) := (Real.rpow_add (by positivity) _ _).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le u1 (by norm_num)
          have w2 : (v ^ 2)⁻¹ ^ p ≤ (v ^ 2)⁻¹ := by
            refine Real.rpow_le_self_of_le_one (by positivity) ?_ (by norm_num [hp])
            exact inv_le_one_of_one_le₀ (one_le_pow₀ v1)
          calc x.2.2 ^ (-(9 / 8) : ℝ) / cell ν * ‖F x‖ ^ p
              ≤ x.2.2 ^ (-(9 / 8) : ℝ) / cell ν
                * ((2 * A) ^ p * (√x.2.2 ^ p * (u ^ 2)⁻¹ ^ p * (v ^ 2)⁻¹ ^ p)) := by gcongr
            _ = (2 * A) ^ p * ((cell ν)⁻¹
                * ((x.2.2 ^ (-(9 / 8) : ℝ) * (√x.2.2 ^ p * (u ^ 2)⁻¹ ^ p)) * (v ^ 2)⁻¹ ^ p)) := by
                rw [div_eq_mul_inv]; ring
            _ ≤ (2 * A) ^ p * ((cell ν)⁻¹ * ((u ^ 2)⁻¹ * (v ^ 2)⁻¹)) := by gcongr
            _ = _ := by ring
      _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * A) ^ p * G x) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ x, (2 * A) ^ p * G x) := by
          refine (ofReal_integral_eq_lintegral_ofReal (iG.const_mul _)
            (Filter.Eventually.of_forall fun x => ?_)).symm
          simp only [hG]
          have : 0 ≤ (Ico 0 (cell ν)).indicator (fun _ => (cell ν)⁻¹) x.1 :=
            indicator_nonneg (fun _ _ => by positivity) _
          positivity
      _ = _ := by rw [integral_const_mul, vG]
  have nrm : eLpNorm F pX (chartMeasure ν) ≤ ENNReal.ofReal (2 * (I * I) ^ (1 / p) * A) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt mF, hpr]
    refine (ENNReal.rpow_le_rpow key (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    rw [mul_one_div_cancel (by norm_num [hp]), Real.rpow_one]; ring
  have mem : MemLp F pX (chartMeasure ν) := nrm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨mem, ?_⟩
  rw [srcOf, dite_eq_left mem, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) nrm

variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E)

end NoFeller.Ray
