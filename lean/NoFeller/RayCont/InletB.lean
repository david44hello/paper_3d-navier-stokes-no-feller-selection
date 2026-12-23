-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Poly

@[expose] public section

/-!
# Bounds of the two inlet velocities in the chart
-/

namespace NoFeller.RayC

open MeasureTheory Set
open scoped ENNReal ContDiff

/-- The profile `√s (1+s)^{-2} (1+|η|)^{-2}` is in the source space, with a norm that does not
depend on the cell. -/
theorem srcOf_bound_sqrt : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ν, 0 < ν → ∀ (f : Fin 2 → Pt → ℝ) (A : ℝ), 0 ≤ A →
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

/-! ### Bounds with a polynomial cost in `1/ν` -/

/-- The property `Q ν b` holds with `b = C ν^{-N}` for all small `ν`. -/
def Bd (Q : ℝ → ℝ → Prop) : Prop := ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧
  ∀ ν, 0 < ν → ν < ν₁ → Q ν (C * ν⁻¹ ^ N)

theorem Bd.and {Q R : ℝ → ℝ → Prop} (hQ : Bd Q) (hR : Bd R) (mQ : ∀ ν a b, a ≤ b → Q ν a → Q ν b)
    (mR : ∀ ν a b, a ≤ b → R ν a → R ν b) : Bd fun ν b => Q ν b ∧ R ν b := by
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := hQ
  obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := hR
  refine ⟨C + C', N + N', min ν₁ ν₂, by positivity, lt_min h1 h2, (min_le_left _ _).trans h1', fun ν a b => ?_⟩
  have b1 := b.trans_le (min_le_left ν₁ ν₂)
  have b2 := b.trans_le (min_le_right ν₁ ν₂)
  have u := one_le_inv_pow a (b1.le.trans h1') N
  have v := one_le_inv_pow a (b1.le.trans h1') N'
  have p1 : (0 : ℝ) ≤ ν⁻¹ ^ N := by positivity
  have p2 : (0 : ℝ) ≤ ν⁻¹ ^ N' := by positivity
  refine ⟨mQ ν _ _ ?_ (H ν a b1), mR ν _ _ ?_ (H' ν a b2)⟩
  · rw [pow_add]
    calc C * ν⁻¹ ^ N ≤ (C + C') * ν⁻¹ ^ N := by gcongr; linarith
      _ ≤ (C + C') * (ν⁻¹ ^ N * ν⁻¹ ^ N') := by gcongr; exact le_mul_of_one_le_right p1 v
  · rw [pow_add]
    calc C' * ν⁻¹ ^ N' ≤ (C + C') * ν⁻¹ ^ N' := by gcongr; linarith
      _ ≤ (C + C') * (ν⁻¹ ^ N * ν⁻¹ ^ N') := by gcongr; exact le_mul_of_one_le_left p2 u

/-- `√s f` is bounded by `b` pointwise and in the source space. -/
def Tri (f : Fin 2 → ℝ → ℝ → Pt → ℝ) (ν b : ℝ) : Prop := ∀ ε, 0 ≤ ε → ε ≤ 1 →
    (∀ i, ∀ x ∈ ages, |√x.2.2 * f i ν ε x| ≤ b) ∧
    MemLp (vec fun i x => √x.2.2 * f i ν ε x) pX (chartMeasure ν) ∧ ‖srcOf ν fun i x => √x.2.2 * f i ν ε x‖ ≤ b

theorem Tri.mono {f : Fin 2 → ℝ → ℝ → Pt → ℝ} (ν a b : ℝ) (hab : a ≤ b) (H : Tri f ν a) : Tri f ν b := fun ε c d =>
  ⟨fun i x hx => ((H ε c d).1 i x hx).trans hab, (H ε c d).2.1, (H ε c d).2.2.trans hab⟩

theorem sp_bounds {f : Fin 2 → ℝ → ℝ → Pt → ℝ} (h : ∀ i, SP (f i)) : Bd (Tri f) := by
  obtain ⟨C₀, hC₀, B⟩ := srcOf_bound_sqrt
  have one : ∀ i, Bd fun ν b => ∀ ε, 0 ≤ ε → ε ≤ 1 → ContinuousOn (f i ν ε) ages ∧ ∀ x ∈ ages,
      |x.2.2 * f i ν ε x| ≤ b * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := fun i => by
    obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := (h i).dec.profile
    obtain ⟨ν₂, h2, S⟩ := (h i).smooth
    refine ⟨C, N, min ν₁ ν₂, hC, lt_min h1 h2, (min_le_left _ _).trans h1', fun ν a b ε c d => ⟨?_, ?_⟩⟩
    · exact (S ν a (b.trans_le (min_le_right _ _)) ε c d).continuousOn
    · exact H ν a (b.trans_le (min_le_left _ _)) ε c d
  have mono : ∀ i, ∀ ν a b, a ≤ b → (∀ ε, 0 ≤ ε → ε ≤ 1 → ContinuousOn (f i ν ε) ages ∧ ∀ x ∈ ages,
      |x.2.2 * f i ν ε x| ≤ a * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) →
      ∀ ε, 0 ≤ ε → ε ≤ 1 → ContinuousOn (f i ν ε) ages ∧ ∀ x ∈ ages,
      |x.2.2 * f i ν ε x| ≤ b * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := fun i ν a b hab H ε c d =>
    ⟨(H ε c d).1, fun x hx => ((H ε c d).2 x hx).trans (by
      have hs : 0 < x.2.2 := hx
      exact mul_le_mul_of_nonneg_right hab (by positivity))⟩
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := (one 0).and (one 1) (mono 0) (mono 1)
  refine ⟨(1 + C₀) * C, N, ν₁, by positivity, h1, h1', fun ν a b ε c d => ?_⟩
  have H' : ∀ i, ContinuousOn (f i ν ε) ages ∧ ∀ x ∈ ages, |x.2.2 * f i ν ε x|
      ≤ C * ν⁻¹ ^ N * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := fun i => by
    fin_cases i
    · exact (H ν a b).1 ε c d
    · exact (H ν a b).2 ε c d
  have K0 : 0 ≤ C * ν⁻¹ ^ N := by positivity
  have pw : ∀ i, ∀ x ∈ ages, |√x.2.2 * f i ν ε x|
      ≤ C * ν⁻¹ ^ N * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := fun i x hx => by
    have hs : 0 < x.2.2 := hx
    have h3 := (H' i).2 x hx
    rw [abs_mul, abs_of_pos hs] at h3
    have h4 : |f i ν ε x| ≤ C * ν⁻¹ ^ N * (((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hs
      ring
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ √x.2.2 * (C * ν⁻¹ ^ N * (((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  have cont : ∀ i, ContinuousOn (fun x => √x.2.2 * f i ν ε x) ages := fun i => cont_sqrt.mul (H' i).1
  obtain ⟨m, n⟩ := B ν a (fun i x => √x.2.2 * f i ν ε x) _ K0 cont pw
  refine ⟨fun i x hx => (pw i x hx).trans ?_, m, n.trans (by nlinarith)⟩
  have hs : 0 < x.2.2 := hx
  have q1 : √x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [Real.sq_sqrt hs.le, Real.sqrt_nonneg x.2.2, sq_nonneg (√x.2.2 - 1)]
  have q2 : ((1 + |x.2.1|) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg x.2.1]))
  have q3 : √x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹ ≤ 1 := mul_le_one₀ q1 (by positivity) q2
  nlinarith [mul_nonneg hC₀ K0]

theorem SP.radial {f : ℝ → ℝ → Pt → ℝ} (h : SP f) : SP fun ν ε => radial ε (f ν ε) := by
  have := (h.pd 0).add ((h.dil.add h).smul PB.eps).neg
  refine cast (congrArg SP (funext fun ν => funext fun ε => funext fun x => ?_)) this
  simp only [NoFeller.radial]; ring

variable {D : Train} {E : FreeResponse}

/-- All bounds of the inlet velocities that the quadratic term needs. -/
structure InB (ν b : ℝ) (φ : Fin 2 → Pt → ℝ) : Prop where
  sm : ∀ l, Sm (φ l)
  sup : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ l i, ∀ x ∈ ages, |√x.2.2 * vel ε (φ l) i x| ≤ b
  rad : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ l, MemLp (vec fun i x => √x.2.2 * NoFeller.radial ε (vel ε (φ l) i) x) pX (chartMeasure ν) ∧
    ‖srcOf ν fun i x => √x.2.2 * NoFeller.radial ε (vel ε (φ l) i) x‖ ≤ b
  ax : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ l, MemLp (vec fun i x => √x.2.2 * pd 1 (vel ε (φ l) i) x) pX (chartMeasure ν) ∧
    ‖srcOf ν fun i x => √x.2.2 * pd 1 (vel ε (φ l) i) x‖ ≤ b

theorem InB.mono {ν a b : ℝ} {φ : Fin 2 → Pt → ℝ} (hab : a ≤ b) (h : InB ν a φ) : InB ν b φ :=
  ⟨h.sm, fun ε c d l i x hx => (h.sup ε c d l i x hx).trans hab, fun ε c d l => ⟨(h.rad ε c d l).1, (h.rad ε c d l).2.trans hab⟩,
    fun ε c d l => ⟨(h.ax ε c d l).1, (h.ax ε c d l).2.trans hab⟩⟩

theorem inlet_bounds (Z : FlatInverse D E) {m : ℝ} (hm : 0 < m) : Bd fun ν b => InB ν b (Z.inlet m ν) := by
  have hs : ∀ l, SP fun ν _ => Z.inlet m ν l := fun l => inlet_sp Z hm l
  have mk : ∀ l, Bd fun ν b => (Tri (fun i ν ε => vel ε (Z.inlet m ν l) i) ν b ∧
      Tri (fun i ν ε => NoFeller.radial ε (vel ε (Z.inlet m ν l) i)) ν b) ∧
      Tri (fun i ν ε => pd 1 (vel ε (Z.inlet m ν l) i)) ν b := fun l =>
    ((sp_bounds fun i => (hs l).vel i).and (sp_bounds fun i => SP.radial ((hs l).vel i)) Tri.mono Tri.mono).and
      (sp_bounds fun i => ((hs l).vel i).pd 1) (fun ν a b hab H => ⟨H.1.mono ν a b hab, H.2.mono ν a b hab⟩) Tri.mono
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := mk 0
  obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := mk 1
  obtain ⟨ν₃, h3, S0⟩ := (hs 0).smooth
  obtain ⟨ν₄, h4, S1⟩ := (hs 1).smooth
  have b0 : Bd fun ν b => (∀ l, l = (0 : Fin 2) → InB ν b fun _ => Z.inlet m ν l) := by
    refine ⟨C, N, min ν₁ ν₃, hC, lt_min h1 h3, (min_le_left _ _).trans h1', fun ν a b l hl => ?_⟩
    subst hl
    have K := H ν a (b.trans_le (min_le_left _ _))
    exact ⟨fun _ => S0 ν a (b.trans_le (min_le_right _ _)) 0 le_rfl zero_le_one, fun ε c d _ => (K.1.1 ε c d).1,
      fun ε c d _ => (K.1.2 ε c d).2, fun ε c d _ => (K.2 ε c d).2⟩
  have b1 : Bd fun ν b => (∀ l, l = (1 : Fin 2) → InB ν b fun _ => Z.inlet m ν l) := by
    refine ⟨C', N', min ν₂ ν₄, hC', lt_min h2 h4, (min_le_left _ _).trans h2', fun ν a b l hl => ?_⟩
    subst hl
    have K := H' ν a (b.trans_le (min_le_left _ _))
    exact ⟨fun _ => S1 ν a (b.trans_le (min_le_right _ _)) 0 le_rfl zero_le_one, fun ε c d _ => (K.1.1 ε c d).1,
      fun ε c d _ => (K.1.2 ε c d).2, fun ε c d _ => (K.2 ε c d).2⟩
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := b0.and b1 (fun ν a b hab K l hl => (K l hl).mono hab) (fun ν a b hab K l hl => (K l hl).mono hab)
  refine ⟨C, N, ν₁, hC, h1, h1', fun ν a b => ?_⟩
  have K : ∀ l, InB ν (C * ν⁻¹ ^ N) fun _ => Z.inlet m ν l := fun l => by
    fin_cases l
    · exact (H ν a b).1 0 rfl
    · exact (H ν a b).2 1 rfl
  exact ⟨fun l => (K l).sm l, fun ε c d l => (K l).sup ε c d l, fun ε c d l => (K l).rad ε c d l, fun ε c d l => (K l).ax ε c d l⟩

end NoFeller.RayC
