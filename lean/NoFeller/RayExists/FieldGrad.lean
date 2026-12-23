-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.FieldDef

@[expose] public section

/-!
# Gradient, equation and pressure of the background field
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

theorem WD.congr_g {per : ℝ} {k : Fin 3} {f1 g1 g2 : ℝ × E3 → ℝ} (h : WD per k f1 g1) (hP : 0 < per)
    (m1 : MemLp f1 pX (perMeas per)) (n1 : MemLp g1 pX (perMeas per)) (n2 : MemLp g2 pX (perMeas per))
    (he : g1 =ᵐ[perMeas per] g2) : WD per k f1 g2 := by
  rw [wd_iff hP m1 n2]
  intro th ht
  rw [← (wd_iff hP m1 n1).1 h th ht]
  refine integral_congr_ae ?_
  filter_upwards [he] with q hq
  rw [hq]

section
variable {nu : ℝ} {E : FreeResponse}

/-- The weak gradient of the corrector, as measurable periodic functions. -/
theorem phys_grads (H : FreeEquation E) (hn : 0 < nu) (hn1 : nu ≤ 1) {e : ℝ} (he : e ∈ Eok nu) (FF : Src nu) :
    ∃ Gk : Fin 3 → Fin 3 → ℝ × E3 → ℝ, ∀ k j, Measurable (Gk k j) ∧ (∀ t y, Gk k j (t + period nu e, y) = Gk k j (t, y)) ∧
      LocallyIntegrable (Gk k j) ∧ MemLp (Gk k j) pX (perMeas (period nu e)) ∧
      WD (period nu e) k (fun q => lift nu e ((E.T nu e).val FF) q.1 q.2 j) (Gk k j) := by
  have hP := period_pos hn he.1
  set P := period nu e
  obtain ⟨K, _, bd⟩ := ru_bounds H hn hn1
  obtain ⟨GG, g0, _⟩ := bd P hP he.2 _ _ (free_ru (E := E) hn hn1 he FF)
  -- a periodic representative on the unit phase
  set uu : Fin 3 → Fin 3 → ℝ × E3 → ℝ := fun k j => (g0 k j).1.aestronglyMeasurable.mk _
  have mu' : ∀ k j, Measurable (uu k j) := fun k j => (g0 k j).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set VV : Fin 3 → Fin 3 → ℝ × E3 → ℝ := fun k j q => uu k j (wrT 1 q.1, q.2)
  have mV : ∀ k j, Measurable (VV k j) := fun k j => (mu' k j).comp (((measurable_wrT 1).comp measurable_fst).prodMk measurable_snd)
  have pV : ∀ k j t y, VV k j (t + 1, y) = VV k j (t, y) := fun k j t y => by
    simp only [VV, wrT_add 1 t one_pos]
  have eV : ∀ k j, GG k j =ᵐ[perMeas 1] VV k j := fun k j => by
    have ht : ∀ᵐ q ∂perMeas 1, q.1 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [(g0 k j).1.aestronglyMeasurable.ae_eq_mk, ht] with q hq h1
    simp only [VV, wrT_of_mem one_pos h1]
    exact hq
  have lV : ∀ k j, MemLp (VV k j) pX (perMeas 1) := fun k j => (g0 k j).1.ae_eq (eV k j)
  refine ⟨fun k j q => VV k j (scT P⁻¹ q), fun k j => ?_⟩
  have m1 : Measurable fun q => VV k j (scT P⁻¹ q) := (mV k j).comp (scT_emb (inv_pos.2 hP)).measurable
  have p1 : ∀ t y, VV k j (scT P⁻¹ (t + P, y)) = VV k j (scT P⁻¹ (t, y)) := fun t y => by
    have : scT P⁻¹ (t + P, y) = ((scT P⁻¹ (t, y)).1 + 1, y) := by
      refine Prod.ext ?_ rfl
      simp only [scT]; field_simp
    rw [this, pV]; rfl
  have l1 : MemLp (fun q => VV k j (scT P⁻¹ q)) pX (perMeas P) := by
    have h2 : MemLp (fun q => (fun q => VV k j (scT P⁻¹ q)) (scT P q)) pX (perMeas 1) := by
      simpa only [scT_inv hP] using lV k j
    have h3 : MemLp (fun q => VV k j (scT P⁻¹ q)) pX (Measure.map (scT P) (perMeas 1)) :=
      ((scT_emb hP).memLp_map_measure_iff).2 h2
    rw [map_scT hP] at h3
    have h4 := h3.smul_measure (c := ENNReal.ofReal P) ENNReal.ofReal_ne_top
    rwa [smul_smul, ← ENNReal.ofReal_mul hP.le, mul_inv_cancel₀ hP.ne', ENNReal.ofReal_one, one_smul] at h4
  refine ⟨m1, p1, loc_int_per hP p1 fun r => ?_, l1, ?_⟩
  · have fin : IsFiniteMeasure ((perMeas P).restrict (univ ×ˢ Metric.closedBall (0 : E3) r)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, perMeas, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top
    exact memLp_one_iff_integrable.1 ((l1.restrict _).mono_exponent Fact.out)
  · refine WD.unscale hP ?_ (memLp_comp (memLp_lift hn he.1 _) j) l1
    simp only [scT_inv hP]
    exact WD.congr_g (g0 k j).2.1 one_pos (ulf_lp hn he.1 _ j).mem (g0 k j).1 (lV k j) (eV k j)

/-- The weak equation of the corrector on one period. -/
theorem corr_weak (hn : 0 < nu) (hn1 : nu ≤ 1) {e : ℝ} (he : e ∈ Eok nu) (FF : Src nu) :
    (∀ th, PT (period nu e) th → ∫ q, ∑ i, lift nu e ((E.T nu e).val FF) q.1 q.2 i * dX i th q ∂perMeas (period nu e) = 0) ∧
    ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, PT (period nu e) (et i)) → (∀ p, ∑ i, dX i (et i) p = 0) →
      ∫ q, ∑ i, lift nu e ((E.T nu e).val FF) q.1 q.2 i * Lst nu (et i) q ∂perMeas (period nu e)
        = ∫ q, ∑ i, lift nu e FF q.1 q.2 i * et i q ∂perMeas (period nu e) := by
  have hP := period_pos hn he.1
  have R := free_ru (E := E) hn hn1 he FF
  constructor
  · intro th ht
    rw [int_scT hP]
    have w := R.div _ ht.scale
    simp only [dX_scT ht.smooth] at w
    refine mul_eq_zero_of_right _ (Eq.trans ?_ w)
    rfl
  · intro et ht hd
    rw [int_scT hP, int_scT hP]
    congr 1
    have w := R.eqn (fun i q => et i (scT (period nu e) q)) (fun i => (ht i).scale) fun p => by
      rw [← hd (scT (period nu e) p)]
      exact Finset.sum_congr rfl fun i _ => dX_scT (ht i).smooth _ i p
    simp only [LsP_scale hP (ht _).smooth] at w
    exact w

end

/-! ### The pressure -/

/-- Powers of the age against the exponential. -/
theorem pow_mul_exp_le {a : ℝ} (ha : 0 < a) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : s ^ n ≤ (n.factorial / a ^ n) * Real.exp (a * s) := by
  have h := Real.pow_div_factorial_le_exp (a * s) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- All derivatives of the pressure, with polynomial weights, are bounded. -/
theorem press_dec {D : Train} (Y : TrainPressure D) {nu : ℝ} (hn : 0 < nu) (hD : nu < D.νT) (w : List (Fin 3)) (m n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ ages, |x.2.2 ^ n * (x.2.1 ^ m * pds w (Y.p nu) x)| ≤ C := by
  obtain ⟨ka, hk, C, hC⟩ := Y.decay_fixed nu hn hD w m
  have hc := cell_pos hn
  set a := ka * nu / cell nu ^ 2
  have ha : 0 < a := by positivity
  refine ⟨(n.factorial / a ^ n) * |C|, by positivity, fun x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have h1 := hC x hx
  have e1 : ka * nu * x.2.2 / cell nu ^ 2 = a * x.2.2 := by simp only [a]; ring
  rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
  have h2 := pow_mul_exp_le ha n hs.le
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc x.2.2 ^ n * |x.2.1 ^ m * pds w (Y.p nu) x|
      ≤ (n.factorial / a ^ n) * Real.exp (a * x.2.2) * |x.2.1 ^ m * pds w (Y.p nu) x| := by gcongr
    _ = (n.factorial / a ^ n) * (|x.2.1 ^ m * pds w (Y.p nu) x| * Real.exp (a * x.2.2)) := by ring
    _ ≤ (n.factorial / a ^ n) * |C| := by gcongr; exact h1.trans (le_abs_self C)

theorem abs_fk_le (q : ℝ × E3) (j : Fin 3) : |fk q j| ≤ 1 := by
  fin_cases j
  · exact abs_er_le 0 q
  · exact abs_er_le 1 q
  · simp [fk]

/-- **The pressure term vanishes on solenoidal tests.** -/
theorem press_zero {D : Train} (Y : TrainPressure D) {nu e : ℝ} (hn : 0 < nu) (hD : nu < D.νT) (he : 0 < e) (he1 : e ≤ 1)
    {et : Fin 3 → ℝ × E3 → ℝ} (ht : ∀ i, PT (period nu e) (et i)) (hd : ∀ p, ∑ i, dX i (et i) p = 0) :
    ∫ q, ∑ i, lcp e (fun i x => x.2.2 * ![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] i) i q
      * et i q ∂perMeas (period nu e) = 0 := by
  have hp : Sm (Y.p nu) := Y.smooth nu hn hD
  have pp : PerC nu (Y.p nu) := Y.periodic nu hn hD
  obtain ⟨A0, _, a0⟩ := press_dec Y hn hD [] 0 2
  obtain ⟨B0, b0', b0⟩ := press_dec Y hn hD [0] 0 1
  obtain ⟨B1, b1', b1⟩ := press_dec Y hn hD [1] 1 1
  obtain ⟨B2, b2', b2⟩ := press_dec Y hn hD [2] 0 2
  obtain ⟨B3, b3', b3⟩ := press_dec Y hn hD [] 0 1
  obtain ⟨B4, b4', b4⟩ := press_dec Y hn hD [1] 0 1
  obtain ⟨C0, c0', c0⟩ := press_dec Y hn hD [0] 0 2
  obtain ⟨C1, c1', c1⟩ := press_dec Y hn hD [1] 1 2
  obtain ⟨C2, c2', c2⟩ := press_dec Y hn hD [2] 0 3
  obtain ⟨C3, c3', c3⟩ := press_dec Y hn hD [] 0 2
  obtain ⟨C4, c4', c4⟩ := press_dec Y hn hD [1] 0 2
  simp only [pds, pow_zero, one_mul, pow_one] at a0 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4
  have hP := period_pos hn he
  have sP : Sm fun x => x.2.2 * Y.p nu x := sm_age.mul hp
  set M := (B0 + (B1 + 2 * B2 + 2 * B3) + B4) + (C0 + (C1 + 2 * C2 + 2 * C3) + C4)
  have hM : 0 ≤ M := by positivity
  refine pres_zero hP (Ph := pul e fun x => x.2.2 * Y.p nu x) (C0 := |A0| * e ^ 2) (C1 := M) (by positivity) hM
    (fun q hq => contDiffAt_pul he sP hq) (fun q => ?_) (fun q hq => ?_) (fun k q hq => ?_)
    (fun k q hq => (grad_pres he hp hq k).symm) ht hd
  · -- periodicity
    have hc := cell_pos hn
    have e1 : chU e (q.1 + period nu e, q.2) = ((chU e q).1 + cell nu, (chU e q).2) := by
      refine Prod.ext ?_ rfl
      simp only [chU, period]; field_simp; ring
    simp only [pul, e1]
    by_cases hq : q ∈ OffAx
    · rw [pp _ (chU_age he hq)]
    · have h0 : cylRad q.2 = 0 := not_not.1 hq
      have : (chU e q).2.2 = 0 := by simp [chU, h0]
      rw [this, zero_mul, zero_mul]
  · -- the bound near the axis
    have hr := cylRad_pos hq
    have hx := chU_age he hq
    have h1 := a0 _ hx
    have hs : (chU e q).2.2 = ((e * cylRad q.2) ^ 2)⁻¹ := rfl
    have hs0 : 0 < (chU e q).2.2 := hx
    simp only [pul]
    have e2 : |A0| * e ^ 2 * cylRad q.2 ^ 2 = |A0| * (chU e q).2.2⁻¹ := by rw [hs, inv_inv]; ring
    rw [e2, ← div_eq_mul_inv, le_div_iff₀ hs0]
    refine le_trans (le_of_eq ?_) (h1.trans (le_abs_self A0))
    rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg (by positivity : 0 ≤ (chU e q).2.2 ^ 2)]; ring
  · -- the bound of the gradient
    have hx := chU_age he hq
    rw [grad_pres he hp hq k, lcp_fac]
    set x := chU e q
    have hs0 : 0 < x.2.2 := hx
    rw [abs_mul]
    refine (mul_le_mul (abs_fk_le q k) le_rfl (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos hs0]
    have h1 : √x.2.2 ≤ 1 + x.2.2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    -- the two components
    have key : ∀ i : Fin 2, |![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] i|
        ≤ |pd 0 (Y.p nu) x| + (|x.2.1 * pd 1 (Y.p nu) x| + 2 * (x.2.2 * |pd 2 (Y.p nu) x|) + 2 * |Y.p nu x|) + |pd 1 (Y.p nu) x| := by
      intro i
      have g0 := abs_nonneg (pd 0 (Y.p nu) x)
      have g1 := abs_nonneg (x.2.1 * pd 1 (Y.p nu) x)
      have g2 := abs_nonneg (pd 2 (Y.p nu) x)
      have g3 := abs_nonneg (Y.p nu x)
      have g4 := abs_nonneg (pd 1 (Y.p nu) x)
      have g5 : 0 ≤ x.2.2 * |pd 2 (Y.p nu) x| := by positivity
      fin_cases i
      · change |pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x)| ≤ _
        have k1 : |dil (Y.p nu) x + 2 * Y.p nu x| ≤ |x.2.1 * pd 1 (Y.p nu) x| + 2 * (x.2.2 * |pd 2 (Y.p nu) x|) + 2 * |Y.p nu x| := by
          rw [dil]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))
          · rw [abs_mul, abs_mul, abs_of_pos hs0, abs_two]; ring
          · rw [abs_mul, abs_two]
        have k2 : |e * (dil (Y.p nu) x + 2 * Y.p nu x)| ≤ |x.2.1 * pd 1 (Y.p nu) x| + 2 * (x.2.2 * |pd 2 (Y.p nu) x|) + 2 * |Y.p nu x| := by
          rw [abs_mul, abs_of_pos he]
          exact (mul_le_of_le_one_left (abs_nonneg _) he1).trans k1
        refine (abs_sub _ _).trans ?_
        linarith
      · change |pd 1 (Y.p nu) x| ≤ _
        linarith
    have m1 := b0 x hx
    have m2 := b1 x hx
    have m3 := b2 x hx
    have m4 := b3 x hx
    have m5 := b4 x hx
    have r1 := c0 x hx
    have r2 := c1 x hx
    have r3 := c2 x hx
    have r4 := c3 x hx
    have r5 := c4 x hx
    simp only [abs_mul, abs_of_pos hs0, abs_pow] at m1 m2 m3 m4 m5 r1 r2 r3 r4 r5
    set Q := |pd 0 (Y.p nu) x| + (|x.2.1 * pd 1 (Y.p nu) x| + 2 * (x.2.2 * |pd 2 (Y.p nu) x|) + 2 * |Y.p nu x|) + |pd 1 (Y.p nu) x|
    have hQ : 0 ≤ Q := by positivity
    calc √x.2.2 * (x.2.2 * |![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] (ci k)|)
        ≤ (1 + x.2.2) * (x.2.2 * Q) := by
          refine mul_le_mul h1 (mul_le_mul_of_nonneg_left (key _) hs0.le) (by positivity) (by positivity)
      _ = x.2.2 * Q + x.2.2 ^ 2 * Q := by ring
      _ ≤ M := by
          have t1 : x.2.2 * Q ≤ B0 + (B1 + 2 * B2 + 2 * B3) + B4 := by
            simp only [Q, abs_mul]
            nlinarith
          have t2 : x.2.2 ^ 2 * Q ≤ C0 + (C1 + 2 * C2 + 2 * C3) + C4 := by
            simp only [Q, abs_mul]
            nlinarith
          simp only [M]; linarith

end NoFeller.Ray
