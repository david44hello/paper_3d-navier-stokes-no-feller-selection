-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Family

@[expose] public section

/-!
# The choice of the viscosity and of the first radius
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

theorem expI {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (κ : ℝ) : ExpLe κ fun ν => C * ν⁻¹ ^ N * Real.exp (-κ / ν) :=
  ⟨C, N, 1, hC, one_pos, le_rfl, fun ν a _ => ⟨by positivity, le_rfl⟩⟩

/-! ### The constants as functions of the viscosity -/

/-- `C ν^{-N} e^{m/ν}`. -/
noncomputable def pe (m C : ℝ) (N : ℕ) (ν : ℝ) : ℝ := C * ν⁻¹ ^ N * Real.exp (-(-m) / ν)

/-- `C ν^{-N}`. -/
noncomputable def pp (C : ℝ) (N : ℕ) (ν : ℝ) : ℝ := C * ν⁻¹ ^ N

/-- The radius constant of the ball. -/
noncomputable def cF (m Cj Cr Cg : ℝ) (Nj Nr Ng : ℕ) (ν : ℝ) : ℝ :=
  2 * pe m (2 * Cj) Nj ν * pp Cr Nr ν + pe m Cg Ng ν + pe m 1 0 ν

theorem small_num {d m Cj Cr Cg Cb S0 B0 : ℝ} (hd0 : 0 < d) (m3 : m ≤ d / 11) (hm : 0 < m) (hCj : 0 ≤ Cj) (hCr : 0 ≤ Cr)
    (hCg : 0 ≤ Cg) (hCb : 0 ≤ Cb) (hS0 : 0 ≤ S0) (hB0 : 0 ≤ B0) (Nj Nr Ng Nb Ns : ℕ) : ∃ ν₀ > 0, ∀ ν, 0 < ν → ν < ν₀ →
    8 * pe m (2 * Cj) Nj ν * (2 * (2 * pp Cb Nb ν + pp S0 Ns ν) * (2 * pp Cb Nb ν + pp B0 1 ν)) * cF m Cj Cr Cg Nj Nr Ng ν
      * Real.exp (-(3 * d / 11) / ν) ≤ 1 ∧ Real.exp (-d / ν) ≤ 1 / 2 ∧ Real.exp (-d / ν) * (2 * ν⁻¹ ^ 2) ≤ 1 := by
  have two : ExpLe 0 fun ν : ℝ => 2 * ν⁻¹ ^ 0 := ExpLe.poly (by norm_num) 0
  have Ej : ExpLe (-m) (pe m (2 * Cj) Nj) := expI (by positivity) Nj (-m)
  have Ea : ExpLe 0 (pp Cr Nr) := ExpLe.poly hCr Nr
  have Eb : ExpLe 0 (pp Cb Nb) := ExpLe.poly hCb Nb
  have ES : ExpLe 0 (pp S0 Ns) := ExpLe.poly hS0 Ns
  have EB : ExpLe 0 (pp B0 1) := ExpLe.poly hB0 1
  have Eg : ExpLe (-m) (pe m Cg Ng) := expI hCg Ng (-m)
  have E1 : ExpLe (-m) (pe m 1 0) := expI zero_le_one 0 (-m)
  have Ec : ExpLe (-m) (cF m Cj Cr Cg Nj Nr Ng) := by
    have t2 := ((((two.mul Ej).mul Ea).weaken (κ' := -m) (by linarith)).add Eg).add E1
    refine cast (congrArg (ExpLe (-m)) (funext fun ν => ?_)) t2
    rw [cF, pow_zero, mul_one]
  have E2 : ExpLe 0 fun ν => 2 * (2 * pp Cb Nb ν + pp S0 Ns ν) * (2 * pp Cb Nb ν + pp B0 1 ν) := by
    have u1 := ((two.mul Eb).weaken (κ' := 0) (by simp)).add ES
    have u2 := ((two.mul Eb).weaken (κ' := 0) (by simp)).add EB
    have := ((two.mul u1).mul u2).weaken (κ' := 0) (by simp)
    refine cast (congrArg (ExpLe 0) (funext fun ν => ?_)) this
    simp only [pow_zero, mul_one]
  have ES' : ExpLe (d / 11) fun ν => 8 * pe m (2 * Cj) Nj ν * (2 * (2 * pp Cb Nb ν + pp S0 Ns ν) * (2 * pp Cb Nb ν + pp B0 1 ν))
      * cF m Cj Cr Cg Nj Nr Ng ν * Real.exp (-(3 * d / 11) / ν) := by
    have := ((((ExpLe.poly (C := 8) (by norm_num) 0).mul Ej).mul E2).mul Ec).mul (ExpLe.exp (3 * d / 11))
    refine cast (congrArg (ExpLe (d / 11)) (funext fun ν => ?_)) (this.weaken (κ' := d / 11) (by linarith))
    simp only [pow_zero, mul_one]
  obtain ⟨ν₇, h7, -, K9⟩ := ES'.small (by positivity) one_pos
  obtain ⟨ν₈, h8, -, K10⟩ := (ExpLe.exp d).small hd0 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ν₉, h9, -, K11⟩ := ((ExpLe.exp d).mul (ExpLe.poly (C := 2) (by norm_num) 2)).small (by simpa using hd0) one_pos
  refine ⟨min ν₇ (min ν₈ ν₉), lt_min h7 (lt_min h8 h9), fun ν a b => ⟨K9 ν a (b.trans_le (min_le_left _ _)),
    K10 ν a (b.trans_le ((min_le_right _ _).trans (min_le_left _ _))), K11 ν a (b.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

theorem pe_nonneg {m C : ℝ} (hC : 0 ≤ C) (N : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 ≤ pe m C N ν := by unfold pe; positivity
theorem pp_nonneg {C : ℝ} (hC : 0 ≤ C) (N : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 ≤ pp C N ν := by unfold pp; positivity

/-- For every small viscosity and every radius beyond `e^{d/ν}` the choice is good. -/
theorem exists_choice {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D) (W : RawLift D Y)
    (H : FreeEquation E) {d m₀ : ℝ} (hd0 : 0 < d) (hm₀ : 0 < m₀) : ∃ m, 0 < m ∧ m < m₀ ∧ ∀ (Cg : ℝ) (Ng : ℕ), 0 ≤ Cg →
    ∃ (c : ℝ → ℝ), ∃ ν₀ > 0, ∀ ν, 0 < ν → ν < ν₀ → pe m Cg Ng ν ≤ c ν ∧ ∀ ε₀, 0 < ε₀ → ε₀ ≤ Real.exp (-d / ν) →
      (∃ b B S j a, Choice Z Y m ν ε₀ b B S j a (c ν)) ∧ ∀ ε ∈ Ioc 0 ε₀,
        row ν ε (D.ψ ν) (Z.inlet m ν) (E.T ν ε) ∘L Z.curved m ν ε = ContinuousLinearMap.id ℝ (Src ν) := by
  obtain ⟨m₁, hm₁, K1⟩ := Z.curved_right_inverse hd0
  obtain ⟨m, hm, m1, m2, m3⟩ : ∃ m, 0 < m ∧ m ≤ m₁ ∧ m < m₀ ∧ m ≤ d / 11 := by
    refine ⟨min (min m₁ (m₀ / 2)) (d / 11), by positivity, (min_le_left _ _).trans (min_le_left _ _), ?_, min_le_right _ _⟩
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hm₀)
  refine ⟨m, hm, m2, fun Cg Ng hCg => ?_⟩
  obtain ⟨ν₁, h1, K1⟩ := K1 m hm m1
  obtain ⟨Cb, Nb, ν₂, hCb, h2, -, K2⟩ := inlet_bounds Z hm
  obtain ⟨ν₃, h3, K3⟩ := inlet_mem Z hm
  obtain ⟨ν₄, h4, K4⟩ := train_psb D
  obtain ⟨Cr, Nr, ν₅, hCr, h5, h5', K5⟩ := raw_bound W
  obtain ⟨B0, S0, Ns, hB0, hS0, K6⟩ := response_bounds H
  obtain ⟨Cj, Nj, ν₆, h6, K7⟩ := Z.bound m hm
  obtain ⟨ν₇, h7, K8⟩ := small_num hd0 m3 hm (abs_nonneg Cj) hCr hCg hCb hS0 hB0 Nj Nr Ng Nb Ns
  refine ⟨cF m |Cj| Cr Cg Nj Nr Ng, min (min (min ν₁ ν₂) (min ν₃ ν₄)) (min (min ν₅ ν₆) (min ν₇ D.νT)),
    lt_min (lt_min (lt_min h1 h2) (lt_min h3 h4)) (lt_min (lt_min h5 h6) (lt_min h7 D.νT_pos)), fun ν pν hν => ?_⟩
  have a1 := hν.trans_le (min_le_left _ _)
  have a2 := hν.trans_le (min_le_right _ _)
  have l1 := a1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 := a1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 := a1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l4 := a1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have l5 := a2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l6 := a2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l7 := a2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l8 := a2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have l9 : ν ≤ 1 := l5.le.trans h5'
  have pj : 0 ≤ pe m (2 * |Cj|) Nj ν := pe_nonneg (by positivity) _ pν
  have pa := pp_nonneg hCr Nr pν
  have pb := pp_nonneg hCb Nb pν
  have pS := pp_nonneg hS0 Ns pν
  have pB := pp_nonneg hB0 1 pν
  have pg := pe_nonneg (m := m) hCg Ng pν
  have p1 : 0 < pe m 1 0 ν := by unfold pe; positivity
  have pja := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) pj) pa
  obtain ⟨s1, s2, s3⟩ := K8 ν pν l7
  refine ⟨by rw [cF]; linarith, fun ε₀ pε eexp => ⟨⟨pp Cb Nb ν, pp B0 1 ν, pp S0 Ns ν, pe m (2 * |Cj|) Nj ν, pp Cr Nr ν, ?_⟩,
    fun ε hε => (K1 ν pν l1 ε hε.1 (hε.2.trans eexp)).2.1⟩⟩
  have half : ε₀ ≤ 1 / 2 := eexp.trans s2
  have cadm : 2 * ε₀ * cell ν ≤ 1 := by
    refine le_trans ?_ s3
    have : cell ν = ν⁻¹ ^ 2 := by rw [cell, inv_pow]
    rw [this]
    calc 2 * ε₀ * ν⁻¹ ^ 2 ≤ 2 * Real.exp (-d / ν) * ν⁻¹ ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨pν, l9, l8, pε, half, cadm, pb, pB, pS, pj, by rw [cF]; linarith, K2 ν pν l2, K4 ν pν l4, K3 ν pν l3,
      fun ε hε => ?_, fun ε a b => K5 ν pν l5 ε a b, fun e he => (K1 ν pν l1 e he.1 (he.2.trans eexp)).1, fun e he => ?_, ?_, ?_⟩
  · have := K6 ν pν l9 ε hε
    rw [pp, pp, pow_one]; exact this
  · refine (K1 ν pν l1 e he.1 (he.2.trans eexp)).2.2.trans ?_
    have k := K7 ν pν l6
    have : Cj * ν⁻¹ ^ Nj * Real.exp (m / ν) ≤ |Cj| * ν⁻¹ ^ Nj * Real.exp (m / ν) := by gcongr; exact le_abs_self _
    rw [pe, neg_neg]
    linarith
  · refine le_trans ?_ s1
    have q : ε₀ ^ (3 / 11 : ℝ) ≤ Real.exp (-(3 * d / 11) / ν) := by
      refine (Real.rpow_le_rpow pε.le eexp (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.exp_mul]; congr 1; ring
    have p : 0 ≤ 8 * pe m (2 * |Cj|) Nj ν * (2 * (2 * pp Cb Nb ν + pp S0 Ns ν) * (2 * pp Cb Nb ν + pp B0 1 ν))
        * cF m |Cj| Cr Cg Nj Nr Ng ν := by
      have : 0 ≤ cF m |Cj| Cr Cg Nj Nr Ng ν := by rw [cF]; linarith
      positivity
    exact mul_le_mul_of_nonneg_left q p
  · rw [cF]; linarith

/-- **The family of corrections.** One viscosity, one loss exponent and one first radius `R₀ = 1/ε₀`, with the corrections
`z ε` for all `0 < ε ≤ ε₀`: size `ε`, continuous in `ε`, and at `ε₀` the background has the growing mode. -/
theorem exists_family {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D) (W : RawLift D Y)
    (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) {νmax : ℝ} (hmax : 0 < νmax) :
    ∃ (ν m ε₀ C : ℝ) (z : ℝ → Src ν × V2), 0 < ν ∧ ν < νmax ∧ ν < 1 ∧ ν < W.νR ∧ 0 < m ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      2 * ε₀ * cell ν ≤ 1 ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → Z.IsCorrection Y (Z.curved m ν ε) m ε (z ε) ∧ ‖z ε‖ ≤ C * ε ∧
        row ν ε (D.ψ ν) (Z.inlet m ν) (E.T ν ε) ∘L Z.curved m ν ε = ContinuousLinearMap.id ℝ (Src ν)) ∧
      ContinuousOn z (Ioc 0 ε₀) ∧
      ∃ σ, 0 < σ ∧ σ < 1 / 4 ∧ ∃ b, IsEnergyMode ν (period ν ε₀) σ (Z.background m ν ε₀ (z ε₀)) b := by
  set d := G.d₀ / 2 with hd
  have hd0 : 0 < d := half_pos G.d₀_pos
  obtain ⟨m, hm, m2, K⟩ := exists_choice Z Y W H hd0 G.m₀_pos
  obtain ⟨Cg, Ng, K8⟩ := G.mode m hm m2
  obtain ⟨c, ν₀, h0, K⟩ := K |Cg| Ng (abs_nonneg Cg)
  have lt : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, G.ν n < t := fun t ht => G.ν_zero.eventually_lt_const ht
  have rate : ∀ᶠ n in atTop, d < -G.ν n * Real.log (G.ε n) :=
    G.rate.eventually_const_lt (half_lt_self G.d₀_pos)
  obtain ⟨n, ⟨⟨zn, z1, z2, σ, hσ, hσ', bm, hbm⟩, hr⟩, l1, l2⟩ :=
    ((K8.and rate).and ((lt _ h0).and (lt _ (lt_min hmax (lt_min one_pos W.νR_pos))))).exists
  have pν : 0 < G.ν n := G.ν_pos n
  have pε : 0 < G.ε n := G.ε_pos n
  have eexp : G.ε n ≤ Real.exp (-d / G.ν n) := by
    rw [← Real.exp_log pε]
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ pν]
    have : Real.log (G.ε n) * G.ν n = -(-G.ν n * Real.log (G.ε n)) := by ring
    rw [this]; linarith
  obtain ⟨kc, K⟩ := K _ pν l1
  obtain ⟨⟨b, B, S, j, a, good⟩, inv⟩ := K _ pε eexp
  obtain ⟨z, F1, F2⟩ := good.family H
  have last : G.ε n ∈ Ioc 0 (G.ε n) := ⟨pε, le_rfl⟩
  have en : zn = z (G.ε n) := by
    refine (F1 _ last).2.2 zn z1 (z2.trans ?_)
    have k1 : Cg * (G.ν n)⁻¹ ^ Ng * Real.exp (m / G.ν n) ≤ c (G.ν n) := by
      refine le_trans ?_ kc
      rw [pe, neg_neg]
      gcongr; exact le_abs_self _
    have k5 : 0 ≤ c (G.ν n) * G.ε n := mul_nonneg good.c_pos.le pε.le
    calc _ ≤ c (G.ν n) * G.ε n := by gcongr
      _ ≤ 2 * (c (G.ν n) * G.ε n) := by linarith
  refine ⟨G.ν n, m, G.ε n, c (G.ν n), z, pν, l2.trans_le (min_le_left _ _), l2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    l2.trans_le ((min_le_right _ _).trans (min_le_right _ _)), hm, pε, good.e_le, good.e_adm, fun ε a b => ?_, F2,
    σ, hσ, hσ', bm, ?_⟩
  · exact ⟨(F1 ε ⟨a, b⟩).1, (F1 ε ⟨a, b⟩).2.1, inv ε ⟨a, b⟩⟩
  · rw [← en]; exact hbm

end NoFeller.RayC
