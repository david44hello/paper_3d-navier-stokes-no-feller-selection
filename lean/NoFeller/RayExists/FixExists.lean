-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.FieldSim

@[expose] public section

/-!
# The constants at one viscosity
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} (Z : FlatInverse D E) (W : RawLift D Y)

/-- Bounds of the velocity of the train with the weights that are used. -/
theorem train_vel (D : Train) : ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧ ∀ nu, 0 < nu → nu < n1 → ∀ e, 0 ≤ e → e ≤ 1 →
    ∀ i, ∀ x ∈ ages, |vel e (D.ψ nu) i x| ≤ C * nu⁻¹ ^ N ∧ |x.2.1 * vel e (D.ψ nu) i x| ≤ C * nu⁻¹ ^ N ∧
      √x.2.2 * |vel e (D.ψ nu) i x| ≤ C * nu⁻¹ ^ N * (√x.2.2 * (1 + x.2.2)⁻¹ + e) := by
  -- the families
  have hax1 : PB fun nu _ x => x.2.1 * axial (D.ψ nu) x := by
    have p1 := psi_bound (D := D) [] 0 1 (Or.inr (by simp [cnt]))
    have p2 := psi_bound (D := D) [1] 0 2 (Or.inr (by simp [cnt]))
    have p3 := psi_term (D := D) [2] 0 1 1 (Or.inr (by simp [cnt]))
    refine ((p1.sub p2).sub (p3.const_mul 2)).congr 1 one_pos fun nu _ _ e _ _ x _ => ?_
    rw [axial_eq]; ring
  have fam : ∀ k : Fin 5 × Fin 2, PB fun nu _ x => ![vel 0 (D.ψ nu) k.2 x, x.2.1 * vel 0 (D.ψ nu) k.2 x,
      √(1 + x.2.2) ^ 2 * vel 0 (D.ψ nu) k.2 x, √(1 + x.2.2) * axial (D.ψ nu) x, x.2.1 * axial (D.ψ nu) x] k.1 := by
    rintro ⟨k, i⟩
    fin_cases k
    · exact (psi_vel (D := D) i 0 0 (by norm_num)).congr 1 one_pos fun nu _ _ e _ _ x _ => by simp
    · exact (psi_vel (D := D) i 0 1 (by norm_num)).congr 1 one_pos fun nu _ _ e _ _ x _ => by simp
    · exact (psi_vel (D := D) i 2 0 (by norm_num)).congr 1 one_pos fun nu _ _ e _ _ x _ => by simp
    · exact psi_axial (D := D)
    · exact hax1
  obtain ⟨C, N, n1, hC, h1, h2, H⟩ := PB.family fam
  refine ⟨2 * C, N, n1, by positivity, h1, h2, fun nu p q e e0 e1 i x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have B : ∀ k, |(![vel 0 (D.ψ nu) i x, x.2.1 * vel 0 (D.ψ nu) i x,
      √(1 + x.2.2) ^ 2 * vel 0 (D.ψ nu) i x, √(1 + x.2.2) * axial (D.ψ nu) x, x.2.1 * axial (D.ψ nu) x] : Fin 5 → ℝ) k|
      ≤ C * nu⁻¹ ^ N := fun k => H nu p q e e0 e1 x hx (k, i)
  set A := C * nu⁻¹ ^ N
  have hA : 0 ≤ A := by positivity
  have b0 : |vel 0 (D.ψ nu) i x| ≤ A := B 0
  have b1 : |x.2.1 * vel 0 (D.ψ nu) i x| ≤ A := B 1
  have b2 : |√(1 + x.2.2) ^ 2 * vel 0 (D.ψ nu) i x| ≤ A := B 2
  have b3 : |√(1 + x.2.2) * axial (D.ψ nu) x| ≤ A := B 3
  have b4 : |x.2.1 * axial (D.ψ nu) x| ≤ A := B 4
  have r1 : 1 ≤ √(1 + x.2.2) := by rw [Real.one_le_sqrt]; linarith
  have b5 : |axial (D.ψ nu) x| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity)] at b3
    exact (le_mul_of_one_le_left (abs_nonneg _) r1).trans b3
  have b6 : √x.2.2 * |axial (D.ψ nu) x| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity)] at b3
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg _)).trans b3
  have b7 : |vel 0 (D.ψ nu) i x| ≤ A * (1 + x.2.2)⁻¹ := by
    rw [Real.sq_sqrt (by positivity), abs_mul, abs_of_nonneg (by positivity)] at b2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  -- the velocity is `v + ε w`
  have e3 : vel e (D.ψ nu) i x = vel 0 (D.ψ nu) i x + e * (if i = 0 then 0 else axial (D.ψ nu) x) := by
    fin_cases i
    · simp [vel]
    · simp [vel, axial]
  set w := if i = 0 then 0 else axial (D.ψ nu) x
  have w1 : |w| ≤ A := by
    simp only [w]
    split_ifs
    · simp [hA]
    · exact b5
  have w2 : |x.2.1 * w| ≤ A := by
    simp only [w]
    split_ifs
    · simp [hA]
    · exact b4
  have w3 : √x.2.2 * |w| ≤ A := by
    simp only [w]
    split_ifs
    · simp [hA]
    · exact b6
  have ew : ∀ a : ℝ, 0 ≤ a → a ≤ A → e * a ≤ A := fun a a0 a1 => by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg e0]
    have := ew _ (abs_nonneg _) w1
    linarith
  · rw [e3, mul_add]
    refine (abs_add_le _ _).trans ?_
    have e4 : |x.2.1 * (e * w)| = e * |x.2.1 * w| := by
      rw [show x.2.1 * (e * w) = e * (x.2.1 * w) by ring, abs_mul, abs_of_nonneg e0]
    rw [e4]
    have := ew _ (abs_nonneg _) w2
    linarith
  · rw [e3]
    have s0 : 0 ≤ √x.2.2 := Real.sqrt_nonneg _
    have i0 : 0 ≤ √x.2.2 * (1 + x.2.2)⁻¹ := by positivity
    calc √x.2.2 * |vel 0 (D.ψ nu) i x + e * w| ≤ √x.2.2 * (|vel 0 (D.ψ nu) i x| + e * |w|) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) s0
          rw [abs_mul, abs_of_nonneg e0]
      _ = √x.2.2 * |vel 0 (D.ψ nu) i x| + e * (√x.2.2 * |w|) := by ring
      _ ≤ √x.2.2 * (A * (1 + x.2.2)⁻¹) + e * A := by gcongr
      _ = A * (√x.2.2 * (1 + x.2.2)⁻¹ + e) := by ring
      _ ≤ 2 * C * nu⁻¹ ^ N * (√x.2.2 * (1 + x.2.2)⁻¹ + e) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          simp only [A]; nlinarith

/-- Bounds of the inlet streams and velocities. -/
theorem inlet_vel {m : ℝ} (hm : 0 < m) : ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧ ∀ nu, 0 < nu → nu < n1 →
    ∀ l, ∀ x ∈ ages, |Z.inlet m nu l x| ≤ C * nu⁻¹ ^ N ∧ ∀ e, 0 ≤ e → e ≤ 1 → ∀ i,
      |vel e (Z.inlet m nu l) i x| ≤ C * nu⁻¹ ^ N ∧ |x.2.1 * vel e (Z.inlet m nu l) i x| ≤ C * nu⁻¹ ^ N := by
  have fam : ∀ k : Fin 3 × Fin 2 × Fin 2, PB fun nu e x => ![Z.inlet m nu k.2.1 x, vel e (Z.inlet m nu k.2.1) k.2.2 x,
      x.2.1 * vel e (Z.inlet m nu k.2.1) k.2.2 x] k.1 := by
    rintro ⟨k, l, i⟩
    have h1 := (inlet_sp Z hm l).dec 0 0
    have h2 := ((inlet_sp Z hm l).vel i).dec 0 0
    have h3 := ((inlet_sp Z hm l).vel i).dec 0 1
    fin_cases k
    · exact h1.congr 1 one_pos fun nu _ _ e _ _ x _ => by simp
    · exact h2.congr 1 one_pos fun nu _ _ e _ _ x _ => by simp
    · exact h3.congr 1 one_pos fun nu _ _ e _ _ x _ => by simp
  obtain ⟨C, N, n1, hC, h1, h2, H⟩ := PB.family fam
  refine ⟨C, N, n1, hC, h1, h2, fun nu p q l x hx => ⟨H nu p q 0 le_rfl zero_le_one x hx (0, l, 0), fun e e0 e1 i =>
    ⟨H nu p q e e0 e1 x hx (1, l, i), H nu p q e e0 e1 x hx (2, l, i)⟩⟩⟩

/-- **One viscosity with all bounds and the growing mode.** -/
theorem exists_fix (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) :
    ∃ m > 0, ∀ nn > 0, ∃ (nu e0 K : ℝ) (zz : ℝ → Src nu × V2) (C0 Ki Kd Cs Cr Cv : ℝ), nu < nn ∧
      FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv ∧
      ∃ sg, 0 < sg ∧ sg < 1 / 4 ∧ ∃ b, IsEnergyMode nu (period nu e0) sg (Z.background m nu e0 (zz e0)) b := by
  obtain ⟨m, hm, F⟩ := exists_family Z Y W H G
  obtain ⟨CR, NR, n1, a0, a1, a2, a3, T1⟩ := raw_src W
  obtain ⟨Ci, Ni, n2, b0, b1, b2, T2⟩ := inlet_ok Z hm
  obtain ⟨n3, c1, c2, c3, T3⟩ := advect_coefs D
  obtain ⟨Cp, Np, n4, d0, d1, d2, d3, T4⟩ := inlet_profile Z hm
  obtain ⟨C0, hC0, SC⟩ := srcOf_sqrt_bound
  obtain ⟨C1, hC1, SC1⟩ := srcOf_bound
  obtain ⟨Cb, Cs, Ns, hCb, hCs, T5⟩ := resp_ok E H
  obtain ⟨Ct, Nt, n5, e0', e1', e2', T6⟩ := train_vel D
  obtain ⟨Cq, Nq, n6, f0, f1, f2, T7⟩ := inlet_vel Z hm
  refine ⟨m, hm, fun nn hnn => ?_⟩
  set n0 := min nn (min n1 (min n2 (min n3 (min n4 (min n5 n6)))))
  have hn0 : 0 < n0 := lt_min hnn (lt_min a1 (lt_min b1 (lt_min c1 (lt_min d1 (lt_min e1' f1)))))
  obtain ⟨nu, e0, K, zz, sm, hn, hlt, hn1, he0, heh, hper, hK, fam, cont, sg, hsg, hsg2, b, hb⟩ := F n0 hn0 (4 * Cq) Nq (by positivity)
  simp only [n0, lt_min_iff] at hlt
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := hlt
  have hR : nu < W.νR := g1.trans_le a3
  obtain ⟨Cr, hCr⟩ := W.raw_bounded_fixed nu hn hR 0
  obtain ⟨A, hA⟩ := T3 nu hn g3
  obtain ⟨smI, prI⟩ := T4 nu hn g4
  have sp : Sm (D.ψ nu) := D.ψ_smooth nu hn (hR.trans_le W.νR_le)
  refine ⟨nu, e0, K, zz, C0, Ci * nu⁻¹ ^ Ni, Cb * nu⁻¹, Cs * nu⁻¹ ^ Ns, Cr, Ct * nu⁻¹ ^ Nt + Cq * nu⁻¹ ^ Nq, g0,
    ⟨hm, hn, hn1, hR, he0, heh, hper, hK, SC, T2 nu hn g2, by positivity, by positivity, fun e he => T5 nu e hn hn1 he,
      ⟨A, hA⟩, (T1 nu hn g1).2.1, fun e e0 e1 l => ?_, fun e he he2 t y => ?_, fun e e0 e1 i x hx => ?_, fun e e0 e1 l i x hx => ?_,
      fam, cont, fun e e0 e1 i x hx => ?_, ⟨Cq * nu⁻¹ ^ Nq, fun l x hx => (T7 nu hn g6 l x hx).1, ?_⟩⟩, sg, hsg, hsg2, b, hb⟩
  · exact (SC1 nu hn _ (Cp * nu⁻¹ ^ Np) (by positivity) (fun i => ((pf_inletSource sp (smI l) nu i).sm e).continuousOn)
      fun i x hx => prI e e0 e1 l i x hx).1
  · have := hCr e he he2 t y
    rwa [norm_iteratedFDeriv_zero] at this
  · obtain ⟨k1, k2, _⟩ := T6 nu hn g5 e e0 e1 i x hx
    have : 0 ≤ Cq * nu⁻¹ ^ Nq := by positivity
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨k1, k2⟩ := (T7 nu hn g6 l x hx).2 e e0 e1 i
    have : 0 ≤ Ct * nu⁻¹ ^ Nt := by positivity
    exact ⟨by linarith, by linarith⟩
  · refine (T6 nu hn g5 e e0 e1 i x hx).2.2.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have : 0 ≤ Cq * nu⁻¹ ^ Nq := by positivity
      linarith
    · have hs : 0 < x.2.2 := hx
      positivity
  · refine le_trans (le_of_eq ?_) sm
    ring

end

end NoFeller.Ray
