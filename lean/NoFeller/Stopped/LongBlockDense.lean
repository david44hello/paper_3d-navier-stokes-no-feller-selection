-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockErr
public import NoFeller.Stopped.LongBlockEqn
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: from a dense family of tests to all tests
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c : ℝ} {K : ℕ → ℝ}

theorem lb_sub_comm (u v : E3 → E3) : eLpNorm (fun y => u y - v y) 2 (volume : Measure E3)
    = eLpNorm (fun y => v y - u y) 2 (volume : Measure E3) := eLpNorm_sub_comm u v 2 volume

theorem Near.symm {φ ψ : E3 → E3} {δ : ℝ≥0∞} (h : Near φ ψ δ) : Near ψ φ δ := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [lb_sub_comm]; exact h.1
  · rw [lb_sub_comm]; exact h.2.1 i
  · rw [lb_sub_comm]; exact h.2.2

theorem Near.refl (φ : E3 → E3) {δ : ℝ≥0∞} (hδ : 0 < δ) : Near φ φ δ := by
  simp [Near, hδ]

theorem Near.trans {φ ψ χ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hψ : IsSmoothCompactVec ψ)
    (hχ : IsSmoothCompactVec χ) {δ δ' : ℝ≥0∞} (h : Near φ ψ δ) (h' : Near ψ χ δ') : Near φ χ (δ + δ') := by
  have key : ∀ {u v w : E3 → E3}, IsSmoothCompactVec u → IsSmoothCompactVec v → IsSmoothCompactVec w →
      eLpNorm (fun y => u y - v y) 2 (volume : Measure E3) < δ →
      eLpNorm (fun y => v y - w y) 2 (volume : Measure E3) < δ' →
      eLpNorm (fun y => u y - w y) 2 (volume : Measure E3) < δ + δ' := by
    intro u v w hu hv hw h1 h2
    have e : (fun y => u y - w y) = (fun y => u y - v y) + fun y => v y - w y := by
      funext y; simp
    rw [e]
    exact (eLpNorm_add_le (by norm_num)).trans_lt (ENNReal.add_lt_add h1 h2)
  exact ⟨key hφ hψ hχ h.1 h'.1, fun i => key (test_deriv hφ i) (test_deriv hψ i) (test_deriv hχ i) (h.2.1 i) (h'.2.1 i),
    key (test_lap hφ) (test_lap hψ) (test_lap hχ) h.2.2 h'.2.2⟩

/-- `φ + t ψ`. -/
theorem lb_comb_fderiv {φ ψ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) (y v : E3) :
    fderiv ℝ (fun x => φ x + t • ψ x) y v = fderiv ℝ φ y v + t • fderiv ℝ ψ y v := by
  have h1 := hφ.differentiable (by simp) y
  have h2 := hψ.differentiable (by simp) y
  rw [fderiv_fun_add h1 (h2.fun_const_smul t), fderiv_fun_const_smul h2]
  rfl

theorem lb_comb_lap3 {φ ψ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) (y : E3) :
    lap3 (fun x => φ x + t • ψ x) y = lap3 φ y + t • lap3 ψ y := by
  have h : ∀ {χ : E3 → E3}, ContDiff ℝ ∞ χ → ∀ i : Fin 3,
      ContDiff ℝ ∞ fun z => fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) := fun hχ i =>
    (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [lap3, lb_comb_fderiv hφ hψ, lb_comb_fderiv (h hφ _) (h hψ _), Finset.sum_add_distrib, Finset.smul_sum]

theorem lb_comb_sol {φ ψ : E3 → E3} (hφ : IsSmoothCompactSolenoidal φ) (hψ : IsSmoothCompactSolenoidal ψ) (t : ℝ) :
    IsSmoothCompactSolenoidal fun x => φ x + t • ψ x := by
  have h1 := isSolTest_space.2 hφ
  have h2 := isSolTest_space.2 hψ
  refine isSolTest_space.1 ⟨isTest_add h1.1 (isTest_const_smul t h2.1), fun x => ?_⟩
  have h3 := h1.2 x
  have h4 := h2.2 x
  simp only [div3] at h3 h4 ⊢
  simp only [lb_comb_fderiv hφ.1.1 hψ.1.1, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, smul_eq_mul,
    ← Finset.mul_sum, h3, h4]
  simp

/-- A small multiple of a test can be added. -/
theorem lb_comb_near {φ ψ : E3 → E3} (hφ : IsSmoothCompactVec φ) (hψ : IsSmoothCompactVec ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ Near (fun x => φ x + t • ψ x) φ (ENNReal.ofReal δ) := by
  set A : ℝ := (eLpNorm ψ 2 (volume : Measure E3)).toReal
    + (∑ i : Fin 3, (eLpNorm (fun y => fderiv ℝ ψ y (basis3 i)) 2 (volume : Measure E3)).toReal)
    + (eLpNorm (lap3 ψ) 2 (volume : Measure E3)).toReal with hA
  have h0 : 0 ≤ ∑ i : Fin 3, (eLpNorm (fun y => fderiv ℝ ψ y (basis3 i)) 2 (volume : Measure E3)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hA0 : 0 ≤ A := by positivity
  have ht : 0 < δ / (A + 1) := by positivity
  have key : ∀ {u : E3 → E3}, IsSmoothCompactVec u → (eLpNorm u 2 (volume : Measure E3)).toReal ≤ A →
      eLpNorm (fun y => (δ / (A + 1)) • u y) 2 (volume : Measure E3) < ENNReal.ofReal δ := by
    intro u hu h1
    have h2 : eLpNorm (fun y => (δ / (A + 1)) • u y) 2 (volume : Measure E3)
        = ENNReal.ofReal (δ / (A + 1)) * eLpNorm u 2 (volume : Measure E3) := by
      rw [← Real.enorm_of_nonneg ht.le]
      exact eLpNorm_const_smul (δ / (A + 1)) u 2 volume
    have h3 : eLpNorm u 2 (volume : Measure E3) ≠ ⊤ := (memLp_iff.1 (test_memLp hu)).ne
    rw [h2, ← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_mul ht.le, ENNReal.ofReal_lt_ofReal_iff hδ]
    calc δ / (A + 1) * (eLpNorm u 2 (volume : Measure E3)).toReal ≤ δ / (A + 1) * A := by gcongr
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have ha1 := ENNReal.toReal_nonneg (a := eLpNorm ψ 2 (volume : Measure E3))
  have ha3 := ENNReal.toReal_nonneg (a := eLpNorm (lap3 ψ) 2 (volume : Measure E3))
  refine ⟨δ / (A + 1), ht, ?_, fun i => ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    exact key hψ (by linarith)
  · simp only [lb_comb_fderiv hφ.1 hψ.1, add_sub_cancel_left]
    refine key (test_deriv hψ i) ?_
    have := Finset.single_le_sum (f := fun i : Fin 3 =>
      (eLpNorm (fun y => fderiv ℝ ψ y (basis3 i)) 2 (volume : Measure E3)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    linarith
  · simp only [lb_comb_lap3 hφ.1 hψ.1, add_sub_cancel_left]
    exact key (test_lap hψ) (by linarith)

/-! ### The two cases -/

namespace Resc

variable {η : ℝ} (X : Resc F f a N c K η)

/-- The equation holds for the test `n` up to a small error. -/
def Gd (n : ℕ) : Prop := ∫⁻ s in Ioo X.σ X.h, ‖X.dfc (fun _ => 1) 1 n s‖ₑ ^ 2 ≤ ENNReal.ofReal (K n * η)

/-- The path is almost orthogonal to the test `n`. -/
def Bd (n : ℕ) : Prop := ∫⁻ s in Ioo X.σ X.h, ‖∫ y, inner ℝ (X.Z s y) (testSeq n y)‖ₑ ^ 2 ≤ ENNReal.ofReal (K n * η)

theorem gd_or_bd {n : ℕ} (hn : tsupport (rtest X.T n) ⊆ Metric.ball 0 (1 / 2)) : X.Gd n ∨ X.Bd n := by
  obtain ⟨μ, hμ, h | h⟩ := X.eqn n hn
  · refine Or.inl (le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_) hμ)
    have h1 := h s hs
    rw [← X.Z_pair, ← X.Z0_pair] at h1
    simp only [dfc, one_smul]
    rw [h1]
    congr 2
    change _ + (∫ r in X.σ..s, linD (X.Z r) (Vr F f X.b X.T r) (testSeq n)) + μ s - _ - _ = _
    ring
  · refine Or.inr (le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_) hμ)
    simp only [X.Z_pair, h.1 s hs]

end Resc

theorem lb_two_ofReal (r : ℝ) : 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
  rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]

theorem lb_const_tendsto {ηs : ℕ → ℝ} (hη : Tendsto ηs atTop (𝓝 0)) (k : ℝ) :
    Tendsto (fun j => ENNReal.ofReal (k * ηs j)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (hη.const_mul k)
  rwa [mul_zero, ENNReal.ofReal_zero] at h

/-- A sequence is small if it is small up to any error. -/
theorem lb_tendsto_of_approx {u : ℕ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ v : ℕ → ℝ≥0∞, Tendsto v atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, u j ≤ v j + ENNReal.ofReal (C * δ ^ 2)) : Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (lt_min hε one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne, ?_⟩
    rw [ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]
    exact min_le_left _ _
  have hd : 0 < √(e / (2 * (C + 1))) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨v, hv, huv⟩ := h _ hd
  have h1 : ∀ᶠ j in atTop, v j ≤ ENNReal.ofReal (e / 2) :=
    (ENNReal.tendsto_nhds_zero.1 hv) _ (ENNReal.ofReal_pos.2 (half_pos he0))
  filter_upwards [huv, h1] with j h2 h3
  refine h2.trans ((add_le_add h3 (ENNReal.ofReal_le_ofReal (?_ : _ ≤ e / 2))).trans ?_)
  · rw [Real.sq_sqrt (by positivity)]
    have : C * (e / (2 * (C + 1))) = e / 2 * (C / (C + 1)) := by field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact heε

variable {ηs : ℕ → ℝ} (X : ∀ j, Resc F f a N c K (ηs j))

/-- The errors tend to zero for tests that are limits of good tests. -/
theorem lb_err_tendsto (ha : 0 < a) (hf : NiceRep D g f C₀) (hη : Tendsto ηs atTop (𝓝 0)) (n : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ k, Near (testSeq n) (testSeq k) (ENNReal.ofReal δ) ∧ ∀ᶠ j in atTop, (X j).Gd k) :
    Tendsto (fun j => ∫⁻ s in Ioo (X j).σ (X j).h, ‖(X j).dfc (fun _ => 1) 1 n s‖ₑ ^ 2) atTop (𝓝 0) := by
  set B := F.C * Real.exp (N / 2) + C₀ with hB
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (C_nonneg F) (Real.exp_pos _).le) (lb_C0_nonneg hf)
  refine lb_tendsto_of_approx (C := 4 * (1 + (4 + 12 * B) ^ 2)) (by positivity) fun δ hδ => ?_
  obtain ⟨k, hk, hkg⟩ := h δ hδ
  refine ⟨fun j => 2 * ENNReal.ofReal (K k * ηs j), ?_, ?_⟩
  · have := ENNReal.Tendsto.const_mul (lb_const_tendsto hη (K k)) (a := 2) (Or.inr (by norm_num))
    rwa [mul_zero] at this
  filter_upwards [hkg, lb_supp_ev X hη n, lb_supp_ev X hη k] with j h1 h2 h3
  have h4 : ∀ s ∈ Ioo (X j).σ (X j).h, ‖(X j).dfc (fun _ => 1) 1 n s‖ₑ ^ 2
      ≤ (ENNReal.ofReal (4 * δ ^ 2) * ‖(X j).Z s‖ₑ ^ 2 + ENNReal.ofReal (4 * (4 + 12 * B) ^ 2 * δ ^ 2))
        + 2 * ‖(X j).dfc (fun _ => 1) 1 k s‖ₑ ^ 2 := by
    intro s hs
    have h5 := (X j).dfc_near ha hf h2 h3 hδ hk hs
    have h6 := lb_add_sq_le ((X j).dfc (fun _ => 1) 1 n s - (X j).dfc (fun _ => 1) 1 k s) ((X j).dfc (fun _ => 1) 1 k s)
    rw [sub_add_cancel, mul_add] at h6
    refine h6.trans (add_le_add ?_ le_rfl)
    rw [← ofReal_norm, ← ofReal_norm ((X j).Z s), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      lb_two_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖(X j).Z s‖ * δ - (4 + 12 * B) * δ)]
  have hm : AEMeasurable (fun s => ENNReal.ofReal (4 * δ ^ 2) * ‖(X j).Z s‖ₑ ^ 2
      + ENNReal.ofReal (4 * (4 + 12 * B) ^ 2 * δ ^ 2)) (volume.restrict (Ioo (X j).σ (X j).h)) :=
    (((X j).Z_meas.restrict.enorm.pow_const 2).const_mul _).add aemeasurable_const
  refine (setLIntegral_mono' measurableSet_Ioo h4).trans ?_
  rw [lintegral_add_left' hm, lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (by norm_num), setLIntegral_const, add_comm]
  refine add_le_add (by gcongr; exact h1) ?_
  calc _ ≤ ENNReal.ofReal (4 * δ ^ 2) * 1 + ENNReal.ofReal (4 * (4 + 12 * B) ^ 2 * δ ^ 2) * 1 := by
        gcongr
        · exact (setLIntegral_le_lintegral _ _).trans (X j).Z_sq
        · exact (X j).vol_le_one
    _ = _ := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- If all tests near one test are bad, the paths are almost orthogonal to all tests. -/
theorem lb_pair_tendsto (hη : Tendsto ηs atTop (𝓝 0)) {n₀ : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ k, Near (testSeq k) (testSeq n₀) (ENNReal.ofReal δ₀) → ∀ᶠ j in atTop, (X j).Bd k) (n : ℕ) :
    Tendsto (fun j => ∫⁻ s in Ioo (X j).σ (X j).h, ‖∫ y, inner ℝ ((X j).Z s y) (testSeq n y)‖ₑ ^ 2) atTop (𝓝 0) := by
  have hn0 := testSeq_sol n₀
  have hn := testSeq_sol n
  obtain ⟨t, ht, htn⟩ := lb_comb_near hn0.1 hn.1 (half_pos hδ₀)
  set ψ : E3 → E3 := fun x => testSeq n₀ x + t • testSeq n x with hψd
  have hψ : IsSmoothCompactSolenoidal ψ := lb_comb_sol hn0 hn t
  refine lb_tendsto_of_approx (C := 4 / t ^ 2) (by positivity) fun δ hδ => ?_
  obtain ⟨k, hk⟩ : ∃ k, Near (testSeq k) ψ (ENNReal.ofReal (min δ (δ₀ / 2))) :=
    testSeq_dense hψ (ENNReal.ofReal_pos.2 (lt_min hδ (half_pos hδ₀)))
  have hmin : 0 < min δ (δ₀ / 2) := lt_min hδ (half_pos hδ₀)
  have hkb : ∀ᶠ j in atTop, (X j).Bd k := by
    refine h k ?_
    have h1 := Near.trans (testSeq_sol k).1 hψ.1 hn0.1 hk htn
    have h2 : ENNReal.ofReal (min δ (δ₀ / 2)) + ENNReal.ofReal (δ₀ / 2) ≤ ENNReal.ofReal δ₀ := by
      rw [← ENNReal.ofReal_add hmin.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [min_le_right δ (δ₀ / 2)]
    exact ⟨h1.1.trans_le h2, fun i => (h1.2.1 i).trans_le h2, h1.2.2.trans_le h2⟩
  have h0b : ∀ᶠ j in atTop, (X j).Bd n₀ := h n₀ (Near.refl _ (ENNReal.ofReal_pos.2 hδ₀))
  refine ⟨fun j => ENNReal.ofReal (4 / t ^ 2) * (ENNReal.ofReal (K k * ηs j) + ENNReal.ofReal (K n₀ * ηs j)), ?_, ?_⟩
  · have := ENNReal.Tendsto.const_mul ((lb_const_tendsto hη (K k)).add (lb_const_tendsto hη (K n₀)))
      (a := ENNReal.ofReal (4 / t ^ 2)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [add_zero, mul_zero] at this
  filter_upwards [hkb, h0b] with j h1 h2
  set P : ℕ → ℝ → ℝ := fun m s => ∫ y, inner ℝ ((X j).Z s y) (testSeq m y) with hP
  have hPm : ∀ m, AEMeasurable (P m) (volume.restrict (Ioo (X j).σ (X j).h)) := fun m => by
    simp only [hP, ← inner_tLp _ (testSeq_sol m).1]
    exact ((X j).Z_meas.inner aestronglyMeasurable_const).aemeasurable.restrict
  have h4 : ∀ s, ‖P n s‖ₑ ^ 2 ≤ (ENNReal.ofReal (4 / t ^ 2) * ‖P k s‖ₑ ^ 2 + ENNReal.ofReal (4 / t ^ 2) * ‖P n₀ s‖ₑ ^ 2)
      + ENNReal.ofReal (4 / t ^ 2 * δ ^ 2) * ‖(X j).Z s‖ₑ ^ 2 := by
    intro s
    have h5 := lb_pair_near ((X j).Z s) (testSeq_sol k).1 hψ.1 hk.1
    have h6 : ∫ y, inner ℝ ((X j).Z s y) (ψ y) = P n₀ s + t * P n s := by
      rw [hP, ← integral_const_mul, ← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hψd, inner_add_right, inner_smul_right]
      · exact lb_inner_int (D := Dom.space) (Lp.memLp ((X j).Z s)) (test_memLp hn0.1)
      · exact (lb_inner_int (D := Dom.space) (Lp.memLp ((X j).Z s)) (test_memLp hn.1)).const_mul t
    rw [h6] at h5
    change |P k s - (P n₀ s + t * P n s)| ≤ _ at h5
    have h7 : |t * P n s| ≤ ‖(X j).Z s‖ * δ + |P k s| + |P n₀ s| := by
      have h8 : ‖(X j).Z s‖ * min δ (δ₀ / 2) ≤ ‖(X j).Z s‖ * δ := by gcongr; exact min_le_left _ _
      have e : t * P n s = -(P k s - (P n₀ s + t * P n s)) + P k s - P n₀ s := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_neg]
      linarith
    have h9 : (P n s) ^ 2 ≤ 4 / t ^ 2 * |P k s| ^ 2 + 4 / t ^ 2 * |P n₀ s| ^ 2 + 4 / t ^ 2 * δ ^ 2 * ‖(X j).Z s‖ ^ 2 := by
      have h10 := pow_le_pow_left₀ (abs_nonneg _) h7 2
      rw [sq_abs, mul_pow] at h10
      have h11 : (‖(X j).Z s‖ * δ + |P k s| + |P n₀ s|) ^ 2
          ≤ 4 * (|P k s| ^ 2 + |P n₀ s| ^ 2 + δ ^ 2 * ‖(X j).Z s‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(X j).Z s‖ * δ - |P k s|), sq_nonneg (‖(X j).Z s‖ * δ - |P n₀ s|),
          sq_nonneg (|P k s| - |P n₀ s|), sq_nonneg (‖(X j).Z s‖ * δ), sq_nonneg |P k s|, sq_nonneg |P n₀ s|]
      have h12 : (P n s) ^ 2 ≤ 4 * (|P k s| ^ 2 + |P n₀ s| ^ 2 + δ ^ 2 * ‖(X j).Z s‖ ^ 2) / t ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      refine h12.trans (le_of_eq ?_)
      ring
    have h13 : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (|r| ^ 2) := fun r => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    rw [h13, h13, h13, ← ofReal_norm ((X j).Z s), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), sq_abs (P n s)]
    exact ENNReal.ofReal_le_ofReal h9
  refine (lintegral_mono h4).trans ?_
  have hm : AEMeasurable (fun s => ENNReal.ofReal (4 / t ^ 2) * ‖P k s‖ₑ ^ 2
      + ENNReal.ofReal (4 / t ^ 2) * ‖P n₀ s‖ₑ ^ 2) (volume.restrict (Ioo (X j).σ (X j).h)) :=
    (((hPm k).enorm.pow_const 2).const_mul _).add (((hPm n₀).enorm.pow_const 2).const_mul _)
  rw [lintegral_add_left' hm,
    lintegral_add_left' (((hPm k).enorm.pow_const 2).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add]
  refine add_le_add (add_le_add (by gcongr; exact h1) (by gcongr; exact h2)) ?_
  refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (X j).Z_sq) _).trans (le_of_eq (mul_one _))

end NoFeller.Stp
