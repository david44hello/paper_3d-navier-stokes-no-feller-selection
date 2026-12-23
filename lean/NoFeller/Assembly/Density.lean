-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Mollify

@[expose] public section

/-!
# Smooth fields are dense in `H^s ∩ H`
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology Convolution

/-! ### Translations and mollification keep the divergence zero -/

theorem Dom.gradient_shift (D : Dom) {g : E3 → ℝ} (hg : D.IsTest g) (z x : E3) :
    gradient g (D.shift z x) = gradient (fun w => g (w + z)) x := by
  have h1 : gradient (fun w => g (w + z)) x = gradient g (x + z) := by
    simp only [gradient, fderiv_comp_add_right]
  have tor : ∀ (hD : D ≠ .space), gradient g (wrap3 (x + z)) = gradient g (x + z) := by
    intro hD
    obtain ⟨k, hk⟩ := wrap3_eq (x + z)
    have h2 : (fun w => g (w + latt k)) = g := funext fun w => hg.periodic hD k w
    have h3 : gradient (fun w => g (w + latt k)) (x + z) = gradient g (x + z + latt k) := by
      simp only [gradient, fderiv_comp_add_right]
    rw [hk, ← h3, h2]
  rw [h1]
  cases D
  · rfl
  · exact tor (by simp)
  · exact tor (by simp)

theorem Dom.IsTest.translate {D : Dom} {g : E3 → ℝ} (hg : D.IsTest g) (z : E3) :
    D.IsTest fun w => g (w + z) where
  smooth := hg.smooth.comp (contDiff_id.add contDiff_const)
  support h := (hg.support h).comp_homeomorph (Homeomorph.addRight z)
  periodic h k x := by
    rw [show x + latt k + z = x + z + latt k by abel]; exact hg.periodic h k _

theorem Dom.tr_mem_gradients (D : Dom) (z : E3) {f : D.L2} (hf : f ∈ D.gradients) :
    D.tr z f ∈ D.gradients := by
  have q := (D.measurePreserving_shift z).quasiMeasurePreserving
  have h0 := Lp.coeFn_compMeasurePreserving f (D.measurePreserving_shift z)
  rcases hf with ⟨g, hg, hfg⟩ | ⟨hD, c, hc⟩
  · refine Or.inl ⟨_, hg.translate z, ?_⟩
    filter_upwards [h0, q.ae hfg] with x h1 h2
    exact h1.trans (h2.trans (D.gradient_shift hg z x))
  · refine Or.inr ⟨hD, c, ?_⟩
    filter_upwards [h0, q.ae hc] with x h1 h2
    exact h1.trans h2

theorem Dom.mem_sol (D : Dom) (u : D.L2) : u ∈ D.sol ↔ ∀ f ∈ D.gradients, inner ℝ f u = 0 := by
  rw [Dom.sol, Submodule.mem_orthogonal]
  refine ⟨fun h f hf => h f (Submodule.subset_span hf), fun h f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

theorem Dom.tr_mem_sol (D : Dom) (y : E3) {u : D.L2} (hu : u ∈ D.sol) : D.tr y u ∈ D.sol := by
  rw [D.mem_sol] at hu ⊢
  intro f hf
  have h : f = D.tr y (D.tr (-y) f) := by rw [D.tr_tr, add_neg_cancel, D.tr_zero]
  rw [h, (D.tr y).inner_map_map]
  exact hu _ (D.tr_mem_gradients _ hf)

theorem Dom.moll_mem_sol (D : Dom) (φ : ContDiffBump (0 : E3)) {u : D.L2} (hu : u ∈ D.sol) :
    D.moll φ u ∈ D.sol := by
  rw [D.mem_sol]
  intro f hf
  rw [Dom.moll, ← integral_inner (D.integrable_moll φ u)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_smul_right, Pi.zero_apply]
  rw [(D.mem_sol _).1 (D.tr_mem_sol (-y) hu) f hf, mul_zero]

/-! ### Convergence -/

theorem Dom.moll_sub (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) :
    D.moll φ u - u = ∫ y, φ.normed volume y • (D.tr (-y) u - u) := by
  simp only [smul_sub]
  rw [integral_sub (D.integrable_moll φ u) (φ.integrable_normed.smul_const u), integral_smul_const,
    φ.integral_normed, one_smul]
  rfl

theorem Dom.norm_moll_sub_le (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) {r : ℝ}
    (h : ∀ y, ‖y‖ < φ.rOut → ‖D.tr (-y) u - u‖ ≤ r) : ‖D.moll φ u - u‖ ≤ r := by
  rw [D.moll_sub]
  have i1 : Integrable fun y => φ.normed volume y * r := φ.integrable_normed.mul_const r
  refine (norm_integral_le_of_norm_le i1 (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
    by_cases hy : ‖y‖ < φ.rOut
    · exact mul_le_mul_of_nonneg_left (h y hy) (φ.nonneg_normed y)
    · have : φ.normed (volume : Measure E3) y = 0 := by
        by_contra hne
        have : y ∈ Function.support (φ.normed (volume : Measure E3)) := hne
        rw [φ.support_normed_eq, mem_ball_zero_iff] at this
        exact hy this
      simp [this]
  · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem Dom.norm_moll_sub_le_two (D : Dom) (φ : ContDiffBump (0 : E3)) (u : D.L2) :
    ‖D.moll φ u - u‖ ≤ 2 * ‖u‖ :=
  D.norm_moll_sub_le φ u fun y _ => (norm_sub_le _ _).trans (by
    rw [(D.tr (-y)).norm_map]; linarith)

theorem Dom.tr_moll (D : Dom) (φ : ContDiffBump (0 : E3)) (z : E3) (u : D.L2) :
    D.tr z (D.moll φ u) = D.moll φ (D.tr z u) := by
  rw [Dom.moll, Dom.moll]
  have h := (D.tr z).toContinuousLinearMap.integral_comp_comm (D.integrable_moll φ u)
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, D.tr_tr, add_comm]

/-- The bumps with outer radius `1/(n+3)`. -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : E3) :=
  ⟨1 / (2 * (n + 3)), 1 / (n + 3), by positivity, by
    apply one_div_lt_one_div_of_lt <;> nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

theorem bump_rOut (n : ℕ) : (bump n).rOut = 1 / ((n : ℝ) + 3) := rfl

theorem bump_lt (n : ℕ) : (bump n).rOut < 1 / 2 := by
  rw [bump_rOut]
  apply one_div_lt_one_div_of_lt <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_bump : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := by
  simp only [bump_rOut]
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 3)
  refine h.congr fun n => ?_
  simp

theorem Dom.tendsto_moll (D : Dom) (u : D.L2) :
    Tendsto (fun n => ‖D.moll (bump n) u - u‖ₑ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ‖D.moll (bump n) u - u‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    have h1 := (Metric.tendsto_nhds_nhds.1 (D.tendsto_tr_zero u)) (r / 2) (by positivity)
    obtain ⟨d, hd, hd2⟩ := h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 tendsto_bump) d hd
    refine ⟨N, fun n hn => ?_⟩
    have h2 := D.norm_moll_sub_le (bump n) u (r := r / 2) fun y hy => by
      have h3 : dist (-y) 0 < d := by
        rw [dist_zero_right, norm_neg]
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (bump n).rOut_pos] at this
        exact hy.trans this
      have := hd2 h3
      rw [dist_eq_norm] at this
      exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  have h2 := ENNReal.tendsto_ofReal h
  simpa using h2

theorem Dom.tendsto_sobSq_moll (D : Dom) (s : ℝ) (u : D.L2) (hu : D.sobSq s u < ⊤) :
    Tendsto (fun n => D.sobSq s (D.moll (bump n) u - u)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖D.moll (bump n) u - u‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.pow (n := 2) (D.tendsto_moll u)
  have comm : ∀ n y, D.tr y (D.moll (bump n) u - u) - (D.moll (bump n) u - u)
      = D.moll (bump n) (D.tr y u - u) - (D.tr y u - u) := fun n y => by
    have hs : D.moll (bump n) (D.tr y u - u) = D.moll (bump n) (D.tr y u) - D.moll (bump n) u := by
      simp only [Dom.moll, map_sub, smul_sub]
      exact integral_sub (D.integrable_moll _ _) (D.integrable_moll _ _)
    rw [hs, map_sub, D.tr_moll]; abel
  have fin : ∫⁻ y in Metric.ball (0 : E3) 1, sobWeight s y * ‖D.tr y u - u‖ₑ ^ 2 ≠ ⊤ := by
    rw [← D.sobSemi_eq']
    exact ((le_add_left le_rfl).trans_lt hu).ne
  have h2 : Tendsto (fun n => D.sobSemi s ⇑(D.moll (bump n) u - u)) atTop (𝓝 0) := by
    simp only [D.sobSemi_eq']
    have h := tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Metric.ball (0 : E3) 1))
      (F := fun n y => sobWeight s y * ‖D.tr y (D.moll (bump n) u - u) - (D.moll (bump n) u - u)‖ₑ ^ 2)
      (f := fun _ => 0) (fun y => 4 * (sobWeight s y * ‖D.tr y u - u‖ₑ ^ 2))
      (fun n => D.measurable_tr_sub s _)
      (fun n => Eventually.of_forall fun y => by
        simp only [comm]
        have h3 := D.norm_moll_sub_le_two (bump n) (D.tr y u - u)
        have h4 : ‖D.moll (bump n) (D.tr y u - u) - (D.tr y u - u)‖ₑ ≤ 2 * ‖D.tr y u - u‖ₑ := by
          have := ENNReal.ofReal_le_ofReal h3
          rwa [ENNReal.ofReal_mul (by norm_num), ofReal_norm_eq_enorm, ofReal_norm_eq_enorm,
            ENNReal.ofReal_ofNat] at this
        calc _ ≤ sobWeight s y * (2 * ‖D.tr y u - u‖ₑ) ^ 2 := by gcongr
          _ = _ := by ring)
      (by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        exact ENNReal.mul_ne_top (by norm_num) fin)
      (Eventually.of_forall fun y => by
        simp only [comm]
        have h3 : Tendsto (fun n => ‖D.moll (bump n) (D.tr y u - u) - (D.tr y u - u)‖ₑ ^ 2) atTop
            (𝓝 0) := by
          simpa using ENNReal.Tendsto.pow (n := 2) (D.tendsto_moll (D.tr y u - u))
        have h4 := ENNReal.Tendsto.const_mul (a := sobWeight s y) h3
          (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
        simpa using h4)
    simpa using h
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3

/-- Fields with a smooth bounded representative with bounded and square integrable gradient are dense
in `H^s ∩ H`. -/
theorem Dom.exists_smooth_near (D : Dom) (s : ℝ) {u : D.H} (hu : u ∈ D.Hs s) {r : ℝ≥0∞}
    (hr : 0 < r) :
    ∃ g : D.H, D.sobNorm s (g - u) < r ∧ ∃ f : E3 → E3, ContDiff ℝ ∞ f ∧
      (D ≠ .space → ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x) ∧ g.1 =ᵐ[D.vol] f ∧
      (∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) ∧ MemLp (fderiv ℝ f) 2 D.vol := by
  have hu' : D.sobSq s u.1 < ⊤ := by
    rw [← D.sobNorm_sq]; exact ENNReal.pow_lt_top hu
  have h1 : Tendsto (fun n => D.sobSq s (D.moll (bump n) u.1 - u.1) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞) |>.comp
      (D.tendsto_sobSq_moll s u.1 hu')
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    exact h
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hr)).exists
  refine ⟨⟨D.moll (bump n) u.1, D.moll_mem_sol _ u.2⟩, hn, D.mollRep (bump n) u.1,
    D.mollRep_contDiff _ _, fun hD => D.mollRep_periodic hD _ _, D.moll_ae (bump_lt n) _,
    D.mollRep_bounded (bump_lt n) _, D.fderiv_mollRep_memLp (bump_lt n) _⟩

end NoFeller
