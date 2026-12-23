-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Slice
public import NoFeller.LawsLimit.Noise

@[expose] public section

/-!
# The coefficient and the drift at one time
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {χ : E3 → ℝ} {c : ℝ≥0} {ι : Type}

theorem ofReal_sq_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The norm of a square summable family. -/
theorem lp_sq (g : lp (fun _ : ι => D.H) 2) : ‖g‖ₑ ^ 2 = ∑' k, ‖g k‖ₑ ^ 2 := by
  have h1 : HasSum (fun k => ‖g k‖ ^ 2) (‖g‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) g
    simpa using this
  simp only [ofReal_sq_norm]
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) h1.summable]

/-- The part of a family outside the set `F`. -/
noncomputable def tailG (F : Set ι) (g : lp (fun _ : ι => D.H) 2) : ℝ≥0∞ :=
  ∑' k, Fᶜ.indicator (fun k => ‖g k‖ₑ ^ 2) k

theorem tailG_le (F : Set ι) (g : lp (fun _ : ι => D.H) 2) : tailG F g ≤ ‖g‖ₑ ^ 2 := by
  rw [lp_sq]
  exact ENNReal.tsum_le_tsum fun k => indicator_le_self _ _ _

/-- The parts outside of an exhausting sequence of sets tend to zero. -/
theorem tailG_tendsto {F : ℕ → Set ι} (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n) (g : lp (fun _ : ι => D.H) 2) :
    Tendsto (fun n => tailG (F n) g) atTop (𝓝 0) := by
  letI : MeasurableSpace ι := ⊤
  have e : ∀ f : ι → ℝ≥0∞, ∑' k, f k = ∫⁻ k, f k ∂Measure.count := fun f =>
    (lintegral_count' measurable_from_top).symm
  have h1 : ∫⁻ k, ‖g k‖ₑ ^ 2 ∂Measure.count ≠ ⊤ := by rw [← e, ← lp_sq]; simp
  have h2 : ∫⁻ _ : ι, (0 : ℝ≥0∞) ∂Measure.count = 0 := by simp
  simp only [tailG, e]
  rw [← h2]
  refine tendsto_lintegral_of_dominated_convergence (fun k => ‖g k‖ₑ ^ 2) (fun n => measurable_from_top)
    (fun n => Eventually.of_forall fun k => indicator_le_self _ _ _) h1 (Eventually.of_forall fun k => ?_)
  refine tendsto_const_nhds.congr' ((hF k).mono fun n hn => ?_)
  exact (indicator_of_notMem (by simpa using hn) _).symm

/-! ### The Itô correction -/

/-- `∑_{k ∈ F} ∫ χ |g_k|² / 2`. -/
noncomputable def gsum (F : Set ι) (χ : E3 → ℝ) (g : lp (fun _ : ι => D.H) 2) : ℝ :=
  ∑' k, F.indicator (fun k => D.energyOn χ (g k)) k

theorem enorm_energyOn_le (h : Wt χ c) (u : D.H) : ‖D.energyOn χ u‖ₑ ≤ c * ‖u‖ₑ ^ 2 := by
  rw [← ofReal_norm, Real.norm_of_nonneg (energyOn_nonneg h.nonneg u), ofReal_sq_norm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h.energyOn_le u)

theorem gsum_enorm_le (h : Wt χ c) (F : Set ι) (g : lp (fun _ : ι => D.H) 2) :
    ∑' k, ‖F.indicator (fun k => D.energyOn χ (g k)) k‖ₑ ≤ c * ‖g‖ₑ ^ 2 := by
  rw [lp_sq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k ∈ F
  · rw [indicator_of_mem hk]; exact enorm_energyOn_le h _
  · rw [indicator_of_notMem hk]; simp

theorem gsum_summable (h : Wt χ c) (F : Set ι) (g : lp (fun _ : ι => D.H) 2) :
    Summable (F.indicator fun k => D.energyOn χ (g k)) := by
  refine Summable.of_enorm (ne_top_of_le_ne_top ?_ (gsum_enorm_le h F g))
  exact ENNReal.mul_ne_top (by simp) (by simp)

theorem gsum_le (h : Wt χ c) (F : Set ι) (g : lp (fun _ : ι => D.H) 2) : ‖gsum F χ g‖ₑ ≤ c * ‖g‖ₑ ^ 2 :=
  enorm_tsum_le_tsum_enorm.trans (gsum_enorm_le h F g)

theorem gsum_nonneg (h : ∀ x, 0 ≤ χ x) (F : Set ι) (g : lp (fun _ : ι => D.H) 2) : 0 ≤ gsum F χ g :=
  tsum_nonneg fun k => indicator_nonneg (fun k _ => energyOn_nonneg h _) k

theorem gsum_mono (h : Wt χ c) (F : Set ι) (g : lp (fun _ : ι => D.H) 2) : gsum F χ g ≤ gsum univ χ g := by
  refine Summable.tsum_le_tsum (fun k => ?_) (gsum_summable h F g) (gsum_summable h univ g)
  rw [indicator_univ]
  exact indicator_le_self' (fun k _ => energyOn_nonneg h.nonneg _) k

/-- The difference of two Itô corrections. -/
theorem gsum_sub_le (h : Wt χ c) (F : Set ι) {η : ℝ} (hη : 0 < η) (g g' : lp (fun _ : ι => D.H) 2) :
    ‖gsum F χ g - gsum univ χ g'‖ₑ ≤ c * (ENNReal.ofReal η * ‖g'‖ₑ ^ 2 + ENNReal.ofReal (1 + 1 / η) * ‖g - g'‖ₑ ^ 2)
      + c * tailG F g' := by
  rw [gsum, gsum, ← (gsum_summable h F g).tsum_sub (gsum_summable h univ g')]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  rw [lp_sq g', lp_sq (g - g'), tailG, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [indicator_univ]
  by_cases hk : k ∈ F
  · rw [indicator_of_mem hk, indicator_of_notMem (by simpa using hk), mul_zero, add_zero, ofReal_sq_norm,
      ofReal_sq_norm, ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.coe_nonneg, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (h.abs_energyOn_sub_le hη (g k) (g' k))
  · rw [indicator_of_notMem hk, indicator_of_mem (by simpa using hk), zero_sub, enorm_neg]
    exact (enorm_energyOn_le h _).trans le_add_self

/-! ### Linear functionals of the coefficient -/

theorem abs_inner_enorm_le (x y : D.H) : ‖(inner ℝ x y : ℝ)‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm x y)

theorem fun_sq_le (F : Set ι) (g : lp (fun _ : ι => D.H) 2) (κ : D.H) :
    ∑' k, ‖F.indicator (fun k => (inner ℝ (g k) κ : ℝ)) k‖ₑ ^ 2 ≤ ‖κ‖ₑ ^ 2 * ‖g‖ₑ ^ 2 := by
  rw [lp_sq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k ∈ F
  · rw [indicator_of_mem hk, mul_comm, ← mul_pow]
    gcongr; exact abs_inner_enorm_le _ _
  · rw [indicator_of_notMem hk]; simp

theorem fun_sub_le (F : Set ι) (g g' : lp (fun _ : ι => D.H) 2) (κ κ' : D.H) :
    ∑' k, ‖F.indicator (fun k => (inner ℝ (g k) κ : ℝ)) k - inner ℝ (g' k) κ'‖ₑ ^ 2
      ≤ 2 * (‖κ‖ₑ ^ 2 * ‖g - g'‖ₑ ^ 2) + 2 * (‖κ - κ'‖ₑ ^ 2 * ‖g'‖ₑ ^ 2) + ‖κ'‖ₑ ^ 2 * tailG F g' := by
  rw [lp_sq g', lp_sq (g - g'), tailG, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k ∈ F
  · rw [indicator_of_mem hk, indicator_of_notMem (by simpa using hk), mul_zero, add_zero]
    have h1 : (inner ℝ (g k) κ : ℝ) - inner ℝ (g' k) κ' = inner ℝ (g k - g' k) κ + inner ℝ (g' k) (κ - κ') := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [h1]
    refine (enorm_add_sq_le _ _).trans ?_
    have h2 : (g - g') k = g k - g' k := rfl
    rw [h2, mul_comm (‖κ‖ₑ ^ 2), mul_comm (‖κ - κ'‖ₑ ^ 2), ← mul_pow, ← mul_pow]
    gcongr
    · exact abs_inner_enorm_le _ _
    · exact abs_inner_enorm_le _ _
  · rw [indicator_of_notMem hk, indicator_of_mem (by simpa using hk), zero_sub, enorm_neg]
    refine le_trans ?_ le_add_self
    rw [mul_comm, ← mul_pow]
    gcongr; exact abs_inner_enorm_le _ _

/-- The functional of the energy noise: `∫ χ v · g = ⟨g, K v⟩`. -/
noncomputable def wK (h : Wt χ c) (v : D.H) : D.H := D.sol.orthogonalProjectionOnto (h.mul v.1)

theorem inner_wK (h : Wt χ c) (v g : D.H) :
    (inner ℝ g (wK h v) : ℝ) = ∫ x, χ x * inner ℝ (v.1 x) (g.1 x) ∂D.vol := by
  have h1 : (inner ℝ g (wK h v) : ℝ) = inner ℝ g.1 (h.mul v.1) :=
    D.sol.inner_orthogonalProjectionOnto_eq_of_mem_left g (h.mul v.1)
  rw [h1, h.inner_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_comm])

theorem norm_mul_le (h : Wt χ c) (v : D.L2) : ‖h.mul v‖ₑ ≤ c * ‖v‖ₑ := by
  have h1 : ‖h.mul v‖ₑ ^ 2 ≤ (c * ‖v‖ₑ) ^ 2 := by
    rw [Stp.enorm_sq_Lp, mul_pow, Stp.enorm_sq_Lp v, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [(h.memLp v).coeFn_toLp] with x hx
    rw [Wt.mul, hx, enorm_smul, mul_pow]
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h.abs_le x)
  by_contra hlt
  exact absurd h1 (not_le.2 (ENNReal.pow_lt_pow_left (by norm_num) (not_le.1 hlt)))

theorem mul_sub_eq (h : Wt χ c) (u v : D.L2) : h.mul u - h.mul v = h.mul (u - v) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (h.mul u) (h.mul v), (h.memLp u).coeFn_toLp, (h.memLp v).coeFn_toLp,
    (h.memLp (u - v)).coeFn_toLp, Lp.coeFn_sub u v] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, Wt.mul, Wt.mul, Wt.mul, h2, h3, h4, h5, Pi.sub_apply, smul_sub]

theorem enorm_proj_le (f : D.L2) : ‖D.sol.orthogonalProjectionOnto f‖ₑ ≤ ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (D.sol.norm_orthogonalProjectionOnto_apply_le f)

theorem wK_le (h : Wt χ c) (v : D.H) : ‖wK h v‖ₑ ≤ c * ‖v‖ₑ := (enorm_proj_le _).trans (norm_mul_le h v.1)

theorem wK_sub_le (h : Wt χ c) (u v : D.H) : ‖wK h u - wK h v‖ₑ ≤ c * ‖u - v‖ₑ := by
  rw [wK, wK, ← map_sub, mul_sub_eq]
  exact (enorm_proj_le _).trans (norm_mul_le h (u - v).1)

theorem continuous_wK (h : Wt χ c) : Continuous fun v : D.H => wK h v := by
  have h1 : LipschitzWith c fun v : D.H => wK h v := fun u v => by
    rw [edist_eq_enorm_sub, edist_eq_enorm_sub]; exact wK_sub_le h u v
  exact h1.continuous

/-! ### The drift -/

/-- The integrand of the drift. -/
noncomputable def drI (φ u b : E3 → E3) (x : E3) : ℝ := inner ℝ (u x) (lap3 φ x) + inner ℝ (u x) (fderiv ℝ φ x (b x))

/-- **The drift at one time.** -/
theorem drift_bounds {φ : E3 → E3} (hφ : D.IsTest φ) : ∃ C : ℝ≥0, ∀ u b w : D.H,
    ‖D.drift₂ u b φ‖ₑ ≤ C * (‖u‖ₑ * (1 + ‖b‖ₑ)) ∧
    ‖D.drift₂ u b φ - D.drift w φ‖ₑ ≤ C * (‖u - w‖ₑ * (1 + ‖b‖ₑ) + ‖w‖ₑ * ‖b - w‖ₑ) := by
  obtain ⟨B, hB0, hB⟩ := (isTest_fderiv_clm hφ).bdd
  have hl := isTest_memLp (isTest_lap3 hφ) 2
  set l : D.L2 := hl.toLp (lap3 φ) with hldef
  have hle : ∀ᵐ x ∂D.vol, lap3 φ x = l x := hl.coeFn_toLp.mono fun x hx => hx.symm
  set B' : ℝ≥0 := ⟨B, hB0⟩
  have hB' : ∀ x v, ‖fderiv ℝ φ x v‖ₑ ≤ B' * ‖v‖ₑ := fun x v => by
    refine ((fderiv ℝ φ x).le_opNorm_enorm v).trans ?_
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hB x)
  have hin : ∀ x y : E3, ‖(inner ℝ x y : ℝ)‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := fun x y => by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm x y)
  -- the basic bound
  have key : ∀ (e f : D.L2), ∫⁻ x, (‖e x‖ₑ * ‖lap3 φ x‖ₑ + ‖e x‖ₑ * (B' * ‖f x‖ₑ)) ∂D.vol
      ≤ ‖e‖ₑ * ‖l‖ₑ + B' * (‖e‖ₑ * ‖f‖ₑ) := fun e f => by
    have m1 : AEMeasurable (fun x => ‖e x‖ₑ * ‖l x‖ₑ) D.vol := (aesm e).enorm.mul (aesm l).enorm
    have h1 : ∫⁻ x, (‖e x‖ₑ * ‖lap3 φ x‖ₑ + ‖e x‖ₑ * (B' * ‖f x‖ₑ)) ∂D.vol
        = ∫⁻ x, (‖e x‖ₑ * ‖l x‖ₑ + B' * (‖e x‖ₑ * ‖f x‖ₑ)) ∂D.vol := by
      refine lintegral_congr_ae ?_
      filter_upwards [hle] with x hx
      rw [hx]; ring
    rw [h1, lintegral_add_left' m1, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    gcongr
    · exact int_mul_le (aesm e).enorm (aesm l).enorm (int_two e) (int_two l)
    · exact int_mul_le (aesm e).enorm (aesm f).enorm (int_two e) (int_two f)
  have hm : ∀ e f : D.L2, AEStronglyMeasurable (drI φ e f) D.vol := fun e f => by
    refine ((aesm e).inner (isTest_lap3 hφ).smooth.continuous.aestronglyMeasurable).add ((aesm e).inner ?_)
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := E3)).continuous.comp_aestronglyMeasurable
      (((isTest_fderiv_clm hφ).smooth.continuous.aestronglyMeasurable (μ := D.vol)).prodMk (aesm f))
  have hp : ∀ (e f : E3 → E3) x, ‖drI φ e f x‖ₑ ≤ ‖e x‖ₑ * ‖lap3 φ x‖ₑ + ‖e x‖ₑ * (B' * ‖f x‖ₑ) := fun e f x => by
    refine (enorm_add_le _ _).trans (add_le_add (hin _ _) ((hin _ _).trans ?_))
    gcongr; exact hB' _ _
  have hi : ∀ e f : D.L2, Integrable (drI φ e f) D.vol := fun e f => by
    refine ⟨hm e f, (lintegral_mono fun x => hp e f x).trans_lt ((key e f).trans_lt ?_)⟩
    finiteness
  refine ⟨‖l‖₊ + B', fun u b w => ⟨?_, ?_⟩⟩
  · refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun x => hp u.1 b.1 x).trans
      ((key u.1 b.1).trans ?_))
    rw [enorm_coe, enorm_coe]
    push_cast
    calc ‖u‖ₑ * ‖l‖ₑ + B' * (‖u‖ₑ * ‖b‖ₑ) ≤ (‖u‖ₑ * ‖l‖ₑ + B' * (‖u‖ₑ * ‖b‖ₑ)) + (‖l‖ₑ * (‖u‖ₑ * ‖b‖ₑ) + B' * ‖u‖ₑ) :=
          le_self_add
      _ = (‖l‖ₑ + B') * (‖u‖ₑ * (1 + ‖b‖ₑ)) := by ring
  · have e1 : D.drift₂ u b φ - D.drift w φ = ∫ x, (drI φ u.1 b.1 x - drI φ w.1 w.1 x) ∂D.vol :=
      (integral_sub (hi u.1 b.1) (hi w.1 w.1)).symm
    rw [e1]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h1 : ∀ᵐ x ∂D.vol, ‖drI φ u.1 b.1 x - drI φ w.1 w.1 x‖ₑ
        ≤ (‖(u - w).1 x‖ₑ * ‖lap3 φ x‖ₑ + ‖(u - w).1 x‖ₑ * (B' * ‖b.1 x‖ₑ)) + B' * (‖w.1 x‖ₑ * ‖(b - w).1 x‖ₑ) := by
      filter_upwards [Lp.coeFn_sub u.1 w.1, Lp.coeFn_sub b.1 w.1] with x h1 h2
      have h1' : (u - w).1 x = u.1 x - w.1 x := h1
      have h2' : (b - w).1 x = b.1 x - w.1 x := h2
      have h3 : drI φ u.1 b.1 x - drI φ w.1 w.1 x = drI φ (fun x => (u - w).1 x) b.1 x
          + inner ℝ (w.1 x) (fderiv ℝ φ x ((b - w).1 x)) := by
        simp only [drI, h1', h2', map_sub, inner_sub_left, inner_sub_right]; ring
      rw [h3]
      refine (enorm_add_le _ _).trans (add_le_add (hp _ _ x) ((hin _ _).trans ?_))
      calc ‖w.1 x‖ₑ * ‖fderiv ℝ φ x ((b - w).1 x)‖ₑ ≤ ‖w.1 x‖ₑ * (B' * ‖(b - w).1 x‖ₑ) := by gcongr; exact hB' _ _
        _ = _ := by ring
    refine (lintegral_mono_ae h1).trans ?_
    have m2 : AEMeasurable (fun x => B' * (‖w.1 x‖ₑ * ‖(b - w).1 x‖ₑ)) D.vol :=
      ((aesm w.1).enorm.mul (aesm (b - w).1).enorm).const_mul _
    rw [lintegral_add_right' _ m2, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine (add_le_add (key (u - w).1 b.1) (mul_le_mul_right (int_mul_le (aesm w.1).enorm (aesm (b - w).1).enorm
      (int_two w.1) (int_two (b - w).1)) _)).trans ?_
    rw [enorm_coe, enorm_coe, enorm_coe, enorm_coe]
    push_cast
    calc _ ≤ (‖u - w‖ₑ * ‖l‖ₑ + B' * (‖u - w‖ₑ * ‖b‖ₑ) + B' * (‖w‖ₑ * ‖b - w‖ₑ))
          + (‖l‖ₑ * (‖u - w‖ₑ * ‖b‖ₑ) + B' * ‖u - w‖ₑ + ‖l‖ₑ * (‖w‖ₑ * ‖b - w‖ₑ)) := le_self_add
      _ = (‖l‖ₑ + B') * (‖u - w‖ₑ * (1 + ‖b‖ₑ) + ‖w‖ₑ * ‖b - w‖ₑ) := by ring

end NoFeller.Lim
