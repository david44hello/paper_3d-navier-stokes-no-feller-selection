-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockInt
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: one path before and after rescaling
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- A path on `(q, h)` with weighted energy at most `A`, whose residual and noise are smaller than `A` by
the factor `K₀ x`, and whose potential term is at least `c A / (N + 1)`. -/
structure Raw (F : CutFamily Q D ρ) (f : E3 → E3) (a : ℝ) (N : ℕ) (c K₀ x : ℝ) where
  /-- the parameter of the background -/
  b : ℝ
  /-- the scale -/
  T : ℝ
  /-- the initial time -/
  q : ℝ
  /-- the final time -/
  h : ℝ
  /-- the energy -/
  A : ℝ
  /-- the path -/
  w : ℝ → D.H
  /-- the noise -/
  ν : ℕ → ℝ → ℝ
  hb : b ∈ Icc (0 : ℝ) 1
  T_pos : 0 < T
  T_le : T ≤ 1 / 2
  T_x : T ≤ x
  q_ge : T * Real.exp (-N) ≤ q
  q_lt : q < h
  h_le : h ≤ T
  A_pos : 0 < A
  A_le : A ≤ 1
  w_meas : AEStronglyMeasurable w (volume.restrict (Ioo q h))
  ν_meas : ∀ n, AEMeasurable (ν n) (volume.restrict (Ioo q h))
  en : ∫⁻ r in Ioo q h, den a r (w r) ≤ ENNReal.ofReal A
  res : ∫⁻ r in Ioo q h, res2 F f b r ≤ ENNReal.ofReal (K₀ * x * (T ^ (1 / 2 + 2 * a) * A))
  noi : ∀ n, ENNReal.ofReal (wgt n) * ∫⁻ r in Ioo q h, ‖ν n r‖ₑ ^ 2
    ≤ ENNReal.ofReal (K₀ * x * (T ^ (1 / 2 + 2 * a) * A) * T)
  noi0 : ∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) →
    ENNReal.ofReal (wgt n) * ‖ν n q‖ₑ ^ 2 ≤ ENNReal.ofReal (K₀ * x * (T ^ (1 / 2 + 2 * a) * A))
  w0 : ‖w q‖ ^ 2 ≤ 2 * (q ^ (1 / 2 + 2 * a) * A)
  w0_far : T * Real.exp (1 - N) < q → w q = 0
  low : ENNReal.ofReal (c / (N + 1) * A) ≤ ∫⁻ r in Ioo (max q (T * Real.exp (-1))) h,
    ENNReal.ofReal (r ^ (-(1 / 2 + 2 * a))) * pot F f b r (w r)
  eqn : ∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) →
    (∀ r ∈ Ioo q h, D.pair (w r) (D.ext (rtest T n)) = D.pair (w q) (D.ext (rtest T n))
      + (∫ s in q..r, flux F f b s (w s) (D.ext (rtest T n))) + (ν n r - ν n q)) ∨
    ((∀ r ∈ Ioo q h, D.pair (w r) (D.ext (rtest T n)) = ν n r) ∧
      D.pair (w q) (D.ext (rtest T n)) = ν n q)

/-- A path in rescaled time with values in `H`, normalized to energy at most one. -/
structure Resc (F : CutFamily Q D ρ) (f : E3 → E3) (a : ℝ) (N : ℕ) (c : ℝ) (K : ℕ → ℝ) (η : ℝ) where
  /-- the parameter of the background -/
  b : ℝ
  /-- the scale -/
  T : ℝ
  /-- the initial time -/
  σ : ℝ
  /-- the final time -/
  h : ℝ
  /-- the path -/
  z : ℝ → D.H
  /-- the initial value -/
  z0 : D.H
  hb : b ∈ Icc (0 : ℝ) 1
  T_pos : 0 < T
  T_le : T ≤ 1 / 2
  T_small : T ≤ η
  σ_ge : Real.exp (-N) ≤ σ
  σ_le : σ ≤ h
  h_le : h ≤ 1
  z_meas : AEStronglyMeasurable z volume
  z_off : ∀ s, s ∉ Ioo σ h → z s = 0
  z_sq : ∫⁻ s, ‖z s‖ₑ ^ 2 ≤ 1
  z_grad : ∫⁻ s, ENNReal.ofReal T * D.dissip (z s) ≤ 1
  z0_sq : ‖z0‖ ^ 2 ≤ 2 * σ ^ (1 / 2 + 2 * a)
  z0_far : Real.exp (1 - N) < σ → z0 = 0
  low : ENNReal.ofReal (c / (N + 1)) ≤ ∫⁻ s in Ioo (Real.exp (-1)) 1,
    ENNReal.ofReal (s ^ (-(1 / 2 + 2 * a)))
      * ∫⁻ y, ‖Vr F f b T s y‖ₑ ^ 2 * ‖zL D T_pos (z s).1 y‖ₑ ^ 2
  lin_int : ∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) →
    IntegrableOn (fun s => linD (zL D T_pos (z s).1) (Vr F f b T s) (testSeq n)) (Ioo σ h)
  eqn : ∀ n, tsupport (rtest T n) ⊆ Metric.ball 0 (1 / 2) → ∃ μ : ℝ → ℝ,
    ∫⁻ s in Ioo σ h, ‖μ s‖ₑ ^ 2 ≤ ENNReal.ofReal (K n * η) ∧
    ((∀ s ∈ Ioo σ h, D.pair (z s) (D.ext (rtest T n)) = D.pair z0 (D.ext (rtest T n))
      + (∫ r in σ..s, linD (zL D T_pos (z r).1) (Vr F f b T r) (testSeq n)) + μ s) ∨
    ((∀ s ∈ Ioo σ h, D.pair (z s) (D.ext (rtest T n)) = μ s) ∧
      ‖D.pair z0 (D.ext (rtest T n))‖ₑ ^ 2 ≤ ENNReal.ofReal (K n * η)))

/-! ### Time -/

theorem lb_time {T : ℝ} (hT : 0 < T) (G : ℝ → ℝ≥0∞) :
    ∫⁻ s, G (T * s) = ENNReal.ofReal T⁻¹ * ∫⁻ r, G r := by
  have h1 : ∫⁻ s, G (T * s) = ∫⁻ r, G r ∂(Measure.map (fun s : ℝ => T * s) volume) :=
    ((Homeomorph.mulLeft₀ T hT.ne').measurableEmbedding.lintegral_map G).symm
  rw [h1, Real.map_volume_mul_left hT.ne', lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 hT)]

theorem lb_time_Ioo {T : ℝ} (hT : 0 < T) (u v : ℝ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (u / T) (v / T), G (T * s) = ENNReal.ofReal T⁻¹ * ∫⁻ r in Ioo u v, G r := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← lb_time hT]
  refine lintegral_congr fun s => ?_
  have h1 : s ∈ Ioo (u / T) (v / T) ↔ T * s ∈ Ioo u v := by
    rw [mem_Ioo, mem_Ioo, div_lt_iff₀ hT, lt_div_iff₀ hT, mul_comm s T]
  by_cases h2 : T * s ∈ Ioo u v
  · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]
  · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.1 h3)]

/-! ### Multiples of a field -/

theorem lb_enorm_smul_sq (k : ℝ) (w : D.H) : ‖k • w‖ₑ ^ 2 = ENNReal.ofReal (k ^ 2) * ‖w‖ₑ ^ 2 := by
  rw [enorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem lb_dissip_smul {k : ℝ} (hk : k ≠ 0) (w : D.H) :
    D.dissip (k • w) ≤ ENNReal.ofReal (k ^ 2) * D.dissip w := by
  rcases eq_or_ne (D.dissip w) ⊤ with h | h
  · rw [h, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  · obtain ⟨G, hG, hGe⟩ := exists_weakGrad (lt_top_iff_ne_top.2 h)
    have h1 : D.IsWeakGrad (k • w).1 fun i => k • G i := by
      intro φ hφ i
      have h2 : ∫ x, inner ℝ ((k • G i) x) (φ x) ∂D.vol = k * ∫ x, inner ℝ (G i x) (φ x) ∂D.vol := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul k (G i)] with x hx
        rw [hx, Pi.smul_apply, inner_smul_left]; rfl
      have h3 : ∫ x, inner ℝ ((k • w).1 x) (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol
          = k * ∫ x, inner ℝ (w.1 x) (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [lb_coe_smul k w] with x hx
        rw [hx, inner_smul_left]; rfl
      rw [h2, h3, hG φ hφ i, mul_neg]
    refine (iInf₂_le _ h1).trans (le_of_eq ?_)
    rw [hGe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [enorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem lb_pot_smul (b q k : ℝ) (w : D.H) :
    pot F f b q (k • w) = ENNReal.ofReal (k ^ 2) * pot F f b q w := by
  rw [pot, pot, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [lb_coe_smul k w] with x hx
  rw [hx, enorm_smul, mul_pow, ← ofReal_norm k, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  ring

theorem lb_pair_smul (k : ℝ) (w : D.H) (φ : E3 → E3) : D.pair (k • w) φ = k * D.pair w φ := by
  rw [Dom.pair, Dom.pair, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [lb_coe_smul k w] with x hx
  rw [hx, inner_smul_left]; rfl

/-- The pairing in enlarged variables. -/
theorem lb_pair_zoom {T : ℝ} (hT : 0 < T) (w : D.H) (n : ℕ) :
    ∫ y, inner ℝ (zL D hT w.1 y) (testSeq n y) = D.pair w (D.ext (rtest T n)) := by
  rw [zL_inner hT, Dom.pair]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_cell D] with x hx
  rw [ext_apply_cell D _ hx, rtest_eq]

end NoFeller.Stp
