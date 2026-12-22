-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.BlowLim
public import NoFeller.Stopped.BlowEhr
import Mathlib

@[expose] public section

/-!
# Section 6: strong convergence of the rescaled paths on balls
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-! ### The local compactness inequality in `ℝ≥0∞` -/

theorem ofReal_norm_sq {F : Type*} [NormedAddCommGroup F] (x : F) : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem local_ehrling_enn {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → L2Field) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ (u : L2Field) (g : Fin 3 → L2Field),
      GradOn (R + 4) u g → ∫⁻ y in Metric.ball (0 : E3) R, ‖u y‖ₑ ^ 2 ≤
        ε * (‖u‖ₑ ^ 2 + ∑ i, ‖g i‖ₑ ^ 2) + C * ∑ n, ‖(inner ℝ u (e n) : ℝ)‖ₑ ^ 2 := by
  obtain ⟨ι, hι, e, C, hC, h⟩ := local_ehrling hR (NNReal.coe_pos.2 hε)
  refine ⟨ι, hι, e, ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun u g hg => ?_⟩
  rw [AubinLions.lintegral_enorm_sq ((Lp.memLp u).restrict _)]
  refine (ENNReal.ofReal_le_ofReal (h u g hg)).trans (le_of_eq ?_)
  have h1 : 0 ≤ ∑ i, ‖g i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ n, (inner ℝ u (e n) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := fun x => by
    rw [← ofReal_norm_sq x, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hC h2), ENNReal.ofReal_mul (NNReal.coe_nonneg ε),
    ENNReal.ofReal_mul hC, ENNReal.ofReal_add (sq_nonneg _) h1,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ofReal_norm_sq, ENNReal.ofReal_coe_nnreal]
  simp only [ofReal_norm_sq, h3, enorm_norm]

/-! ### Restriction to a ball -/

/-- Restriction of a curve to a ball. -/
noncomputable def ballL (κ R : ℝ) : Lp L2Field 2 (tim κ) →L[ℝ]
    Lp (Lp E3 2 ((volume : Measure E3).restrict (Metric.ball 0 R))) 2 (tim κ) :=
  (LpToLpRestrictCLM E3 E3 ℝ (volume : Measure E3) 2 (Metric.ball 0 R)).compLpL 2 (tim κ)

theorem enorm_ballL_sq (κ R : ℝ) (f : Lp L2Field 2 (tim κ)) :
    ‖ballL κ R f‖ₑ ^ 2 = ∫⁻ s, (∫⁻ y in Metric.ball (0 : E3) R, ‖(f s : L2Field) y‖ₑ ^ 2) ∂(tim κ) := by
  rw [enorm_sq_Lp]
  refine lintegral_congr_ae ?_
  filter_upwards [(LpToLpRestrictCLM E3 E3 ℝ (volume : Measure E3) 2 (Metric.ball 0 R)).coeFn_compLpL
    (p := 2) f] with s hs
  rw [ballL, hs, enorm_sq_Lp]
  refine lintegral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Metric.ball (0 : E3) R) (f s)] with y hy
  rw [hy]

/-! ### Strong convergence from weak convergence and smallness of the differences -/

theorem tendsto_zero_of_split {a : ℕ × ℕ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∃ b : ℕ × ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ p in atTop, a p ≤ δ * M + b p) :
    Tendsto a atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hM hε2.ne'
  obtain ⟨b, hb, hab⟩ := h δ hδ
  filter_upwards [hab, ENNReal.tendsto_nhds_zero.1 hb (ε / 2) hε2] with p h1 h2
  calc a p ≤ δ * M + b p := h1
    _ ≤ ε / 2 + ε / 2 := add_le_add hδε.le h2
    _ = ε := ENNReal.add_halves ε

theorem tendsto_diff_sq {F : Type*} [NormedAddCommGroup F] {x : ℕ → F} (h : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ‖x p.1 - x p.2‖ₑ ^ 2) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  have h3 := (h.comp tendsto_fst).sub (h.comp (tendsto_snd (f := atTop) (g := atTop)))
  rw [sub_zero] at h3
  have h4 := ENNReal.Tendsto.pow (n := 2) h3.enorm
  rwa [enorm_zero, zero_pow two_ne_zero] at h4

theorem WTo.strong_of_cauchy {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {x : ℕ → E} {v : E} (h : WTo x v)
    (T : E →L[ℝ] G) (hsq : Tendsto (fun p : ℕ × ℕ => ‖T (x p.1 - x p.2)‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => T (x j)) atTop (𝓝 (T v)) := by
  have hcau : CauchySeq fun j => T (x j) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_zero_of_sq hsq)
    refine h1.congr fun p => ?_
    rw [Function.comp_apply, map_sub, toReal_enorm, dist_eq_norm]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  rwa [(h.clm T).eq_of_tendsto hg]

theorem WTo.strong_sq {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {x : ℕ → E} {v : E} (h : WTo x v)
    (T : E →L[ℝ] G) (hsq : Tendsto (fun p : ℕ × ℕ => ‖T (x p.1 - x p.2)‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => ‖T (x j - v)‖ₑ ^ 2) atTop (𝓝 0) := by
  have h2 := (h.strong_of_cauchy T hsq).sub_const (T v)
  rw [sub_self] at h2
  have h3 := ENNReal.Tendsto.pow (n := 2) h2.enorm
  rw [enorm_zero, zero_pow two_ne_zero] at h3
  refine h3.congr fun j => ?_
  rw [map_sub]

/-- The energy of a curve on a ball. -/
noncomputable def ballN (κ R : ℝ) (f : Lp L2Field 2 (tim κ)) : ℝ≥0∞ :=
  ∫⁻ s, (∫⁻ y in Metric.ball (0 : E3) R, ‖(f s : L2Field) y‖ₑ ^ 2) ∂(tim κ)

theorem ballN_strong {κ R : ℝ} {x : ℕ → Lp L2Field 2 (tim κ)} {v : Lp L2Field 2 (tim κ)} (h : WTo x v)
    (hsq : Tendsto (fun p : ℕ × ℕ => ballN κ R (x p.1 - x p.2)) atTop (𝓝 0)) :
    Tendsto (fun j => ballN κ R (x j - v)) atTop (𝓝 0) := by
  have h1 := h.strong_sq (ballL κ R) (hsq.congr fun p => (enorm_ballL_sq κ R _).symm)
  exact h1.congr fun j => enorm_ballL_sq κ R _

section Strong

variable {U : ℝ → E3 → E3} {κ : ℝ} {W : Blow U κ} {sub : ℕ → ℕ} {θ0 σ0 h0 : ℝ} {z0 : L2Field}
  {Z : Lp L2Field 2 (tim κ)}

/-- The gradient at almost every time, with the value zero outside the interval. -/
theorem Blow.grad_all (W : Blow U κ) (R : ℝ) : ∀ᶠ j in atTop, ∀ᵐ s, ∃ g : Fin 3 → L2Field,
    ∑ i, ‖g i‖ₑ ^ 2 ≤ W.G j s ∧ GradOn R (W.z j s) g := by
  filter_upwards [W.grad R] with j hj
  filter_upwards [hj] with s hs
  by_cases h : s ∈ Ioo (W.σ j) (W.h j)
  · exact hs h
  · refine ⟨0, by simp, ?_⟩
    rw [W.z_off j s h]
    exact GradOn.zero R

/-- The local compactness inequality for the difference of two paths. -/
theorem Blow.ballL_sub_le (W : Blow U κ) {R : ℝ} {ε : ℝ≥0} {ι : Type} [Fintype ι] {e : ι → L2Field} {C : ℝ≥0∞}
    (hC : C ≠ ⊤)
    (hE : ∀ (u : L2Field) (g : Fin 3 → L2Field), GradOn (R + 4) u g →
      ∫⁻ y in Metric.ball (0 : E3) R, ‖u y‖ₑ ^ 2 ≤
        ε * (‖u‖ₑ ^ 2 + ∑ i, ‖g i‖ₑ ^ 2) + C * ∑ n, ‖(inner ℝ u (e n) : ℝ)‖ₑ ^ 2)
    {j k : ℕ} (hj : ∀ᵐ s, ∃ g : Fin 3 → L2Field, ∑ i, ‖g i‖ₑ ^ 2 ≤ W.G j s ∧ GradOn (R + 4) (W.z j s) g)
    (hk : ∀ᵐ s, ∃ g : Fin 3 → L2Field, ∑ i, ‖g i‖ₑ ^ 2 ≤ W.G k s ∧ GradOn (R + 4) (W.z k s) g) :
    ballN κ R (W.ZL j - W.ZL k) ≤
      ε * (8 * W.M) + C * ∑ n, ‖pairL (tim κ) (e n) (W.ZL j - W.ZL k)‖ₑ ^ 2 := by
  have sub_le : ∀ {F : Type} [NormedAddCommGroup F] (a b : F), ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
    intro F _ a b
    have := enorm_add_sq_le a (-b)
    rwa [← sub_eq_add_neg, enorm_neg] at this
  rw [ballN]
  have hpt : ∀ᵐ s ∂(tim κ), ∫⁻ y in Metric.ball (0 : E3) R, ‖((W.ZL j - W.ZL k : Lp L2Field 2 (tim κ)) s : L2Field) y‖ₑ ^ 2 ≤
      ε * (2 * (‖W.z j s‖ₑ ^ 2 + ‖W.z k s‖ₑ ^ 2) + 2 * (W.G j s + W.G k s))
        + C * ∑ n, ‖pairL (tim κ) (e n) (W.ZL j - W.ZL k) s‖ₑ ^ 2 := by
    filter_upwards [ae_restrict_of_ae hj, ae_restrict_of_ae hk, W.ZL_ae j, W.ZL_ae k,
      Lp.coeFn_sub (W.ZL j) (W.ZL k), ae_all_iff.2 fun n => pairL_ae (e n) (W.ZL j - W.ZL k)]
      with s ⟨g, hg, hg'⟩ ⟨g', hg2, hg2'⟩ h1 h2 h3 h4
    simp only [h4]
    rw [h3, Pi.sub_apply, h1, h2]
    refine (hE _ _ (hg'.sub hg2')).trans (add_le_add (mul_le_mul' le_rfl (add_le_add (sub_le _ _) ?_)) le_rfl)
    calc ∑ i, ‖(g - g') i‖ₑ ^ 2 ≤ ∑ i, 2 * (‖g i‖ₑ ^ 2 + ‖g' i‖ₑ ^ 2) :=
          Finset.sum_le_sum fun i _ => sub_le _ _
      _ = 2 * (∑ i, ‖g i‖ₑ ^ 2 + ∑ i, ‖g' i‖ₑ ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have hpm : ∀ n, AEMeasurable (fun s => ‖pairL (tim κ) (e n) (W.ZL j - W.ZL k) s‖ₑ ^ 2) (tim κ) := fun n =>
    (Lp.aestronglyMeasurable _).enorm.pow_const 2
  have hzm : ∀ i, AEMeasurable (fun s => ‖W.z i s‖ₑ ^ 2) (tim κ) := fun i =>
    (W.z_meas i).restrict.enorm.pow_const 2
  have hGm : ∀ i, AEMeasurable (W.G i) (tim κ) := fun i => (W.G_meas i).restrict
  have hG2 : AEMeasurable (fun s => 2 * (W.G j s + W.G k s)) (tim κ) := ((hGm j).add (hGm k)).const_mul 2
  have hGi : ∀ i, ∫⁻ s, W.G i s ∂(tim κ) ≤ W.M := fun i =>
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (W.G_int i)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right' _ ((Finset.aemeasurable_fun_sum _ fun n _ => hpm n).const_mul C),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ hC,
    lintegral_finsetSum' _ fun n _ => hpm n,
    lintegral_add_right' _ hG2, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp), lintegral_add_left' (hzm j), lintegral_add_left' (hGm j)]
  have hs : ∀ n, ‖pairL (tim κ) (e n) (W.ZL j - W.ZL k)‖ₑ ^ 2 =
      ∫⁻ s, ‖pairL (tim κ) (e n) (W.ZL j - W.ZL k) s‖ₑ ^ 2 ∂(tim κ) := fun n => enorm_sq_Lp _
  simp only [hs]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  calc _ ≤ 2 * ((W.M : ℝ≥0∞) + W.M) + 2 * ((W.M : ℝ≥0∞) + W.M) :=
        add_le_add (mul_le_mul' le_rfl (add_le_add (W.lint_le j) (W.lint_le k)))
          (mul_le_mul' le_rfl (add_le_add (hGi j) (hGi k)))
    _ = 8 * W.M := by ring

/-- The pairings of the differences tend to zero. -/
theorem Blow.Ext.pair_diff (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) (e : L2Field) :
    Tendsto (fun p : ℕ × ℕ => ‖pairL (tim κ) e (W.ZL (sub p.1) - W.ZL (sub p.2))‖ₑ ^ 2) atTop (𝓝 0) := by
  have h1 : ∀ p : ℕ × ℕ, pairL (tim κ) e (W.ZL (sub p.1) - Z) - pairL (tim κ) e (W.ZL (sub p.2) - Z) =
      pairL (tim κ) e (W.ZL (sub p.1) - W.ZL (sub p.2)) := fun p => by
    have h2 := (pairL (tim κ) e).map_sub (W.ZL (sub p.1) - Z) (W.ZL (sub p.2) - Z)
    rw [sub_sub_sub_cancel_right] at h2
    exact h2.symm
  have h3 := tendsto_diff_sq (H.pair_all hκ hU hUb e)
  simp only [h1] at h3
  exact h3

/-- The paths converge strongly on every ball. -/
theorem Blow.Ext.strong (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => ballN κ R (W.ZL (sub j) - Z)) atTop (𝓝 0) := by
  refine ballN_strong H.Z_lim ?_
  refine tendsto_zero_of_split (M := 8 * W.M) (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) fun δ hδ => ?_
  obtain ⟨ι, hι, e, C, hC, hE⟩ := local_ehrling_enn hR hδ
  refine ⟨fun p => C * ∑ n, ‖pairL (tim κ) (e n) (W.ZL (sub p.1) - W.ZL (sub p.2))‖ₑ ^ 2, ?_, ?_⟩
  · have h1 := tendsto_finsetSum Finset.univ fun n _ => H.pair_diff hκ hU hUb (e n)
    rw [Finset.sum_const_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := C) h1 (Or.inr hC)
    rw [mul_zero] at h2
    exact h2
  · have hg := H.mono.tendsto_atTop.eventually (W.grad_all (R + 4))
    rw [← prod_atTop_atTop_eq]
    filter_upwards [hg.prod_mk hg] with p hp
    exact W.ballL_sub_le hC hE hp.1 hp.2

/-- The same statement with integrals. -/
theorem Blow.Ext.strong_lint (H : W.Ext sub θ0 σ0 h0 z0 Z) (hκ : 0 < κ) (hU : Continuous (Function.uncurry U))
    {CU : ℝ} (hUb : ∀ τ y, ‖U τ y‖ ≤ CU) (R : ℝ) :
    Tendsto (fun j => ∫⁻ s, ∫⁻ y in Metric.ball (0 : E3) R, ‖W.z (sub j) s y - limZ σ0 h0 Z s y‖ₑ ^ 2)
      atTop (𝓝 0) := by
  rcases le_or_gt R 0 with hR | hR
  · simp only [Metric.ball_eq_empty.2 hR, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero]
    exact tendsto_const_nhds
  refine (H.strong hκ hU hUb hR).congr fun j => ?_
  rw [ballN]
  have h3 : ∀ s, s ∉ Icc κ 1 →
      ∫⁻ y in Metric.ball (0 : E3) R, ‖W.z (sub j) s y - limZ σ0 h0 Z s y‖ₑ ^ 2 = 0 := by
    intro s hs
    rw [W.z_off (sub j) s fun h => hs ⟨(W.σ_ge _).trans h.1.le, h.2.le.trans (W.h_le _)⟩, limZ,
      indicator_of_notMem fun h => hs (H.Ioo_subset h)]
    simp
  rw [← setLIntegral_eq_of_support_subset (s := Icc κ 1) fun s hs => by_contra fun h => hs (h3 s h)]
  refine lintegral_congr_ae ?_
  filter_upwards [H.limZ_ae hκ hU hUb, W.ZL_ae (sub j), Lp.coeFn_sub (W.ZL (sub j)) Z] with s h4 h5 h6
  rw [h6, Pi.sub_apply, h5, h4]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_sub (W.z (sub j) s) (limZ σ0 h0 Z s)] with y hy
  rw [hy, Pi.sub_apply]

end Strong

end NoFeller.Stp
