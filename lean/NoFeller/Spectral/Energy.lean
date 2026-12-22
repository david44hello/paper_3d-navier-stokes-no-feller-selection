-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Phys
import Mathlib

@[expose] public section

/-!
# The energy estimate for mild solutions

The equation is cut off at the frequencies `|ξ| ≤ n`, where everything is differentiable in time.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (IsDeriv fieldMult cutSym isSymbol_cutSym isSymbol_cut_deriv compL2_fieldMult
  fieldMult_fieldMult inner_fieldMult cutSym_mul_of_le conj_cutSym)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

/-! ### Truncated operators -/

/-- The projection to low frequencies. -/
noncomputable def cutF (n : ℕ) : L2Field →L[ℝ] L2Field := fieldMult (cutSym n)

/-- The truncated derivative. -/
noncomputable def gradF (n : ℕ) (k : Fin 3) : L2Field →L[ℝ] L2Field := fieldMult fun ξ => cutSym n ξ * derivSym k ξ

/-- The symbol of the truncated Laplacian. -/
noncomputable def lapSym (n : ℕ) (ξ : Space3) : ℂ := ∑ k : Fin 3, (cutSym n ξ * derivSym k ξ) * (cutSym n ξ * derivSym k ξ)

/-- The truncated Laplacian. -/
noncomputable def lapF (n : ℕ) : L2Field →L[ℝ] L2Field := fieldMult (lapSym n)

theorem isSymbol_mul' {m m' : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hm' : IsSymbol m' B') : IsSymbol (fun ξ => m ξ * m' ξ) (B * B') :=
  isSymbol_mul hm hm'

theorem isSymbol_lapSym (n : ℕ) : IsSymbol (lapSym n) (3 * (2 * Real.pi * n * (2 * Real.pi * n))) := by
  have h := fun k => isSymbol_mul' (isSymbol_cut_deriv n k) (isSymbol_cut_deriv n k)
  refine ⟨?_, fun ξ => ?_, fun ξ => ?_⟩
  · unfold lapSym; exact Finset.measurable_fun_sum _ fun k _ => (h k).measurable
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (h k).bound ξ).trans (le_of_eq ?_))
    simp
  · unfold lapSym; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => (h k).herm ξ

theorem cut_mul_cut (n : ℕ) (ξ : Space3) : cutSym n ξ * cutSym n ξ = cutSym n ξ := cutSym_mul_of_le le_rfl ξ

theorem lapSym_eq (n : ℕ) (ξ : Space3) : lapSym n ξ = -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * cutSym n ξ := by
  have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h1 : ∀ k, (cutSym n ξ * derivSym k ξ) * (cutSym n ξ * derivSym k ξ) = cutSym n ξ * derivSym k ξ ^ 2 := fun k => by
    rw [mul_mul_mul_comm, cut_mul_cut]; ring
  unfold lapSym
  simp_rw [h1]
  rw [Fin.sum_univ_three, hn]
  unfold derivSym
  push_cast
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) * cutSym n ξ) * Complex.I_sq

/-- Convergence of all components. -/
theorem tendsto_of_compL2 {ι : Type*} {l : Filter ι} {F : ι → L2Field} {v : L2Field}
    (h : ∀ i, Tendsto (fun t => compL2 i (F t)) l (𝓝 (compL2 i v))) : Tendsto F l (𝓝 v) := by
  have h3 : ∀ v : L2Field, v = ∑ i, ForcedHeat.embL2 i (compL2 i v) := fun v => by
    refine ForcedHeat.ext_compL2 fun i => ?_
    rw [map_sum]; simp_rw [ForcedHeat.compL2_embL2]; simp
  rw [h3 v]
  exact (tendsto_finsetSum _ fun i _ => ((ForcedHeat.embL2 i).continuous.tendsto _).comp (h i)).congr fun t => (h3 _).symm

/-- The heat flow is differentiable on low frequencies. -/
theorem tendsto_heatV_cut (n : ℕ) (u : L2Field) :
    Tendsto (fun t : ℝ => t⁻¹ • (heatV t (cutF n u) - cutF n u)) (𝓝[>] 0) (𝓝 (lapF n u)) := by
  refine tendsto_of_compL2 fun i => ?_
  have h1 : hatL2 (compL2 i (lapF n u)) =ᵐ[volume] fun ξ => -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 (compL2 i (cutF n u)) ξ := by
    rw [lapF, cutF, compL2_fieldMult, compL2_fieldMult]
    filter_upwards [hatL2_mult (isSymbol_lapSym n) (compL2 i u), hatL2_mult (isSymbol_cutSym n) (compL2 i u)] with ξ h1 h2
    rw [h1, h2, lapSym_eq, mul_assoc]
  refine (tendsto_heat_slope h1).congr fun t => ?_
  rw [map_smul, map_sub, compL2_heatV]

/-- The symbol of the truncated drift kernel at lag `h ≥ 0`. -/
noncomputable def rSym (n : ℕ) (h : ℝ) (i j k : Fin 3) (ξ : Space3) : ℂ :=
  heatSym h ξ * (leraySym i j ξ * (cutSym n ξ * derivSym k ξ))

theorem isSymbol_rSym (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (i j k : Fin 3) : IsSymbol (rSym n h i j k) (1 * (2 * (2 * Real.pi * n))) :=
  isSymbol_mul' (isSymbol_heatSym hh) (isSymbol_mul' (isSymbol_leraySym i j) (isSymbol_cut_deriv n k))

/-- The truncated drift kernel. -/
noncomputable def Rh (n : ℕ) (h : ℝ) : Ten →L[ℝ] L2Field := ∑ j, ∑ k, (colOp fun i => mult (rSym n h i j k)).comp (cmp j k)

theorem Rh_apply (n : ℕ) (h : ℝ) (g : Ten) : Rh n h g = ∑ j, ∑ k, colOp (fun i => mult (rSym n h i j k)) (g j k) := by
  simp only [Rh, sum_apply, ContinuousLinearMap.comp_apply, cmp_apply]

theorem cut_driftT (n : ℕ) {h : ℝ} (hh : 0 < h) (g : Ten) : cutF n (driftT h g) = Rh n h g := by
  rw [driftT_apply, Rh_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => L2Field_ext fun i => ?_
  rw [cutF, compL2_fieldMult, compL2_driftJK, compL2_colOp, ForcedHeat.mult_mult (isSymbol_cutSym n) (isSymbol_driftSym hh i j k)]
  congr 2; funext ξ; unfold rSym driftSym; ring

theorem norm_Rh_le (n : ℕ) {h : ℝ} (hh : 0 ≤ h) : ‖Rh n h‖ ≤ 9 * (3 * (1 * (2 * (2 * Real.pi * n)))) := by
  set B := 1 * (2 * (2 * Real.pi * n)) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [Rh_apply]
  have h1 : ∀ j k : Fin 3, ‖colOp (fun i => mult (rSym n h i j k)) (g j k)‖ ≤ 3 * B * ‖g‖ := fun j k =>
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_colOp_le _ hB0 fun i => norm_mult_le (isSymbol_rSym n hh i j k)) _).trans
      (mul_le_mul_of_nonneg_left (norm_cmp_apply_le j k g) (by positivity))
  calc _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖colOp (fun i => mult (rSym n h i j k)) (g j k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, 3 * B * ‖g‖ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
    _ = _ := by simp; ring

theorem continuousOn_Rh_apply (n : ℕ) (g : Ten) : ContinuousOn (fun h => Rh n h g) (Ici 0) := by
  simp only [Rh_apply]
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => fun h₀ hh₀ => ?_
  refine tendsto_colOp _ fun i => ?_
  have hmem : ∀ᶠ h in 𝓝[Ici 0] h₀, (0 : ℝ) ≤ h := self_mem_nhdsWithin
  refine tendsto_mult (hmem.mono fun h hh => isSymbol_rSym n hh i j k) (isSymbol_rSym n hh₀ i j k) (Eventually.of_forall fun ξ => ?_) _
  have hc : Continuous fun h : ℝ => rSym n h i j k ξ := by unfold rSym heatSym; fun_prop
  exact (hc.tendsto h₀).mono_left nhdsWithin_le_nhds

/-! ### Averages -/

/-- Averages of a continuous function of the time and the lag over short intervals. -/
theorem tendsto_avgE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Φ : ℝ × ℝ → E} {t τ : ℝ} (ht : t < τ)
    (hcont : ContinuousOn Φ (Icc t τ ×ˢ Ici 0)) :
    Tendsto (fun k : ℝ => k⁻¹ • ∫ s in Ioo t (t + k), Φ (s, t + k - s)) (𝓝[>] 0) (𝓝 (Φ (t, 0))) := by
  have h0 : ((t, 0) : ℝ × ℝ) ∈ Icc t τ ×ˢ Ici (0 : ℝ) := ⟨⟨le_rfl, ht.le⟩, le_rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hcont (t, 0) h0) (ε / 2) (half_pos hε)
  have hτ' : 0 < min δ (τ - t) := lt_min hδ (sub_pos.2 ht)
  filter_upwards [Ioo_mem_nhdsGT hτ'] with k hk
  have hk1 : k < δ := hk.2.trans_le (min_le_left _ _)
  have hk2 : k < τ - t := hk.2.trans_le (min_le_right _ _)
  have hb : ∀ s ∈ Ioo t (t + k), ‖Φ (s, t + k - s) - Φ (t, 0)‖ ≤ ε / 2 := by
    intro s hs
    have h1 := hd (x := (s, t + k - s)) ⟨⟨hs.1.le, by linarith [hs.2]⟩, mem_Ici.2 (by linarith [hs.2])⟩ (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hs.1]), sub_zero,
        abs_of_pos (by linarith [hs.2])]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [← dist_eq_norm]; exact h1.le
  have hint : IntegrableOn (fun s => Φ (s, t + k - s)) (Ioo t (t + k)) := by
    refine (ContinuousOn.integrableOn_Icc (a := t) (b := t + k) ?_).mono_set Ioo_subset_Icc_self
    exact hcont.comp (f := fun s : ℝ => (s, t + k - s)) (by fun_prop) fun s hs =>
      ⟨⟨hs.1, by linarith [hs.2]⟩, mem_Ici.2 (by linarith [hs.2])⟩
  have hvol : volume.real (Ioo t (t + k)) = k := by
    rw [Real.volume_real_Ioo_of_le (by linarith [hk.1])]; ring
  have e1 : k⁻¹ • (∫ s in Ioo t (t + k), Φ (s, t + k - s)) - Φ (t, 0) =
      k⁻¹ • ∫ s in Ioo t (t + k), (Φ (s, t + k - s) - Φ (t, 0)) := by
    rw [integral_sub hint (integrableOn_const (by simp)), setIntegral_const, hvol, smul_sub, smul_smul, inv_mul_cancel₀ hk.1.ne', one_smul]
  rw [dist_eq_norm, e1, norm_smul, norm_inv, Real.norm_of_nonneg hk.1.le]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo t (t + k)) (by simp) hb
  rw [hvol] at h2
  calc k⁻¹ * _ ≤ k⁻¹ * (ε / 2 * k) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hk.1.le)
    _ = ε / 2 := by have := hk.1.ne'; field_simp
    _ < ε := half_lt_self hε

/-! ### The truncated equation -/

theorem integrableOn_driftT {g : ℝ → Ten} {s t : ℝ} (hg : ContinuousOn g (Icc s t)) :
    IntegrableOn (fun r => driftT (t - r) (g r)) (Ioo s t) := by
  rcases le_or_gt t s with h | h
  · rw [Ioo_eq_empty (not_lt.2 h)]; exact integrableOn_empty
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.mono' ((integrableOn_sing h.le 54).mul_const M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioo
    have hpos : 0 < t - r := sub_pos.2 hr.2
    have hlim : Tendsto (fun r' => t - r') (𝓝[Ioo s t] r) (𝓝 (t - r)) := ((continuous_const.sub continuous_id).tendsto r).mono_left nhdsWithin_le_nhds
    have hnear := hlim.eventually_const_lt (show (t - r) / 2 < t - r by linarith)
    refine tendsto_clm_apply_of_bdd (A := fun r' => driftT (t - r')) (M := 54 * ((t - r) / 2) ^ (-(1 / 2) : ℝ)) ?_ ?_
      ((hg r (Ioo_subset_Icc_self hr)).mono Ioo_subset_Icc_self)
    · filter_upwards [hnear] with r' hr'
      refine (norm_driftT_le (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hr'.le (by norm_num)
    · have e : ∀ h, (t - r) / 2 < h → driftT h (g r) = heatV (h - (t - r) / 2) (driftT ((t - r) / 2) (g r)) := fun h hh => by
        rw [heatV_driftT (by linarith) (by linarith), sub_add_cancel]
      change Tendsto (fun r' => driftT (t - r') (g r)) _ (𝓝 (driftT (t - r) (g r)))
      rw [e (t - r) (by linarith)]
      refine Tendsto.congr' (hnear.mono fun r' hr' => (e _ hr').symm) ?_
      exact tendsto_heatV (hnear.mono fun r' hr' => by linarith) (by linarith) (hlim.sub_const _) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ((driftT _).le_opNorm _).trans (mul_le_mul (norm_driftT_le (sub_pos.2 hr.2)) (hM r (Ioo_subset_Icc_self hr)) (norm_nonneg _)
      (by have := Real.rpow_nonneg (show 0 ≤ t - r by linarith [hr.2]) (-(1 / 2)); positivity))

theorem heatV_cutF {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (u : L2Field) : cutF n (heatV t u) = heatV t (cutF n u) := by
  refine L2Field_ext fun i => ?_
  rw [cutF, compL2_fieldMult, compL2_heatV, compL2_heatV, compL2_fieldMult,
    ForcedHeat.mult_comm_apply (isSymbol_cutSym n) (isSymbol_heatSym ht)]

/-- The low frequencies of a mild solution are differentiable from the right. -/
theorem hasDerivWithinAt_cut {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hg : ContinuousOn g (Icc a b)) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico a b) : HasDerivWithinAt (fun t => cutF n (z t)) (lapF n (z t) - Rh n 0 (g t)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hsub : Tendsto (fun r : ℝ => r - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => r - t := by fun_prop
      simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.2 hr
  have hg' : ContinuousOn g (Icc t b) := hg.mono (Icc_subset_Icc_left ht.1)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => Rh n q.2 (g q.1)) (Icc t b ×ˢ Ici 0) := by
    rintro ⟨s, h₀⟩ ⟨hs, hh₀⟩
    refine tendsto_clm_apply_of_bdd (A := fun q : ℝ × ℝ => Rh n q.2) (v₀ := g s) (M := 9 * (3 * (1 * (2 * (2 * Real.pi * n))))) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq; exact norm_Rh_le n hq.2
    · exact ((continuousOn_Rh_apply n (g s)).comp (f := fun q : ℝ × ℝ => q.2) (s := Icc t b ×ˢ Ici 0) continuousOn_snd fun q hq => hq.2) (s, h₀) ⟨hs, hh₀⟩
    · exact (hg'.comp (f := fun q : ℝ × ℝ => q.1) (s := Icc t b ×ˢ Ici (0 : ℝ)) continuousOn_fst fun q hq => hq.1) (s, h₀) ⟨hs, hh₀⟩
  have t2 := tendsto_avgE ht.2 hcont
  refine (((tendsto_heatV_cut n (z t)).sub t2).comp hsub).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
  have h1 := h.eq t r ht.1 hr.1.le hr.2.le
  have hi := integrableOn_driftT (hg.mono (Icc_subset_Icc ht.1 hr.2.le))
  have h2 : cutF n (z r) = heatV (r - t) (cutF n (z t)) - ∫ s in Ioo t r, Rh n (r - s) (g s) := by
    rw [h1, map_sub, heatV_cutF (sub_nonneg.2 hr.1.le), ← (cutF n).integral_comp_comm hi]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => cut_driftT n (sub_pos.2 hs.2) (g s)
  simp only [Function.comp_apply]
  rw [slope_def_module, h2, add_sub_cancel, ← smul_sub]
  congr 1; abel

/-- The square of the norm of the truncated gradient. -/
noncomputable def Dn (n : ℕ) (u : L2Field) : ℝ := ∑ k, ‖gradF n k u‖ ^ 2

theorem Dn_nonneg (n : ℕ) (u : L2Field) : 0 ≤ Dn n u := Finset.sum_nonneg fun _ _ => by positivity

theorem conj_cut_deriv (n : ℕ) (k : Fin 3) (ξ : Space3) : conj (cutSym n ξ * derivSym k ξ) = -1 * (cutSym n ξ * derivSym k ξ) := by
  rw [map_mul, conj_cutSym]
  unfold derivSym
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  ring

theorem fieldMult_neg_one {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (u : L2Field) : fieldMult (fun ξ => -1 * m ξ) u = -fieldMult m u := by
  refine L2Field_ext fun i => ?_
  rw [compL2_fieldMult, map_neg, compL2_fieldMult]
  have hm1 : IsSymbol (fun ξ => -1 * m ξ) B := ⟨hm.measurable.const_mul _, fun ξ => by simpa using hm.bound ξ, fun ξ => by simp [hm.herm]⟩
  refine hatL2_injective ?_
  have hneg : hatL2 (-mult m (compL2 i u)) = -hatL2 (mult m (compL2 i u)) := map_neg hatIso _
  rw [hneg]
  refine Lp.ext ?_
  filter_upwards [hatL2_mult hm1 (compL2 i u), hatL2_mult hm (compL2 i u), Lp.coeFn_neg (hatL2 (mult m (compL2 i u)))] with ξ h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2]; ring

theorem inner_lapF (n : ℕ) (u : L2Field) : inner ℝ (cutF n u) (lapF n u) = -Dn n u := by
  have h1 : lapF n u = ∑ k, gradF n k (gradF n k u) := by
    refine L2Field_ext fun i => ?_
    rw [lapF, compL2_fieldMult, map_sum]
    have h2 : ∀ k, compL2 i (gradF n k (gradF n k u)) = mult (fun ξ => (cutSym n ξ * derivSym k ξ) * (cutSym n ξ * derivSym k ξ)) (compL2 i u) := fun k => by
      rw [gradF, compL2_fieldMult, compL2_fieldMult, ForcedHeat.mult_mult (isSymbol_cut_deriv n k) (isSymbol_cut_deriv n k)]
    simp_rw [h2]
    refine hatL2_injective (Lp.ext ?_)
    have h3 := fun k => isSymbol_mul' (isSymbol_cut_deriv n k) (isSymbol_cut_deriv n k)
    filter_upwards [hatL2_mult (isSymbol_lapSym n) (compL2 i u), ForcedHeat.hatL2_sum_three fun k => mult (fun ξ => (cutSym n ξ * derivSym k ξ) * (cutSym n ξ * derivSym k ξ)) (compL2 i u),
      eventually_all.2 fun k => hatL2_mult (h3 k) (compL2 i u)] with ξ a b c
    rw [a, b, lapSym, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (c k).symm
  have h2 : ∀ k v, inner ℝ v (gradF n k (gradF n k u)) = -inner ℝ (gradF n k v) (gradF n k u) := fun k v => by
    rw [real_inner_comm, gradF, inner_fieldMult (isSymbol_cut_deriv n k)]
    simp_rw [conj_cut_deriv]
    rw [fieldMult_neg_one (isSymbol_cut_deriv n k), inner_neg_right, real_inner_comm]
  have h3 : ∀ k, gradF n k (cutF n u) = gradF n k u := fun k => by
    rw [gradF, cutF, fieldMult_fieldMult (isSymbol_cut_deriv n k) (isSymbol_cutSym n)]
    congr 2; funext ξ; rw [mul_right_comm, cut_mul_cut]
  rw [h1, inner_sum, Dn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2, h3, real_inner_self_eq_norm_sq]

theorem abs_inner_Rh_le (n : ℕ) (u : L2Field) (g : Ten) : |inner ℝ (cutF n u) (Rh n 0 g)| ≤ 18 * (∑ k, ‖gradF n k u‖) * ‖g‖ := by
  have h1 : ∀ i j k : Fin 3, |inner ℝ (compL2 i (cutF n u)) (mult (rSym n 0 i j k) (g j k))| ≤ 2 * ‖gradF n k u‖ * ‖g‖ := by
    intro i j k
    have e : inner ℝ (compL2 i (cutF n u)) (mult (rSym n 0 i j k) (g j k)) = inner ℝ (mult (leraySym i j) (compL2 i (-gradF n k u))) (g j k) := by
      rw [real_inner_comm, inner_mult (isSymbol_rSym n le_rfl i j k), real_inner_comm]
      congr 1
      have e5 : -gradF n k u = fieldMult (fun ξ => -1 * (cutSym n ξ * derivSym k ξ)) u := (fieldMult_neg_one (isSymbol_cut_deriv n k) u).symm
      rw [e5, cutF, compL2_fieldMult, compL2_fieldMult]
      have hm1 : IsSymbol (fun ξ => -1 * (cutSym n ξ * derivSym k ξ)) (2 * Real.pi * n) :=
        ⟨(isSymbol_cut_deriv n k).measurable.const_mul _, fun ξ => by simpa using (isSymbol_cut_deriv n k).bound ξ,
          fun ξ => by simp only [(isSymbol_cut_deriv n k).herm]; simp⟩
      rw [ForcedHeat.mult_mult (isSymbol_leraySym i j) hm1,
        ForcedHeat.mult_mult (isSymbol_conj (isSymbol_rSym n le_rfl i j k)) (isSymbol_cutSym n)]
      congr 2; funext ξ
      have h2 : conj (leraySym i j ξ) = leraySym i j ξ := congrFun (conj_leraySym i j) ξ
      have h3 : heatSym 0 ξ = 1 := congrFun heatSym_zero ξ
      simp only [rSym, h3, one_mul]
      rw [map_mul, h2, conj_cut_deriv]
      linear_combination (-leraySym i j ξ * derivSym k ξ) * cut_mul_cut n ξ
    rw [e]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (norm_cmp_apply_le j k g) (norm_nonneg _) (by positivity))
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_mult_le (isSymbol_leraySym i j)) _).trans ?_
    refine mul_le_mul_of_nonneg_left ((norm_compL2_le i _).trans (norm_neg _).le) (by norm_num)
  have h2 : inner ℝ (cutF n u) (Rh n 0 g) = ∑ j, ∑ k, ∑ i, inner ℝ (compL2 i (cutF n u)) (mult (rSym n 0 i j k) (g j k)) := by
    rw [Rh_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_eq_sum_compL2]
    exact Finset.sum_congr rfl fun i _ => by rw [compL2_colOp]
  rw [h2]
  calc _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, 2 * ‖gradF n k u‖ * ‖g‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i j k)
    _ = _ := by simp [Fin.sum_univ_three]; ring

theorem continuous_Dn (n : ℕ) : Continuous (Dn n) := by
  unfold Dn; exact continuous_finsetSum _ fun k _ => ((gradF n k).continuous.norm).pow 2

/-- The energy estimate, uniform in the frequency cutoff. -/
theorem ph_energy {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∫ t in a..b, Dn n (z t) ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  refine ⟨Z ^ 2 + (b - a) * (972 * M ^ 2), by have := sub_nonneg.2 hab; positivity, fun n => ?_⟩
  have hYc : ContinuousOn (fun t => ‖cutF n (z t)‖ ^ 2) (Icc a b) := (((cutF n).continuous.comp_continuousOn h.cont).norm).pow 2
  have hd : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun t => ‖cutF n (z t)‖ ^ 2) (2 * inner ℝ (cutF n (z t)) (lapF n (z t) - Rh n 0 (g t))) (Ioi t) t :=
    fun t ht => (hasDerivWithinAt_cut h hg n (Ioo_subset_Ico_self ht)).norm_sq
  have hd' : ContinuousOn (fun t => 2 * inner ℝ (cutF n (z t)) (lapF n (z t) - Rh n 0 (g t))) (Icc a b) := by
    refine continuousOn_const.mul (ContinuousOn.inner ((cutF n).continuous.comp_continuousOn h.cont) ?_)
    exact ((lapF n).continuous.comp_continuousOn h.cont).sub ((Rh n 0).continuous.comp_continuousOn hg)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hYc hd (hd'.intervalIntegrable_of_Icc hab)
  have hpt : ∀ t ∈ Icc a b, Dn n (z t) ≤ -(2 * inner ℝ (cutF n (z t)) (lapF n (z t) - Rh n 0 (g t))) + 972 * M ^ 2 := by
    intro t ht
    have h1 := (abs_le.1 (abs_inner_Rh_le n (z t) (g t))).1
    have h2 : 18 * (∑ k, ‖gradF n k (z t)‖) * ‖g t‖ ≤ 18 * (∑ k, ‖gradF n k (z t)‖) * M :=
      mul_le_mul_of_nonneg_left (hM t ht) (by positivity)
    rw [inner_sub_right, inner_lapF]
    unfold Dn
    rw [Fin.sum_univ_three] at h1 h2 ⊢
    nlinarith [sq_nonneg (‖gradF n 0 (z t)‖ - 18 * M), sq_nonneg (‖gradF n 1 (z t)‖ - 18 * M), sq_nonneg (‖gradF n 2 (z t)‖ - 18 * M)]
  have hDc : ContinuousOn (fun t => Dn n (z t)) (Icc a b) := (continuous_Dn n).comp_continuousOn h.cont
  set Q : ℝ → ℝ := fun t => 2 * inner ℝ (cutF n (z t)) (lapF n (z t) - Rh n 0 (g t)) with hQ
  have i1 : IntervalIntegrable (fun t => -Q t) volume a b := hd'.neg.intervalIntegrable_of_Icc hab
  have h3 : ∫ t in a..b, Dn n (z t) ≤ ∫ t in a..b, (-Q t + 972 * M ^ 2) :=
    intervalIntegral.integral_mono_on hab (hDc.intervalIntegrable_of_Icc hab) (i1.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_neg, hFTC,
    intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 : ‖cutF n (z a)‖ ^ 2 ≤ Z ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((ForcedHeat.norm_fieldMult_le (isSymbol_cutSym n) _).trans (hZ a ⟨le_rfl, hab⟩)) 2
  have h5 : 0 ≤ ‖cutF n (z b)‖ ^ 2 := by positivity
  linarith

end NoFeller.Spectral
