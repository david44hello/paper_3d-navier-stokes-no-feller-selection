-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Energy
import Mathlib

@[expose] public section

/-!
# Weak derivatives from truncated derivatives, and the gradient of mild solutions
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (IsDeriv fieldMult cutSym isSymbol_cutSym isSymbol_cut_deriv compL2_fieldMult
  fieldMult_fieldMult inner_fieldMult cutSym_mul_of_le conj_cutSym)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

theorem cutF_gradF {n m : ℕ} (h : n ≤ m) (k : Fin 3) (u : L2Field) : cutF n (gradF m k u) = gradF n k u := by
  rw [cutF, gradF, fieldMult_fieldMult (isSymbol_cutSym n) (isSymbol_cut_deriv m k), gradF]
  congr 2; funext ξ; rw [← mul_assoc, cutSym_mul_of_le h]

theorem norm_cutF_le (n : ℕ) (u : L2Field) : ‖cutF n u‖ ≤ ‖u‖ := ForcedHeat.norm_fieldMult_le (isSymbol_cutSym n) u

theorem norm_gradF_mono {n m : ℕ} (h : n ≤ m) (k : Fin 3) (u : L2Field) : ‖gradF n k u‖ ≤ ‖gradF m k u‖ := by
  rw [← cutF_gradF h]; exact norm_cutF_le n _

theorem inner_cutF (n : ℕ) (u v : L2Field) : inner ℝ (cutF n u) v = inner ℝ u (cutF n v) := by
  rw [cutF, inner_fieldMult (isSymbol_cutSym n)]; simp_rw [conj_cutSym]

theorem cutF_cutF (n : ℕ) (u : L2Field) : cutF n (cutF n u) = cutF n u := by
  rw [cutF, fieldMult_fieldMult (isSymbol_cutSym n) (isSymbol_cutSym n)]; simp_rw [cut_mul_cut]

/-- Bounded truncated derivatives give a weak derivative. -/
theorem exists_isDeriv {k : Fin 3} {u : L2Field} {M : ℝ} (hM : ∀ n, ‖gradF n k u‖ ≤ M) : ∃ w, IsDeriv k u w ∧ ‖w‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hpyth : ∀ n m, n ≤ m → ‖gradF m k u - gradF n k u‖ ^ 2 = ‖gradF m k u‖ ^ 2 - ‖gradF n k u‖ ^ 2 := by
    intro n m h
    have h1 : inner ℝ (gradF m k u) (gradF n k u) = ‖gradF n k u‖ ^ 2 := by
      rw [← cutF_gradF h, ← real_inner_self_eq_norm_sq, inner_cutF, cutF_cutF]
    rw [norm_sub_sq_real, h1]; ring
  have hmono : Monotone fun n => ‖gradF n k u‖ ^ 2 := fun n m h => pow_le_pow_left₀ (norm_nonneg _) (norm_gradF_mono h k u) 2
  have hconv := tendsto_atTop_ciSup hmono ⟨M ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hM n) 2⟩
  have hcs : CauchySeq fun n => gradF n k u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hconv.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq] at h1
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hpyth N n hn]
    exact (le_abs_self _).trans_lt h1
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨w, ForcedHeat.isDeriv_of_fieldMult_eq fun n => ?_, le_of_tendsto hw.norm (Eventually.of_forall hM)⟩
  have h1 : Tendsto (fun m => cutF n (gradF m k u)) atTop (𝓝 (cutF n w)) := ((cutF n).continuous.tendsto _).comp hw
  have h2 : Tendsto (fun m => cutF n (gradF m k u)) atTop (𝓝 (gradF n k u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [cutF_gradF hm]
  exact tendsto_nhds_unique h2 h1

theorem Dn_mono (u : L2Field) : Monotone fun n => Dn n u := fun _ _ h =>
  Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_gradF_mono h k u) 2

/-- A field with bounded truncated gradients has a weak gradient. -/
theorem exists_grad_of_Dn {u : L2Field} {M : ℝ} (hM : ∀ n, Dn n u ≤ M) :
    ∃ w : Fin 3 → L2Field, (∀ k, IsDeriv k u (w k)) ∧ ∑ k, ‖w k‖ ^ 2 ≤ 3 * M := by
  have hM0 : 0 ≤ M := (Dn_nonneg 0 u).trans (hM 0)
  have h1 : ∀ k n, ‖gradF n k u‖ ≤ Real.sqrt M := fun k n => by
    refine Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun k => ‖gradF n k u‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)).trans (hM n))
  choose w hw1 hw2 using fun k => exists_isDeriv (h1 k)
  refine ⟨w, hw1, ?_⟩
  calc ∑ k, ‖w k‖ ^ 2 ≤ ∑ _k : Fin 3, M := Finset.sum_le_sum fun k _ => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hw2 k) 2
        rwa [Real.sq_sqrt hM0] at this
    _ = 3 * M := by simp

/-- The integral of the full gradient is finite. -/
theorem lintegral_iSup_Dn {z : ℝ → L2Field} {a b B : ℝ} (hz : ContinuousOn z (Icc a b)) (hab : a ≤ b)
    (hB : ∀ n : ℕ, ∫ t in a..b, Dn n (z t) ≤ B) : ∫⁻ t in Ioc a b, ⨆ n, ENNReal.ofReal (Dn n (z t)) ≤ ENNReal.ofReal B := by
  have hc : ∀ n, ContinuousOn (fun t => Dn n (z t)) (Icc a b) := fun n => (continuous_Dn n).comp_continuousOn hz
  rw [lintegral_iSup']
  · refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun t => Dn_nonneg n _),
      ← intervalIntegral.integral_of_le hab]
    exact ENNReal.ofReal_le_ofReal (hB n)
  · exact fun n => (((hc n).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal
  · exact Eventually.of_forall fun t n m h => ENNReal.ofReal_le_ofReal (Dn_mono (z t) h)

/-- Mild solutions have a weak gradient at almost every time. -/
theorem MildPh.ae_grad {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) :
    ∀ᵐ t ∂(volume.restrict (Ioc a b)), ∃ w : Fin 3 → L2Field, ∀ k, IsDeriv k (z t) (w k) := by
  obtain ⟨B, -, hB⟩ := ph_energy h hg hab
  have h1 := lintegral_iSup_Dn h.cont hab hB
  have hc : ∀ n, AEMeasurable (fun t => ENNReal.ofReal (Dn n (z t))) (volume.restrict (Ioc a b)) := fun n =>
    ((((continuous_Dn n).comp_continuousOn h.cont).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal
  have h2 := ae_lt_top' (AEMeasurable.iSup hc) (h1.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [h2] with t ht
  obtain ⟨w, hw, -⟩ := exists_grad_of_Dn (M := (⨆ n, ENNReal.ofReal (Dn n (z t))).toReal) fun n => by
    rw [← ENNReal.ofReal_le_iff_le_toReal ht.ne]
    exact le_iSup (fun n => ENNReal.ofReal (Dn n (z t))) n
  exact ⟨w, hw⟩

/-- There are times arbitrarily close to the start at which a mild solution has a weak gradient. -/
theorem MildPh.exists_grad {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hg : ContinuousOn g (Icc a b)) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ w : Fin 3 → L2Field, ∀ k, IsDeriv k (z t) (w k) := by
  have h1 := h.ae_grad hg hab.le
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at h1
  have : NeZero (volume.restrict (Ioo a b)) := ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith⟩
  obtain ⟨t, ht, hw⟩ := ((ae_restrict_mem measurableSet_Ioo).and h1).exists
  exact ⟨t, ht, hw⟩

end NoFeller.Spectral
