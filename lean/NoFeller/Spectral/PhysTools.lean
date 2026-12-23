-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Coef
import Mathlib

@[expose] public section

/-!
# Linear operations and limits for mild solutions in physical variables
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

theorem MildPh.sub {g g' : ℝ → Ten} {a b : ℝ} {z z' : ℝ → L2Field} (h : MildPh g a b z) (h' : MildPh g' a b z')
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b)) : MildPh (fun t => g t - g' t) a b fun t => z t - z' t := by
  refine ⟨h.cont.sub h'.cont, fun s t h1 h2 h3 => ?_⟩
  have i1 := integrableOn_driftT (hg.mono (Icc_subset_Icc h1 h3))
  have i2 := integrableOn_driftT (hg'.mono (Icc_subset_Icc h1 h3))
  simp only [map_sub]
  rw [integral_sub i1 i2, h.eq s t h1 h2 h3, h'.eq s t h1 h2 h3]; abel

theorem MildPh.add {g g' : ℝ → Ten} {a b : ℝ} {z z' : ℝ → L2Field} (h : MildPh g a b z) (h' : MildPh g' a b z')
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b)) : MildPh (fun t => g t + g' t) a b fun t => z t + z' t := by
  refine ⟨h.cont.add h'.cont, fun s t h1 h2 h3 => ?_⟩
  have i1 := integrableOn_driftT (hg.mono (Icc_subset_Icc h1 h3))
  have i2 := integrableOn_driftT (hg'.mono (Icc_subset_Icc h1 h3))
  simp only [map_add]
  rw [integral_add i1 i2, h.eq s t h1 h2 h3, h'.eq s t h1 h2 h3]; abel

theorem MildPh.smul {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (c : ℝ) :
    MildPh (fun t => c • g t) a b fun t => c • z t := by
  refine ⟨h.cont.const_smul c, fun s t h1 h2 h3 => ?_⟩
  simp only [map_smul]
  rw [integral_smul, h.eq s t h1 h2 h3, smul_sub]

theorem continuous_trT (e : Space3) : Continuous (trT e) :=
  continuous_pi fun j => continuous_pi fun k => (trS e).continuous.comp (cmp j k).continuous

theorem MildPh.tr {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hg : ContinuousOn g (Icc a b)) (e : Space3) :
    MildPh (fun t => trT e (g t)) a b fun t => trF e (z t) := by
  refine ⟨(trF e).continuous.comp_continuousOn h.cont, fun s t h1 h2 h3 => ?_⟩
  have i1 := integrableOn_driftT (hg.mono (Icc_subset_Icc h1 h3))
  rw [h.eq s t h1 h2 h3, map_sub, heatV_trF (sub_nonneg.2 h2), ← (trF e).integral_comp_comm i1]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => driftT_trT (sub_pos.2 hr.2) e (g r)

theorem integral_sing_le {a t : ℝ} (hat : a ≤ t) : ∫ r in Ioo a t, 54 * (t - r) ^ (-(1 / 2) : ℝ) = 108 * Real.sqrt (t - a) := by
  rw [setIntegral_reflect hat]
  simp only [sub_sub_cancel]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num
  ring

theorem norm_duhamel_le {g : ℝ → Ten} {a t ρ : ℝ} (hat : a ≤ t) (hρ : 0 ≤ ρ) (hg : ∀ r ∈ Icc a t, ‖g r‖ ≤ ρ) :
    ‖∫ r in Ioo a t, driftT (t - r) (g r)‖ ≤ 108 * Real.sqrt (t - a) * ρ := by
  have hi := (integrableOn_sing hat 54).mul_const ρ
  refine (norm_integral_le_of_norm_le hi ?_).trans (by rw [integral_mul_const, integral_sing_le hat])
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (driftT _).le_of_opNorm_le_of_le (norm_driftT_le (sub_pos.2 hr.2)) (hg r (Ioo_subset_Icc_self hr))

/-- Gronwall's inequality for the linearized equation in physical variables. -/
theorem MildPh.bound {V : ℝ → Space3 → Space3} {R : ℝ → Ten} {a b C ρ : ℝ} {y : ℝ → L2Field}
    (h : MildPh (fun t => fluxT (V t) (y t) + R t) a b y) (hV : ∀ t ∈ Icc a b, Bdd (V t) C) (hC : 0 < C)
    (hVy : ContinuousOn (fun t => fluxT (V t) (y t)) (Icc a b)) (hR : ContinuousOn R (Icc a b)) (hρ : ∀ t ∈ Icc a b, ‖R t‖ ≤ ρ) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ 2 * (‖y a‖ + 108 * Real.sqrt (b - a) * ρ) * Real.exp (vRate (108 * C) * (b - a)) := by
  intro t₁ ht₁
  have hab : a ≤ b := ht₁.1.trans ht₁.2
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ a ⟨le_rfl, hab⟩)
  have hC' : 0 < 108 * C := by positivity
  have key := singular_gronwall (a := a) (b := b) (φ := fun t => ‖y t‖) (M := ‖y a‖ + 108 * Real.sqrt (b - a) * ρ) hC' (by positivity)
    h.cont.norm (fun _ _ => norm_nonneg _) (fun t ht => ?_) t₁ ht₁
  · refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) (vRate_pos hC').le
  · have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have i1 := integrableOn_driftT (hVy.mono hsub)
    have i2 := integrableOn_driftT (hR.mono hsub)
    have e := h.eq a t le_rfl ht.1 ht.2
    simp only [map_add] at e
    rw [integral_add i1 i2] at e
    rw [e]
    have n1 : ‖heatV (t - a) (y a)‖ ≤ ‖y a‖ := norm_heatV_apply_le (sub_nonneg.2 ht.1) _
    have n2 : ‖∫ r in Ioo a t, driftT (t - r) (R r)‖ ≤ 108 * Real.sqrt (b - a) * ρ :=
      (norm_duhamel_le ht.1 hρ0 fun r hr => hρ r (hsub hr)).trans (by gcongr; exact ht.2)
    have n3 : ‖∫ r in Ioo a t, driftT (t - r) (fluxT (V r) (y r))‖ ≤ ∫ r in Ioo a t, 108 * C * (t - r) ^ (-(1 / 2) : ℝ) * ‖y r‖ := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
      refine norm_integral_le_of_norm_le ?_ ?_
      · have hs := integrableOn_sing ht.1 (108 * C)
        refine Integrable.mono' (hs.mul_const B) ?_ ?_
        · exact hs.aestronglyMeasurable.mul ((h.cont.norm.mono fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩).aestronglyMeasurable measurableSet_Ioo)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have h3 := Real.rpow_nonneg (show 0 ≤ t - s by linarith [hs.2]) (-(1 / 2))
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hB s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have h3 := Real.rpow_nonneg (show 0 ≤ t - s by linarith [hs.2]) (-(1 / 2))
        calc ‖driftT (t - s) (fluxT (V s) (y s))‖ ≤ 54 * (t - s) ^ (-(1 / 2) : ℝ) * (2 * C * ‖y s‖) :=
              (driftT _).le_of_opNorm_le_of_le (norm_driftT_le (sub_pos.2 hs.2))
                ((fluxT (V s)).le_of_opNorm_le (norm_fluxT_le (hV s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) _)
          _ = _ := by ring
    calc _ ≤ ‖heatV (t - a) (y a)‖ + (‖∫ r in Ioo a t, driftT (t - r) (fluxT (V r) (y r))‖ + ‖∫ r in Ioo a t, driftT (t - r) (R r)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ _ := by linarith

/-- Uniform limits of mild solutions are mild. -/
theorem MildPh.limit {g : ℕ → ℝ → Ten} {g₀ : ℝ → Ten} {a b : ℝ} {z : ℕ → ℝ → L2Field} {z₀ : ℝ → L2Field}
    (h : ∀ n, MildPh (g n) a b (z n)) (hgc : ∀ n, ContinuousOn (g n) (Icc a b)) (hg : TendstoUniformlyOn g g₀ atTop (Icc a b))
    (hz : TendstoUniformlyOn z z₀ atTop (Icc a b)) : MildPh g₀ a b z₀ := by
  have hg₀c : ContinuousOn g₀ (Icc a b) := hg.continuousOn (Frequently.of_forall hgc)
  refine ⟨hz.continuousOn (Frequently.of_forall fun n => (h n).cont), fun s t h1 h2 h3 => ?_⟩
  have hs : s ∈ Icc a b := ⟨h1, h2.trans h3⟩
  have ht : t ∈ Icc a b := ⟨h1.trans h2, h3⟩
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc h1 h3
  have l1 : Tendsto (fun n => heatV (t - s) (z n s)) atTop (𝓝 (heatV (t - s) (z₀ s))) := ((heatV (t - s)).continuous.tendsto _).comp (hz.tendsto_at hs)
  have l2 : Tendsto (fun n => ∫ r in Ioo s t, driftT (t - r) (g n r)) atTop (𝓝 (∫ r in Ioo s t, driftT (t - r) (g₀ r))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 : ∀ ε > 0, ∀ᶠ n in atTop, ‖(∫ r in Ioo s t, driftT (t - r) (g n r)) - ∫ r in Ioo s t, driftT (t - r) (g₀ r)‖ ≤ 108 * Real.sqrt (t - s) * ε := by
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg ε hε] with n hn
      rw [← integral_sub (integrableOn_driftT ((hgc n).mono hsub)) (integrableOn_driftT (hg₀c.mono hsub))]
      simp only [← map_sub]
      refine norm_duhamel_le (g := fun r => g n r - g₀ r) h2 hε.le fun r hr => ?_
      have := hn r (hsub hr)
      rw [dist_comm, dist_eq_norm] at this
      exact this.le
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h5 (ε / (108 * Real.sqrt (t - s) + 1)) (by positivity)] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine hn.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (t - s)]
  refine tendsto_nhds_unique (hz.tendsto_at ht) ((l1.sub l2).congr fun n => ((h n).eq s t h1 h2 h3).symm)

end NoFeller.Spectral
