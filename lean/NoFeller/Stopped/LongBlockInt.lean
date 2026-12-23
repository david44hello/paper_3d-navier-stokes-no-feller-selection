-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockRest
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the parts of the flux are integrable in time
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

theorem lb_coe_smul (k : ℝ) (w : D.H) : ∀ᵐ x ∂D.vol, (k • w).1 x = k • w.1 x := by
  filter_upwards [Lp.coeFn_smul k w.1] with x hx
  exact hx

theorem lb_linF_smul (b q k : ℝ) (w : D.H) (φ : E3 → E3) :
    linF F f b q (k • w) φ = k * linF F f b q w φ := by
  rw [linF, linF, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [lb_coe_smul k w] with x hx
  rw [hx, inner_smul_left]; rfl

theorem lb_restF_neg (b q : ℝ) (w : D.H) (φ : E3 → E3) :
    restF F f b q ((-1 : ℝ) • w) φ = restF F f b q w φ := by
  refine integral_congr_ae ?_
  filter_upwards [lb_coe_smul (-1) w] with x hx
  rw [hx, map_smul, inner_smul_left, inner_smul_right]
  simp

section Time

variable {b q h : ℝ} {w : ℝ → D.H} {φ : E3 → E3}

theorem lb_Ioo_sub (hq : 0 < q) (hh : h ≤ 1) : Ioo q h ⊆ Ioc (0 : ℝ) 1 := fun _ hr =>
  ⟨hq.trans hr.1, hr.2.le.trans hh⟩

theorem lb_parts (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) (hq : 0 < q) (hh : h ≤ 1)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioo q h))) (hφ : D.IsTest φ) :
    AEStronglyMeasurable (fun r => linF F f b r (w r) φ) (volume.restrict (Ioo q h)) ∧
      AEStronglyMeasurable (fun r => restF F f b r (w r) φ) (volume.restrict (Ioo q h)) := by
  have h1 := lb_flux_meas F hf hb measurableSet_Ioo (lb_Ioo_sub hq hh) hw hφ
  have h2 := lb_flux_meas F hf hb measurableSet_Ioo (lb_Ioo_sub hq hh) (hw.const_smul (-1 : ℝ)) hφ
  constructor
  · refine ((h1.sub h2).const_mul (1 / 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h3 := lb_Ioo_sub hq hh hr
    simp only [Pi.sub_apply, Pi.smul_apply, lb_flux_split F hρ' hf hb h3 _ hφ, lb_linF_smul, lb_restF_neg]
    ring
  · refine ((h1.add h2).const_mul (1 / 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h3 := lb_Ioo_sub hq hh hr
    simp only [Pi.add_apply, Pi.smul_apply, lb_flux_split F hρ' hf hb h3 _ hφ, lb_linF_smul, lb_restF_neg]
    ring

theorem lb_linF_int (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) (hq : 0 < q) (hh : h ≤ 1)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioo q h))) (hw2 : ∫⁻ r in Ioo q h, ‖w r‖ₑ ^ 2 < ⊤)
    (hφ : D.IsTest φ) : IntegrableOn (fun r => linF F f b r (w r) φ) (Ioo q h) := by
  refine ⟨(lb_parts F hρ' hf hb hq hh hw hφ).1, ?_⟩
  set B : ℝ := F.C / √q + C₀ with hB
  set Ψ : E3 → ℝ := fun y => ‖lap3 φ y‖ + 2 * B * ∑ i, ‖fderiv ℝ φ y (basis3 i)‖ with hΨ
  have h1 : MemLp Ψ 2 D.vol := by
    refine ((isTest_lap3 hφ).memLp 2).norm.add (MemLp.const_mul ?_ _)
    exact memLp_finsetSum _ fun i _ => ((hφ.fderiv_apply (basis3 i)).memLp 2).norm
  set M : ℝ≥0∞ := (∫⁻ x, ‖Ψ x‖ₑ ^ 2 ∂D.vol) ^ (1 / 2 : ℝ) with hM
  have hM1 : M < ⊤ := by
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      h1.aestronglyMeasurable).1 (memLp_iff.1 h1)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2.ne
  have h3 : ∀ r ∈ Ioo q h, ‖linF F f b r (w r) φ‖ₑ ≤ (1 + ‖w r‖ₑ ^ 2) * M := by
    intro r hr
    have hr1 := lb_Ioo_sub hq hh hr
    calc ‖linF F f b r (w r) φ‖ₑ ≤ ∫⁻ x, ‖(w r).1 x‖ₑ * ‖Ψ x‖ₑ ∂D.vol := by
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
          gcongr
          refine (norm_linK_le (B := B) ?_).trans (le_abs_self _)
          refine (lb_vt_le F hf hb hr1 x).trans ?_
          rw [hB]
          gcongr
          · exact C_nonneg F
          · exact hr.1.le
      _ ≤ (∫⁻ x, ‖(w r).1 x‖ₑ ^ 2 ∂D.vol) ^ (1 / 2 : ℝ) * M := by
          have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq D.vol Real.HolderConjugate.two_two
            (Lp.aestronglyMeasurable (w r).1).enorm h1.aestronglyMeasurable.enorm
          simp only [ENNReal.rpow_ofNat, Pi.mul_apply] at h4
          exact h4
      _ ≤ _ := by
          rw [← enorm_sq_L2]
          gcongr
          change (‖w r‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ _
          rcases le_total (‖w r‖ₑ ^ 2) 1 with h5 | h5
          · exact (ENNReal.rpow_le_one h5 (by norm_num)).trans le_self_add
          · refine (ENNReal.rpow_le_rpow_of_exponent_le h5 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
            rw [ENNReal.rpow_one]
            exact le_add_self
  refine (setLIntegral_mono' measurableSet_Ioo h3).trans_lt ?_
  rw [lintegral_mul_const' _ _ hM1.ne]
  refine ENNReal.mul_lt_top ?_ hM1
  rw [lintegral_add_left measurable_const]
  refine ENNReal.add_lt_top.2 ⟨?_, hw2⟩
  rw [setLIntegral_const, one_mul, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

/-- The rest of the flux is integrable in time, with a bound. -/
theorem lb_restF_lint {n : ℕ} {K T : ℝ} (hT : 0 < T)
    (hK : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ w : D.H, ‖restF F f b r w (D.ext (rtest T n))‖ₑ
        ≤ ENNReal.ofReal (K * T ^ (-(5 / 4) : ℝ)) * ‖w‖ₑ ^ 2
          + ENNReal.ofReal (K * T ^ (-(1 / 2) : ℝ)) * res2 F f b r ^ (1 / 2 : ℝ))
    (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) (hq : 0 < q) (hhT : h ≤ T) (hT1 : T ≤ 1)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioo q h))) :
    ∫⁻ r in Ioo q h, ‖restF F f b r (w r) (D.ext (rtest T n))‖ₑ
      ≤ ENNReal.ofReal (K * T ^ (-(5 / 4) : ℝ)) * (∫⁻ r in Ioo q h, ‖w r‖ₑ ^ 2)
        + ENNReal.ofReal (K * T ^ (-(1 / 2) : ℝ)) * ((ENNReal.ofReal T) ^ (1 / 2 : ℝ)
          * (∫⁻ r in Ioo q h, res2 F f b r) ^ (1 / 2 : ℝ)) := by
  have hsub := lb_Ioo_sub hq (hhT.trans hT1)
  refine (setLIntegral_mono' measurableSet_Ioo fun r hr => hK r (hsub hr) (w r)).trans ?_
  rw [lintegral_add_left' ((hw.enorm.pow_const 2).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  have h1 : AEMeasurable (fun r => res2 F f b r) (volume.restrict (Ioo q h)) :=
    (aemeasurable_res2' F hf hb).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo q h)) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun r => res2 F f b r ^ (1 / 2 : ℝ)) aemeasurable_const (h1.pow_const _)
  have h3 : ∀ r, (res2 F f b r ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = res2 F f b r := fun r => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, one_mul, h3, ENNReal.one_rpow, setLIntegral_const, Real.volume_Ioo] at h2
  refine h2.trans ?_
  gcongr
  linarith

end Time

end NoFeller.Stp
