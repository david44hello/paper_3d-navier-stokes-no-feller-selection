-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Shift
public import NoFeller.RayCont.Poly

@[expose] public section

/-!
# The residual of the raw lift in the source space
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {D : Train} {Y : TrainPressure D}

theorem sm_raw {ψ p : Pt → ℝ} (hψ : Sm ψ) (hp : Sm p) (ν ε : ℝ) (i : Fin 2) : Sm (rawSource ν ε ψ p i) := by
  have h : Sm (vel ε ψ i) := hψ.vel ε i
  have hi : Sm fun x => if i = 0 then vel ε ψ i x else 0 := by
    by_cases h0 : i = 0
    · simpa only [h0, if_true] using hψ.vel ε 0
    · simpa only [h0, if_false] using (contDiffOn_const : Sm fun _ => (0 : ℝ))
  have h1 : Sm (chartHeat ν ε (vel ε ψ) i) :=
    (h.pd 2).sub (contDiffOn_const.mul (((((h.pd 0).pd 0).add ((h.pd 1).pd 1)).sub
      (contDiffOn_const.mul ((h.pd 0).dil.add (h.pd 0)))).add
      (contDiffOn_const.mul (((Sm.dil (h.dil.add h)).add (h.dil.add h)).sub hi))))
  have h2 : Sm fun x => (![pd 0 p x - ε * (dil p x + 2 * p x), pd 1 p x] : Fin 2 → ℝ) i := by
    fin_cases i
    · exact (hp.pd 0).sub (contDiffOn_const.mul (hp.dil.add (contDiffOn_const.mul hp)))
    · exact hp.pd 1
  exact sm_age.mul (((h1.add ((hψ.vel ε 0).mul (h.radial ε))).add ((hψ.vel ε 1).mul (h.pd 1))).add h2)

/-- A field with bounded `L^p` norms at every time has a bounded physical norm. -/
theorem physNorm_le_of_slice {P : ℝ} (hP : 0 < P) {w : ℝ → E3 → E3} {K : ℝ} (hK : 0 ≤ K)
    (hm : AEStronglyMeasurable (Function.uncurry w) (phase P))
    (h : ∀ᵐ τ ∂(volume.restrict (Ioc 0 P)), eLpNorm (w τ) pX volume ≤ ENNReal.ofReal K) :
    physNorm P w ≤ ENNReal.ofReal K := by
  have e1 : eLpNorm (Function.uncurry w) pX (phase P)
      = (∫⁻ τ in Ioc 0 P, ∫⁻ y, ‖w τ y‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top hm, pX_toReal]
    congr 1
    exact lintegral_prod _ (hm.enorm.pow_const _)
  have e2 : ∫⁻ τ in Ioc 0 P, ∫⁻ y, ‖w τ y‖ₑ ^ (11 / 4 : ℝ) ≤ ENNReal.ofReal (K ^ (11 / 4 : ℝ) * P) := by
    calc _ ≤ ∫⁻ _ in Ioc 0 P, ENNReal.ofReal (K ^ (11 / 4 : ℝ)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [h, hm.prodMk_left] with τ h1 h2
          have h3 : AEStronglyMeasurable (w τ) volume := h2
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top h3, pX_toReal] at h1
          have h4 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 11 / 4 by norm_num)
          rwa [← ENNReal.rpow_mul, show (1 / (11 / 4) : ℝ) * (11 / 4) = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)] at h4
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have e3 := ENNReal.rpow_le_rpow e2 (show (0 : ℝ) ≤ 1 / (11 / 4) by norm_num)
  unfold phase at e1
  rw [physNorm, e1]
  refine (mul_le_mul_of_nonneg_left e3 bot_le).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hP.le, ← Real.rpow_mul hK]
  have : P ^ (-(4 / 11) : ℝ) * P ^ (1 / (11 / 4) : ℝ) = 1 := by rw [← Real.rpow_add hP]; norm_num
  calc _ = K ^ (11 / 4 * (1 / (11 / 4)) : ℝ) * (P ^ (-(4 / 11) : ℝ) * P ^ (1 / (11 / 4) : ℝ)) := by ring
    _ = K := by rw [this]; norm_num

/-- **The raw source is of size `ε`** in the source space. -/
theorem raw_bound (W : RawLift D Y) : ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧ ∀ ν, 0 < ν → ν < ν₁ →
    ∀ ε, 0 < ε → ε ≤ 1 / 2 → MemLp (vec (rawSource ν ε (D.ψ ν) (Y.p ν))) pX (chartMeasure ν) ∧
      ‖srcOf ν (rawSource ν ε (D.ψ ν) (Y.p ν))‖ ≤ C * ν⁻¹ ^ N * ε := by
  obtain ⟨C, N, ν₁, h1, H⟩ := W.res_bound
  refine ⟨|C|, N, min (min ν₁ W.νR) 1, abs_nonneg _, lt_min (lt_min h1 W.νR_pos) one_pos, min_le_right _ _,
    fun ν hν hν' ε hε hε' => ?_⟩
  have n1 := hν'.trans_le ((min_le_left _ _).trans (min_le_left ν₁ W.νR))
  have n2 := hν'.trans_le ((min_le_left _ _).trans (min_le_right ν₁ W.νR))
  have hP := period_pos hν hε
  set b : Pt → V2 := vec (rawSource ν ε (D.ψ ν) (Y.p ν)) with hb
  have sψ : Sm (D.ψ ν) := D.ψ_smooth ν hν (n2.trans_le W.νR_le)
  have sp : Sm (Y.p ν) := Y.smooth ν hν (n2.trans_le W.νR_le)
  have mb : AEStronglyMeasurable b (chartMeasure ν) :=
    aesm_of_continuousOn ((PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.2 fun i => (sm_raw sψ sp ν ε i).continuousOn)) ν
  have ml := lift_aesm hν hε mb
  have sl : ∀ᵐ z ∂phase (period ν ε), lift ν ε b z.1 z.2 = W.res ν ε z.1 z.2 := by
    filter_upwards [ae_axis (period ν ε)] with z hz
    exact (W.res_eq ν ε hν n2 hε hε' z.1 z.2 hz).symm
  set K := |C| * ν⁻¹ ^ N * ε ^ (3 / 11 : ℝ) with hK
  have K0 : 0 ≤ K := by positivity
  have p1 : physNorm (period ν ε) (lift ν ε b) ≤ ENNReal.ofReal K := by
    refine physNorm_le_of_slice hP K0 ml ?_
    filter_upwards [Measure.ae_ae_of_ae_prod sl] with τ hτ
    rw [eLpNorm_congr_ae hτ]
    refine ((H ν ε hν n1 hε hε').1 τ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hK]; gcongr; exact le_abs_self C
  rw [physNorm_eq hν hε mb] at p1
  have hn := nn_pos hε
  have p2 : eLpNorm b pX (chartMeasure ν) ≤ ENNReal.ofReal (|C| * ν⁻¹ ^ N * ε) := by
    have q1 : ENNReal.ofReal ((π / ε ^ 2) ^ (4 / 11 : ℝ)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have q2 : eLpNorm b pX (chartMeasure ν) ≤ (ENNReal.ofReal ((π / ε ^ 2) ^ (4 / 11 : ℝ)))⁻¹ * ENNReal.ofReal K := by
      calc _ = (ENNReal.ofReal ((π / ε ^ 2) ^ (4 / 11 : ℝ)))⁻¹
            * (ENNReal.ofReal ((π / ε ^ 2) ^ (4 / 11 : ℝ)) * eLpNorm b pX (chartMeasure ν)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel q1 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := by gcongr
    refine q2.trans ?_
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q3 : ((π / ε ^ 2) ^ (4 / 11 : ℝ))⁻¹ ≤ ε ^ (8 / 11 : ℝ) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
      have q4 : ε ^ (8 / 11 : ℝ) = (ε ^ 2) ^ (4 / 11 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
      rw [q4]
      refine Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) ?_) (by norm_num)
      linarith [Real.pi_gt_three]
    calc _ ≤ ε ^ (8 / 11 : ℝ) * K := by gcongr
      _ = |C| * ν⁻¹ ^ N * (ε ^ (8 / 11 : ℝ) * ε ^ (3 / 11 : ℝ)) := by rw [hK]; ring
      _ = _ := by rw [← Real.rpow_add hε]; norm_num
  have mem : MemLp b pX (chartMeasure ν) := p2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨mem, ?_⟩
  have e : srcOf ν (rawSource ν ε (D.ψ ν) (Y.p ν)) = mem.toLp b := dif_pos mem
  rw [e, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) p2

end NoFeller.RayC
