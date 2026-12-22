-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.CurvedTendsto

@[expose] public section

/-!
# The residual of the raw lift in the chart space
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {Y : TrainPressure D}

theorem pf_raw {nu : ℝ} (hn : 0 < nu) (hD : nu < D.νT) (i : Fin 2) :
    PF 3 fun e => rawSource nu e (D.ψ nu) (Y.p nu) i := by
  have hs : Sm (D.ψ nu) := D.ψ_smooth nu hn hD
  have hp : Sm (Y.p nu) := Y.smooth nu hn hD
  have h1 := pf_chartHeat (fun i => pf_vel hs i) nu i
  have a1 := ((pf_vel hs i).radial.vel0_mul hs).mono (by omega : 2 ≤ 3)
  have a2 := (((pf_vel hs i).pd 1).vel1_mul hs).mono (by omega : 2 ≤ 3)
  have a3 : PF 3 fun e x => ![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] i := by
    fin_cases i
    · have b1 := (PF.const (hp.pd 0)).mono (Nat.zero_le 3)
      have b2 := ((PF.const ((show Sm (dil (Y.p nu)) from hp.dil).add ((contDiffOn_const (c := (2 : ℝ))).mul hp))).eps).mono (by omega : 1 ≤ 3)
      exact (b1.sub b2).congr fun e x _ => rfl
    · exact ((PF.const (hp.pd 1)).mono (Nat.zero_le 3)).congr fun e x _ => rfl
  refine ((((h1.add a1).add a2).add a3).smul sm_age).congr fun e x _ => ?_
  simp only [rawSource]

/-- A pair that is continuous at positive ages, set to zero elsewhere. -/
theorem meas_ind {ee : Fin 2 → Pt → ℝ} (h : ∀ i, ContinuousOn (ee i) ages) : Measurable (ages.indicator (pr ee)) := by
  classical
  have hc : ContinuousOn (pr ee) ages := (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 h)
  have := hc.measurable_piecewise (g := fun _ => (0 : V2)) continuousOn_const isOpen_ages.measurableSet
  have e : ages.indicator (pr ee) = ages.piecewise (pr ee) fun _ => (0 : V2) := by
    funext x
    by_cases hx : x ∈ ages
    · rw [indicator_of_mem hx, piecewise_eq_of_mem _ _ _ hx]
    · rw [indicator_of_notMem hx, piecewise_eq_of_notMem _ _ _ hx]
  rw [e]; exact this

/-- **The residual in the chart space**: its norm is at most `P ε`. -/
theorem raw_src (W : RawLift D Y) : ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧ n1 ≤ W.νR ∧
    ∀ nu, 0 < nu → nu < n1 →
      (∀ e, 0 < e → e ≤ 1 / 2 → ‖srcOf nu (rawSource nu e (D.ψ nu) (Y.p nu))‖ ≤ C * nu⁻¹ ^ N * e) ∧
      (∀ e, MemLp (pr (rawSource nu e (D.ψ nu) (Y.p nu))) pX (chartMeasure nu)) ∧
      Continuous fun e => srcOf nu (rawSource nu e (D.ψ nu) (Y.p nu)) := by
  obtain ⟨C, N, n1, h1, H⟩ := W.res_bound
  refine ⟨|C|, N, min (min n1 1) W.νR, abs_nonneg _, lt_min (lt_min h1 one_pos) W.νR_pos,
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, fun nu p q => ?_⟩
  have q1 : nu < n1 := q.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have q2 : nu < W.νR := q.trans_le (min_le_right _ _)
  have q3 : nu < D.νT := q2.trans_le W.νR_le
  have hc := cell_pos p
  have key : ∀ e, 0 < e → e ≤ 1 / 2 → MemLp (pr (rawSource nu e (D.ψ nu) (Y.p nu))) pX (chartMeasure nu) ∧
      eLpNorm (pr (rawSource nu e (D.ψ nu) (Y.p nu))) pX (chartMeasure nu) ≤ ENNReal.ofReal (|C| * nu⁻¹ ^ N * e) := by
    intro e he he2
    have hP := period_pos p he
    set ee := rawSource nu e (D.ψ nu) (Y.p nu)
    have ce : ∀ i, ContinuousOn (ee i) ages := fun i => ((pf_raw (Y := Y) p q3 i).sm e).continuousOn
    set bb := ages.indicator (pr ee)
    have mb : Measurable bb := meas_ind ce
    have eb : bb =ᵐ[chartMeasure nu] pr ee := by
      filter_upwards [ae_ages nu] with x hx using indicator_of_mem hx _
    -- the lift is the residual
    have el : ∀ t, ∀ y, cylRad y ≠ 0 → lift nu e bb t y = W.res nu e t y := by
      intro t y hy
      rw [W.res_eq nu e p q2 he he2 t y hy]
      have hx : chartOf nu e t y ∈ ages := by
        have := cylRad_pos hy
        change 0 < ((e * cylRad y) ^ 2)⁻¹
        positivity
      simp only [lift, bb, indicator_of_mem hx]; rfl
    set B := |C| * nu⁻¹ ^ N * e ^ (3 / 11 : ℝ)
    have hB : 0 ≤ B := by positivity
    have bt : ∀ t, ∫⁻ y, ‖lift nu e bb t y‖ₑ ^ (11 / 4 : ℝ) ≤ ENNReal.ofReal B ^ (11 / 4 : ℝ) := by
      intro t
      have a1 := (H nu e p q1 he he2).1 t
      have a2 : eLpNorm (W.res nu e t) pX volume ≤ ENNReal.ofReal B := by
        refine a1.trans (ENNReal.ofReal_le_ofReal ?_)
        simp only [B]
        gcongr
        exact le_abs_self C
      have a3 : MemLp (W.res nu e t) pX volume := a2.trans_lt ENNReal.ofReal_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top a3.aestronglyMeasurable, pX_toReal] at a2
      have a4 := ENNReal.rpow_le_rpow a2 (show (0 : ℝ) ≤ 11 / 4 by norm_num)
      rw [← ENNReal.rpow_mul] at a4
      norm_num at a4
      refine le_trans (le_of_eq ?_) (a4.trans (le_of_eq (by norm_num)))
      refine lintegral_congr_ae ?_
      filter_upwards [ae_off_axis] with y hy
      rw [el t y hy]
    have tot : ∫⁻ t in Ioc 0 (period nu e), ∫⁻ y, ‖lift nu e bb t y‖ₑ ^ (11 / 4 : ℝ)
        ≤ ENNReal.ofReal (period nu e) * ENNReal.ofReal B ^ (11 / 4 : ℝ) := by
      refine (lintegral_mono bt).trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    rw [lintegral_lift p he mb] at tot
    have k0 : 0 < 2 * Real.pi * cell nu / e := by positivity
    have t2 : ∫⁻ x, ‖bb x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu ≤ ENNReal.ofReal (e ^ 2) * ENNReal.ofReal B ^ (11 / 4 : ℝ) := by
      have e1 : ∫⁻ x, ‖bb x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu = ENNReal.ofReal (2 * Real.pi * cell nu / e)⁻¹
          * (ENNReal.ofReal (2 * Real.pi * cell nu / e) * ∫⁻ x, ‖bb x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure nu) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ k0.ne', ENNReal.ofReal_one, one_mul]
      rw [e1]
      refine (mul_le_mul_right tot _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have : (2 * Real.pi * cell nu / e)⁻¹ * period nu e = e ^ 2 / Real.pi := by
        unfold period; field_simp
      rw [this]
      exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    have t3 : eLpNorm bb pX (chartMeasure nu) ≤ ENNReal.ofReal (|C| * nu⁻¹ ^ N * e) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top mb.aestronglyMeasurable, pX_toReal]
      refine (ENNReal.rpow_le_rpow t2 (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      have e3 : (11 / 4 : ℝ) * (1 / (11 / 4)) = 1 := by norm_num
      rw [e3, ENNReal.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e4 : (e ^ 2) ^ (1 / (11 / 4) : ℝ) * e ^ (3 / 11 : ℝ) = e := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
        norm_num
      calc (e ^ 2) ^ (1 / (11 / 4) : ℝ) * B = |C| * nu⁻¹ ^ N * ((e ^ 2) ^ (1 / (11 / 4) : ℝ) * e ^ (3 / 11 : ℝ)) := by
            simp only [B]; ring
        _ = _ := by rw [e4]
    have m3 : MemLp bb pX (chartMeasure nu) := t3.trans_lt ENNReal.ofReal_lt_top
    exact ⟨m3.ae_eq eb, (eLpNorm_congr_ae eb).symm.le.trans t3⟩
  obtain ⟨m1, m2⟩ := src_interp (nu := nu) (n := 3) le_rfl (ff := fun e => rawSource nu e (D.ψ nu) (Y.p nu))
    (fun i => pf_raw p q3 i) fun k => (key _ (nd_mem k).1 (nd_mem k).2).1
  refine ⟨fun e he he2 => ?_, m1, m2⟩
  obtain ⟨k1, k2⟩ := key e he he2
  have e5 : srcOf nu (rawSource nu e (D.ψ nu) (Y.p nu)) = k1.toLp _ := by
    unfold srcOf; exact dif_pos k1
  rw [e5, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) k2

end

end NoFeller.Ray
