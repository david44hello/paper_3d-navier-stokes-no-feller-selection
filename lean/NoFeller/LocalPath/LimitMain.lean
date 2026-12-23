-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.LimitZero
import Mathlib

@[expose] public section

/-!
# The limit of the rescaled paths is zero
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A limit of rescaled paths: local bounds with growth `R^d`, the linearized equation about `V`, and zero initial value. -/
structure LimD (V : ℝ → E3 → E3) (d σ S M Cv : ℝ) (z : ℝ → E3 → E3) : Prop where
  σ_nonneg : 0 ≤ σ
  lt : σ < S
  S_le : S ≤ 1
  M_nonneg : 0 ≤ M
  Cv_pos : 0 < Cv
  slice : ∀ s ∈ Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : E3) R))
  div : ∀ s ∈ Icc σ S, ∀ φ : E3 → ℝ, IsSmoothCompactScalar φ → ∫ y, inner ℝ (z s y) (gradScalar φ y) = 0
  joint : ∀ R : ℝ, 0 < R → MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo σ S)).prod (volume.restrict (Metric.ball 0 R)))
  grow : ∀ s ∈ Icc σ S, ∀ R : ℝ, 0 < R → √s ≤ R → mss R (z s) ≤ ENNReal.ofReal (M * R ^ (2 * d))
  V_meas : Measurable (Function.uncurry V)
  V_cont : ∀ s ∈ Ioo σ S, Continuous (V s)
  V_bd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, ‖V s y‖ ≤ Cv / (√s + ‖y‖)
  eqn : ∀ η, IsSmoothCompactSolenoidal η → ∀ a s, σ < a → a ≤ s → s < S →
    ∫ y, inner ℝ (z s y) (η y) = (∫ y, inner ℝ (z a y) (η y)) + ∫ τ in a..s, linD (z τ) (V τ) η
  cont : ∀ η, IsSmoothCompactSolenoidal η → ContinuousOn (fun s => ∫ y, (inner ℝ (z s y) (η y) : ℝ)) (Icc σ S)
  init : ∀ η, IsSmoothCompactSolenoidal η → ∫ y, inner ℝ (z σ y) (η y) = 0

namespace LimD

variable {V : ℝ → E3 → E3} {d σ S M Cv : ℝ} {z : ℝ → E3 → E3}

theorem mem_time (h : LimD V d σ S M Cv z) {s : ℝ} (hs : s ∈ Ioo σ S) : s ∈ Ioc (0 : ℝ) 1 :=
  ⟨h.σ_nonneg.trans_lt hs.1, hs.2.le.trans h.S_le⟩

/-- The linear flux at one time. -/
theorem flux_slice (hd : 0 < d) (hd1 : d < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (V : ℝ → E3 → E3) (σ S M Cv : ℝ) (z : ℝ → E3 → E3),
    LimD V d σ S M Cv z → ∀ s ∈ Ioo σ S, ∫⁻ y, ‖V s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2 ≤ ENNReal.ofReal (C * Cv ^ 2 * M * s ^ (d - 1)) := by
  obtain ⟨C, hC, h1⟩ := hardy_bound (m := 2 * d) (by positivity) (by linarith)
  refine ⟨C, hC, fun V σ S M Cv z h s hs => ?_⟩
  have hCv := h.Cv_pos
  have hs1 := h.mem_time hs
  have hsI : s ∈ Icc σ S := Ioo_subset_Icc_self hs
  have hss : 0 < √s := Real.sqrt_pos.2 hs1.1
  refine lint_of_balls fun n => ?_
  have hL : √s ≤ (n : ℝ) + 1 := (Real.sqrt_le_one.2 hs1.2).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 := h1 (z s) s (n + 1) M (fun y => ‖V s y‖ / Cv) hs1.1 hL h.M_nonneg
    (fun R hR _ => h.grow s hsI R (hss.trans_le hR) hR) (fun y _ => by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hCv]
      refine (h.V_bd s hs1 y).trans (le_of_eq ?_)
      ring)
  have e1 : ∀ y, ‖V s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2 = ENNReal.ofReal (Cv ^ 2) * (ENNReal.ofReal ((‖V s y‖ / Cv) ^ 2) * ‖z s y‖ₑ ^ 2) := fun y => by
    rw [← ofReal_norm (V s y), enorm_div_sq hCv (norm_nonneg _), mul_assoc]
  simp only [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e2 : (2 * d / 2 - 1 : ℝ) = d - 1 := by ring
  rw [e2]
  ring

theorem meas_z (h : LimD V d σ S M Cv z) :
    AEStronglyMeasurable (fun p : ℝ × E3 => z p.1 p.2) ((volume.restrict (Ioo σ S)).prod (volume : Measure E3)) := by
  have h1 : (⋃ n : ℕ, (univ : Set ℝ) ×ˢ Metric.ball (0 : E3) (n + 1)) = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p.2‖
    exact ⟨n, mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
  rw [← Measure.restrict_univ (μ := (volume.restrict (Ioo σ S)).prod (volume : Measure E3)), ← h1, aestronglyMeasurable_iUnion_iff]
  intro n
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact (h.joint (n + 1) (by positivity)).aestronglyMeasurable

/-- The tensor is square integrable in space-time. -/
theorem tensor_memLp (hd : 0 < d) (hd1 : d < 1) (h : LimD V d σ S M Cv z) (i k : Fin 3) :
    MemLp (fun p : ℝ × E3 => linG (V p.1) (z p.1) p.2 i k) 2 ((volume.restrict (Ioo σ S)).prod (volume : Measure E3)) := by
  obtain ⟨C, hC, h1⟩ := flux_slice hd hd1
  have hc : ∀ i : Fin 3, Continuous fun y : E3 => y i := fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  have mz := h.meas_z
  have mV : AEStronglyMeasurable (fun p : ℝ × E3 => V p.1 p.2) ((volume.restrict (Ioo σ S)).prod (volume : Measure E3)) :=
    h.V_meas.stronglyMeasurable.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun p : ℝ × E3 => linG (V p.1) (z p.1) p.2 i k) ((volume.restrict (Ioo σ S)).prod (volume : Measure E3)) :=
    (((hc i).comp_aestronglyMeasurable mV).mul ((hc k).comp_aestronglyMeasurable mz)).add
      (((hc i).comp_aestronglyMeasurable mz).mul ((hc k).comp_aestronglyMeasurable mV))
  rw [memLp_two_iff_lintegral hm, lintegral_prod _ (hm.enorm.pow_const 2)]
  have h2 : ∀ s ∈ Ioo σ S, ∫⁻ y, ‖linG (V s) (z s) y i k‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * (C * Cv ^ 2 * M)) * ENNReal.ofReal (s ^ (d - 1)) := by
    intro s hs
    have hs0 := (h.mem_time hs).1
    have hM := h.M_nonneg
    calc ∫⁻ y, ‖linG (V s) (z s) y i k‖ₑ ^ 2 ≤ ∫⁻ y, 4 * (‖V s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2) := by
          refine lintegral_mono fun y => ?_
          have h3 : ‖linG (V s) (z s) y i k‖ₑ ≤ 2 * (‖V s y‖ₑ * ‖z s y‖ₑ) := by
            have h4 : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), h4]
            exact ENNReal.ofReal_le_ofReal (linG_comp _ _ _ _ _)
          refine (pow_le_pow_left₀ zero_le h3 2).trans (le_of_eq ?_)
          ring
      _ = 4 * ∫⁻ y, ‖V s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2 := lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 4 * ENNReal.ofReal (C * Cv ^ 2 * M * s ^ (d - 1)) := mul_le_mul_right (h1 V σ S M Cv z h s hs) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hS0 : 0 ≤ S := h.σ_nonneg.trans h.lt.le
  calc _ ≤ ∫⁻ s in Ioo σ S, ENNReal.ofReal (4 * (C * Cv ^ 2 * M)) * ENNReal.ofReal (s ^ (d - 1)) := setLIntegral_mono' measurableSet_Ioo h2
    _ = ENNReal.ofReal (4 * (C * Cv ^ 2 * M)) * ∫⁻ s in Ioo σ S, ENNReal.ofReal (s ^ (d - 1)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 * (C * Cv ^ 2 * M)) * ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (d - 1)) :=
        mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_left h.σ_nonneg)) _
    _ < ⊤ := by
        rw [time_pow hd hS0]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The space integral of the square of the tensor. -/
theorem tensor_int (h : LimD V d σ S M Cv z) {s : ℝ} (hs : s ∈ Ioo σ S) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∫⁻ y, ‖V s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2 ≤ ENNReal.ofReal B) : ∫ y, tensorNormSq (linG (V s) (z s) y) ≤ 4 * B := by
  have hzm : AEStronglyMeasurable (z s) (volume : Measure E3) := by
    have h2 : (⋃ n : ℕ, Metric.ball (0 : E3) (n + 1)) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n, mem_ball_zero_iff.2 (by linarith)⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure E3)), ← h2, aestronglyMeasurable_iUnion_iff]
    exact fun n => (h.slice s (Ioo_subset_Icc_self hs) (n + 1) (by positivity)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun y => ‖V s y‖ ^ 2 * ‖z s y‖ ^ 2) (volume : Measure E3) :=
    ((h.V_cont s hs).norm.pow 2).aestronglyMeasurable.mul (hzm.norm.pow 2)
  have e1 : ∀ y, ENNReal.ofReal (‖V s y‖ ^ 2 * ‖z s y‖ ^ 2) = ‖V s y‖ₑ ^ 2 * ‖z s y‖ₑ ^ 2 := fun y => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  have h2 : ∫⁻ y, ENNReal.ofReal (‖V s y‖ ^ 2 * ‖z s y‖ ^ 2) ≤ ENNReal.ofReal B := by
    simp only [e1]
    exact h1
  have h3 : Integrable fun y => ‖V s y‖ ^ 2 * ‖z s y‖ ^ 2 :=
    (lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall fun y => by positivity)).1 (h2.trans_lt ENNReal.ofReal_lt_top).ne
  calc _ ≤ ∫ y, 4 * (‖V s y‖ ^ 2 * ‖z s y‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (h3.const_mul 4) (Eventually.of_forall fun y => linG_norm _ _ _)
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    _ = 4 * ∫ y, ‖V s y‖ ^ 2 * ‖z s y‖ ^ 2 := integral_const_mul _ _
    _ ≤ 4 * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => by positivity) hm]
        exact ENNReal.toReal_le_of_le_ofReal hB h2

/-- **Recovery.** The limit is a continuous curve in `H` that starts at zero with `‖z(s)‖² ≤ C s^d`. -/
theorem recover (hd : 0 < d) (hd1 : d < 1) (h : LimD V d σ S M Cv z) : ∃ (zH : ℝ → EnergySpace) (B : ℝ), 0 ≤ B ∧
    ContinuousOn zH (Icc σ S) ∧ zH σ = 0 ∧ (∀ s ∈ Icc σ S, ((zH s).1 : E3 → E3) =ᵐ[volume] z s) ∧
      ∀ s ∈ Icc σ S, ‖zH s‖ ^ 2 ≤ B * s ^ d := by
  obtain ⟨CH, hCH, hL⟩ := exists_forced_heat_liouville
  obtain ⟨C, hC, h1⟩ := flux_slice hd hd1
  have hM := h.M_nonneg
  have hCv := h.Cv_pos
  have hweak : SatisfiesForcedHeatEq σ S (fun s y i k => linG (V s) (z s) y i k) z := by
    refine forcedHeat_of_slices h.lt h.slice h.div h.joint (h.tensor_memLp hd hd1) fun η hη a s ha has hsS => ?_
    rw [h.eqn η hη a s ha has hsS]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le has] at hτ
    have hτI : τ ∈ Ioo σ S := ⟨ha.trans_le hτ.1, hτ.2.trans_lt hsS⟩
    exact (heatL_linG (h.V_cont τ hτI) (h.slice τ (Ioo_subset_Icc_self hτI)) hη.1).symm
  have hgrow : ∀ s ∈ Icc σ S, ∀ R : ℝ, 0 < R → ∫ y in Metric.ball (0 : E3) R, ‖z s y‖ ^ 2 ≤ (√M * (1 + R ^ d)) ^ 2 := by
    intro s hs R hR
    have hRd : 0 ≤ R ^ d := Real.rpow_nonneg hR.le _
    set R' : ℝ := max R 1 with hR'
    have hR'0 : 0 < R' := lt_max_of_lt_right one_pos
    have hs' : √s ≤ R' := (Real.sqrt_le_one.2 (hs.2.trans h.S_le)).trans (le_max_right _ _)
    have h2 := (mss_mono (le_max_left R 1) (z s)).trans (h.grow s hs R' hR'0 hs')
    rw [mss_eq_ofReal (h.slice s hs R hR), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine h2.trans ?_
    rw [mul_pow, Real.sq_sqrt hM]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rcases le_total R 1 with h3 | h3
    · rw [hR', max_eq_right h3, Real.one_rpow]
      nlinarith
    · rw [hR', max_eq_left h3, two_mul, Real.rpow_add hR]
      nlinarith
  obtain ⟨zH, gZ, c1, c2, c3, -, -, c4⟩ := hL σ S d (√M) (fun s y i k => linG (V s) (z s) y i k) z 0 h.σ_nonneg h.lt h.S_le hd hd1
    (Real.sqrt_nonneg _) (h.tensor_memLp hd hd1) hweak hgrow fun η hη => ⟨h.cont η hη, by
      rw [h.init η hη]
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero E3 2 (volume : Measure E3)] with y hy
      have : ((0 : EnergySpace).1 : E3 → E3) y = 0 := hy
      rw [this]
      simp⟩
  refine ⟨zH, CH * (4 * (C * Cv ^ 2 * M) / d), by positivity, c1, c2, c3, fun s hs => ?_⟩
  have h2 := c4 s hs
  have h3 : 0 ≤ ∫ r in Ioo σ s, ∫ y, gradNormSq gZ r y :=
    integral_nonneg fun r => integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs0 : 0 ≤ s := h.σ_nonneg.trans hs.1
  have h4 : ∫ r in Ioo σ s, ∫ y, tensorNormSq (linG (V r) (z r) y) ≤ 4 * (C * Cv ^ 2 * M) / d * s ^ d := by
    have hint : IntegrableOn (fun r : ℝ => 4 * (C * Cv ^ 2 * M) * r ^ (d - 1)) (Ioo 0 s) := by
      have h5 : IntervalIntegrable (fun r : ℝ => r ^ (d - 1)) volume 0 s := intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).1 h5).mono_set Ioo_subset_Ioc_self).const_mul _
    have hsub : Ioo σ s ⊆ Ioo 0 s := Ioo_subset_Ioo_left h.σ_nonneg
    calc _ ≤ ∫ r in Ioo σ s, 4 * (C * Cv ^ 2 * M) * r ^ (d - 1) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun r => integral_nonneg fun y =>
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (hint.mono_set hsub) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hrI : r ∈ Ioo σ S := ⟨hr.1, hr.2.trans_le hs.2⟩
          have hr0 : 0 < r := (h.mem_time hrI).1
          refine (h.tensor_int hrI (by positivity) (h1 V σ S M Cv z h r hrI)).trans (le_of_eq ?_)
          ring
      _ ≤ ∫ r in Ioo 0 s, 4 * (C * Cv ^ 2 * M) * r ^ (d - 1) := by
          refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have := Real.rpow_nonneg hr.1.le (d - 1)
          simp only [Pi.zero_apply]
          positivity
      _ = _ := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hd.ne', sub_zero]
          ring
  rw [norm_zero] at h2
  have h5 := mul_le_mul_of_nonneg_left h4 hCH.le
  have h6 : CH * (4 * (C * Cv ^ 2 * M) / d) * s ^ d = CH * (4 * (C * Cv ^ 2 * M) / d * s ^ d) := by ring
  rw [h6]
  linarith

end LimD

/-- **The limit is zero.** -/
theorem limit_zero {lam : ℝ} (Q : Profile lam) {a θ σ S M Cv : ℝ} (ha0 : 0 < a) (ha : lam < a) (ha1 : 1 / 2 + 2 * a < 1)
    {z : ℝ → E3 → E3} (h : LimD (ust Q.U θ) (1 / 2 + 2 * a) σ S M Cv z) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo σ S)), z s =ᵐ[volume] 0 := by
  obtain ⟨zH, B, hB, c1, c2, c3, c4⟩ := h.recover (by linarith) ha1
  set β : ℝ := (lam + a) / 2 with hβ
  obtain ⟨C, hC, hG⟩ := LimSol.growth Q (β := β) (by rw [hβ]; linarith)
  have hσ0 := h.σ_nonneg
  have hlt := h.lt
  -- the growth bound from every intermediate time
  have key : ∀ κ ∈ Ioo σ S, ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo κ S)), ‖(zH s).1‖ ≤ C * (s / κ) ^ (1 / 4 + β) * ‖(zH κ).1‖ := by
    intro κ hκ
    have hκ0 : 0 < κ := (h.mem_time hκ).1
    have hsub : Ioo κ S ⊆ Icc σ S := fun s hs => ⟨(hκ.1.trans hs.1).le, hs.2.le⟩
    have c5 : ContinuousOn (fun s => ((zH s).1 : L2Field)) (Icc σ S) := continuous_subtype_val.comp_continuousOn c1
    refine hG θ κ S (zH κ).1 (fun s => (zH s).1) hκ0 hκ.2 h.S_le ⟨(zH κ).2, ?_, ?_, ?_, ?_⟩
    · exact (c5.mono hsub).aestronglyMeasurable measurableSet_Ioo
    · obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn c5
      calc _ ≤ ∫⁻ _s in Ioo κ S, ENNReal.ofReal X ^ 2 := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs => pow_le_pow_left₀ zero_le ?_ 2
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hX s (hsub hs))
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by finiteness) measure_Ioo_lt_top
    · exact Eventually.of_forall fun s => (zH s).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs φ hφ
      have e1 : ∀ r ∈ Icc σ S, ∫ y, (inner ℝ ((zH r).1 y) (φ y) : ℝ) = ∫ y, inner ℝ (z r y) (φ y) := fun r hr => by
        refine integral_congr_ae ?_
        filter_upwards [c3 r hr] with y hy
        rw [hy]
      rw [e1 s (hsub hs), e1 κ (Ioo_subset_Icc_self hκ), h.eqn φ hφ κ s hκ.1 hs.1.le hs.2]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1.le] at hr
      exact (linD_congr (c3 r ⟨(hκ.1.trans_le hr.1).le, hr.2.trans hs.2.le⟩)).symm
  -- a sequence of times that tends to the initial time
  set κ : ℕ → ℝ := fun n => σ + (S - σ) / ((n : ℝ) + 2) with hκ
  have hκI : ∀ n, κ n ∈ Ioo σ S := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : 0 < (S - σ) / ((n : ℝ) + 2) := div_pos (by linarith) h1
    refine ⟨by rw [hκ]; linarith, ?_⟩
    have h3 : (S - σ) / ((n : ℝ) + 2) < S - σ := by
      rw [div_lt_iff₀ h1]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hκ]
    linarith
  have hκt : Tendsto κ atTop (𝓝 σ) := by
    have h1 : Tendsto (fun n : ℕ => (S - σ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := h1.const_add σ
    rwa [add_zero] at this
  have hall : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo σ S)), ∀ n, κ n < s → ‖(zH s).1‖ ≤ C * (s / κ n) ^ (1 / 4 + β) * ‖(zH (κ n)).1‖ := by
    rw [ae_all_iff]
    intro n
    have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (key (κ n) (hκI n))
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1] with s h2 hs hn using h2 ⟨hn, hs.2⟩
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  have hsI' : s ∈ Icc σ S := Ioo_subset_Icc_self hsI
  have hs0 : 0 < s := (h.mem_time hsI).1
  have hβ0 : 0 ≤ β ∨ β < 0 := le_or_gt 0 β
  -- the right side tends to zero
  have hlim : Tendsto (fun n => C * (s / κ n) ^ (1 / 4 + β) * ‖(zH (κ n)).1‖) atTop (𝓝 0) := by
    have hzt : Tendsto (fun n => ‖(zH (κ n)).1‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => zH (κ n)) atTop (𝓝 (zH σ)) :=
        (c1 σ (left_mem_Icc.2 hlt.le)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hκt, Eventually.of_forall fun n => Ioo_subset_Icc_self (hκI n)⟩)
      rw [c2] at h1
      have h2 := h1.norm
      rw [norm_zero] at h2
      exact h2
    rcases hσ0.eq_or_lt with h0 | h0
    · -- the initial time is zero
      have hexp : 0 < a - β := by rw [hβ]; linarith
      have h1 : ∀ n, C * (s / κ n) ^ (1 / 4 + β) * ‖(zH (κ n)).1‖ ≤ C * s ^ (1 / 4 + β) * √B * (κ n) ^ (a - β) := fun n => by
        have hκ0 : 0 < κ n := (h.mem_time (hκI n)).1
        have h2 : ‖(zH (κ n)).1‖ ≤ √B * κ n ^ (1 / 4 + a) := by
          have h3 := c4 (κ n) (Ioo_subset_Icc_self (hκI n))
          have h4 : B * κ n ^ (1 / 2 + 2 * a) = (√B * κ n ^ (1 / 4 + a)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hB, ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
            congr 2
            push_cast
            ring
          rw [h4] at h3
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
        calc C * (s / κ n) ^ (1 / 4 + β) * ‖(zH (κ n)).1‖ ≤ C * (s / κ n) ^ (1 / 4 + β) * (√B * κ n ^ (1 / 4 + a)) := by gcongr
          _ = C * s ^ (1 / 4 + β) * √B * (κ n ^ (1 / 4 + a) / κ n ^ (1 / 4 + β)) := by
              rw [Real.div_rpow hs0.le hκ0.le]
              ring
          _ = _ := by
              rw [← Real.rpow_sub hκ0]
              congr 2
              ring
      have h2 : Tendsto (fun n => C * s ^ (1 / 4 + β) * √B * (κ n) ^ (a - β)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun n => (κ n) ^ (a - β)) atTop (𝓝 (σ ^ (a - β))) := hκt.rpow_const (Or.inr hexp.le)
        rw [← h0, Real.zero_rpow hexp.ne'] at h3
        have := h3.const_mul (C * s ^ (1 / 4 + β) * √B)
        rwa [mul_zero] at this
      refine squeeze_zero (fun n => ?_) h1 h2
      have hκ0 : 0 < κ n := (h.mem_time (hκI n)).1
      positivity
    · have h1 : Tendsto (fun n => C * (s / κ n) ^ (1 / 4 + β)) atTop (𝓝 (C * (s / σ) ^ (1 / 4 + β))) := by
        refine Tendsto.const_mul C ?_
        exact ((tendsto_const_nhds.div hκt h0.ne')).rpow_const (Or.inl (div_pos hs0 h0).ne')
      have := h1.mul hzt
      rwa [mul_zero] at this
  have hev : ∀ᶠ n in atTop, ‖(zH s).1‖ ≤ C * (s / κ n) ^ (1 / 4 + β) * ‖(zH (κ n)).1‖ := by
    filter_upwards [hκt.eventually_lt_const hsI.1] with n hn using hs n hn
  have h1 : ‖(zH s).1‖ ≤ 0 := ge_of_tendsto hlim hev
  have h2 : (zH s).1 = 0 := norm_le_zero_iff.1 h1
  filter_upwards [c3 s hsI', Lp.coeFn_zero E3 2 (volume : Measure E3)] with y h3 h4
  rw [← h3, h2, h4]

end NoFeller.Pth
