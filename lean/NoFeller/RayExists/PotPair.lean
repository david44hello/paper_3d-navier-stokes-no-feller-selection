-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Pairing
public import NoFeller.RayExists.Rep

@[expose] public section

/-!
# The potential of a square integrable tensor against tests
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Measurable in time and space, with `L²` norm at most `A` at every time. -/
structure L2F (gg : ℝ → E3 → ℝ) (AA : ℝ) : Prop where
  sm : Measurable (Function.uncurry gg)
  bd : ∀ r, ∫⁻ x, ‖gg r x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal AA ^ (2 : ℝ)

theorem L2F.slice {gg : ℝ → E3 → ℝ} {AA : ℝ} (h : L2F gg AA) (r : ℝ) : Measurable (gg r) :=
  h.sm.comp measurable_prodMk_left

theorem L2F.twoN_le {gg : ℝ → E3 → ℝ} {AA : ℝ} (h : L2F gg AA) (r : ℝ) :
    twoN (fun x => ‖gg r x‖ₑ) ≤ ENNReal.ofReal AA := (lpN_le_iff (by norm_num)).2 (h.bd r)

theorem holder_two {ff gg : E3 → ℝ} (hf : Measurable ff) (hg : Measurable gg) :
    ∫⁻ x, ‖ff x‖ₑ * ‖gg x‖ₑ ≤ twoN (fun x => ‖ff x‖ₑ) * twoN (fun x => ‖gg x‖ₑ) := by
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc hf.enorm.aemeasurable hg.enorm.aemeasurable

theorem TB.two_lt {psi : E3 → ℝ} {rho MM : ℝ} (h : TB psi rho MM) :
    twoN (fun x => ‖psi x‖ₑ) < ⊤ := by
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  calc ∫⁻ x, ‖psi x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, (Metric.ball (0 : E3) rho).indicator (fun _ => ENNReal.ofReal MM ^ (2 : ℝ)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Metric.ball (0 : E3) rho
        · rw [indicator_of_mem hx]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h.bd x)
        · rw [indicator_of_notMem hx, h.supp, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
          rw [mem_ball_zero_iff, not_lt] at hx; exact hx
    _ = ENNReal.ofReal MM ^ (2 : ℝ) * volume (Metric.ball (0 : E3) rho) := by
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        measure_ball_lt_top

/-- A square integrable function has polynomial local growth. -/
theorem lg_of_two {ff : E3 → ℝ} {AA : ℝ} (hA : 0 ≤ AA) (hf : Measurable ff)
    (h : ∫⁻ x, ‖ff x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal AA ^ (2 : ℝ)) :
    LG ff (AA * (volume (Metric.ball (0 : E3) 1)).toReal ^ (1 / 2 : ℝ)) := by
  set V1 := (volume (Metric.ball (0 : E3) 1)).toReal
  have hV : 0 ≤ V1 := ENNReal.toReal_nonneg
  refine ⟨hf, fun rho h0 => ?_⟩
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball (0 : E3) rho)) hc
    hf.enorm.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at key
  refine key.trans ?_
  have v : volume (Metric.ball (0 : E3) rho) = ENNReal.ofReal (rho ^ 3 * V1) := by
    have := Measure.addHaar_ball volume (0 : E3) h0.le
    rw [this, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul, v]
  have h1 : (∫⁻ x in Metric.ball (0 : E3) rho, ‖ff x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal AA := by
    refine (ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral _ _).trans h) (by norm_num)).trans ?_
    rw [← ENNReal.rpow_mul]; norm_num
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul hA]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) hV, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (rho ^ 3) ^ (1 / 2 : ℝ) ≤ ((1 + rho) ^ 3) ^ (1 / 2 : ℝ) := by gcongr; linarith
    _ ≤ ((1 + rho) ^ 3) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) (by norm_num)
    _ = _ := Real.rpow_one _

section
variable {ka zt : E3 → ℝ} {gg : ℝ → E3 → ℝ} {AA rho MM : ℝ}

theorem pot_pair_int (hk : Integrable ka) (sk : Measurable ka) (hg : L2F gg AA) (hz : TB zt rho MM)
    {tau : ℝ} (h0 : 0 ≤ tau) (tt : ℝ) :
    Integrable (fun qq : (ℝ × E3) × E3 =>
      ((√qq.1.1)⁻¹ * ka qq.1.2) * (gg (tt - qq.1.1) qq.2 * zt (qq.2 + √qq.1.1 • qq.1.2)))
      ((volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3))).prod volume) := by
  have mg := hg.sm
  have mz := hz.cont.measurable
  have mm : Measurable fun qq : (ℝ × E3) × E3 =>
      ((√qq.1.1)⁻¹ * ka qq.1.2) * (gg (tt - qq.1.1) qq.2 * zt (qq.2 + √qq.1.1 • qq.1.2)) := by
    refine Measurable.mul (by fun_prop) (Measurable.mul ?_ (by fun_prop))
    exact mg.comp (by fun_prop : Measurable fun qq : (ℝ × E3) × E3 => (tt - qq.1.1, qq.2))
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ mm.enorm.aemeasurable]
  have w := (integrableOn_weight h0 hk).2
  rw [hasFiniteIntegral_iff_enorm] at w
  set Zn := twoN (fun x => ‖zt x‖ₑ)
  refine lt_of_le_of_lt (b := ∫⁻ pp : ℝ × E3 in Ioo (0 : ℝ) tau ×ˢ (univ : Set E3),
    ‖(√pp.1)⁻¹ * ka pp.2‖ₑ * (ENNReal.ofReal AA * Zn)) (lintegral_mono fun pp => ?_) ?_
  · simp only
    have e : ∀ y, ‖((√pp.1)⁻¹ * ka pp.2) * (gg (tt - pp.1) y * zt (y + √pp.1 • pp.2))‖ₑ
        = ‖(√pp.1)⁻¹ * ka pp.2‖ₑ * (‖gg (tt - pp.1) y‖ₑ * ‖zt (y + √pp.1 • pp.2)‖ₑ) := fun y => by
      rw [enorm_mul, enorm_mul (gg _ _)]
    simp only [e]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    gcongr
    refine (holder_two (hg.slice _) (mz.comp (by fun_prop))).trans (mul_le_mul' (hg.twoN_le _) ?_)
    have sh := isNorm_two.shift (fun x => ‖zt x‖ₑ) (-(√pp.1 • pp.2))
    simp only [sub_neg_eq_add] at sh
    exact le_of_eq sh
  · rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.two_lt.ne)]
    exact ENNReal.mul_lt_top w (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz.two_lt)

/-- The pairing of a potential with a test. -/
theorem pot_pair (hk : Integrable ka) (sk : Measurable ka) (hg : L2F gg AA) (hz : TB zt rho MM)
    {tau : ℝ} (h0 : 0 ≤ tau) (tt : ℝ) :
    Integrable (fun x => pot (fun z r x => ka z * gg r x) tau tt x * zt x) ∧
    IntegrableOn (fun c => (√c)⁻¹ * ∫ y, gg (tt - c) y * ∫ z, ka z * zt (y + √c • z))
      (Ioo (0 : ℝ) tau) ∧
    (∀ᵐ c ∂(volume.restrict (Ioo (0 : ℝ) tau)),
      Integrable fun y => (√c)⁻¹ * (gg (tt - c) y * ∫ z, ka z * zt (y + √c • z))) ∧
    ∫ x, pot (fun z r x => ka z * gg r x) tau tt x * zt x
      = ∫ c in Ioo (0 : ℝ) tau, (√c)⁻¹ * ∫ y, gg (tt - c) y * ∫ z, ka z * zt (y + √c • z) := by
  have hI := pot_pair_int hk sk hg hz h0 tt
  -- shift the space variable
  have hs : MeasurePreserving (fun qq : (ℝ × E3) × E3 => (qq.1, qq.2 - √qq.1.1 • qq.1.2))
      ((volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3))).prod volume)
      ((volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3))).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun (pp : ℝ × E3) (x : E3) => x - √pp.1 • pp.2)
      (by fun_prop)
      (Eventually.of_forall fun pp => (measurePreserving_sub_right volume _).map_eq)
  have hI2 : Integrable (fun qq : (ℝ × E3) × E3 =>
      ((√qq.1.1)⁻¹ * ka qq.1.2) * (gg (tt - qq.1.1) (qq.2 - √qq.1.1 • qq.1.2) * zt qq.2))
      ((volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3))).prod volume) := by
    refine (hs.integrable_comp_of_integrable hI).congr (Eventually.of_forall fun qq => ?_)
    simp only [Function.comp, sub_add_cancel]
  have e1 : ∀ x, pot (fun z r x => ka z * gg r x) tau tt x * zt x
      = ∫ pp in Ioo (0 : ℝ) tau ×ˢ (univ : Set E3),
        ((√pp.1)⁻¹ * ka pp.2) * (gg (tt - pp.1) (x - √pp.1 • pp.2) * zt x) := fun x => by
    rw [pot, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun pp => ?_)
    simp only [smul_eq_mul]; ring
  -- the inner integral for a fixed time
  have e2 : ∀ c, (√c)⁻¹ * ∫ y, gg (tt - c) y * ∫ z, ka z * zt (y + √c • z)
      = ∫ y, ∫ z, ((√c)⁻¹ * ka z) * (gg (tt - c) y * zt (y + √c • z)) := fun c => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  have hR : (volume.restrict (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) : Measure (ℝ × E3))
      = (volume.restrict (Ioo (0 : ℝ) tau)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hI3 : Integrable (fun qq : ℝ × (E3 × E3) =>
      ((√qq.1)⁻¹ * ka qq.2.1) * (gg (tt - qq.1) qq.2.2 * zt (qq.2.2 + √qq.1 • qq.2.1)))
      ((volume.restrict (Ioo (0 : ℝ) tau)).prod (volume.prod volume)) := by
    have := hI
    rw [hR] at this
    exact (measurePreserving_prodAssoc _ _ _).symm.integrable_comp_emb
      (MeasurableEquiv.prodAssoc.symm.measurableEmbedding) |>.2 this
  have hI4 : ∀ᵐ c ∂(volume.restrict (Ioo (0 : ℝ) tau)), Integrable (fun qq : E3 × E3 =>
      ((√c)⁻¹ * ka qq.1) * (gg (tt - c) qq.2 * zt (qq.2 + √c • qq.1))) (volume.prod volume) :=
    hI3.prod_right_ae
  have sw : ∀ᵐ c ∂(volume.restrict (Ioo (0 : ℝ) tau)),
      ∫ qq : E3 × E3, ((√c)⁻¹ * ka qq.1) * (gg (tt - c) qq.2 * zt (qq.2 + √c • qq.1)) ∂(volume.prod volume)
      = (√c)⁻¹ * ∫ y, gg (tt - c) y * ∫ z, ka z * zt (y + √c • z) := by
    filter_upwards [hI4] with c hc
    rw [e2, integral_prod_symm _ hc]
  refine ⟨?_, hI3.integral_prod_left.congr sw, ?_, ?_⟩
  · simp only [e1]; exact hI2.integral_prod_right
  · filter_upwards [hI4] with c hc
    refine hc.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  · simp only [e1]
    rw [← integral_integral_swap (f := fun (pp : ℝ × E3) x => ((√pp.1)⁻¹ * ka pp.2) *
      (gg (tt - pp.1) (x - √pp.1 • pp.2) * zt x)) hI2]
    have e3 : ∀ pp : ℝ × E3, ∫ x, ((√pp.1)⁻¹ * ka pp.2) * (gg (tt - pp.1) (x - √pp.1 • pp.2) * zt x)
        = ∫ y, ((√pp.1)⁻¹ * ka pp.2) * (gg (tt - pp.1) y * zt (y + √pp.1 • pp.2)) := fun pp => by
      rw [← integral_add_right_eq_self _ (√pp.1 • pp.2)]
      simp only [add_sub_cancel_right]
    simp only [e3]
    rw [← integral_congr_ae sw, ← integral_prod _ hI3,
      ← integral_prod (f := fun qq : (ℝ × E3) × E3 => ((√qq.1.1)⁻¹ * ka qq.1.2) *
        (gg (tt - qq.1.1) qq.2 * zt (qq.2 + √qq.1.1 • qq.1.2))) hI, hR]
    exact (measurePreserving_prodAssoc _ _ _).integral_comp
      (MeasurableEquiv.prodAssoc.measurableEmbedding) (fun qq : ℝ × (E3 × E3) =>
        ((√qq.1)⁻¹ * ka qq.2.1) * (gg (tt - qq.1) qq.2.2 * zt (qq.2.2 + √qq.1 • qq.2.1)))

end

end NoFeller.Ray
