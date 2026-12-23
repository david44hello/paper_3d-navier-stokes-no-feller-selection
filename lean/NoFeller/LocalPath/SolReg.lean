-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Curves
import Mathlib

@[expose] public section

/-!
# The space-time bound for `‖u‖₄²`, and the size of the pressure
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- `‖u‖₄²`. -/
noncomputable def x4 (D : Dom) (u : E3 → E3) : ℝ≥0∞ := (∫⁻ x, ‖u x‖ₑ ^ 4 ∂D.vol) ^ (1 / 2 : ℝ)

theorem x4_congr {u v : E3 → E3} (h : u =ᵐ[D.vol] v) : x4 D u = x4 D v := by
  rw [x4, x4]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- `‖u‖₄²` at one time. -/
theorem x4_le (D : Dom) : ∃ c : ℝ, 0 < c ∧ ∀ u : D.H, D.dissip u < ⊤ →
    x4 D u.1 ≤ ENNReal.ofReal c * ‖u‖ₑ ^ (1 / 2 : ℝ) * (D.dissip u + ‖u‖ₑ ^ 2) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := l4_dom D
  refine ⟨(C : ℝ) ^ (1 / 2 : ℝ) + 1, by positivity, fun u hu => ?_⟩
  obtain ⟨g, hg, hd⟩ := exists_weakGrad hu
  have h1 := ENNReal.rpow_le_rpow (hC u.1 g hg) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [x4]
  refine h1.trans ?_
  rw [sqrt_mul, sqrt_mul, ← ENNReal.rpow_mul, hd]
  have e2 : (3 / 2 * (1 / 2) : ℝ) = 3 / 4 := by norm_num
  have e3 : (C : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((C : ℝ) ^ (1 / 2 : ℝ) + 1) := by
    calc (C : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((C : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← ofReal_rpow' (NNReal.coe_nonneg C) (by norm_num), ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  rw [e2]
  exact mul_le_mul_left (mul_le_mul_left e3 _) _

/-- **The time integral of `‖u‖₄²`.** -/
theorem x4_time (D : Dom) : ∃ c : ℝ, 0 < c ∧ ∀ (U : ℝ → D.H), Measurable U → ∀ a b A B : ℝ, a ≤ b → 0 ≤ A → 0 ≤ B →
    (∀ s ∈ Ioo a b, ‖U s‖ ^ 2 ≤ B) → ∫⁻ s in Ioo a b, D.dissip (U s) ≤ ENNReal.ofReal A →
      ∫⁻ s in Ioo a b, x4 D (U s).1 ≤ ENNReal.ofReal (c * B ^ (1 / 4 : ℝ) * (A + B * (b - a)) ^ (3 / 4 : ℝ) * (b - a) ^ (1 / 4 : ℝ)) := by
  obtain ⟨c, hc, h1⟩ := x4_le D
  refine ⟨c, hc, fun U hU a b A B hab hA hB hb hd => ?_⟩
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hdm : Measurable fun s => D.dissip (U s) := (measurable_dissip D).comp hU
  have hfin : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), D.dissip (U s) < ⊤ :=
    ae_lt_top hdm (hd.trans_lt ENNReal.ofReal_lt_top).ne
  have hn : ∀ s ∈ Ioo a b, ‖U s‖ₑ ^ 2 ≤ ENNReal.ofReal B := fun s hs => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb s hs)
  have h2 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), x4 D (U s).1
      ≤ ENNReal.ofReal (c * B ^ (1 / 4 : ℝ)) * (D.dissip (U s) + ENNReal.ofReal B) ^ (3 / 4 : ℝ) := by
    filter_upwards [hfin, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    refine (h1 _ hs).trans ?_
    rw [ENNReal.ofReal_mul hc.le, ← ofReal_rpow' hB (by norm_num)]
    have e1 : ‖U s‖ₑ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B ^ (1 / 4 : ℝ) := by
      calc ‖U s‖ₑ ^ (1 / 2 : ℝ) = (‖U s‖ₑ ^ 2) ^ (1 / 4 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
        _ ≤ _ := ENNReal.rpow_le_rpow (hn s hsI) (by norm_num)
    exact mul_le_mul' (mul_le_mul_right e1 _) (ENNReal.rpow_le_rpow (add_le_add le_rfl (hn s hsI)) (by norm_num))
  have h5 : ∫⁻ s in Ioo a b, (D.dissip (U s) + ENNReal.ofReal B) ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal ((A + B * (b - a)) ^ (3 / 4 : ℝ) * (b - a) ^ (1 / 4 : ℝ)) := by
    have h6 := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure ℝ).restrict (Ioo a b)) (f := fun s => D.dissip (U s) + ENNReal.ofReal B)
      (g := fun _ => 1) (hdm.add measurable_const).aemeasurable aemeasurable_const (p := 3 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    simp only [ENNReal.one_rpow, mul_one, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo] at h6
    refine h6.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ofReal_rpow' (by positivity) (by norm_num), ← ofReal_rpow' hba (by norm_num)]
    gcongr
    rw [lintegral_add_left hdm, setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul hB]
    exact add_le_add hd le_rfl
  calc ∫⁻ s in Ioo a b, x4 D (U s).1
      ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal (c * B ^ (1 / 4 : ℝ)) * (D.dissip (U s) + ENNReal.ofReal B) ^ (3 / 4 : ℝ) := lintegral_mono_ae h2
    _ = ENNReal.ofReal (c * B ^ (1 / 4 : ℝ)) * ∫⁻ s in Ioo a b, (D.dissip (U s) + ENNReal.ofReal B) ^ (3 / 4 : ℝ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ### The pressure -/

theorem sq_memD {μ : Measure E3} {F : Type*} [NormedAddCommGroup F] {f : E3 → F} (hf : AEStronglyMeasurable f μ) (h4 : ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ < ⊤) :
    MemLp (fun x => ‖f x‖ ^ 2) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) μ := hf.norm.pow 2
  rw [memLp_two_iff_lintegral hm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h4
  rw [enorm_pow, enorm_norm, ← pow_mul]

theorem x4_eq {f : E3 → E3} (hf : AEStronglyMeasurable f D.vol) : x4 D f = eLpNorm (fun x => ‖f x‖ ^ 2) 2 D.vol := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) D.vol := hf.norm.pow 2
  rw [← sqrt_sq' (eLpNorm _ 2 D.vol), lint_sq hm, x4]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [enorm_pow, enorm_norm, ← pow_mul]

theorem prod_mem {f : E3 → E3} (hf : AEStronglyMeasurable f D.vol) (h4 : ∫⁻ x, ‖f x‖ₑ ^ 4 ∂D.vol < ⊤) (i k : Fin 3) :
    MemLp (fun x => f x i * f x k) 2 D.vol := by
  have hc : ∀ i : Fin 3, AEStronglyMeasurable (fun x => f x i) D.vol := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable hf
  refine (sq_memD hf h4).of_le ((hc i).mul (hc k)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul (PiLp.norm_apply_le (f x) i) (PiLp.norm_apply_le (f x) k) (norm_nonneg _) (norm_nonneg _)

theorem prod_le {f : E3 → E3} (hf : AEStronglyMeasurable f D.vol) (i k : Fin 3) :
    eLpNorm (fun x => f x i * f x k) 2 D.vol ≤ x4 D f := by
  have hc : ∀ i : Fin 3, AEStronglyMeasurable (fun x => f x i) D.vol := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable hf
  rw [x4_eq hf]
  refine eLpNorm_mono_ae ((hc i).mul (hc k)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul (PiLp.norm_apply_le (f x) i) (PiLp.norm_apply_le (f x) k) (norm_nonneg _) (norm_nonneg _)

theorem pressD_enorm (T : T2 D) {X : ℝ≥0∞} (h : ∀ ik, ‖T ik‖ₑ ≤ X) : ‖pressD D T‖ₑ ≤ 9 * X := by
  have h1 : ‖T‖ ^ 2 = ∑ ik, ‖T ik‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have h2 : ‖pressD D T‖ₑ ≤ 3 * ‖T‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (norm_pressD_le T)
  have h3 : ‖T‖ₑ ≤ 3 * X := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    have h4 : ‖T‖ₑ ^ 2 = ∑ ik, ‖T ik‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h1, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine Finset.sum_congr rfl fun ik _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h4]
    refine (Finset.sum_le_sum fun ik _ => pow_le_pow_left₀ zero_le (h ik) 2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    norm_num
  calc ‖pressD D T‖ₑ ≤ 3 * (3 * X) := h2.trans (mul_le_mul_right h3 _)
    _ = 9 * X := by rw [← mul_assoc]; norm_num

/-- The size of the pressure. -/
theorem press_le {u : D.H} {p : E3 → ℝ} (hp : D.IsPressure u p) (h4 : ∫⁻ x, ‖u.1 x‖ₑ ^ 4 ∂D.vol < ⊤) :
    eLpNorm p 2 D.vol ≤ 9 * x4 D u.1 := by
  have hu := Lp.aestronglyMeasurable u.1
  have hm := fun ik : Fin 3 × Fin 3 => prod_mem hu h4 ik.1 ik.2
  set T : T2 D := WithLp.toLp 2 fun ik => (hm ik).toLp with hT
  have h1 := isPressure_eq hp (T := T) fun i k => (hm (i, k)).coeFn_toLp
  rw [eLpNorm_congr_ae h1, ← Lp.enorm_def]
  refine pressD_enorm T fun ik => ?_
  change ‖(hm ik).toLp _‖ₑ ≤ _
  rw [Lp.enorm_toLp]
  exact prod_le hu ik.1 ik.2

end NoFeller.Pth
