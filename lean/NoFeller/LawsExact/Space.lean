-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
public import NoFeller.LocalEvent.Noise
public import NavierStokesPrevalence.Analysis.Interpolation.Sobolev
public import NavierStokesPrevalence.Analysis.RieszPressure.Harmonic

@[expose] public section

/-!
# Fourth powers and pressures on `ℝ³`

`∫ |v|⁴ ≤ C ‖v‖ ‖∇v‖³`, the pressure of `v` is bounded in `L²` by `9 ‖ |v|² ‖₂`, and the flux of the local energy
inequality is bounded by `K (1 + ‖v‖)² (1 + ‖∇v‖²)`.
-/

namespace NoFeller.Exa

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NavierStokesPrevalence
open scoped ENNReal NNReal Topology ContDiff

theorem lint_pow {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) [NeZero n] :
    eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  have hn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn (ENNReal.natCast_ne_top n) hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  have h1 : 1 / ((n : ℝ≥0∞)).toReal * (n : ℝ) = 1 := by
    rw [ENNReal.toReal_natCast, one_div, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)]
  rw [h1, ENNReal.rpow_one]
  simp

/-- Hölder's inequality with the exponents two and two. -/
theorem lint_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) :
    ∫⁻ x, a x * b x ∂μ ≤ (∫⁻ x, a x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  simpa using h

/-- **The fourth power of a field with a weak gradient.** -/
theorem four_le : ∃ C : ℝ≥0, ∀ v : Dom.space.H, Dom.space.dissip v < ⊤ →
    ∫⁻ x, ‖v.1 x‖ₑ ^ 4 ∂Dom.space.vol ≤ C * ((1 + ‖v‖ₑ) * (1 + Dom.space.dissip v)) ^ 2 := by
  obtain ⟨S, hS⟩ := Interp.exists_sobolev_sum
  refine ⟨S ^ 3 * 27, fun v hv => ?_⟩
  obtain ⟨g, hg, he⟩ := exists_weakGrad hv
  set u : E3 → E3 := ⇑v.1 with hu
  change ∫⁻ x, ‖u x‖ₑ ^ 4 ≤ _
  have hu2 : MemLp u 2 (volume : Measure E3) := Lp.memLp v.1
  have hum := hu2.aestronglyMeasurable
  have h1 := hS u (fun x i => g i x) hu2 (fun i => Lp.memLp (g i)) fun i η hη => hg η (isTest_space_vec.2 hη) i
  have h2 : ∫⁻ x, ‖u x‖ₑ ^ 4 ≤ (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖u x‖ₑ ^ 6) ^ (1 / 2 : ℝ) := by
    have h3 := lint_mul_le (μ := (volume : Measure E3)) hum.enorm (hum.enorm.pow_const 3)
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (h3.trans (le_of_eq ?_))
    · ring
    · congr 2
      exact lintegral_congr fun x => by ring
  have hA : (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ‖v‖ₑ := by
    have h3 : ‖v‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := enorm_sq_L2 v.1
    rw [← h3, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h6 : (∫⁻ x, ‖u x‖ₑ ^ 6) ^ (1 / 2 : ℝ) = eLpNorm u 6 volume ^ 3 := by
    have h3 := lint_pow hum 6
    rw [show ((6 : ℕ) : ℝ≥0∞) = 6 by norm_num] at h3
    rw [← h3, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set G : ℝ≥0∞ := Dom.space.dissip v with hG
  have hgi : ∀ i, eLpNorm (g i) 2 volume ≤ G ^ (1 / 2 : ℝ) := by
    intro i
    have h3 : ‖g i‖ₑ ^ 2 ≤ G := by
      rw [he]; exact Finset.single_le_sum (f := fun i => ‖g i‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ i)
    have h4 : eLpNorm (g i) 2 volume = ‖g i‖ₑ := (Lp.enorm_def (g i)).symm
    rw [h4]
    calc ‖g i‖ₑ = (‖g i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h3 (by norm_num)
  have h7 : eLpNorm u 6 volume ^ 3 ≤ (S : ℝ≥0∞) ^ 3 * 27 * G ^ (3 / 2 : ℝ) := by
    calc eLpNorm u 6 volume ^ 3 ≤ (S * ∑ i : Fin 3, eLpNorm (g i) 2 volume) ^ 3 := by gcongr
      _ ≤ (S * ∑ _i : Fin 3, G ^ (1 / 2 : ℝ)) ^ 3 := by gcongr with i; exact hgi i
      _ = (S : ℝ≥0∞) ^ 3 * 27 * (G ^ (1 / 2 : ℝ)) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ = _ := by
          rw [← ENNReal.rpow_natCast (G ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
          norm_num
  have h8 : G ^ (3 / 2 : ℝ) ≤ (1 + G) ^ 2 := by
    calc G ^ (3 / 2 : ℝ) ≤ (1 + G) ^ (3 / 2 : ℝ) := ENNReal.rpow_le_rpow le_add_self (by norm_num)
      _ ≤ (1 + G) ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le le_self_add (by norm_num)
      _ = _ := by rw [← ENNReal.rpow_natCast]; norm_num
  have h9 : ‖v‖ₑ ≤ (1 + ‖v‖ₑ) ^ 2 :=
    (le_add_self (a := ‖v‖ₑ) (b := 1)).trans (le_self_pow₀ le_self_add two_ne_zero)
  calc ∫⁻ x, ‖u x‖ₑ ^ 4 ≤ ‖v‖ₑ * ((S : ℝ≥0∞) ^ 3 * 27 * G ^ (3 / 2 : ℝ)) := by
        refine h2.trans ?_
        rw [hA, h6]
        gcongr
    _ ≤ (1 + ‖v‖ₑ) ^ 2 * ((S : ℝ≥0∞) ^ 3 * 27 * (1 + G) ^ 2) := by gcongr
    _ = _ := by push_cast; ring

/-- **The pressure in `L²`.** -/
theorem press_le {v : Dom.space.H} {p : E3 → ℝ} (hp : Dom.space.IsPressure v p)
    (h4 : ∫⁻ x, ‖v.1 x‖ₑ ^ 4 ∂Dom.space.vol < ⊤) :
    (∫⁻ x, ‖p x‖ₑ ^ 2 ∂Dom.space.vol) ^ (1 / 2 : ℝ) ≤ 9 * (∫⁻ x, ‖v.1 x‖ₑ ^ 4 ∂Dom.space.vol) ^ (1 / 2 : ℝ) := by
  set u : E3 → E3 := ⇑v.1 with hu
  change ∫⁻ x, ‖u x‖ₑ ^ 4 < ⊤ at h4
  change (∫⁻ x, ‖p x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 9 * (∫⁻ x, ‖u x‖ₑ ^ 4) ^ (1 / 2 : ℝ)
  have hum : AEStronglyMeasurable u (volume : Measure E3) := (Lp.memLp v.1).aestronglyMeasurable
  have hpm : MemLp p 2 (volume : Measure E3) := hp.mem
  have two : ∀ f : E3 → ℝ, AEStronglyMeasurable f (volume : Measure E3) →
      eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := fun f hf => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
    simp
  -- the tensor
  have hcm : ∀ i, AEStronglyMeasurable (fun x => u x i) (volume : Measure E3) := fun i =>
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable hum
  have htm : ∀ i k, AEStronglyMeasurable (fun x => u x i * u x k) (volume : Measure E3) := fun i k => (hcm i).mul (hcm k)
  have hte : ∀ i k, eLpNorm (fun x => u x i * u x k) 2 volume ≤ (∫⁻ x, ‖u x‖ₑ ^ 4) ^ (1 / 2 : ℝ) := by
    intro i k
    rw [two _ (htm i k)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
    have h1 : ∀ i, ‖u x i‖ₑ ≤ ‖u x‖ₑ := fun i => by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (u x) i)
    calc ‖u x i * u x k‖ₑ ^ 2 = (‖u x i‖ₑ * ‖u x k‖ₑ) ^ 2 := by rw [enorm_mul]
      _ ≤ (‖u x‖ₑ * ‖u x‖ₑ) ^ 2 := by gcongr <;> exact h1 _
      _ = ‖u x‖ₑ ^ 4 := by ring
  have hQ : (∫⁻ x, ‖u x‖ₑ ^ 4) ^ (1 / 2 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) h4.ne
  have ht2 : ∀ i k, MemLp (fun x => u x i * u x k) 2 (volume : Measure E3) := fun i k =>
    (hte i k).trans_lt hQ
  set T : Fin 3 → Fin 3 → L2Scalar := fun i k => (ht2 i k).toLp with hT
  have hTae : ∀ i k, T i k =ᵐ[volume] fun x => u x i * u x k := fun i k => (ht2 i k).coeFn_toLp
  set q : L2Scalar := ∑ i, ∑ k, mult (rieszSym i k) (T i k) with hq
  -- the pressure is the double Riesz transform
  have hzero : hpm.toLp p - q = 0 := by
    refine RieszPressure.eq_zero_of_harmonic _ fun ζ hζ => ?_
    have hLm : MemLp (laplacianScalar ζ) 2 (volume : Measure E3) :=
      RieszPressure.memLp_test (RieszPressure.isSmoothCompact_laplacian hζ) 2
    have hin : ∀ f : L2Scalar, ∫ x, f x * laplacianScalar ζ x = inner ℝ f (hLm.toLp _) := fun f => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hLm.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have e1 : ∫ x, hpm.toLp p x * laplacianScalar ζ x = ∫ x, p x * lapS ζ x := by
      refine integral_congr_ae ?_
      filter_upwards [hpm.coeFn_toLp] with x hx
      rw [hx]; rfl
    have e2 := hp.equation ζ (isTest_space_scalar.2 hζ)
    have hD : ∀ i k, IsSmoothCompactScalar (partialDerivScalar k (partialDerivScalar i ζ)) := fun i k =>
      RieszPressure.isSmoothCompact_partialDeriv (RieszPressure.isSmoothCompact_partialDeriv hζ i) k
    have hint : ∀ i k, Integrable (fun x => u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x)
        (volume : Measure E3) := fun i k => (ht2 i k).integrable_mul (RieszPressure.memLp_test (hD i k) 2)
    have e3 : ∫ x, ∑ i, ∑ k, u x i * u x k * fderiv ℝ (fun z => fderiv ℝ ζ z (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single i 1)
        = ∑ i, ∑ k, ∫ x, u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x := by
      have h1 : ∀ i, Integrable (fun x => ∑ k, u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x)
          (volume : Measure E3) := fun i => integrable_finsetSum _ fun k _ => hint i k
      have h2 : ∀ i, ∑ k, ∫ x, u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x
          = ∫ x, ∑ k, u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x := fun i =>
        (integral_finsetSum _ fun k _ => hint i k).symm
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← integral_finsetSum _ fun i _ => h1 i]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [RieszPressure.partialDeriv_comm hζ.1 k i x]; rfl
    have e4 : ∀ i k, (inner ℝ (mult (rieszSym i k) (T i k)) (hLm.toLp _) : ℝ)
        = -∫ x, u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x := fun i k => by
      rw [← hin, RieszPressure.integral_riesz_mul_laplacian (T i k) hζ i k]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hTae i k] with x hx
      rw [hx]
    rw [hin, inner_sub_left, ← hin, e1, hq, sum_inner]
    simp only [sum_inner, e4, Finset.sum_neg_distrib]
    have e5 : ∫ x, p x * lapS ζ x = -∑ i, ∑ k, ∫ x, u x i * u x k * partialDerivScalar k (partialDerivScalar i ζ) x := by
      rw [← e3]; exact e2
    rw [e5]; ring
  have hpq : hpm.toLp p = q := sub_eq_zero.1 hzero
  have hTn : ∀ i k, ‖T i k‖ₑ ≤ (∫⁻ x, ‖u x‖ₑ ^ 4) ^ (1 / 2 : ℝ) := fun i k => by
    rw [hT, Lp.enorm_def, eLpNorm_congr_ae (ht2 i k).coeFn_toLp]
    exact hte i k
  have hmn : ∀ i k, ‖mult (rieszSym i k) (T i k)‖ₑ ≤ ‖T i k‖ₑ := fun i k => by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ((mult (rieszSym i k)).le_opNorm _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_mult_le (isSymbol_rieszSym i k))
  calc (∫⁻ x, ‖p x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ‖hpm.toLp p‖ₑ := by
        rw [Lp.enorm_def, eLpNorm_congr_ae hpm.coeFn_toLp, two _ hpm.aestronglyMeasurable]
    _ = ‖q‖ₑ := by rw [hpq]
    _ ≤ ∑ i, ∑ k, ‖mult (rieszSym i k) (T i k)‖ₑ :=
        (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => enorm_sum_le _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, (∫⁻ x, ‖u x‖ₑ ^ 4) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hmn i k).trans (hTn i k)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc]; norm_num

/-- The majorant of the flux at one time. -/
noncomputable def fluxM (v : Dom.space.H) (p : E3 → ℝ) (x : E3) : ℝ :=
  ‖v.1 x‖ ^ 2 + ‖v.1 x‖ ^ 2 * ‖v.1 x‖ + |p x| * ‖v.1 x‖

/-- **The majorant is integrable, with a bound for the integral.** -/
theorem fluxM_le : ∃ K : ℝ≥0, ∀ (v : Dom.space.H) (p : E3 → ℝ), Dom.space.IsPressure v p → Dom.space.dissip v < ⊤ →
    Integrable (fluxM v p) Dom.space.vol ∧
      ∫ x, fluxM v p x ∂Dom.space.vol ≤ K * (1 + ‖v‖) ^ 2 * (1 + (Dom.space.dissip v).toReal) := by
  obtain ⟨C, hC⟩ := four_le
  refine ⟨1 + 10 * NNReal.sqrt C, fun v p hp hd => ?_⟩
  have h4 := hC v hd
  set G : ℝ≥0∞ := Dom.space.dissip v with hG
  set E : ℝ≥0∞ := (1 + ‖v‖ₑ) * (1 + G) with hE
  have hEt : E < ⊤ := by
    have := hd.ne
    exact lt_top_iff_ne_top.2 (by finiteness)
  have h4t : ∫⁻ x, ‖v.1 x‖ₑ ^ 4 ∂Dom.space.vol < ⊤ := h4.trans_lt (by finiteness)
  have hQ : (∫⁻ x, ‖v.1 x‖ₑ ^ 4 ∂Dom.space.vol) ^ (1 / 2 : ℝ) ≤ NNReal.sqrt C * E := by
    calc _ ≤ (C * E ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h4 (by norm_num)
      _ = _ := by
          have hs : ((NNReal.sqrt C : ℝ≥0) : ℝ≥0∞) = (C : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
            rw [NNReal.sqrt_eq_rpow, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hs]
          norm_num
  have hP := press_le hp h4t
  have hvm : AEStronglyMeasurable v.1 Dom.space.vol := Lp.aestronglyMeasurable v.1
  have hpm : AEStronglyMeasurable p Dom.space.vol := hp.mem.aestronglyMeasurable
  have hA : (∫⁻ x, ‖v.1 x‖ₑ ^ 2 ∂Dom.space.vol) ^ (1 / 2 : ℝ) = ‖v‖ₑ := by
    have h3 : ‖v‖ₑ ^ 2 = ∫⁻ x, ‖v.1 x‖ₑ ^ 2 ∂Dom.space.vol := enorm_sq_L2 v.1
    rw [← h3, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have b2 : ∫⁻ x, ‖v.1 x‖ₑ ^ 2 * ‖v.1 x‖ₑ ∂Dom.space.vol ≤ NNReal.sqrt C * E * ‖v‖ₑ := by
    refine (lint_mul_le (hvm.enorm.pow_const 2) hvm.enorm).trans ?_
    rw [hA]
    gcongr
    refine le_trans (le_of_eq ?_) hQ
    congr 1
    exact lintegral_congr fun x => by ring
  have b3 : ∫⁻ x, ‖p x‖ₑ * ‖v.1 x‖ₑ ∂Dom.space.vol ≤ 9 * (NNReal.sqrt C * E) * ‖v‖ₑ := by
    refine (lint_mul_le hpm.enorm hvm.enorm).trans ?_
    rw [hA]
    gcongr
    exact hP.trans (by gcongr)
  have hMm : AEStronglyMeasurable (fluxM v p) Dom.space.vol :=
    (((hvm.norm.aemeasurable.pow_const 2).add ((hvm.norm.aemeasurable.pow_const 2).mul hvm.norm.aemeasurable)).add
      (hpm.norm.aemeasurable.mul hvm.norm.aemeasurable)).aestronglyMeasurable
  have hM0 : ∀ x, 0 ≤ fluxM v p x := fun x => by unfold fluxM; positivity
  have hMe : ∀ x, ENNReal.ofReal (fluxM v p x) = ‖v.1 x‖ₑ ^ 2 + ‖v.1 x‖ₑ ^ 2 * ‖v.1 x‖ₑ + ‖p x‖ₑ * ‖v.1 x‖ₑ := fun x => by
    unfold fluxM
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, Real.enorm_eq_ofReal_abs]
  have hv2 : ‖v‖ₑ ^ 2 ≤ (1 + ‖v‖ₑ) * E := by
    calc ‖v‖ₑ ^ 2 = ‖v‖ₑ * (‖v‖ₑ * 1) := by ring
      _ ≤ (1 + ‖v‖ₑ) * ((1 + ‖v‖ₑ) * (1 + G)) := by
          gcongr
          · exact le_add_self
          · exact le_add_self
          · exact le_self_add
  have hint : ∫⁻ x, ENNReal.ofReal (fluxM v p x) ∂Dom.space.vol ≤ (1 + 10 * NNReal.sqrt C) * ((1 + ‖v‖ₑ) * E) := by
    simp only [hMe]
    have m1 : AEMeasurable (fun x => ‖v.1 x‖ₑ ^ 2) Dom.space.vol := hvm.enorm.pow_const 2
    have m2 : AEMeasurable (fun x => ‖v.1 x‖ₑ ^ 2 + ‖v.1 x‖ₑ ^ 2 * ‖v.1 x‖ₑ) Dom.space.vol := m1.add (m1.mul hvm.enorm)
    rw [lintegral_add_left' m2, lintegral_add_left' m1, ← enorm_sq_L2]
    calc _ ≤ (1 + ‖v‖ₑ) * E + NNReal.sqrt C * E * ‖v‖ₑ + 9 * (NNReal.sqrt C * E) * ‖v‖ₑ := by
          gcongr; exact hv2
      _ ≤ (1 + ‖v‖ₑ) * E + NNReal.sqrt C * E * (1 + ‖v‖ₑ) + 9 * (NNReal.sqrt C * E) * (1 + ‖v‖ₑ) := by
          gcongr <;> exact le_add_self
      _ = _ := by ring
  have hfin : (1 + 10 * (NNReal.sqrt C : ℝ≥0∞)) * ((1 + ‖v‖ₑ) * E) ≠ ⊤ := by
    have := hEt.ne
    finiteness
  have hMi : Integrable (fluxM v p) Dom.space.vol := by
    refine ⟨hMm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hM0)]
    exact hint.trans_lt hfin.lt_top
  refine ⟨hMi, ?_⟩
  have h5 := (ofReal_integral_eq_lintegral_ofReal hMi (ae_of_all _ hM0)).le.trans hint
  have h6 := ENNReal.toReal_mono hfin h5
  rw [ENNReal.toReal_ofReal (integral_nonneg hM0)] at h6
  refine h6.trans (le_of_eq ?_)
  have h10 : 10 * (NNReal.sqrt C : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [hE, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hd.ne,
    ENNReal.toReal_add ENNReal.one_ne_top h10, ENNReal.toReal_add ENNReal.one_ne_top enorm_ne_top, ENNReal.toReal_mul]
  simp only [toReal_enorm, ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.toReal_ofNat]
  push_cast
  ring

end NoFeller.Exa
