-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.HeatPart
import Mathlib

@[expose] public section

/-!
# The background minus the cut off datum is a continuous curve in `L²`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

theorem trF_ae (e : Space3) (u : L2Field) : trF e u =ᵐ[volume] fun x => u (x + e) := by
  have hmp : MeasurePreserving (fun x : Space3 => x + e) volume volume := measurePreserving_add_right volume e
  have h1 : ∀ᵐ x : Space3, ∀ i, trF e u x i = u (x + e) i := eventually_all.2 fun i => by
    filter_upwards [compL2_ae i (trF e u), trS_ae e (compL2 i u), hmp.quasiMeasurePreserving.ae (compL2_ae i u)] with x a b c
    rw [← a, compL2_trF, b, c]
  filter_upwards [h1] with x hx
  ext i; exact hx i

theorem continuous_trF (u : L2Field) : Continuous fun e : Space3 => trF e u := by
  refine continuous_iff_continuousAt.2 fun e₀ => tendsto_of_compL2 fun i => ?_
  simp only [compL2_trF]
  refine tendsto_mult (B := 1) (Eventually.of_forall fun e => isSymbol_trSym e) (isSymbol_trSym e₀) (Eventually.of_forall fun ξ => ?_) _
  have hc : Continuous fun e : Space3 => trSym e ξ := by unfold trSym; fun_prop
  exact hc.tendsto e₀

/-- `zoom f τ` is a dilation. -/
theorem zoom_eq (f : E3 → E3) (τ : ℝ) (y : E3) : zoom f τ y = ce (-τ) • f (ce (-τ) • y) := by
  have : Real.exp (τ / 2) = ce (-τ) := by unfold ce; congr 1; ring
  rw [zoom, this]

/-- The increments of the cut off datum as elements of `L²`. -/
noncomputable def shiftA (A : E3 → E3) (e : E3) : L2Field := cl fun x => cutA A (x + e) - cutA A x

theorem Back.shift_memLp (h : Back P U A) (e : E3) : MemLp (fun x => cutA A (x + e) - cutA A x) 2 volume := by
  obtain ⟨K, hK0, hK⟩ := h.cutA_shift
  have hc := h.contDiff_cutA.continuous
  refine (memLp_decay.const_mul (K * (1 + ‖e‖) ^ 2)).of_le (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact hK e x

theorem Back.norm_shiftA_le (h : Back P U A) : ∃ K, 0 ≤ K ∧ ∀ e, ‖shiftA A e‖ ≤ K * (1 + ‖e‖) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := h.cutA_shift
  refine ⟨K * ‖memLp_decay.toLp _‖, by positivity, fun e => ?_⟩
  have h1 : ‖shiftA A e‖ ≤ K * (1 + ‖e‖) ^ 2 * ‖memLp_decay.toLp _‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [cl_ae (h.shift_memLp e), memLp_decay.coeFn_toLp] with x a b
    rw [shiftA, a, b, Real.norm_of_nonneg (by positivity)]; exact hK e x
  exact h1.trans (le_of_eq (by ring))

theorem Back.continuous_shiftA (h : Back P U A) : Continuous (shiftA A) := by
  obtain ⟨K, hK0, hK⟩ := h.cutA_shift
  have hc := h.contDiff_cutA.continuous
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  have hnear : ∀ᶠ e in 𝓝 e₀, ‖e‖ < ‖e₀‖ + 1 := (continuous_norm.tendsto e₀).eventually_lt_const (by linarith)
  refine tendsto_Lp_two_of_dominated (G := fun e x => cutA A (x + e) - cutA A x) (G₀ := fun x => cutA A (x + e₀) - cutA A x)
    (g := fun x => K * (1 + (‖e₀‖ + 1)) ^ 2 * ((1 + ‖x‖) ^ 2)⁻¹) (memLp_decay.const_mul _)
    (Eventually.of_forall fun e => cl_ae (h.shift_memLp e)) (cl_ae (h.shift_memLp e₀)) ?_ ?_ ?_
  · filter_upwards [hnear] with e he
    refine Eventually.of_forall fun x => (hK e x).trans ?_
    gcongr
  · refine Eventually.of_forall fun x => (hK e₀ x).trans ?_
    gcongr; linarith
  · refine Eventually.of_forall fun x => ?_
    exact ((by fun_prop : Continuous fun e => cutA A (x + e) - cutA A x).tendsto e₀)

/-- The integrand of the heat evolution minus the cut off datum. -/
noncomputable def pH (A : E3 → E3) (τ : ℝ) (q : E3 × E3) : E3 := zoom A τ (q.1 - q.2) - zoom (cutA A) τ q.1

/-- The same as an element of `L²` in the first variable. -/
noncomputable def qH (A : E3 → E3) (τ : ℝ) (z : E3) : L2Field :=
  trF (-z) (dl (ce (-τ)) (cl (nearA A))) + dl (ce (-τ)) (shiftA A (-(ce (-τ) • z)))

theorem Back.qH_ae (h : Back P U A) (τ : ℝ) (z : E3) : qH A τ z =ᵐ[volume] fun y => pH A τ (y, z) := by
  set c := ce (-τ) with hc
  have hc0 : 0 < c := ce_pos _
  have hmp : MeasurePreserving (fun x : Space3 => x + -z) volume volume := measurePreserving_add_right volume (-z)
  filter_upwards [Lp.coeFn_add (trF (-z) (dl c (cl (nearA A)))) (dl c (shiftA A (-(c • z)))), trF_ae (-z) (dl c (cl (nearA A))),
    hmp.quasiMeasurePreserving.ae (dil_ae c (cl (nearA A))), hmp.quasiMeasurePreserving.ae (ae_comp_smul hc0.ne' (cl_ae h.memLp_nearA)),
    dil_ae c (shiftA A (-(c • z))), ae_comp_smul hc0.ne' (cl_ae (h.shift_memLp (-(c • z))))] with y a1 a2 a3 a4 a5 a6
  rw [qH, a1, Pi.add_apply, a2, a3, a4, a5, shiftA, a6, pH, zoom_eq, zoom_eq, ← hc]
  simp only
  have e1 : c • (y + -z) = c • (y - z) := by rw [sub_eq_add_neg]
  have e2 : c • y + -(c • z) = c • (y - z) := by rw [smul_sub, sub_eq_add_neg]
  rw [e1, e2, ← nearA_add_cutA A (c • (y - z))]; module

theorem Back.measurable_pH (h : Back P U A) (τ : ℝ) : Measurable (pH A τ) := by
  have h1 := h.measurable_A
  have h2 := h.contDiff_cutA.continuous.measurable
  unfold pH zoom; fun_prop

theorem Back.norm_qH_le (h : Back P U A) (T : ℝ) : ∃ K, 0 ≤ K ∧ ∀ τ, |τ| ≤ T → ∀ z, ‖qH A τ z‖ ≤ K * (1 + ‖z‖) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := h.norm_shiftA_le
  set S := Real.sqrt (Real.exp (T / 2)) with hS
  set Q := Real.exp (T / 2) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  refine ⟨S * ‖cl (nearA A)‖ + S * (K * (1 + Q) ^ 2), by positivity, fun τ hτ z => ?_⟩
  rw [abs_le] at hτ
  have h1 : Real.sqrt |ce (-τ)|⁻¹ ≤ S := by
    refine Real.sqrt_le_sqrt ?_
    rw [abs_of_pos (ce_pos _), ce, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : ce (-τ) ≤ Q := Real.exp_le_exp.2 (by linarith)
  have h3 : ‖ce (-τ) • z‖ ≤ Q * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (ce_pos _).le]; gcongr
  have hz : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
  have n1 : ‖trF (-z) (dl (ce (-τ)) (cl (nearA A)))‖ ≤ S * ‖cl (nearA A)‖ := by
    refine (norm_trF_le _ _).trans ?_
    rw [norm_dil_apply]; gcongr
  have n2 : ‖dl (ce (-τ)) (shiftA A (-(ce (-τ) • z)))‖ ≤ S * (K * (1 + Q) ^ 2) * (1 + ‖z‖) ^ 2 := by
    rw [norm_dil_apply]
    have h4 := hK (-(ce (-τ) • z))
    rw [norm_neg] at h4
    have h5 : 1 + ‖ce (-τ) • z‖ ≤ (1 + Q) * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    calc _ ≤ S * (K * (1 + ‖ce (-τ) • z‖) ^ 2) := by gcongr
      _ ≤ S * (K * ((1 + Q) * (1 + ‖z‖)) ^ 2) := by gcongr
      _ = _ := by ring
  have h6 : 0 ≤ S * ‖cl (nearA A)‖ := by positivity
  calc ‖qH A τ z‖ ≤ S * ‖cl (nearA A)‖ + S * (K * (1 + Q) ^ 2) * (1 + ‖z‖) ^ 2 := (norm_add_le _ _).trans (add_le_add n1 n2)
    _ ≤ _ := by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right h6 hz) le_rfl

theorem Back.continuous_qH (h : Back P U A) (z : E3) : Continuous fun τ => qH A τ z := by
  have hc : Continuous fun τ : ℝ => ce (-τ) := continuous_ce.comp continuous_neg
  refine ((trF (-z)).continuous.comp (continuous_dil hc (fun _ => ce_pos _) continuous_const)).add ?_
  exact continuous_dil hc (fun _ => ce_pos _) (h.continuous_shiftA.comp (hc.smul continuous_const).neg)

theorem enorm_sq_L2 (u : L2Field) : ∫⁻ y, ‖u y‖ₑ ^ 2 = ‖u‖ₑ ^ 2 := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Space3)) (f := (u : Space3 → Space3)) (p := 2) two_ne_zero (Lp.aestronglyMeasurable u)
  have h2 : ‖u‖ₑ = eLpNorm u 2 volume := Lp.enorm_def u
  rw [h2]; simpa using h1.symm

/-- The heat evolution of the datum minus the cut off datum. -/
theorem Back.heat_part (h : Back P U A) : (∀ τ, MemLp (fun y => heatOne (zoom A τ) y - zoom (cutA A) τ y) 2 volume) ∧
    ∀ τ₀, Tendsto (fun τ => eLpNorm (fun y => (heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y)) 2 volume)
      (𝓝 τ₀) (𝓝 0) := by
  have hm := h.measurable_pH
  have hasm : ∀ τ, AEStronglyMeasurable (pH A τ) (volume.prod gam) := fun τ => (hm τ).aestronglyMeasurable
  have hsl : ∀ τ z, ∫⁻ y, ‖pH A τ (y, z)‖ₑ ^ 2 = ‖qH A τ z‖ₑ ^ 2 := fun τ z => by
    rw [← enorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [h.qH_ae τ z] with y hy; rw [hy]
  have hsl2 : ∀ τ τ' z, ∫⁻ y, ‖pH A τ (y, z) - pH A τ' (y, z)‖ₑ ^ 2 = ‖qH A τ z - qH A τ' z‖ₑ ^ 2 := fun τ τ' z => by
    rw [← enorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [h.qH_ae τ z, h.qH_ae τ' z, Lp.coeFn_sub (qH A τ z) (qH A τ' z)] with y a b c; rw [c, Pi.sub_apply, a, b]
  have hfin : ∀ τ, ∫⁻ z, (∫⁻ y, ‖pH A τ (y, z)‖ₑ ^ 2) ∂gam < ⊤ := fun τ => by
    obtain ⟨K, hK0, hK⟩ := h.norm_qH_le |τ|
    refine (lintegral_mono fun z => ?_).trans_lt (lintegral_gam_lt (K ^ 2) 4)
    rw [hsl]
    have h1 := hK τ le_rfl z
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq (by ring)))
  -- integrability in `z` for almost every `y`
  have hint : ∀ τ, ∀ᵐ y : E3, Integrable (fun z => pH A τ (y, z)) gam := fun τ => by
    have hme : AEMeasurable (fun q : E3 × E3 => ‖pH A τ q‖ₑ ^ 2) (volume.prod gam) := (hasm τ).enorm.pow_const 2
    have h1 : ∫⁻ y, ∫⁻ z, ‖pH A τ (y, z)‖ₑ ^ 2 ∂gam < ⊤ := by
      rw [← lintegral_prod _ hme, lintegral_prod_symm _ hme]; exact hfin τ
    filter_upwards [ae_lt_top' hme.lintegral_prod_right' h1.ne, (hasm τ).prodMk_left] with y hy1 hy2
    have h2 : eLpNorm (fun z => pH A τ (y, z)) 2 gam < ⊤ := by
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := gam) (f := fun z => pH A τ (y, z)) (p := 2) two_ne_zero hy2
      have h4 : eLpNorm (fun z => pH A τ (y, z)) 2 gam ^ 2 < ⊤ := by
        have h5 : eLpNorm (fun z => pH A τ (y, z)) 2 gam ^ 2 = ∫⁻ z, ‖pH A τ (y, z)‖ₑ ^ 2 ∂gam := by simpa using h3
        rw [h5]; exact hy1
      by_contra hcon
      rw [not_lt, top_le_iff] at hcon
      rw [hcon] at h4; simp at h4
    exact MemLp.integrable (q := 2) one_le_two h2
  have hform : ∀ τ, (fun y => heatOne (zoom A τ) y - zoom (cutA A) τ y) =ᵐ[volume] fun y => ∫ z, pH A τ (y, z) ∂gam := fun τ => by
    filter_upwards [hint τ] with y hy
    have h1 : (fun z => zoom A τ (y - z)) = fun z => pH A τ (y, z) + zoom (cutA A) τ y := funext fun z => by simp [pH]
    rw [heatOne_eq, h1, integral_add hy (integrable_const _), integral_const]; simp
  have hJ : ∀ {f : E3 → E3}, AEStronglyMeasurable f volume → eLpNorm f 2 volume ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 := fun hf => by
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure E3)) (p := 2) two_ne_zero hf
    simpa using h3
  have hmI : ∀ τ, AEStronglyMeasurable (fun y => ∫ z, pH A τ (y, z) ∂gam) volume := fun τ => (hasm τ).integral_prod_right'
  refine ⟨fun τ => ?_, fun τ₀ => ?_⟩
  · refine (memLp_congr_ae (hform τ)).2 ?_
    change eLpNorm (fun y => ∫ z, pH A τ (y, z) ∂gam) 2 volume < ⊤
    have h1 : eLpNorm (fun y => ∫ z, pH A τ (y, z) ∂gam) 2 volume ^ 2 < ⊤ := by
      rw [hJ (hmI τ)]; exact (lintegral_sq_average_le (hasm τ)).trans_lt (hfin τ)
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at h1; simp at h1
  · -- continuity
    have hb : ∀ τ, eLpNorm (fun y => (heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y)) 2 volume ^ 2 ≤
        ∫⁻ z, (∫⁻ y, ‖pH A τ (y, z) - pH A τ₀ (y, z)‖ₑ ^ 2) ∂gam := fun τ => by
      have h1 : (fun y => (heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y)) =ᵐ[volume]
          fun y => ∫ z, (pH A τ (y, z) - pH A τ₀ (y, z)) ∂gam := by
        filter_upwards [hform τ, hform τ₀, hint τ, hint τ₀] with y a b c d
        rw [a, b, integral_sub c d]
      have h2 : AEStronglyMeasurable (fun q => pH A τ q - pH A τ₀ q) (volume.prod gam) := (hasm τ).sub (hasm τ₀)
      rw [eLpNorm_congr_ae h1, hJ h2.integral_prod_right']
      exact lintegral_sq_average_le (p := fun q => pH A τ q - pH A τ₀ q) h2
    have hlim : Tendsto (fun τ => ∫⁻ z, (∫⁻ y, ‖pH A τ (y, z) - pH A τ₀ (y, z)‖ₑ ^ 2) ∂gam) (𝓝 τ₀) (𝓝 (∫⁻ _ : E3, 0 ∂gam)) := by
      obtain ⟨K, hK0, hK⟩ := h.norm_qH_le (|τ₀| + 1)
      have hnear : ∀ᶠ τ in 𝓝 τ₀, |τ| ≤ |τ₀| + 1 := ((continuous_abs.tendsto τ₀).eventually_lt_const (by linarith)).mono fun _ h => h.le
      refine tendsto_lintegral_filter_of_dominated_convergence (fun z => ENNReal.ofReal ((2 * K) ^ 2 * (1 + ‖z‖) ^ 4)) ?_ ?_ (lintegral_gam_lt _ 4).ne ?_
      · refine Eventually.of_forall fun τ => ?_
        exact Measurable.lintegral_prod_left' (f := fun q : E3 × E3 => ‖pH A τ q - pH A τ₀ q‖ₑ ^ 2) (((hm τ).sub (hm τ₀)).enorm.pow_const 2)
      · filter_upwards [hnear] with τ hτ
        refine Eventually.of_forall fun z => ?_
        rw [hsl2, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        have h1 : ‖qH A τ z - qH A τ₀ z‖ ≤ 2 * K * (1 + ‖z‖) ^ 2 := (norm_sub_le _ _).trans (by linarith [hK τ hτ z, hK τ₀ (by linarith) z])
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq (by ring)))
      · refine Eventually.of_forall fun z => ?_
        simp only [hsl2]
        have h1 : Tendsto (fun τ => ‖qH A τ z - qH A τ₀ z‖ₑ ^ 2) (𝓝 τ₀) (𝓝 (‖qH A τ₀ z - qH A τ₀ z‖ₑ ^ 2)) := by
          have h2 : Continuous fun τ => ‖qH A τ z - qH A τ₀ z‖ₑ ^ 2 :=
            (ENNReal.continuous_pow 2).comp ((h.continuous_qH z).sub continuous_const).enorm
          exact h2.tendsto τ₀
        simpa using h1
    rw [lintegral_zero] at hlim
    have h1 : Tendsto (fun τ => eLpNorm (fun y => (heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y)) 2 volume ^ 2)
        (𝓝 τ₀) (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h1
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun τ => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- The background minus the cut off datum, as a curve in `L²`. -/
noncomputable def wSim (U : ℝ → E3 → E3) (A : E3 → E3) (τ : ℝ) : L2Field := cl fun y => U τ y - zoom (cutA A) τ y

theorem Back.wSim_memLp (h : Back P U A) (τ : ℝ) : MemLp (fun y => U τ y - zoom (cutA A) τ y) 2 volume := by
  have h1 : MemLp (fun y => U τ y - heatOne (zoom A τ) y) 2 volume := by
    have h2 := (h.remainder 0 (by norm_num)).1 τ
    have h3 : (iteratedFDeriv ℝ 0 fun y => U τ y - heatOne (zoom A τ) y) = (continuousMultilinearCurryFin0 ℝ E3 E3).symm ∘ fun y => U τ y - heatOne (zoom A τ) y :=
      iteratedFDeriv_zero_eq_comp
    rw [h3] at h2
    have h4 := (continuousMultilinearCurryFin0 ℝ E3 E3).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h2
    refine h4.congr_norm ?_ (Eventually.of_forall fun y => ?_)
    · refine h4.aestronglyMeasurable.congr (Eventually.of_forall fun y => ?_)
      exact (continuousMultilinearCurryFin0 ℝ E3 E3).apply_symm_apply _
    · congr 1
  refine (h1.add (h.heat_part.1 τ)).congr_norm ?_ ?_
  · have h4 := (h.smooth_slice τ).continuous
    have h5 := h.contDiff_cutA.continuous
    exact (by unfold zoom; fun_prop : Continuous fun y => U τ y - zoom (cutA A) τ y).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    simp only [Pi.add_apply]; congr 1; abel

theorem Back.continuous_wSim (h : Back P U A) : Continuous (wSim U A) := by
  refine continuous_iff_continuousAt.2 fun τ₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (h.remainder 0 (by norm_num)).2 τ₀
  have h2 := h1.add (h.heat_part.2 τ₀)
  rw [add_zero] at h2
  have h3 : ∀ τ, ‖wSim U A τ - wSim U A τ₀‖ₑ ≤ eLpNorm (fun y => iteratedFDeriv ℝ 0 (fun z => U τ z - heatOne (zoom A τ) z) y
        - iteratedFDeriv ℝ 0 (fun z => U τ₀ z - heatOne (zoom A τ₀) z) y) 2 volume +
      eLpNorm (fun y => (heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y)) 2 volume := by
    intro τ
    have m1 := (h.remainder 0 (by norm_num)).1
    have m2 := h.heat_part.1
    rw [Lp.enorm_def]
    have e0 : ∀ (F : E3 → E3) y, iteratedFDeriv ℝ 0 F y = (continuousMultilinearCurryFin0 ℝ E3 E3).symm (F y) := fun F y => congrFun iteratedFDeriv_zero_eq_comp y
    set L := (continuousMultilinearCurryFin0 ℝ E3 E3).symm with hL
    have e2 : eLpNorm (fun y => (heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y)) 2 volume =
        eLpNorm (fun y => L ((heatOne (zoom A τ) y - zoom (cutA A) τ y) - (heatOne (zoom A τ₀) y - zoom (cutA A) τ₀ y))) 2 volume :=
      eLpNorm_congr_norm_ae ((m2 τ).sub (m2 τ₀)).aestronglyMeasurable (L.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable ((m2 τ).sub (m2 τ₀)).aestronglyMeasurable)
        (Eventually.of_forall fun y => (L.norm_map _).symm)
    rw [e2]
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le (by norm_num))
    refine (eLpNorm_congr_norm_ae ?_ ?_ ?_)
    · exact Lp.aestronglyMeasurable _
    · exact ((m1 τ).sub (m1 τ₀)).aestronglyMeasurable.add (L.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable ((m2 τ).sub (m2 τ₀)).aestronglyMeasurable)
    · filter_upwards [Lp.coeFn_sub (wSim U A τ) (wSim U A τ₀), cl_ae (h.wSim_memLp τ), cl_ae (h.wSim_memLp τ₀)] with y a b c
      rw [a, Pi.sub_apply, wSim, wSim, b, c]
      simp only [Pi.add_apply, e0]
      rw [← map_sub, ← map_add, L.norm_map]
      congr 1; abel
  have h4 : Tendsto (fun τ => ‖wSim U A τ - wSim U A τ₀‖ₑ) (𝓝 τ₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h3
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] using h5

end NoFeller.Spectral
