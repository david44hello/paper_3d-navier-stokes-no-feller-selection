-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Static
public import NoFeller.Spectral.ModeReg
import Mathlib

@[expose] public section

/-!
# The weight in physical variables and the derivative of the weighted energy
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The factor `1/(R √t)`. -/
noncomputable def lamT (R t : ℝ) : ℝ := ce (Real.log t) / R

theorem ce_log_sq {t : ℝ} (ht : 0 < t) : ce (Real.log t) ^ 2 = t⁻¹ := by
  rw [ce_log ht, inv_pow, Real.sq_sqrt ht.le]

theorem lamT_pos {R t : ℝ} (hR : 0 < R) : 0 < lamT R t := div_pos (ce_pos _) hR

theorem lamT_sq {R t : ℝ} (ht : 0 < t) : lamT R t ^ 2 = (t * R ^ 2)⁻¹ := by
  rw [lamT, div_pow, ce_log_sq ht, mul_inv, div_eq_mul_inv]

/-- The weight in physical variables. -/
noncomputable def MT (N R t : ℝ) (x : E3) : ℝ := muW N (lamT R t • x)

/-- Its time derivative. -/
noncomputable def MT' (N R t : ℝ) (x : E3) : ℝ := -(t⁻¹ * (phW' N (qq (lamT R t • x)) * qq (lamT R t • x)))

theorem qq_smul (c : ℝ) (x : E3) : qq (c • x) = c ^ 2 * qq x := by
  unfold qq; simp only [PiLp.smul_apply, smul_eq_mul]; ring

theorem hasDerivAt_MT (N : ℝ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (x : E3) : HasDerivAt (fun t => MT N R t x) (MT' N R t x) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t * R ^ 2)⁻¹ * qq x) (-(1 * R ^ 2) / (t * R ^ 2) ^ 2 * qq x) t :=
    (((hasDerivAt_id t).mul_const (R ^ 2)).inv (mul_ne_zero ht.ne' (pow_ne_zero 2 hR.ne'))).mul_const (qq x)
  have hq : 0 ≤ (t * R ^ 2)⁻¹ * qq x := by have := qq_nonneg x; positivity
  have h2 := (hasDerivAt_phW N hq).comp t h1
  have e1 : ∀ s, 0 < s → MT N R s x = phW N ((s * R ^ 2)⁻¹ * qq x) := fun s hs => by rw [MT, muW, qq_smul, lamT_sq hs]
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [MT', qq_smul, lamT_sq ht]; field_simp
  · filter_upwards [lt_mem_nhds ht] with s hs; exact e1 s hs

theorem phW'_mul_le {N : ℝ} (hN : 0 ≤ N) {q : ℝ} (hq : 0 ≤ q) : phW' N q * q ≤ N * Real.exp N := by
  have h1 := phW_le N hN hq
  have h0 : 0 < phW N q := Real.exp_pos _
  have h2 : ((1 + q) ^ 2)⁻¹ * q ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
  calc phW' N q * q = phW N q * N * (((1 + q) ^ 2)⁻¹ * q) := by unfold phW'; ring
    _ ≤ Real.exp N * N * 1 := by gcongr
    _ = _ := by ring

theorem phW'_mul_nonneg {N : ℝ} (hN : 0 ≤ N) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ phW' N q * q := by
  have h0 : 0 < phW N q := Real.exp_pos _
  unfold phW'; positivity

theorem abs_MT'_le {N R t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) (x : E3) : |MT' N R t x| ≤ t⁻¹ * (N * Real.exp N) := by
  have h1 := phW'_mul_le hN (qq_nonneg (lamT R t • x))
  have h2 := phW'_mul_nonneg hN (qq_nonneg (lamT R t • x))
  rw [MT', abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

section Weight
variable {N R : ℝ} (hN : 0 ≤ N) (hR : 0 < R)
include hN

theorem MT_ge (t : ℝ) (x : E3) : 1 ≤ MT N R t x := phW_ge N hN (qq_nonneg _)

theorem MT_bdd (t : ℝ) : IsBddMeas (MT N R t) (Real.exp N) :=
  ⟨((contDiff_muW N).continuous.comp (continuous_const_smul _)).measurable, fun x => by
    rw [abs_of_nonneg (zero_le_one.trans (MT_ge hN t x))]; exact phW_le N hN (qq_nonneg _)⟩

omit hN in
theorem contDiff_MT (t : ℝ) : ContDiff ℝ ∞ (MT N R t) := (contDiff_muW N).comp (contDiff_const_smul _)

omit hN in
theorem pd_MT (t : ℝ) (k : Fin 3) (x : E3) : partialDerivScalar k (MT N R t) x = lamT R t * partialDerivScalar k (muW N) (lamT R t • x) := by
  have := pdw_scale (contDiff_muW N) (lamT R t) 1 [k] x
  simp only [pdw, List.length_singleton, pow_one, one_mul] at this
  exact this

omit hN in
theorem pd2_MT (t : ℝ) (k : Fin 3) (x : E3) :
    partialDerivScalar k (partialDerivScalar k (MT N R t)) x = lamT R t ^ 2 * partialDerivScalar k (partialDerivScalar k (muW N)) (lamT R t • x) := by
  have := pdw_scale (contDiff_muW N) (lamT R t) 1 [k, k] x
  simp only [pdw, List.length_cons, List.length_nil, one_mul] at this
  exact this

include hR in
theorem MT₁_bdd (t : ℝ) (k : Fin 3) : IsBddMeas (partialDerivScalar k (MT N R t)) (lamT R t * (N * Real.exp N)) :=
  ⟨(contDiff_pdS (contDiff_MT t) k).continuous.measurable, fun x => by
    rw [pd_MT, abs_mul, abs_of_pos (lamT_pos hR)]; exact mul_le_mul_of_nonneg_left (abs_pd_muW_le hN k _) (lamT_pos hR).le⟩

theorem MT₂_bdd (t : ℝ) (k : Fin 3) : IsBddMeas (partialDerivScalar k (partialDerivScalar k (MT N R t))) (lamT R t ^ 2 * ((N ^ 2 + 4 * N) * Real.exp N)) :=
  ⟨(contDiff_pdS (contDiff_pdS (contDiff_MT t) k) k).continuous.measurable, fun x => by
    rw [pd2_MT, abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (abs_pd2_muW_le hN k _) (sq_nonneg _)⟩

theorem MT'_bdd {t : ℝ} (ht : 0 < t) : IsBddMeas (MT' N R t) (t⁻¹ * (N * Real.exp N)) := by
  refine ⟨?_, abs_MT'_le hN ht⟩
  have h1 : Measurable qq := contDiff_qq.continuous.measurable
  have h2 : Measurable (phW N) := by unfold phW; fun_prop
  unfold MT' phW'; fun_prop

include hR in
/-- The weighted fields are differentiable in time. -/
theorem hasDerivAt_MT_mul {z : ℝ → L2Scalar} {z' : L2Scalar} {t : ℝ} (ht : 0 < t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t => mulB (MT N R t) (z t)) (mulB (MT' N R t) (z t) + mulB (MT N R t) z') t := by
  rw [hasDerivAt_iff_tendsto_slope]
  set B := (t / 2)⁻¹ * (N * Real.exp N) with hB
  have hB0 : 0 ≤ B := by positivity
  have hnear : ∀ᶠ s in 𝓝[≠] t, t / 2 < s := (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
  -- the difference quotients of the weight
  set Q : ℝ → E3 → ℝ := fun s x => (s - t)⁻¹ * (MT N R s x - MT N R t x) with hQ
  have hQb : ∀ s, t / 2 < s → IsBddMeas (Q s) B := fun s hs => by
    refine ⟨((MT_bdd hN s).measurable.sub (MT_bdd hN t).measurable).const_mul _, fun x => ?_⟩
    have h1 := (convex_Ioi (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => MT N R r x) (f' := fun r => MT' N R r x) (C := B)
      (fun r hr => (hasDerivAt_MT N hR ((half_pos ht).trans hr) x).hasDerivWithinAt)
      (fun r hr => (abs_MT'_le hN ((half_pos ht).trans hr) x).trans (by
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos ht) (le_of_lt hr)) (by positivity)))
      (show t ∈ Ioi (t / 2) by simp [ht]) (show s ∈ Ioi (t / 2) from hs)
    simp only [Real.norm_eq_abs] at h1
    simp only [hQ]
    rw [abs_mul, abs_inv]
    rcases eq_or_ne s t with rfl | hst
    · simp [hB0]
    · rw [inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst)), mul_comm]; exact h1
  have hQm : ∀ s, t / 2 < s → ∀ f, mulB (Q s) f = (s - t)⁻¹ • (mulB (MT N R s) f - mulB (MT N R t) f) := fun s hs f => by
    refine Lp.ext ?_
    filter_upwards [mulB_ae (hQb s hs) f, Lp.coeFn_smul (s - t)⁻¹ (mulB (MT N R s) f - mulB (MT N R t) f), Lp.coeFn_sub (mulB (MT N R s) f) (mulB (MT N R t) f),
      mulB_ae (MT_bdd hN s) f, mulB_ae (MT_bdd hN t) f] with x a b c d e
    rw [a, b, Pi.smul_apply, c, Pi.sub_apply, d, e, smul_eq_mul]; ring
  have hzt : Tendsto z (𝓝[≠] t) (𝓝 (z t)) := hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun s => mulB (Q s) (z s)) (𝓝[≠] t) (𝓝 (mulB (MT' N R t) (z t))) := by
    refine tendsto_clm_apply_of_bdd (A := fun s => mulB (Q s)) (v₀ := z t) (M := B) (hnear.mono fun s hs => norm_mulB_le (hQb s hs)) ?_ hzt
    refine tendsto_Lp_two_of_dominated (G := fun s x => Q s x * z t x) (G₀ := fun x => MT' N R t x * z t x) (g := fun x => (B + t⁻¹ * (N * Real.exp N)) * ‖z t x‖)
      ((Lp.memLp (z t)).norm.const_mul _) (hnear.mono fun s hs => mulB_ae (hQb s hs) _) (mulB_ae (MT'_bdd hN ht) _)
      (hnear.mono fun s hs => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]; refine mul_le_mul_of_nonneg_right (((hQb s hs).bound x).trans ?_) (norm_nonneg _)
      have : 0 ≤ t⁻¹ * (N * Real.exp N) := by positivity
      linarith
    · rw [norm_mul]; refine mul_le_mul_of_nonneg_right ((abs_MT'_le hN ht x).trans ?_) (norm_nonneg _); linarith
    · refine Tendsto.mul_const _ ?_
      refine (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_MT N hR ht x)).congr fun s => ?_
      rw [slope_def_field, hQ, div_eq_inv_mul]
  have t2 : Tendsto (fun s => mulB (MT N R t) (slope z t s)) (𝓝[≠] t) (𝓝 (mulB (MT N R t) z')) :=
    ((mulB (MT N R t)).continuous.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 hz)
  refine (t1.add t2).congr' ?_
  filter_upwards [hnear] with s hs
  rw [hQm s hs, slope_def_module, slope_def_module, map_smul, map_sub, ← smul_add]
  congr 1; abel

/-- The weighted energy. -/
noncomputable def PhiT (N R : ℝ) (z : ℝ → L2Field) (t : ℝ) : ℝ := ∑ i, inner ℝ (mulB (MT N R t) (compL2 i (z t))) (compL2 i (z t))

include hR in
theorem hasDerivAt_PhiT {z : ℝ → L2Field} {z' : Fin 3 → L2Scalar} {t : ℝ} (ht : 0 < t) (hz : ∀ i, HasDerivAt (fun t => compL2 i (z t)) (z' i) t) :
    HasDerivAt (PhiT N R z) (∑ i, inner ℝ (mulB (MT' N R t) (compL2 i (z t))) (compL2 i (z t)) + 2 * ∑ i, inner ℝ (mulB (MT N R t) (compL2 i (z t))) (z' i)) t := by
  have h1 : ∀ i, HasDerivAt (fun t => inner ℝ (mulB (MT N R t) (compL2 i (z t))) (compL2 i (z t)))
      (inner ℝ (mulB (MT' N R t) (compL2 i (z t))) (compL2 i (z t)) + 2 * inner ℝ (mulB (MT N R t) (compL2 i (z t))) (z' i)) t := fun i => by
    refine ((hasDerivAt_MT_mul hN hR ht (hz i)).inner ℝ (hz i)).congr_deriv ?_
    rw [inner_add_left, inner_mulB (MT_bdd hN t) (z' i), real_inner_comm (z' i)]
    ring
  refine (HasDerivAt.fun_sum fun i _ => h1 i).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem norm_sq_le_PhiT (z : ℝ → L2Field) (t : ℝ) : ∑ i, ‖compL2 i (z t)‖ ^ 2 ≤ PhiT N R z t := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  filter_upwards [mulB_ae (MT_bdd (R := R) hN t) (compL2 i (z t))] with x hx
  rw [hx, inner_real_mul, inner_real_mul]
  nlinarith [MT_ge (R := R) hN t x, mul_self_nonneg (compL2 i (z t) x)]

include hR in
theorem continuousOn_PhiT {z : ℝ → L2Field} {a b : ℝ} (ha : 0 < a) (hz : ContinuousOn z (Icc a b)) : ContinuousOn (PhiT N R z) (Icc a b) := by
  unfold PhiT
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hzi : ContinuousOn (fun t => compL2 i (z t)) (Icc a b) := (compL2 i).continuous.comp_continuousOn hz
  refine ContinuousOn.inner ?_ hzi
  intro t ht
  have ht0 : 0 < t := ha.trans_le ht.1
  refine tendsto_clm_apply_of_bdd (A := fun t => mulB (MT N R t)) (v₀ := compL2 i (z t)) (M := Real.exp N) (Eventually.of_forall fun s => norm_mulB_le (MT_bdd hN s)) ?_ (hzi t ht)
  refine tendsto_Lp_two_of_dominated (G := fun s x => MT N R s x * compL2 i (z t) x) (G₀ := fun x => MT N R t x * compL2 i (z t) x) (g := fun x => Real.exp N * ‖compL2 i (z t) x‖)
    ((Lp.memLp _).norm.const_mul _) (Eventually.of_forall fun s => mulB_ae (MT_bdd hN s) _) (mulB_ae (MT_bdd hN t) _)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((MT_bdd hN s).bound x) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((MT_bdd hN t).bound x) (norm_nonneg _)
  · exact ((hasDerivAt_MT N hR ht0 x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const _

end Weight

end NoFeller.Spectral
