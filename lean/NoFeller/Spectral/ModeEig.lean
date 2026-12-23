-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.NearEvo
public import NoFeller.Spectral.PerMoll
public import NoFeller.Spectral.Unique
public import NoFeller.Spectral.Concrete
import Mathlib

@[expose] public section

/-!
# A square integrable mode gives an eigenvector of the period map
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology

/-- The pairing with a fixed tensor as a continuous linear map. -/
noncomputable def pTL (q : Ten) : Ten →L[ℝ] ℝ := ∑ j, ∑ k, (innerSL ℝ (q j k)).comp (cmp j k)

theorem pTL_apply (q g : Ten) : pTL q g = pT g q := by
  unfold pTL pT
  simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => real_inner_comm _ _

/-- The pairing with a test. -/
noncomputable def prL (g : L2Field) : EnergySpace →L[ℝ] ℝ := (innerSL ℝ g).comp SolenoidalSubmodule.subtypeL

theorem prL_apply (g : L2Field) (u : EnergySpace) : prL g u = inner ℝ u.1 g := (real_inner_comm _ _ : inner ℝ g u.1 = inner ℝ u.1 g)

/-- The periodic mode as a curve in the energy space, tested with products. -/
structure ModeE (P σ : ℝ) (U : ℝ → E3 → E3) (b : ℝ → EnergySpace) : Prop where
  per : ∀ τ, b (τ + P) = b τ
  li : LocallyIntegrable b
  eq : ∀ φ, IsSmoothCompactSolenoidal φ → ∀ θ θ' : ℝ → ℝ, ContDiff ℝ ∞ θ → (∀ τ, HasDerivAt θ (θ' τ) τ) → (∀ τ, θ (τ + P) = θ τ) →
    ∫ τ in (0 : ℝ)..P, θ' τ • prL (cl φ) (b τ) =
      ∫ τ in (0 : ℝ)..P, θ τ • (σ * prL (cl φ) (b τ) - (prL (cl (Ladj φ)) (b τ) + pTL (Dt φ) (coef U τ (b τ))))
  ne : ¬ ∀ᵐ τ, τ ∈ Ioo 0 P → b τ = 0

section Moll
variable {P σ : ℝ} {U : ℝ → E3 → E3} {C : ℝ} {b : ℝ → EnergySpace}

theorem locallyIntegrable_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {g : ℝ → E} (hg : LocallyIntegrable g) : LocallyIntegrable fun r => L (g r) := fun x => by
  obtain ⟨s, hs, h⟩ := hg x
  exact ⟨s, hs, L.integrable_comp h⟩

theorem locallyIntegrable_op {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} (hA : Continuous A) {a : ℝ} (ha : ∀ r, ‖A r‖ ≤ a) {g : ℝ → E} (hg : LocallyIntegrable g) :
    LocallyIntegrable fun r => A r (g r) := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have h1 := hg.integrableOn_isCompact hK
  refine Integrable.mono' (h1.norm.const_mul a) ?_ (Eventually.of_forall fun r => (A r).le_of_opNorm_le (ha r) _)
  exact (ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).aestronglyMeasurable_comp₂ h1.aestronglyMeasurable hA.aestronglyMeasurable

/-- The mollified pairing has the derivative that the equation gives. -/
theorem ModeE.hasDerivAt_pair (hP : 0 < P) (hU : Bg U C) (hUP : ∀ τ, U (τ + P) = U τ) (hb : ModeE P σ U b) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ x, P / 4 ≤ |x| → ρ x = 0) (h0' : ∀ x, P / 4 ≤ |x| → deriv ρ x = 0) {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) (t : ℝ) :
    HasDerivAt (fun t => prL (cl φ) (moll ρ b t))
      (prL (cl (Ladj φ)) (moll ρ b t) + pTL (Dt φ) (moll ρ (fun r => coef U r (b r)) t) - σ * prL (cl φ) (moll ρ b t)) t := by
  have hA := hU.good
  have hG : LocallyIntegrable fun r => coef U r (b r) := locallyIntegrable_op hA.cont hA.bound hb.li
  have hm := locallyIntegrable_clm (prL (cl φ)) hb.li
  have hm' := locallyIntegrable_clm (prL (cl (Ladj φ))) hb.li
  have hn := locallyIntegrable_clm (pTL (Dt φ)) hG
  have hρc := hρ.continuous
  have e1 : (fun t => prL (cl φ) (moll ρ b t)) = moll ρ fun r => prL (cl φ) (b r) := funext fun t => clm_moll _ hρc hc hb.li t
  rw [e1]
  convert hasDerivAt_moll hρ hc hm t using 1
  have e2 : prL (cl (Ladj φ)) (moll ρ b t) + pTL (Dt φ) (moll ρ (fun r => coef U r (b r)) t) - σ * prL (cl φ) (moll ρ b t) =
      moll ρ (fun r => (prL (cl (Ladj φ)) (b r) + pTL (Dt φ) (coef U r (b r))) - σ * prL (cl φ) (b r)) t := by
    rw [clm_moll _ hρc hc hb.li, clm_moll _ hρc hc hG, clm_moll _ hρc hc hb.li]
    unfold moll
    have i1 := integrable_moll hρc hc hm t
    have i2 := integrable_moll hρc hc hm' t
    have i3 := integrable_moll hρc hc hn t
    have i4 : Integrable fun s => ρ s • prL (cl (Ladj φ)) (b (t - s)) + ρ s • pTL (Dt φ) (coef U (t - s) (b (t - s))) := i2.add i3
    have i5 : Integrable fun s => σ * ρ s • prL (cl φ) (b (t - s)) := i1.const_mul σ
    have j1 := integral_add i2 i3
    have j2 := integral_sub i4 i5
    have j3 := integral_const_mul (μ := (volume : Measure ℝ)) σ fun s => ρ s • prL (cl φ) (b (t - s))
    rw [← j1, ← j3, ← j2]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [smul_eq_mul]; ring)
  rw [e2]
  have hper1 : ∀ r, prL (cl φ) (b (r + P)) = prL (cl φ) (b r) := fun r => by rw [hb.per]
  have hper2 : ∀ r, (prL (cl (Ladj φ)) (b (r + P)) + pTL (Dt φ) (coef U (r + P) (b (r + P)))) - σ * prL (cl φ) (b (r + P)) =
      (prL (cl (Ladj φ)) (b r) + pTL (Dt φ) (coef U r (b r))) - σ * prL (cl φ) (b r) := fun r => by
    have : coef U (r + P) = coef U r := by unfold coef; rw [hUP]
    rw [hb.per, this]
  rw [moll_eq hP h0 hper2 t, moll_eq hP h0' hper1 t]
  have h3 := hb.eq φ hφ (fun r => perExt P ρ (t - r)) (fun r => -perExt P (deriv ρ) (t - r))
    ((contDiff_perExt hP hρ h0).comp (contDiff_const.sub contDiff_id)) (fun r => by
      have h4 := HasDerivAt.comp r (hasDerivAt_perExt hP hρ h0 h0' (t - r)) ((hasDerivAt_id r).const_sub t)
      rw [mul_neg_one] at h4; exact h4) (fun r => by
      rw [← perExt_periodic hP ρ (t - (r + P))]; congr 1; ring)
  have h5 : ∫ r in (0 : ℝ)..P, perExt P (deriv ρ) (t - r) • prL (cl φ) (b r) = -∫ r in (0 : ℝ)..P, -perExt P (deriv ρ) (t - r) • prL (cl φ) (b r) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ => by simp only [neg_smul, neg_neg]
  rw [h5, h3, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun r _ => by simp only [smul_eq_mul]; ring

/-- The mollified mode with its growth factor solves the weak equation. -/
theorem ModeE.weakF (hP : 0 < P) (hU : Bg U C) (hUP : ∀ τ, U (τ + P) = U τ) (hb : ModeE P σ U b) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (h0 : ∀ x, P / 4 ≤ |x| → ρ x = 0) (h0' : ∀ x, P / 4 ≤ |x| → deriv ρ x = 0) (s T : ℝ) :
    WeakF (fun t => Real.exp (σ * t) • moll ρ (fun r => coef U r (b r)) t) s T fun t => Real.exp (σ * t) • moll ρ b t := by
  have hA := hU.good
  have hG : LocallyIntegrable fun r => coef U r (b r) := locallyIntegrable_op hA.cont hA.bound hb.li
  have hRc := continuous_moll hρ.continuous hc hb.li
  have hQc := continuous_moll hρ.continuous hc hG
  have hec : Continuous fun t : ℝ => Real.exp (σ * t) := by fun_prop
  refine ⟨(hec.smul hRc).continuousOn, fun φ hφ t _ => ?_⟩
  have hd : ∀ r, HasDerivAt (fun r => Real.exp (σ * r) * prL (cl φ) (moll ρ b r))
      (Real.exp (σ * r) * (prL (cl (Ladj φ)) (moll ρ b r) + pTL (Dt φ) (moll ρ (fun r => coef U r (b r)) r))) r := fun r => by
    have h1 := hb.hasDerivAt_pair hP hU hUP hρ hc h0 h0' hφ r
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (σ * r)) (Real.exp (σ * r) * (σ * 1)) r := ((hasDerivAt_id r).const_mul σ).exp
    convert h2.mul h1 using 1
    ring
  have hcont : Continuous fun r => Real.exp (σ * r) * (prL (cl (Ladj φ)) (moll ρ b r) + pTL (Dt φ) (moll ρ (fun r => coef U r (b r)) r)) :=
    hec.mul (((prL _).continuous.comp hRc).add ((pTL _).continuous.comp hQc))
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (fun r _ => hd r) (hcont.intervalIntegrable _ _)
  have e1 : ∀ r (g : L2Field), inner ℝ (Real.exp (σ * r) • moll ρ b r : EnergySpace).1 g = Real.exp (σ * r) * prL g (moll ρ b r) := fun r g => by
    rw [← prL_apply, map_smul, smul_eq_mul]
  have e2 : ∀ r, pT (Real.exp (σ * r) • moll ρ (fun r => coef U r (b r)) r) (Dt φ) =
      Real.exp (σ * r) * pTL (Dt φ) (moll ρ (fun r => coef U r (b r)) r) := fun r => by
    rw [← pTL_apply, map_smul, smul_eq_mul]
  simp only [e1, e2, ← mul_add]
  rw [h3]; ring

/-- The mollified mode is close to the evolution of its initial value. -/
theorem ModeE.near (hP : 0 < P) (hU : Bg U C) (hUP : ∀ τ, U (τ + P) = U τ) (hb : ModeE P σ U b) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {d : ℝ} (hd : d ≤ P / 4) (h0 : ∀ x, d ≤ |x| → ρ x = 0) (h0' : ∀ x, d ≤ |x| → deriv ρ x = 0) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1)
    {s T w : ℝ} (hsT : s ≤ T) (hw : ∀ t ∈ Icc s T, ∀ q, |q| < d → ‖coef U (t - q) - coef U t‖ ≤ w) (hw0 : 0 ≤ w) :
    ∫ t in Ioo s T, ‖Real.exp (σ * t) • moll ρ b t - freeSys.evo (coef U) s t (Real.exp (σ * s) • moll ρ b s)‖ ≤
      Real.exp (vRate (freeSys.C * (2 * C)) * (T - s)) * ((2 * C)⁻¹ * (Real.exp (|σ| * (|s| + |T|)) * w * ∫ t in Icc (s - P) (T + P), ‖b t‖)) := by
  have hA := hU.good
  have hG : LocallyIntegrable fun r => coef U r (b r) := locallyIntegrable_op hA.cont hA.bound hb.li
  have hc : HasCompactSupport ρ := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) d) fun x hx => h0 x (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hx; exact hx.le)
  have hρc := hρ.continuous
  have hRc := continuous_moll hρc hc hb.li
  have hQc := continuous_moll hρc hc hG
  have hec : Continuous fun t : ℝ => Real.exp (σ * t) := by fun_prop
  have hGc : Continuous fun t => Real.exp (σ * t) • moll ρ (fun r => coef U r (b r)) t := hec.smul hQc
  have hfc : Continuous fun t => Real.exp (σ * t) • moll ρ b t := hec.smul hRc
  have hm := weak_mild hsT (hb.weakF hP hU hUP hρ hc (fun x hx => h0 x (hd.trans hx)) (fun x hx => h0' x (hd.trans hx)) s T) hGc.continuousOn
  set E : ℝ → Ten := fun t => Real.exp (σ * t) • moll ρ (fun r => coef U r (b r)) t - coef U t (Real.exp (σ * t) • moll ρ b t) with hE
  have hEc : Continuous E := hGc.sub (hA.cont.clm_apply hfc)
  have hm' : freeSys.Mild (fun r => coef U r (Real.exp (σ * r) • moll ρ b r) + E r) s T fun t => Real.exp (σ * t) • moll ρ b t :=
    hm.congr (fun _ _ => rfl) (fun r _ => by rw [hE]; simp only [add_sub_cancel]) hsT
  refine (hA.near_evo hsT hEc.continuousOn hm').trans ?_
  have hC := hU.pos
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
  have hn : LocallyIntegrable fun r => ‖b r‖ := fun x => (hb.li x).norm
  have h1 : ∀ t ∈ Icc s T, ‖E t‖ ≤ Real.exp (|σ| * (|s| + |T|)) * w * moll ρ (fun r => ‖b r‖) t := fun t ht => by
    have e1 : E t = Real.exp (σ * t) • ∫ q, ρ q • ((coef U (t - q) - coef U t) (b (t - q))) := by
      rw [hE]; simp only
      rw [map_smul, ← smul_sub, clm_moll _ hρc hc hb.li]
      congr 1
      have i1 := integrable_moll hρc hc hG t
      have i2 := integrable_moll hρc hc (locallyIntegrable_clm (coef U t) hb.li) t
      unfold moll
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun q => by simp only [sub_apply, smul_sub])
    have h2 : ‖∫ q, ρ q • ((coef U (t - q) - coef U t) (b (t - q)))‖ ≤ ∫ q, w * (ρ q • ‖b (t - q)‖) := by
      refine norm_integral_le_of_norm_le ((integrable_moll hρc hc hn t).const_mul w) (Eventually.of_forall fun q => ?_)
      by_cases hq : d ≤ |q|
      · rw [h0 q hq]; simp
      · rw [norm_smul, Real.norm_of_nonneg (hρ0 q), smul_eq_mul]
        have := (coef U (t - q) - coef U t).le_of_opNorm_le (hw t ht q (not_le.1 hq)) (b (t - q))
        calc _ ≤ ρ q * (w * ‖b (t - q)‖) := mul_le_mul_of_nonneg_left this (hρ0 q)
          _ = _ := by ring
    rw [integral_const_mul] at h2
    have h3 : Real.exp (σ * t) ≤ Real.exp (|σ| * (|s| + |T|)) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
      · have := neg_abs_le s; have := abs_nonneg T; linarith [ht.1]
      · have := le_abs_self T; have := abs_nonneg s; linarith [ht.2]
    rw [e1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul h3 h2 (norm_nonneg _) (Real.exp_pos _).le
  have hMc := continuous_moll hρc hc hn
  have h4 := integral_moll_le hρc hρ0 hρ1 h0 hn (fun _ => norm_nonneg _) s T
  have hdP : Icc (s - d) (T + d) ⊆ Icc (s - P) (T + P) := Icc_subset_Icc (by linarith) (by linarith)
  have h5 : ∫ t in Icc (s - d) (T + d), ‖b t‖ ≤ ∫ t in Icc (s - P) (T + P), ‖b t‖ :=
    setIntegral_mono_set (hn.integrableOn_isCompact isCompact_Icc) (Eventually.of_forall fun _ => norm_nonneg _) hdP.eventuallyLE
  calc ∫ t in Ioo s T, ‖E t‖ ≤ ∫ t in Ioo s T, Real.exp (|σ| * (|s| + |T|)) * w * moll ρ (fun r => ‖b r‖) t :=
        setIntegral_mono_on (hEc.norm.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((hMc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _) measurableSet_Ioo fun t ht => h1 t (Ioo_subset_Icc_self ht)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)

/-- For almost every base time the mode follows the evolution. -/
theorem ModeE.ae_evo (hP : 0 < P) (hU : Bg U C) (hUP : ∀ τ, U (τ + P) = U τ) (hb : ModeE P σ U b) :
    ∀ᵐ s, ∀ T, s ≤ T → ∀ᵐ t ∂(volume.restrict (Ioo s T)),
      Real.exp (σ * t) • b t = freeSys.evo (coef U) s t (Real.exp (σ * s) • b s) := by
  have hA := hU.good
  have hC := hU.pos
  -- the mollifiers
  set d : ℕ → ℝ := fun n => P / 4 * (1 / ((n : ℝ) + 1)) with hd
  have hdpos : ∀ n, 0 < d n := fun n => by positivity
  have hdle : ∀ n, d n ≤ P / 4 := fun n => by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (P / 4)
    rwa [mul_zero] at this
  let β : ℕ → ContDiffBump (0 : ℝ) := fun n => ⟨d n / 2, d n, by have := hdpos n; linarith, by have := hdpos n; linarith⟩
  set ρ : ℕ → ℝ → ℝ := fun n => (β n).normed volume with hρd
  have hρ : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (β n).contDiff_normed
  have hρ0 : ∀ n x, 0 ≤ ρ n x := fun n x => (β n).nonneg_normed x
  have hρ1 : ∀ n, ∫ x, ρ n x = 1 := fun n => (β n).integral_normed
  have hts : ∀ n, tsupport (ρ n) = Metric.closedBall (0 : ℝ) (d n) := fun n => (β n).tsupport_normed_eq
  have h0 : ∀ n x, d n ≤ |x| → ρ n x = 0 := fun n x hx => by
    have h1 : x ∉ Function.support (ρ n) := by
      rw [(β n).support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt, Real.norm_eq_abs]; exact hx
    exact Function.notMem_support.1 h1
  have h0' : ∀ n x, d n ≤ |x| → deriv (ρ n) x = 0 := fun n x hx => by
    -- the point is a minimum
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [h0 n x hx]; exact hρ0 n y
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure ℝ)) (φ := β) (l := atTop) (K := 2) hdlim
    (Eventually.of_forall fun n => by change d n ≤ 2 * (d n / 2); linarith) hb.li
  have hae' : ∀ᵐ t, Tendsto (fun n => moll (ρ n) b t) atTop (𝓝 (b t)) := hae
  filter_upwards [hae'] with s hs T hsT
  -- the distance tends to zero
  set K := Real.exp (vRate (freeSys.C * (2 * C)) * (T - s)) with hK
  set Λ := ∫ t in Icc (s - P) (T + P), ‖b t‖ with hΛ
  have hΛ0 : 0 ≤ Λ := integral_nonneg fun _ => norm_nonneg _
  set X : ℕ → ℝ → EnergySpace := fun n t => Real.exp (σ * t) • moll (ρ n) b t - freeSys.evo (coef U) s t (Real.exp (σ * s) • moll (ρ n) b s) with hX
  have hlim : Tendsto (fun n => ∫ t in Ioo s T, ‖X n t‖) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    set M := K * ((2 * C)⁻¹ * (Real.exp (|σ| * (|s| + |T|)) * Λ)) + 1 with hM
    have hM0 : 0 < M := by positivity
    have hu := (isCompact_Icc (a := s - P) (b := T + P)).uniformContinuousOn_of_continuous hA.cont.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / M) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdlim.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hb.near hP hU hUP (hρ n) (hdle n) (h0 n) (h0' n) (hρ0 n) (hρ1 n) (w := ε / M) hsT (fun t ht q hq => by
      have h2 : |q| < P / 4 := hq.trans_le (hdle n)
      rw [abs_lt] at h2
      have h3 := hδ' (t - q) ⟨by linarith [ht.1], by linarith [ht.2]⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
        rw [Real.dist_eq, show t - q - t = -q by ring, abs_neg]; exact hq.trans (hN n hn.le))
      rw [dist_eq_norm] at h3; exact h3.le) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine lt_of_le_of_lt h1 ?_
    have e1 : K * ((2 * C)⁻¹ * (Real.exp (|σ| * (|s| + |T|)) * (ε / M) * Λ)) = ε * ((M - 1) / M) := by rw [hM]; ring
    rw [e1]
    exact mul_lt_of_lt_one_right hε ((div_lt_one hM0).2 (by linarith))
  -- Fatou
  have hRc : ∀ n, Continuous (moll (ρ n) b) := fun n => continuous_moll (hρ n).continuous (β n).hasCompactSupport_normed hb.li
  have hXc : ∀ n, ContinuousOn (X n) (Icc s T) := fun n =>
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (σ * t)).smul (hRc n)).continuousOn.sub (hA.mild_evo s _ hsT).cont
  have hXm : ∀ n, AEMeasurable (fun t => ‖X n t‖ₑ) (volume.restrict (Ioo s T)) := fun n =>
    (((hXc n).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).enorm
  have h3 : Tendsto (fun n => ∫⁻ t in Ioo s T, ‖X n t‖ₑ) atTop (𝓝 0) := by
    have h4 : ∀ n, ∫⁻ t in Ioo s T, ‖X n t‖ₑ = ENNReal.ofReal (∫ t in Ioo s T, ‖X n t‖) := fun n =>
      (ofReal_integral_norm_eq_lintegral_enorm ((hXc n).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).symm
    simp only [h4]
    have := ENNReal.tendsto_ofReal hlim
    rwa [ENNReal.ofReal_zero] at this
  have h5 : ∫⁻ t in Ioo s T, liminf (fun n => ‖X n t‖ₑ) atTop = 0 := by
    have h : ∫⁻ t in Ioo s T, liminf (fun n => ‖X n t‖ₑ) atTop ≤ liminf (fun n => ∫⁻ t in Ioo s T, ‖X n t‖ₑ) atTop := lintegral_liminf_le' hXm
    rw [h3.liminf_eq] at h
    exact le_antisymm h bot_le
  have hmeas : AEMeasurable (fun t => liminf (fun n => ‖X n t‖ₑ) atTop) (volume.restrict (Ioo s T)) := AEMeasurable.liminf hXm
  have h6 := (lintegral_eq_zero_iff' hmeas).1 h5
  filter_upwards [h6, ae_restrict_of_ae hae'] with t ht1 ht2
  have h7 : Tendsto (fun n => X n t) atTop (𝓝 (Real.exp (σ * t) • b t - freeSys.evo (coef U) s t (Real.exp (σ * s) • b s))) :=
    (ht2.const_smul _).sub (((freeSys.evo (coef U) s t).continuous.tendsto _).comp (hs.const_smul _))
  have h8 := h7.enorm.liminf_eq
  rw [h8] at ht1
  have h9 : ‖Real.exp (σ * t) • b t - freeSys.evo (coef U) s t (Real.exp (σ * s) • b s)‖ₑ = 0 := ht1
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_eq_zero] at h9
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h9)

/-- The mode gives an eigenvector of the period map. -/
theorem ModeE.exists_eigenvector (hP : 0 < P) (hU : Bg U C) (hUP : ∀ τ, U (τ + P) = U τ) (hb : ModeE P σ U b) :
    ∃ v : EnergySpace, v ≠ 0 ∧ freeSys.evo (coef U) 0 P v = Real.exp (σ * P) • v := by
  have hA := hU.good
  have hAP : ∀ r, coef U (r + P) = coef U r := fun r => by unfold coef; rw [hUP]
  set f : ℝ → EnergySpace := fun t => Real.exp (σ * t) • b t with hf
  have hfP : ∀ t, f (t + P) = Real.exp (σ * P) • f t := fun t => by
    rw [hf]; simp only; rw [hb.per, smul_smul, ← Real.exp_add]; congr 2; ring
  -- a good base time
  obtain ⟨s, hs, hsm⟩ : ∃ s, (∀ T, s ≤ T → ∀ᵐ t ∂(volume.restrict (Ioo s T)), f t = freeSys.evo (coef U) s t (f s)) ∧ s ∈ Ioo (-P) 0 := by
    have h1 : ∃ᵐ s ∂(volume.restrict (Ioo (-P) 0)), s ∈ Ioo (-P) 0 := by
      have : NeBot (ae (volume.restrict (Ioo (-P) 0))) := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
      exact (ae_restrict_mem measurableSet_Ioo).frequently
    obtain ⟨s, h2, h3⟩ := (h1.and_eventually (ae_restrict_of_ae (hb.ae_evo hP hU hUP))).exists
    exact ⟨s, h3, h2⟩
  have h2 := hs (2 * P) (by linarith [hsm.2])
  rw [ae_restrict_iff' measurableSet_Ioo] at h2
  have h3 : ∀ᵐ t : ℝ, t + P ∈ Ioo s (2 * P) → f (t + P) = freeSys.evo (coef U) s (t + P) (f s) :=
    (measurePreserving_add_right (volume : Measure ℝ) P).quasiMeasurePreserving.ae h2
  obtain ⟨t, ht0, ht1, ht, hbt⟩ : ∃ t, f t = freeSys.evo (coef U) s t (f s) ∧ f (t + P) = freeSys.evo (coef U) s (t + P) (f s) ∧
      t ∈ Ioo 0 P ∧ b t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hb.ne ?_
    filter_upwards [h2, h3] with t h4 h5 ht
    exact hcon t (h4 ⟨by linarith [ht.1, hsm.2], by linarith [ht.2]⟩) (h5 ⟨by linarith [ht.1, hsm.2], by linarith [ht.2]⟩) ht
  have hst : s ≤ t := by linarith [ht.1, hsm.2]
  have hft : f t ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hbt
  have h4 : freeSys.evo (coef U) t (t + P) (f t) = Real.exp (σ * P) • f t := by
    rw [← hfP, ht1, hA.evo_comp hst (by linarith : t ≤ t + P), ← ht0]
  refine ⟨freeSys.evo (coef U) t P (f t), fun h5 => ?_, ?_⟩
  · have h6 := hA.evo_comp ht.2.le (by linarith [ht.1] : P ≤ t + P) (f t)
    rw [h4, h5, map_zero] at h6
    exact smul_ne_zero (Real.exp_pos _).ne' hft h6
  · have h7 := hA.evo_periodic hAP hP.le (freeSys.evo (coef U) t P (f t))
    rw [zero_add] at h7
    rw [← h7, ← hA.evo_comp ht.2.le (by linarith), hA.evo_comp (show t ≤ t + P by linarith) (by linarith [ht.2]), h4, map_smul,
      hA.evo_periodic hAP ht.2.le]

end Moll

end NoFeller.Spectral
