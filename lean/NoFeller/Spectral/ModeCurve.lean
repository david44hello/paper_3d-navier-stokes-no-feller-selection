-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.ModeEig
public import NoFeller.Spectral.LinSol
public import NoFeller.Defs.Background
public import NavierStokesPrevalence.Analysis.ForcedHeat.Curry
import Mathlib

@[expose] public section

/-!
# The energy mode as a periodic curve in the energy space
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology

/-- The part of `IsEnergyMode` at viscosity one that the proof uses. -/
structure ModeW (P σ : ℝ) (U b : ℝ → E3 → E3) : Prop where
  periodic : ∀ τ, b (τ + P) = b τ
  square_integrable : MemLp (Function.uncurry b) 2 ((volume.restrict (Ioc 0 P)).prod volume)
  ne_zero : ¬ ∀ᵐ x ∂(volume.restrict (Ioc 0 P)).prod (volume : Measure E3), b x.1 x.2 = 0
  div_free : ∀ g : ℝ → E3 → ℝ, IsPhysTest P g → ∫ τ in Ioc 0 P, ∫ y, fderiv ℝ (g τ) y (b τ y) = 0
  equation : ∀ φ : ℝ → E3 → E3, IsPhysTest P φ → (∀ τ y, div3 (φ τ) y = 0) →
    ∫ τ in Ioc 0 P, ∫ y, (inner ℝ (b τ y) (σ • φ τ y - deriv (fun r => φ r y) τ
          + (2⁻¹ : ℝ) • fderiv ℝ (φ τ) y y + φ τ y - (1 : ℝ) • lap3 (φ τ) y)
        - inner ℝ (U τ y) (fderiv ℝ (φ τ) y (b τ y))
        - inner ℝ (b τ y) (fderiv ℝ (φ τ) y (U τ y))) = 0

variable {P σ : ℝ} {U b : ℝ → E3 → E3} {C : ℝ}

/-- There are mollifiers that recover every locally integrable curve almost everywhere. -/
theorem exists_mollifiers (hP : 0 < P) : ∃ ρ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n)) ∧ (∀ n, HasCompactSupport (ρ n)) ∧
    (∀ n x, P / 4 ≤ |x| → ρ n x = 0) ∧ ∀ g : ℝ → L2Field, LocallyIntegrable g → ∀ᵐ t, Tendsto (fun n => moll (ρ n) g t) atTop (𝓝 (g t)) := by
  set d : ℕ → ℝ := fun n => P / 4 * (1 / ((n : ℝ) + 1)) with hd
  have hdpos : ∀ n, 0 < d n := fun n => by positivity
  have hdle : ∀ n, d n ≤ P / 4 := fun n => by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (P / 4)
    rwa [mul_zero] at this
  let β : ℕ → ContDiffBump (0 : ℝ) := fun n => ⟨d n / 2, d n, by have := hdpos n; linarith, by have := hdpos n; linarith⟩
  refine ⟨fun n => (β n).normed volume, fun n => (β n).contDiff_normed, fun n => (β n).hasCompactSupport_normed, fun n x hx => ?_, fun g hg => ?_⟩
  · have h1 : x ∉ Function.support ((β n).normed volume) := by
      rw [(β n).support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt, Real.norm_eq_abs]; exact (hdle n).trans hx
    exact Function.notMem_support.1 h1
  · exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure ℝ)) (φ := β) (l := atTop) (K := 2) hdlim
      (Eventually.of_forall fun n => by change d n ≤ 2 * (d n / 2); linarith) hg

theorem bound_of_compact {F : Type*} [NormedAddCommGroup F] {g : E3 → F} (h : HasCompactSupport g) : ∃ r, ∀ y, g y ≠ 0 → ‖y‖ ≤ r := by
  obtain ⟨r, hr⟩ := h.isCompact.isBounded.exists_norm_le
  exact ⟨r, fun y hy => hr y (subset_tsupport _ hy)⟩

theorem physTest_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθP : ∀ τ, θ (τ + P) = θ τ)
    {g : E3 → G} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : IsPhysTest P fun τ y => θ τ • g y := by
  obtain ⟨r, hr⟩ := bound_of_compact hc
  refine ⟨?_, fun τ => by simp only [hθP], r, fun τ y h => hr y fun h0 => h (by rw [h0, smul_zero])⟩
  exact (hθ.comp contDiff_fst).smul (hg.comp contDiff_snd)

theorem fderiv_const_smul_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}
    (hg : Differentiable ℝ g) (c : ℝ) (y : F) : fderiv ℝ (fun y => c • g y) y = c • fderiv ℝ g y :=
  ((hg y).hasFDerivAt.const_smul c).fderiv

theorem lap3_smul {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (y : E3) : lap3 (fun y => c • φ y) y = c • lap3 φ y := by
  rw [lap3_eq, lap3_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : dk k (fun y => c • φ y) = fun y => c • dk k φ y := funext fun y => by
    unfold dk; rw [fderiv_const_smul_eq (hφ.differentiable (by simp))]; rfl
  rw [h1]
  exact congrArg (fun L : E3 →L[ℝ] E3 => L (basis3 k)) (fderiv_const_smul_eq (g := dk k φ) ((contDiff_dk hφ k).differentiable (by simp)) c y)

theorem div3_smul {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (y : E3) : div3 (fun y => c • φ y) y = c * div3 φ y := by
  unfold div3
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [fderiv_const_smul_eq (hφ.differentiable (by simp))]; rfl

theorem fderiv_scalar {g : E3 → ℝ} (y v : E3) : fderiv ℝ g y v = inner ℝ v (gradScalar g y) := by
  have h1 : inner ℝ (gradient g y) v = fderiv ℝ g y v := by unfold gradient; exact InnerProductSpace.toDual_symm_apply
  rw [← h1, gradient_eq, real_inner_comm]

/-- The curve of the mode in `L²`. -/
theorem mode_curve (hP : 0 < P) (h : ModeW P σ U b) :
    (∀ τ, cl (b (τ + P)) = cl (b τ)) ∧ LocallyIntegrable (fun τ => cl (b τ)) ∧
      ∀ᵐ τ ∂(volume.restrict (Ioc 0 P)), b τ =ᵐ[volume] cl (b τ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hsc : SecondCountableTopology ↥(Lp E3 2 (volume : Measure E3)) := inferInstance
  obtain ⟨β, hβm, hβ2, hβ⟩ := ForcedHeat.exists_curry (E := E3) (ν := (volume : Measure E3)) h.square_integrable
  have h1 : ∀ᵐ τ ∂(volume.restrict (Ioc 0 P)), cl (b τ) = β τ ∧ b τ =ᵐ[volume] cl (b τ) := by
    filter_upwards [hβ] with τ hτ
    have h2 : MemLp (b τ) 2 volume := (memLp_congr_ae hτ).2 (Lp.memLp _)
    exact ⟨(eq_cl h2 hτ.symm).symm, (cl_ae h2).symm⟩
  have hper : Function.Periodic (fun τ => cl (b τ)) P := fun τ => by simp only [h.periodic]
  have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 P)) := ⟨by simp⟩
  have h2 : IntegrableOn (fun τ => cl (b τ)) (Ioc 0 P) := (hβ2.integrable (by norm_num)).congr (h1.mono fun τ hτ => hτ.1.symm)
  have h3 : ∀ a c, IntervalIntegrable (fun τ => cl (b τ)) volume a c := fun a c => by
    refine hper.intervalIntegrable hP.ne' (t := 0) ?_ a c
    rw [zero_add]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hP.le).2 h2
  refine ⟨hper, locallyIntegrable_iff.2 fun K hK => ?_, h1.mono fun τ hτ => hτ.2⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have h4 := (h3 (-|r| - 1) |r|)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [abs_nonneg r])] at h4
  refine h4.mono_set fun x hx => ?_
  have h5 := hr hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h5
  have := le_abs_self r
  exact ⟨by linarith [h5.1], h5.2.trans this⟩

/-- The mode is solenoidal at almost every time. -/
theorem mode_sol (hP : 0 < P) (h : ModeW P σ U b) : ∀ᵐ τ, IsWeaklyDivFree (cl (b τ)) := by
  obtain ⟨hper, hli, hb⟩ := mode_curve hP h
  obtain ⟨ρ, hρ, hc, h0, hae⟩ := exists_mollifiers hP
  have hz : ∀ n t, IsWeaklyDivFree (moll (ρ n) (fun τ => cl (b τ)) t) := fun n t g hg => by
    have hgm : MemLp (gradScalar g) 2 (volume : Measure Space3) :=
      (continuous_gradScalar_of_smooth hg.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hg)
    set L : L2Field →L[ℝ] ℝ := innerSL ℝ (cl (gradScalar g)) with hL
    have hLa : ∀ u, L u = ∫ x : Space3, inner ℝ (u x) (gradScalar g x) := fun u => by
      rw [← inner_cl hgm, real_inner_comm]; rfl
    have e1 : L (moll (ρ n) (fun τ => cl (b τ)) t) = moll (ρ n) (fun τ => L (cl (b τ))) t := clm_moll L (hρ n).continuous (hc n) hli t
    have e2 : moll (ρ n) (fun τ => L (cl (b τ))) t = ∫ r in (0 : ℝ)..P, perExt P (ρ n) (t - r) • L (cl (b r)) :=
      moll_eq hP (h0 n) (g := fun τ => L (cl (b τ))) (fun τ => by simp only [hper]) t
    rw [← hLa, e1, e2]
    have h1 := h.div_free _ (physTest_smul (G := ℝ) (g := g) (P := P) (θ := fun τ => perExt P (ρ n) (t - τ))
      ((contDiff_perExt hP (hρ n) (h0 n)).comp (contDiff_const.sub contDiff_id))
      (fun τ => by rw [← perExt_periodic hP (ρ n) (t - (τ + P))]; congr 1; ring) hg.1 hg.2)
    rw [intervalIntegral.integral_of_le hP.le]
    refine Eq.trans (integral_congr_ae ?_) h1
    filter_upwards [hb] with τ hτ
    rw [hLa, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hτ] with y hy
    rw [fderiv_const_smul_eq (hg.1.differentiable (by simp)), smul_apply, smul_eq_mul, fderiv_scalar, hy]
  filter_upwards [hae _ hli] with τ hτ
  have hcl : IsClosed (SolenoidalSubmodule : Set L2Field) := by
    have e : (SolenoidalSubmodule : Set L2Field) = ((Submodule.span ℝ Dom.space.gradients)ᗮ : Submodule ℝ L2Field) := by
      ext u; exact (mem_sol_iff u).symm
    rw [e]; exact Submodule.isClosed_orthogonal _
  exact hcl.mem_of_tendsto hτ (Eventually.of_forall fun n => hz n τ)

open Classical in
/-- A solenoidal field as an element of the energy space, zero otherwise. -/
noncomputable def toSol (v : L2Field) : EnergySpace := if h : IsWeaklyDivFree v then ⟨v, h⟩ else 0

/-- The curve of the mode in the energy space. -/
noncomputable def bE (b : ℝ → E3 → E3) (τ : ℝ) : EnergySpace := toSol (cl (b τ))

theorem bE_val (hP : 0 < P) (h : ModeW P σ U b) : ∀ᵐ τ, (bE b τ).1 = cl (b τ) := by
  filter_upwards [mode_sol hP h] with τ hτ
  rw [bE, toSol, dite_eq_left hτ]

theorem bE_locallyIntegrable (hP : 0 < P) (h : ModeW P σ U b) : LocallyIntegrable (bE b) := by
  obtain ⟨-, hli, -⟩ := mode_curve hP h
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have h1 : IntegrableOn (fun τ => (bE b τ).1) K := (hli.integrableOn_isCompact hK).congr
    (ae_restrict_of_ae ((bE_val hP h).mono fun τ hτ => hτ.symm))
  have h2 : AEStronglyMeasurable (bE b) (volume.restrict K) :=
    (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff (f := bE b)).1 h1.aestronglyMeasurable
  exact h1.norm.mono' h2 (Eventually.of_forall fun τ => le_rfl)

/-- The space integral of the equation of the mode for a product test. -/
theorem mode_integrand (hU : Bg U C) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) {θ θ' : ℝ → ℝ} {τ : ℝ} (hθ : HasDerivAt θ (θ' τ) τ)
    {v : L2Field} (hv : b τ =ᵐ[volume] v) :
    ∫ y, (inner ℝ (b τ y) (σ • (θ τ • φ y) - deriv (fun r => θ r • φ y) τ
          + (2⁻¹ : ℝ) • fderiv ℝ (fun y => θ τ • φ y) y y + θ τ • φ y - (1 : ℝ) • lap3 (fun y => θ τ • φ y) y)
        - inner ℝ (U τ y) (fderiv ℝ (fun y => θ τ • φ y) y (b τ y))
        - inner ℝ (b τ y) (fderiv ℝ (fun y => θ τ • φ y) y (U τ y))) =
      θ τ * (σ * inner ℝ v (cl φ) - (inner ℝ v (cl (Ladj φ)) + pT (fluxT (U τ) v) (Dt φ))) - θ' τ * inner ℝ v (cl φ) := by
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hm := memLp_test hφ
  rw [← lin_rhs (hU.bdd τ) v hφ, inner_cl hm]
  have i1 : Integrable fun y => inner ℝ (v y) (φ y) := by
    refine (L2.integrable_inner (𝕜 := ℝ) v (cl φ)).congr ?_
    filter_upwards [cl_ae hm] with y hy; rw [hy]
  have i2 : Integrable fun y => inner ℝ (v y) (lap3 φ y - (2⁻¹ : ℝ) • fderiv ℝ φ y y - φ y) + inner ℝ (U τ y) (fderiv ℝ φ y (v y)) + inner ℝ (v y) (fderiv ℝ φ y (U τ y)) := by
    have i3 : Integrable fun y => inner ℝ (v y) (Ladj φ y) := by
      refine (L2.integrable_inner (𝕜 := ℝ) v (cl (Ladj φ))).congr ?_
      filter_upwards [cl_ae (memLp_test (test_Ladj hφ))] with y hy; rw [hy]
    exact (i3.add (pT_flux (hU.bdd τ) v hφ).1).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply, Ladj]; ring)
  have e : ∀ᵐ y, (inner ℝ (b τ y) (σ • (θ τ • φ y) - deriv (fun r => θ r • φ y) τ
          + (2⁻¹ : ℝ) • fderiv ℝ (fun y => θ τ • φ y) y y + θ τ • φ y - (1 : ℝ) • lap3 (fun y => θ τ • φ y) y)
        - inner ℝ (U τ y) (fderiv ℝ (fun y => θ τ • φ y) y (b τ y))
        - inner ℝ (b τ y) (fderiv ℝ (fun y => θ τ • φ y) y (U τ y))) =
      (θ τ * σ - θ' τ) * inner ℝ (v y) (φ y) - θ τ * (inner ℝ (v y) (lap3 φ y - (2⁻¹ : ℝ) • fderiv ℝ φ y y - φ y)
        + inner ℝ (U τ y) (fderiv ℝ φ y (v y)) + inner ℝ (v y) (fderiv ℝ φ y (U τ y))) := by
    filter_upwards [hv] with y hy
    have h1 : deriv (fun r => θ r • φ y) τ = θ' τ • φ y := (hθ.smul_const (φ y)).deriv
    rw [h1, fderiv_const_smul_eq hφd, lap3_smul hφ.1, hy]
    simp only [smul_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  have j1 : Integrable fun y => (θ τ * σ - θ' τ) * inner ℝ (v y) (φ y) := i1.const_mul _
  have j2 := i2.const_mul (θ τ)
  rw [integral_congr_ae e, integral_sub j1 j2, integral_const_mul, integral_const_mul]
  ring

/-- An energy mode is a mode in the sense of `ModeE`. -/
theorem exists_modeE (hP : 0 < P) (hU : Bg U C) (h : ModeW P σ U b) : ModeE P σ U (bE b) := by
  obtain ⟨hper, -, hb⟩ := mode_curve hP h
  have hli := bE_locallyIntegrable hP h
  have hval := bE_val hP h
  refine ⟨fun τ => by unfold bE; rw [hper], hli, fun φ hφ θ θ' hθ hθ' hθP => ?_, fun h0 => h.ne_zero ?_⟩
  · have hdiv := ((solTest_iff φ).2 hφ).2
    have h1 := h.equation _ (physTest_smul hθ hθP hφ.1.1 hφ.1.2) (fun τ y => by rw [div3_smul hφ.1.1, hdiv y, mul_zero])
    have hA := hU.good
    have hG : LocallyIntegrable fun r => coef U r (bE b r) := locallyIntegrable_op hA.cont hA.bound hli
    have hθc' : Continuous θ' := by
      have e : θ' = deriv θ := funext fun τ => (hθ' τ).deriv.symm
      rw [e]; exact hθ.continuous_deriv (by simp)
    have m1 := locallyIntegrable_clm (prL (cl φ)) hli
    have m2 : LocallyIntegrable fun τ => σ * prL (cl φ) (bE b τ) - (prL (cl (Ladj φ)) (bE b τ) + pTL (Dt φ) (coef U τ (bE b τ))) := by
      refine locallyIntegrable_iff.2 fun K hK => ?_
      exact ((m1.integrableOn_isCompact hK).const_mul σ).sub
        (((locallyIntegrable_clm (prL (cl (Ladj φ))) hli).integrableOn_isCompact hK).add ((locallyIntegrable_clm (pTL (Dt φ)) hG).integrableOn_isCompact hK))
    have ii : ∀ {g : ℝ → ℝ}, LocallyIntegrable g → IntervalIntegrable g volume 0 P := fun hg =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le hP.le).2 (hg.integrableOn_isCompact isCompact_Icc)
    have k1 : IntervalIntegrable (fun τ => θ' τ • prL (cl φ) (bE b τ)) volume 0 P :=
      (ii m1).continuousOn_smul hθc'.continuousOn
    have k2 : IntervalIntegrable (fun τ => θ τ • (σ * prL (cl φ) (bE b τ) - (prL (cl (Ladj φ)) (bE b τ) + pTL (Dt φ) (coef U τ (bE b τ))))) volume 0 P :=
      (ii m2).continuousOn_smul hθ.continuous.continuousOn
    symm
    rw [← sub_eq_zero, ← intervalIntegral.integral_sub k2 k1, intervalIntegral.integral_of_le hP.le]
    refine Eq.trans (integral_congr_ae ?_) h1
    filter_upwards [hb, ae_restrict_of_ae hval] with τ h2 h3
    rw [mode_integrand (σ := σ) hU hφ.1 (hθ' τ) h2, prL_apply, prL_apply, pTL_apply, coef_apply, h3, smul_eq_mul, smul_eq_mul]
  · have h1 : ∀ᵐ τ ∂(volume.restrict (Ioc 0 P)), ∫⁻ y, ‖b τ y‖ₑ = 0 := by
      have h2 : ∀ᵐ τ ∂(volume.restrict (Ioc 0 P)), bE b τ = 0 := by
        rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]; exact h0
      filter_upwards [hb, ae_restrict_of_ae hval, h2] with τ h3 h4 h5
      rw [h5] at h4
      have h6 : b τ =ᵐ[volume] 0 := by rw [← h4] at h3; exact h3.trans (Lp.coeFn_zero _ _ _)
      rw [lintegral_congr_ae (h6.mono fun y hy => by rw [hy])]; simp
    have hm := h.square_integrable.aestronglyMeasurable
    have h2 : ∫⁻ x, ‖Function.uncurry b x‖ₑ ∂((volume.restrict (Ioc 0 P)).prod (volume : Measure E3)) = 0 := by
      rw [lintegral_prod _ hm.enorm]
      exact (lintegral_congr_ae h1).trans (by simp)
    filter_upwards [(lintegral_eq_zero_iff' hm.enorm).1 h2] with x hx
    have h3 : ‖b x.1 x.2‖ₑ = 0 := hx
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_eq_zero] at h3
    exact norm_le_zero_iff.1 h3

/-- An energy mode gives an eigenvector of the period map. -/
theorem mode_eigenvector (hP : 0 < P) (hU : Bg U C) (hUP : ∀ τ, U (τ + P) = U τ) (h : ModeW P σ U b) :
    ∃ v : EnergySpace, v ≠ 0 ∧ freeSys.evo (coef U) 0 P v = Real.exp (σ * P) • v :=
  (exists_modeE hP hU h).exists_eigenvector hP hU hUP

end NoFeller.Spectral
