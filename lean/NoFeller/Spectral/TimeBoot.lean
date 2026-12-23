-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.TimeReg
import Mathlib

@[expose] public section

/-!
# Smoothness in time of mild solutions and joint smoothness
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- A continuous right derivative is a derivative. -/
theorem hasDerivAt_of_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b)) (h : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ioi t) t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := by
  intro t ht
  have key : ∀ s ∈ Icc a b, f s = f a + ∫ r in a..s, f' r := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 (hf.mono hsub) (fun r hr => h r ⟨hr.1.le, hr.2.trans_le hs.2⟩)
      ((hf'.mono hsub).intervalIntegrable_of_Icc hs.1)]
    abel
  have h4 : HasDerivAt (fun s => f a + ∫ r in a..s, f' r) (f' t) t := by
    refine (intervalIntegral.integral_hasDerivAt_right ((hf'.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le) ?_ ?_).const_add _
    · exact ⟨Icc a b, Icc_mem_nhds ht.1 ht.2, hf'.aestronglyMeasurable measurableSet_Icc⟩
    · exact hf'.continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact key s (Ioo_subset_Icc_self hs)

/-- The time derivative of a mild solution with enough spatial derivatives. -/
theorem mild_hasDerivAt {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hg : ContinuousOn g (Icc a b))
    {z₁ z₂ : Fin 3 → Fin 3 → ℝ → L2Scalar} {gk : Fin 3 → Fin 3 → ℝ → L2Scalar}
    (h1 : ∀ i l, ∀ t ∈ Icc a b, IsDS l (compL2 i (z t)) (z₁ i l t)) (h2 : ∀ i l, ∀ t ∈ Icc a b, IsDS l (z₁ i l t) (z₂ i l t))
    (h3 : ∀ j k, ∀ t ∈ Icc a b, IsDS k (g t j k) (gk j k t)) (c2 : ∀ i l, ContinuousOn (z₂ i l) (Icc a b))
    (c3 : ∀ j k, ContinuousOn (gk j k) (Icc a b)) (i : Fin 3) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun t => compL2 i (z t)) (∑ l, z₂ i l t - ∑ j, ∑ k, mult (leraySym i j) (gk j k t)) t := by
  set P : ℝ → L2Field := fun t => ofComp fun i => ∑ j, ∑ k, mult (leraySym i j) (gk j k t) with hP
  have hPi : ∀ i t, compL2 i (P t) = ∑ j, ∑ k, mult (leraySym i j) (gk j k t) := fun i t => compL2_ofComp _ i
  have hPc : ContinuousOn P (Icc a b) := fun t ht => tendsto_of_compL2 fun i => by
    simp only [hPi]
    exact (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => (mult (leraySym i j)).continuous.comp_continuousOn (c3 j k)) t ht
  -- the drift is the heat flow of `P`
  have hdr : ∀ r ∈ Icc a b, ∀ s, 0 < s → driftT s (g r) = heatV s (P r) := by
    intro r hr s hs
    refine L2Field_ext fun i => ?_
    rw [driftT_apply, map_sum, compL2_heatV, hPi, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [compL2_driftJK, ForcedHeat.mult_mult (isSymbol_heatSym hs.le) (isSymbol_leraySym i j)]
    refine hatL2_injective (Lp.ext ?_)
    filter_upwards [hatL2_mult (isSymbol_driftSym hs i j k) (g r j k), hatL2_mult (isSymbol_mul' (isSymbol_heatSym hs.le) (isSymbol_leraySym i j)) (gk j k r),
      h3 j k r hr] with ξ e1 e2 e3
    rw [e1, e2, e3]; unfold driftSym; ring
  have hright : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => compL2 i (z t)) (∑ l, z₂ i l t - ∑ j, ∑ k, mult (leraySym i j) (gk j k t)) (Ioi t) t := by
    intro t ht
    have ht' : t ∈ Icc a b := Ico_subset_Icc_self ht
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have hsub : Tendsto (fun r : ℝ => r - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => r - t := by fun_prop
        simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.2 hr
    -- the heat flow
    have t1 : Tendsto (fun s : ℝ => s⁻¹ • (mult (heatSym s) (compL2 i (z t)) - compL2 i (z t))) (𝓝[>] 0) (𝓝 (∑ l, z₂ i l t)) := by
      refine tendsto_heat_slope ?_
      filter_upwards [ForcedHeat.hatL2_sum_three fun l => z₂ i l t, eventually_all.2 fun l => h1 i l t ht', eventually_all.2 fun l => h2 i l t ht'] with ξ e1 e2 e3
      rw [e1]
      simp_rw [e3, e2]
      have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      rw [hn, Fin.sum_univ_three]
      unfold derivSym
      push_cast
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) * hatL2 (compL2 i (z t)) ξ) * Complex.I_sq
    -- the average of the drift
    have hsubI : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    have hcont : ContinuousOn (fun q : ℝ × ℝ => heatV q.2 (P q.1)) (Icc t b ×ˢ Ici 0) := by
      rintro ⟨s, h₀⟩ ⟨hs, hh₀⟩
      have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝[Icc t b ×ˢ Ici 0] (s, h₀), 0 ≤ q.2 := by filter_upwards [self_mem_nhdsWithin] with q hq using hq.2
      refine tendsto_clm_apply_of_bdd (A := fun q : ℝ × ℝ => heatV q.2) (v₀ := P s) (M := 1) (hmem.mono fun q hq => ?_) ?_ ?_
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact norm_heatV_apply_le hq u
      · exact tendsto_heatV hmem hh₀ ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds) _
      · exact ((hPc.mono hsubI).comp (f := fun q : ℝ × ℝ => q.1) (s := Icc t b ×ˢ Ici (0 : ℝ)) continuousOn_fst fun q hq => hq.1) (s, h₀) ⟨hs, hh₀⟩
    have t2 := ((compL2 i).continuous.tendsto _).comp (tendsto_avgE ht.2 hcont)
    simp only [heatV_zero, hPi] at t2
    refine ((t1.sub t2).comp hsub).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
    have e1 := h.eq t r ht.1 hr.1.le hr.2.le
    have e2 : ∫ s in Ioo t r, driftT (r - s) (g s) = ∫ s in Ioo t r, heatV (r - s) (P s) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => hdr s ⟨ht.1.trans hs.1.le, hs.2.le.trans hr.2.le⟩ _ (sub_pos.2 hs.2)
    simp only [Function.comp_apply]
    rw [slope_def_module, e1, e2, add_sub_cancel, map_sub, compL2_heatV, map_smul, ← smul_sub]
    congr 1; abel
  refine hasDerivAt_of_right ((compL2 i).continuous.comp_continuousOn h.cont) ?_ hright
  refine (continuousOn_finsetSum _ fun l _ => c2 i l).sub ?_
  exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => (mult (leraySym i j)).continuous.comp_continuousOn (c3 j k)

/-- Mild solutions are smooth in time if the source is as smooth as the solution. -/
theorem time_boot {g : ℝ → Ten} {a b : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (hz : ∀ i, RegI (Icc a b) fun t => compL2 i (z t))
    (hstep : ∀ m, (∀ i, TReg a b m fun t => compL2 i (z t)) → ∀ j k, TReg a b m fun t => g t j k) :
    ∀ m i, TReg a b m fun t => compL2 i (z t) := by
  have hg0 := hstep 0 hz
  have hgc : ContinuousOn g (Icc a b) := continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => (hg0 j k) 0
  intro m
  induction m with
  | zero => exact hz
  | succ m ih =>
    intro i
    choose z₁ h1 r1 using fun i l => (ih i).deriv l
    choose z₂ h2 r2 using fun i l => (r1 i l).deriv l
    choose gk h3 r3 using fun j k => (hstep m ih j k).deriv k
    refine ⟨hz i, _, mild_hasDerivAt h hgc h1 h2 h3 (fun i l => (r2 i l).reg 0) (fun j k => (r3 j k).reg 0) i, ?_⟩
    have a1 : TReg a b m fun t => ∑ l, z₂ i l t := TReg.sum fun l _ => r2 i l
    have a2 : TReg a b m fun t => ∑ j, ∑ k, mult (leraySym i j) (gk j k t) :=
      TReg.sum fun j _ => TReg.sum fun k _ => (r3 j k).mult (isSymbol_leraySym i j)
    refine (a1.add (a2.smul (-1))).congr fun t _ => ?_
    rw [neg_one_smul, sub_eq_add_neg]

/-! ### Joint smoothness -/

theorem TReg.hasDerivAt_rp {a b : ℝ} {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) {f' : ℝ → L2Scalar} (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : TReg a b 0 f') {t : ℝ} (ht : t ∈ Ioo a b) (x : Space3) : HasDerivAt (fun t => rp (f t) x) (rp (f' t) x) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h.sup_deriv hd hf' ht hε] with s hs
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact hs x

theorem RegI.hasFDerivAt_rp {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegI I f) {fl : Fin 3 → ℝ → L2Scalar} (hl : ∀ l, ∀ t ∈ I, IsDS l (f t) (fl l t))
    {t : ℝ} (ht : t ∈ I) (x : Space3) : HasFDerivAt (rp (f t)) (∑ l, rp (fl l t) x • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ)) x := by
  obtain ⟨D, hD⟩ := h.exists_tree
  have h1 := HInf.hasFD (D := fun w => D w t) (hD.at ht) [] x
  have e0 : D [] t = f t := congrFun hD.nil t
  have e1 : ∀ l, D [l] t = fl l t := fun l => by
    have := hD.at ht [] l
    rw [e0] at this
    exact this.unique (hl l t ht)
  simp only [e0, e1] at h1
  exact h1

/-- The representative of a smooth curve is jointly smooth. -/
theorem TReg.contDiffOn {a b : ℝ} (N : ℕ) : ∀ {f : ℝ → L2Scalar}, TReg a b N f →
    ContDiffOn ℝ N (fun p : ℝ × Space3 => rp (f p.1) p.2) (Ioo a b ×ˢ univ) := by
  have hcont : ∀ {f : ℝ → L2Scalar}, RegI (Icc a b) f → ContinuousOn (fun p : ℝ × Space3 => rp (f p.1) p.2) (Ioo a b ×ˢ univ) := fun hf =>
    ((RegI.sc isCompact_Icc hf).cont []).mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  induction N with
  | zero => intro f hf; exact contDiffOn_zero.2 (hcont hf)
  | succ N ih =>
    intro f hf
    obtain ⟨f', h1, h2⟩ := hf.2
    choose fl h3 h4 using fun l => hf.deriv l
    -- the total derivative
    set T : ℝ × Space3 → (ℝ × Space3 →L[ℝ] ℝ) := fun p =>
      rp (f' p.1) p.2 • ContinuousLinearMap.fst ℝ ℝ Space3 +
        ∑ l, rp (fl l p.1) p.2 • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space3) with hT
    have hder : ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), HasFDerivAt (fun p : ℝ × Space3 => rp (f p.1) p.2) (T p) p := by
      intro p hp
      have hnear : ∀ᶠ v in 𝓝 p, v ∈ Ioo a b ×ˢ (univ : Set Space3) := hopen.mem_nhds hp
      have h5 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := fun t x => rp (f t) x)
        (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (rp (f' t) x))
        (f₂ := fun t x => ∑ l, rp (fl l t) x • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ))
        (hnear.mono fun v hv => (hf.hasDerivAt_rp h1 h2.reg hv.1 v.2).hasFDerivAt)
        (hnear.mono fun v hv => RegI.hasFDerivAt_rp hf.reg h3 (Ioo_subset_Icc_self hv.1) v.2)
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp ((hcont h2.reg).continuousAt (hopen.mem_nhds hp)))
        (by
          have h6 : ContinuousOn (fun p : ℝ × Space3 => ∑ l, rp (fl l p.1) p.2 • (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ)) (Ioo a b ×ˢ univ) :=
            continuousOn_finsetSum _ fun l _ => (hcont (h4 l).reg).smul continuousOn_const
          exact h6.continuousAt (hopen.mem_nhds hp))
      refine h5.hasFDerivAt.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [hT, ContinuousLinearMap.coprod_apply, Function.HasUncurry.uncurry, id, add_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      rw [mul_comm]
    have hTc : ContDiffOn ℝ N T (Ioo a b ×ˢ univ) := by
      refine ((ih h2).smul contDiffOn_const).add (ContDiffOn.sum fun l _ => ?_)
      exact (ih (h4 l).pred).smul contDiffOn_const
    have hN : ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hN, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun p hp => (hder p hp).differentiableAt.differentiableWithinAt, by simp, hTc.congr fun p hp => (hder p hp).fderiv⟩

/-- Curves that are smooth in time have a jointly smooth representative. -/
theorem contDiffOn_rp {a b : ℝ} {f : ℝ → L2Scalar} (hf : ∀ m, TReg a b m f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => rp (f p.1) p.2) (Ioo a b ×ˢ univ) :=
  contDiffOn_infty.2 fun N => (hf N).contDiffOn N

end NoFeller.Spectral
