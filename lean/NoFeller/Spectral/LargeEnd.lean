-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Large
import Mathlib

@[expose] public section

/-!
# No eigenvalue outside the unit disk for large lifting radius
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.FredholmRiesz NavierStokesPrevalence.FredholmRiesz.Complexify
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

/-- The derivative of the weighted energy of a linear solution. -/
theorem PhiT_deriv_le {C₁ L R N : ℝ} (h : Back P U A) (hr : RingBd U C₁ L R) (hN : N = expN C₁ L) (hR1 : 1 ≤ R) (hRk : 8 * kapW N C₁ ≤ R)
    {f : ℝ → EnergySpace} {σ τ : ℝ} (hf : freeSys.Mild (fun r => coef U r (f r)) σ τ f) {a : ℝ} (ha : Real.exp σ < a) (hab : a < Real.exp τ) :
    ∀ t ∈ Ioo a (Real.exp τ), ∃ d, HasDerivAt (PhiT N R (toPh f)) d t ∧ d ≤ 4⁻¹ * t⁻¹ * PhiT N R (toPh f) t := by
  have hN0 : 0 ≤ N := by have := hr.C_nonneg; rw [hN]; unfold expN; positivity
  have ha0 : 0 < a := (Real.exp_pos σ).trans ha
  set b := Real.exp τ with hb
  set z := toPh f with hz
  have hreg := h.mode_reg hf ha hab le_rfl 1
  choose z₁ h1 r1 using fun i l => (hreg i).deriv l
  choose z₂ h2 r2 using fun i l => (r1 i l).deriv l
  have hsc := h.sc_ph (b := b) ha0
  have hph := (h.mode_ph hf).mono ha.le le_rfl
  have hgc : ContinuousOn (fun t => fluxT (uPh U t) (z t)) (Icc a b) := continuousOn_flux hsc hph.cont
  have hzdiv : ∀ t ∈ Icc a b, ∑ k, z₁ k k t = 0 := by
    intro t ht
    have h3 : IsWeaklyDivFree (z t) := isWeaklyDivFree_dil (ce_pos _) (f (Real.log t)).2
    refine hatL2_injective (Lp.ext ?_)
    filter_upwards [ForcedHeat.hatL2_sum_three fun k => z₁ k k t, eventually_all.2 fun k => h1 k k t ht, (isWeaklyDivFree_iff (z t)).1 h3, hatL2_zero_ae] with ξ e1 e2 e3 e4
    rw [e1, e4]
    simp_rw [e2]
    unfold derivSym
    calc ∑ k, 2 * (Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * hatL2 (compL2 k (z t)) ξ = 2 * Real.pi * Complex.I * ∑ k, (ξ k : ℂ) * hatL2 (compL2 k (z t)) ξ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [e3, mul_zero]
  have hgk : ∀ j k, ∀ t ∈ Icc a b, IsDS k (fluxT (uPh U t) (z t) j k) (gkS (fun i x => uPh U t x i) (fun i => compL2 i (z t)) (fun i l => z₁ i l t) j k) := by
    intro j k t ht
    obtain ⟨B, -, hB⟩ := (hsc j).isBddMeas
    obtain ⟨B', -, hB'⟩ := (hsc k).isBddMeas
    obtain ⟨D, -, hD⟩ := ((hsc j).deriv k).isBddMeas
    obtain ⟨D', -, hD'⟩ := ((hsc k).deriv k).isBddMeas
    exact ((h1 k k t ht).mulB ((hsc j).smooth t ht) (hB t ht) (hD t ht)).add ((h1 j k t ht).mulB ((hsc k).smooth t ht) (hB' t ht) (hD' t ht))
  have hgkc : ∀ j k, ContinuousOn (fun t => gkS (fun i x => uPh U t x i) (fun i => compL2 i (z t)) (fun i l => z₁ i l t) j k) (Icc a b) := by
    intro j k
    have c0 : ∀ i, ContinuousOn (fun t => compL2 i (z t)) (Icc a b) := fun i => (hreg i).reg 0
    have c1 : ∀ i l, ContinuousOn (z₁ i l) (Icc a b) := fun i l => (r1 i l).reg 0
    exact (((hsc j).continuousOn_mul (c1 k k)).add (((hsc j).deriv k).continuousOn_mul (c0 k))).add
      (((hsc k).continuousOn_mul (c1 j k)).add (((hsc k).deriv k).continuousOn_mul (c0 j)))
  have hder := fun i => mild_hasDerivAt hph hgc h1 h2 hgk (fun i l => (r2 i l).reg 0) hgkc i
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have ht0 : 0 < t := ha0.trans ht.1
  refine ⟨_, hasDerivAt_PhiT hN0 hr.R_pos ht0 fun i => hder i t ht, ?_⟩
  exact stat_ineq h hr hN hR1 hRk ht0 (fun i l => h1 i l t ht') (fun i l => h2 i l t ht') (hzdiv t ht')

/-- The weighted energy in similarity variables. -/
noncomputable def EW (N R : ℝ) (x : L2Field) : ℝ := PhiT N R (fun _ => x) 1

theorem PhiT_dl (N R : ℝ) {t : ℝ} (x : L2Field) {z : ℝ → L2Field} (hN : 0 ≤ N) (hz : z t = dl (ce (Real.log t)) x) :
    PhiT N R z t = (ce (Real.log t))⁻¹ * EW N R x := by
  set c := ce (Real.log t) with hc
  have hc0 : 0 < c := ce_pos _
  unfold EW PhiT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz, compL2_dil i hc0.ne', L2.inner_def, L2.inner_def]
  set g := compL2 i x with hg
  have e1 : ∫ y, inner ℝ (mulB (MT N R t) (dl c g) y) (dl c g y) = ∫ y, (fun y => c ^ 2 * (MT N R 1 y * g y * g y)) (c • y) := by
    refine integral_congr_ae ?_
    filter_upwards [mulB_ae (MT_bdd (R := R) hN t) (dl c g), dil_ae c g] with y a b
    rw [a, b, inner_real_mul, smul_eq_mul]
    have h1 : MT N R t y = MT N R 1 (c • y) := by
      unfold MT; congr 1; rw [smul_smul]; congr 1; unfold lamT; rw [Real.log_one, ce_zero, ← hc]; ring
    rw [h1]; ring
  have e2 : ∫ y, inner ℝ (mulB (MT N R 1) g y) (g y) = ∫ y, MT N R 1 y * g y * g y := by
    refine integral_congr_ae ?_
    filter_upwards [mulB_ae (MT_bdd (R := R) hN 1) g] with y a
    rw [a, inner_real_mul]
  rw [e1, e2, Measure.integral_comp_smul (volume : Measure E3) (fun y => c ^ 2 * (MT N R 1 y * g y * g y)) c, integral_const_mul]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, abs_inv, abs_pow, abs_of_pos hc0]
  field_simp

/-- Decay of the weighted energy of linear solutions. -/
theorem EW_decay {C₁ L R N : ℝ} (h : Back P U A) (hr : RingBd U C₁ L R) (hN : N = expN C₁ L) (hR1 : 1 ≤ R) (hRk : 8 * kapW N C₁ ≤ R)
    {f : ℝ → EnergySpace} {σ τ : ℝ} (hστ : σ < τ) (hf : freeSys.Mild (fun r => coef U r (f r)) σ τ f) :
    EW N R (f τ).1 ≤ Real.exp (-(τ - σ) / 4) * EW N R (f σ).1 := by
  have hN0 : 0 ≤ N := by have := hr.C_nonneg; rw [hN]; unfold expN; positivity
  set b := Real.exp τ with hb
  have hσb : Real.exp σ < b := Real.exp_lt_exp.2 hστ
  have hσ0 := Real.exp_pos σ
  set ψ : ℝ → ℝ := fun t => t ^ (-(1 / 4) : ℝ) * PhiT N R (toPh f) t with hψ
  have hzc : ContinuousOn (toPh f) (Icc (Real.exp σ) b) := continuousOn_toPh hf.cont
  have hψc : ContinuousOn ψ (Icc (Real.exp σ) b) := by
    refine ContinuousOn.mul (fun t ht => ?_) (continuousOn_PhiT hN0 hr.R_pos hσ0 hzc)
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hσ0.trans_le ht.1).ne')).continuousWithinAt
  -- monotonicity after any positive time
  have hanti : ∀ a, Real.exp σ < a → a < b → ψ b ≤ ψ a := by
    intro a ha hab
    have ha0 : 0 < a := hσ0.trans ha
    have hd := PhiT_deriv_le h hr hN hR1 hRk hf ha hab
    have h1 : AntitoneOn ψ (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hψc.mono (Icc_subset_Icc_left ha.le)) (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        obtain ⟨d, hd1, -⟩ := hd t ht
        exact ((Real.hasDerivAt_rpow_const (Or.inl (ha0.trans ht.1).ne')).mul hd1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        obtain ⟨d, hd1, hd2⟩ := hd t ht
        have ht0 : 0 < t := ha0.trans ht.1
        have h2 := (Real.hasDerivAt_rpow_const (p := -(1 / 4)) (Or.inl ht0.ne')).mul hd1
        have h3 : deriv ψ t = _ := h2.deriv
        rw [h3]
        have h4 : t ^ (-(1 / 4) - 1 : ℝ) = t ^ (-(1 / 4) : ℝ) * t⁻¹ := by rw [Real.rpow_sub_one ht0.ne', div_eq_mul_inv]
        have h5 : 0 < t ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos ht0 _
        rw [h4]
        have h6 := mul_le_mul_of_nonneg_left hd2 h5.le
        nlinarith
    exact h1 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have hlim : ψ b ≤ ψ (Real.exp σ) := by
    have h1 : Tendsto ψ (𝓝[>] Real.exp σ) (𝓝 (ψ (Real.exp σ))) :=
      (hψc _ ⟨le_rfl, hσb.le⟩).mono_of_mem_nhdsWithin (nhdsWithin_mono _ Ioi_subset_Ici_self (Icc_mem_nhdsGE hσb))
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hσb] with a ha
    exact hanti a ha.1 ha.2
  -- back to similarity variables
  have key : ∀ s, ψ (Real.exp s) = Real.exp (s / 4) * EW N R (f s).1 := fun s => by
    have h1 := PhiT_dl N R (t := Real.exp s) (f s).1 (z := toPh f) hN0 (by rw [toPh, Real.log_exp])
    rw [Real.log_exp] at h1
    simp only [hψ]
    rw [h1, ← mul_assoc]
    congr 1
    rw [← Real.exp_mul, ce, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hb, key, key] at hlim
  have h1 := Real.exp_pos (τ / 4)
  have h2 : Real.exp (-(τ - σ) / 4) = (Real.exp (τ / 4))⁻¹ * Real.exp (σ / 4) := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [h2, mul_assoc, le_inv_mul_iff₀ h1]
  exact hlim

theorem EW_bilin (N R : ℝ) (hN : 0 ≤ N) (a b : ℝ) (x y : L2Field) :
    EW N R (a • x - b • y) + EW N R (a • y + b • x) = (a ^ 2 + b ^ 2) * (EW N R x + EW N R y) := by
  unfold EW PhiT
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ∀ f g : L2Scalar, inner ℝ (mulB (MT N R 1) f) g = inner ℝ (mulB (MT N R 1) g) f := fun f g => by
    rw [inner_mulB (MT_bdd hN 1), real_inner_comm]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [hs (compL2 i y) (compL2 i x)]; ring

theorem EW_pos (N R : ℝ) (hN : 0 ≤ N) (x : L2Field) : ‖x‖ ^ 2 ≤ EW N R x := by
  rw [norm_sq_eq_sum_compL2]; exact norm_sq_le_PhiT (R := R) hN (fun _ => x) 1

/-- For large lifting radius the period map has no eigenvalue outside the unit disk. -/
theorem large_no_eig {C₁ L R N : ℝ} (h : Back P U A) (hr : RingBd U C₁ L R) (hN : N = expN C₁ L) (hR1 : 1 ≤ R) (hRk : 8 * kapW N C₁ ≤ R)
    {z : ℂ} (hz : HasEig (complexifyCLM (freeSys.evo (coef U) 0 P)) z) : ‖z‖ ≤ 1 := by
  have hN0 : 0 ≤ N := by have := hr.C_nonneg; rw [hN]; unfold expN; positivity
  obtain ⟨C, hC⟩ := h.bg
  obtain ⟨v, hv0, hv⟩ := hz
  set M := freeSys.evo (coef U) 0 P with hM
  have hdec : ∀ x : EnergySpace, EW N R (M x).1 ≤ EW N R x.1 := fun x => by
    have h1 := EW_decay h hr hN hR1 hRk h.per_pos (hC.good.mild_evo 0 x h.per_pos.le)
    rw [hC.good.evo_self] at h1
    have h2 : Real.exp (-(P - 0) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [h.per_pos])
    have h3 : 0 ≤ EW N R x.1 := (sq_nonneg _).trans (EW_pos N R hN0 x.1)
    exact h1.trans (mul_le_of_le_one_left h3 h2)
  have e1 : M v.re = z.re • v.re - z.im • v.im := by have := congrArg Complexify.re hv; rwa [complexifyCLM_re, complex_smul_re] at this
  have e2 : M v.im = z.re • v.im + z.im • v.re := by have := congrArg Complexify.im hv; rwa [complexifyCLM_im, complex_smul_im] at this
  have h1 := add_le_add (hdec v.re) (hdec v.im)
  rw [e1, e2] at h1
  have h2 := EW_bilin N R hN0 z.re z.im v.re.1 v.im.1
  have h3 : EW N R (z.re • v.re - z.im • v.im).1 + EW N R (z.re • v.im + z.im • v.re).1 = (z.re ^ 2 + z.im ^ 2) * (EW N R v.re.1 + EW N R v.im.1) := h2
  rw [h3] at h1
  have hpos : 0 < EW N R v.re.1 + EW N R v.im.1 := by
    have a1 := EW_pos N R hN0 v.re.1
    have a2 := EW_pos N R hN0 v.im.1
    have a3 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv0; positivity
    rw [norm_sq_eq] at a3
    have b1 : ‖v.re.1‖ = ‖v.re‖ := rfl
    have b2 : ‖v.im.1‖ = ‖v.im‖ := rfl
    rw [b1] at a1; rw [b2] at a2; linarith
  have h4 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have h5 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← h5] at h4
  exact (sq_le_one_iff₀ (norm_nonneg z)).1 h4

end NoFeller.Spectral
