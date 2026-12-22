-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Rep
public import NoFeller.Spectral.Cpt
public import NoFeller.Spectral.GlobCurve
public import NoFeller.Spectral.Radius
import Mathlib

@[expose] public section

/-!
# The unstable background with its mode
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.FredholmRiesz NavierStokesPrevalence.FredholmRiesz.Complexify
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P C lam : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

/-- The mode without its growth factor. -/
noncomputable def Bm (lam : ℝ) (f : ℝ → EnergySpace) (τ : ℝ) (y : E3) : E3 := Real.exp (-(lam * τ)) • Bs f τ y

theorem Glob.smC (h : Back P U A) {f : ℝ → EnergySpace} (hf : Glob U f) (lam a b : ℝ) : SmC (Bm lam f) (Icc a b) := by
  refine ⟨fun t _ => (hf.contDiff_slice h t).const_smul _, fun i w => ?_⟩
  obtain ⟨D, hD, h1⟩ := hf.words h a b i w
  refine ⟨fun t => Real.exp (-(lam * t)) • D t, (by fun_prop : Continuous fun t : ℝ => Real.exp (-(lam * t))).continuousOn.smul hD, fun t ht => ?_⟩
  have e : (pdw w fun y => Bm lam f t y i) = fun x => Real.exp (-(lam * t)) * pdw w (fun y => Bs f t y i) x := by
    funext x
    have h2 := pdw_scale (contDiff_comp_i (hf.contDiff_slice h t) i) 1 (Real.exp (-(lam * t))) w x
    simp only [one_smul, one_pow, mul_one] at h2
    exact h2
  rw [e]
  filter_upwards [Lp.coeFn_smul (Real.exp (-(lam * t))) (D t), h1 t ht] with x a b
  rw [a, Pi.smul_apply, b, smul_eq_mul]

/-- Two representatives with the same class agree. -/
theorem Bs_comb (h : Back P U A) {f f₁ f₂ : ℝ → EnergySpace} (hf : Glob U f) (h₁ : Glob U f₁) (h₂ : Glob U f₂) {s t a b : ℝ}
    (e : f s = a • f₁ t + b • f₂ t) : Bs f s = fun y => a • Bs f₁ t y + b • Bs f₂ t y := by
  have c1 := (hf.contDiff_slice h s).continuous
  have c2 : Continuous fun y => a • Bs f₁ t y + b • Bs f₂ t y :=
    ((h₁.contDiff_slice h t).continuous.const_smul a).add ((h₂.contDiff_slice h t).continuous.const_smul b)
  refine (c1.ae_eq_iff_eq volume c2).1 ?_
  have e' : (f s).1 = a • (f₁ t).1 + b • (f₂ t).1 := congrArg Subtype.val e
  filter_upwards [hf.ae h s, h₁.ae h t, h₂.ae h t, Lp.coeFn_add (a • (f₁ t).1) (b • (f₂ t).1), Lp.coeFn_smul a (f₁ t).1, Lp.coeFn_smul b (f₂ t).1]
    with x a1 a2 a3 a4 a5 a6
  rw [← a1, e', a4, Pi.add_apply, a5, a6, Pi.smul_apply, Pi.smul_apply, a2, a3]

/-- The coefficients that occur: unit complex numbers, real ones if the eigenvalue is real. -/
def coefS (z : ℂ) : Set (ℝ × ℝ) := (fun c : ℂ => (c.re, -c.im)) '' {c | ‖c‖ = 1 ∧ (z.im = 0 → c.im = 0)}

theorem isCompact_coefS (z : ℂ) : IsCompact (coefS z) := by
  refine IsCompact.image ?_ (Complex.continuous_re.prodMk Complex.continuous_im.neg)
  have h1 : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  by_cases hz : z.im = 0
  · have e : {c : ℂ | ‖c‖ = 1 ∧ (z.im = 0 → c.im = 0)} = Metric.sphere (0 : ℂ) 1 ∩ {c | c.im = 0} := by ext c; simp [hz]
    rw [e]; exact h1.inter_right (isClosed_eq Complex.continuous_im continuous_const)
  · have e : {c : ℂ | ‖c‖ = 1 ∧ (z.im = 0 → c.im = 0)} = Metric.sphere (0 : ℂ) 1 := by ext c; simp [hz]
    rw [e]; exact h1

/-- What the eigenvector gives: a global solution whose rescaled values run in a compact set without zero. -/
structure ModeData (U : ℝ → E3 → E3) (P lam : ℝ) (f₁ f₂ : ℝ → EnergySpace) (S : Set (ℝ × ℝ)) : Prop where
  glob₁ : Glob U f₁
  glob₂ : Glob U f₂
  cpt : IsCompact S
  period : ∀ τ, ∃ c ∈ S, ∃ t ∈ Icc 0 P, Real.exp (-(lam * τ)) • f₁ τ = Real.exp (-(lam * t)) • (c.1 • f₁ t + c.2 • f₂ t)
  ne_zero : ∀ c ∈ S, ∀ t ∈ Icc 0 P, c.1 • f₁ t + c.2 • f₂ t ≠ 0

theorem sub_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : ℝ) (x y : E) : a • x - b • y = a • x + (-b) • y := by
  rw [neg_smul, sub_eq_add_neg]

theorem exists_modeData (h : Back P U A) (hU : Bg U C) {z : ℂ} (hz : HasEig (complexifyCLM (freeSys.evo (coef U) 0 P)) z) (hz1 : 1 < ‖z‖)
    (hlam : Real.exp (lam * P) = ‖z‖) : ∃ f₁ f₂ S, ModeData U P lam f₁ f₂ S := by
  have hA := hU.good
  have hP0 := h.per_pos
  have hAP : ∀ r, coef U (r + P) = coef U r := fun r => by unfold coef; rw [h.periodic]
  have hzn : 0 < ‖z‖ := one_pos.trans hz1
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  obtain ⟨v, hv0, hv, hreal⟩ := FreeSys.exists_eigenvector_real hz
  obtain ⟨f₁, f₂, h1, h2, h3⟩ := hA.exists_glob hAP hP0 hz0 hv
  have h4 : ∀ t, 0 ≤ t → f₁ t = freeSys.evo (coef U) 0 t v.re ∧ f₂ t = freeSys.evo (coef U) 0 t v.im := fun t ht => by
    have := h3 0 t ht
    rwa [Int.cast_zero, zero_mul, add_zero, zpow_zero, one_smul] at this
  have h5 : ∀ c : ℂ, ∀ t, 0 ≤ t → freeSys.evo (coef U) 0 t (c • v).re = c.re • f₁ t + (-c.im) • f₂ t := fun c t ht => by
    rw [complex_smul_re, map_sub, map_smul, map_smul, (h4 t ht).1, (h4 t ht).2]
    exact sub_smul_eq _ _ _ _
  refine ⟨f₁, f₂, coefS z, h1, h2, isCompact_coefS z, fun τ => ?_, ?_⟩
  · set n := ⌊τ / P⌋ with hn
    set t := τ - n * P with ht
    have ht0 : 0 ≤ t := by have := (le_div_iff₀ hP0).1 (Int.floor_le (τ / P)); rw [ht]; linarith
    have htP : t ≤ P := by have := (div_lt_iff₀ hP0).1 (Int.lt_floor_add_one (τ / P)); rw [ht]; linarith
    set c : ℂ := (((‖z‖ ^ n)⁻¹ : ℝ) : ℂ) * z ^ n with hc
    have hpos : 0 < ‖z‖ ^ n := zpow_pos hzn n
    have hre : c.re = (‖z‖ ^ n)⁻¹ * (z ^ n).re := by rw [hc, Complex.re_ofReal_mul]
    have him : c.im = (‖z‖ ^ n)⁻¹ * (z ^ n).im := by rw [hc, Complex.im_ofReal_mul]
    refine ⟨(c.re, -c.im), ⟨c, ⟨?_, fun h0 => ?_⟩, rfl⟩, t, ⟨ht0, htP⟩, ?_⟩
    · rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hpos).le, norm_zpow, inv_mul_cancel₀ hpos.ne']
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h0, Complex.ofReal_im])
      rw [him, e, ← Complex.ofReal_zpow, Complex.ofReal_im, mul_zero]
    · have e1 : f₁ τ = freeSys.evo (coef U) 0 t (z ^ n • v).re := by
        rw [← (h3 n t ht0).1]; congr 1; rw [ht]; ring
      have e2 : Real.exp (-(lam * τ)) = Real.exp (-(lam * t)) * (‖z‖ ^ n)⁻¹ := by
        have e3 : ‖z‖ ^ n = Real.exp (lam * P * n) := by rw [← hlam, Real.exp_mul (lam * P) n, Real.rpow_intCast]
        rw [e3, ← Real.exp_neg, ← Real.exp_add]; congr 1; rw [ht]; ring
      rw [e1, h5 _ t ht0, e2, mul_smul, hre, him]
      congr 1
      rw [smul_add, smul_smul, smul_smul]; congr 2; ring
  · rintro _ ⟨c, ⟨hc1, hc2⟩, rfl⟩ t ht
    simp only
    rw [← h5 c t ht.1]
    exact hA.re_ne_zero hz0 hv0 hv hreal (norm_pos_iff.1 (by rw [hc1]; exact one_pos)) hc2 ht

variable {f₁ f₂ : ℝ → EnergySpace} {S : Set (ℝ × ℝ)}

theorem ModeData.period_Bm (h : Back P U A) (hM : ModeData U P lam f₁ f₂ S) (τ : ℝ) :
    ∃ c ∈ S, ∃ t ∈ Icc 0 P, Bm lam f₁ τ = fun y => c.1 • Bm lam f₁ t y + c.2 • Bm lam f₂ t y := by
  obtain ⟨c, hc, t, ht, e⟩ := hM.period τ
  refine ⟨c, hc, t, ht, ?_⟩
  have e1 : f₁ τ = (Real.exp (lam * τ) * Real.exp (-(lam * t)) * c.1) • f₁ t + (Real.exp (lam * τ) * Real.exp (-(lam * t)) * c.2) • f₂ t := by
    have e2 : f₁ τ = Real.exp (lam * τ) • Real.exp (-(lam * τ)) • f₁ τ := by rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [e2, e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc, mul_assoc]
  have e3 := Bs_comb h hM.glob₁ hM.glob₁ hM.glob₂ e1
  funext y
  have e4 : Real.exp (-(lam * τ)) * Real.exp (lam * τ) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold Bm
  rw [e3]; simp only [smul_add, smul_smul]
  congr 2
  · linear_combination (Real.exp (-(lam * t)) * c.1) * e4
  · linear_combination (Real.exp (-(lam * t)) * c.2) * e4

theorem ModeData.compact (h : Back P U A) (hM : ModeData U P lam f₁ f₂ S) : CompactRange (Bm lam f₁) :=
  compactRange_of (hM.glob₁.smC h lam 0 P) (hM.glob₂.smC h lam 0 P) isCompact_Icc hM.cpt (hM.period_Bm h)

theorem ModeData.lower (h : Back P U A) (hM : ModeData U P lam f₁ f₂ S) :
    ∃ R > 0, ∃ c > 0, ∀ τ, c ≤ ∫ y in Metric.ball (0 : E3) R, ‖Bm lam f₁ τ y‖ ^ 2 := by
  set Φ : (ℝ × ℝ) × ℝ → EnergySpace := fun q => Real.exp (-(lam * q.2)) • (q.1.1 • f₁ q.2 + q.1.2 • f₂ q.2) with hΦ
  have hP0 := h.per_pos
  have hc : ContinuousOn Φ (S ×ˢ Icc 0 P) := by
    have hexp : Continuous fun q : (ℝ × ℝ) × ℝ => Real.exp (-(lam * q.2)) := by fun_prop
    refine hexp.continuousOn.smul (ContinuousOn.add ?_ ?_)
    · exact (continuous_fst.comp continuous_fst).continuousOn.smul ((hM.glob₁ 0 P hP0.le).cont.comp continuousOn_snd fun q hq => hq.2)
    · exact (continuous_snd.comp continuous_fst).continuousOn.smul ((hM.glob₂ 0 P hP0.le).cont.comp continuousOn_snd fun q hq => hq.2)
  have hK : IsCompact ((fun q => (Φ q).1) '' (S ×ˢ Icc 0 P)) :=
    (hM.cpt.prod isCompact_Icc).image_of_continuousOn (continuous_subtype_val.comp_continuousOn hc)
  obtain ⟨R, hR, c, hc0, h1⟩ := exists_ball hK (by
    rintro ⟨⟨c, t⟩, ⟨hcS, ht⟩, h0⟩
    have h2 : Φ (c, t) = 0 := Subtype.ext h0
    exact hM.ne_zero c hcS t ht ((smul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'))
  refine ⟨R, hR, c, hc0, fun τ => ?_⟩
  obtain ⟨c', hc', t, ht, e⟩ := hM.period τ
  refine (h1 _ ⟨(c', t), ⟨hc', ht⟩, rfl⟩).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  have e1 : (Φ (c', t)).1 = Real.exp (-(lam * τ)) • (f₁ τ).1 := (congrArg Subtype.val e).symm
  filter_upwards [hM.glob₁.ae h τ, Lp.coeFn_smul (Real.exp (-(lam * τ))) (f₁ τ).1] with y a b
  rw [e1, b, Pi.smul_apply, a]; rfl

theorem ModeData.mem (h : Back P U A) (hM : ModeData U P lam f₁ f₂ S) (τ : ℝ) : ∃ f : Dom.space.H, f.1 =ᵐ[volume] Bm lam f₁ τ := by
  refine ⟨ofE (Real.exp (-(lam * τ)) • f₁ τ), ?_⟩
  filter_upwards [hM.glob₁.ae h τ, Lp.coeFn_smul (Real.exp (-(lam * τ))) (f₁ τ).1] with y a b
  refine Eq.trans b ?_
  rw [Pi.smul_apply, a]; rfl

theorem ModeData.linSol (h : Back P U A) (hU : Bg U C) (hM : ModeData U P lam f₁ f₂ S) {f : ℝ → Dom.space.H}
    (hf : ∀ τ, (f τ).1 =ᵐ[volume] fun y => Real.exp (lam * τ) • Bm lam f₁ τ y) {σ T : ℝ} (hσT : σ ≤ T) : IsLinSol U σ T f := by
  have e : ∀ τ, toE (f τ) = f₁ τ := fun τ => by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hf τ, hM.glob₁.ae h τ] with y a b
    refine Eq.trans a ?_
    rw [b, Bm, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine mild_isLinSol hU hσT ?_
  simp only [e]
  exact hM.glob₁ σ T hσT

/-- The profile from a radius with an eigenvalue. -/
theorem nonempty_profile (h : Back P U A) (hU : Bg U C) {z : ℂ} (hz : HasEig (complexifyCLM (freeSys.evo (coef U) 0 P)) z) (hz1 : 1 < ‖z‖)
    (hlam0 : 0 < lam) (hlam : Real.exp (lam * P) = ‖z‖)
    (hpow : ∀ r > ‖z‖, ∃ K : ℝ, ∀ n : ℕ, ‖(freeSys.evo (coef U) 0 P) ^ n‖ ≤ K * r ^ n) : Nonempty (Profile lam) := by
  have hA := hU.good
  have hAP : ∀ r, coef U (r + P) = coef U r := fun r => by unfold coef; rw [h.periodic]
  obtain ⟨f₁, f₂, S, hM⟩ := exists_modeData h hU hz hz1 hlam
  exact ⟨{
    per := P
    U := U
    B := Bm lam f₁
    A := A
    per_pos := h.per_pos
    U_smooth := h.smooth
    U_periodic := h.periodic
    U_div := h.div_free
    U_bounded := h.bounded
    U_equation := h.equation
    A_smooth := h.A_smooth
    A_bound := h.A_bound
    A_homogeneous := h.A_homogeneous
    A_ne_zero := h.A_ne_zero
    remainder := h.remainder
    B_smooth := (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × E3 => Real.exp (-(lam * q.1))).smul (hM.glob₁.contDiff h)
    B_div := fun τ y => by
      have := div3_smul (hM.glob₁.contDiff_slice h τ) (Real.exp (-(lam * τ))) y
      rw [hM.glob₁.div h, mul_zero] at this
      exact this
    B_compact := hM.compact h
    B_equation := fun f hf σ T hσT => hM.linSol h hU hf hσT
    B_mem := hM.mem h
    B_lower := hM.lower h
    growth := fun β hβ => by
      obtain ⟨K, hK⟩ := hA.growth hAP h.per_pos hlam0 (by rw [hlam]; exact hpow) hβ
      refine ⟨K, fun σ T hσT f hf => ?_⟩
      have h1 := hA.mild_eq_evo (isLinSol_mild hU hσT hf) T ⟨hσT, le_rfl⟩
      rw [← norm_toE, ← norm_toE, h1]
      exact (freeSys.evo (coef U) σ T).le_of_opNorm_le (hK σ T hσT) _
    evolution := fun σ f₀ => by
      refine ⟨fun t => ofE (freeSys.evo (coef U) σ t (toE f₀)), by simp only [hA.evo_self, ofE_toE], fun T hσT => ?_⟩
      exact mild_isLinSol hU hσT (hA.mild_evo σ (toE f₀) hσT) }⟩

/-- Proposition 2.1: along the ray there is a background whose largest growth exponent is positive and as small as we like. -/
theorem profile_of_ray (Y : BackgroundRay) {δ : ℝ} (hδ : 0 < δ) : ∃ lam, 0 < lam ∧ lam < δ ∧ Nonempty (Profile lam) := by
  obtain ⟨R, hR, z, hz, hz1, hz2, hpow⟩ := exists_radius Y hδ
  obtain ⟨C, hC⟩ := bg_ray Y
  have hB := back_ray Y hR
  have hP0 := hB.per_pos
  have hzn : 0 < ‖z‖ := one_pos.trans hz1
  have h1 : 0 < Real.log ‖z‖ / PR Y R := div_pos (Real.log_pos hz1) hP0
  refine ⟨Real.log ‖z‖ / PR Y R, h1, ?_, nonempty_profile hB (hC R hR) hz hz1 h1 ?_ hpow⟩
  · rw [div_lt_iff₀ hP0]; exact (Real.log_lt_iff_lt_exp hzn).2 hz2
  · rw [div_mul_cancel₀ _ hP0.ne', Real.exp_log hzn]

end NoFeller.Spectral
