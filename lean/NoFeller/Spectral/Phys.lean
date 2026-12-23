-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Unique
import Mathlib

@[expose] public section

/-!
# Mild solutions in physical variables

If `f` is a mild solution in similarity variables then `z(t) = t^{-1/2} f(log t, x/√t)` is a mild solution of the heat
equation with the source `div g`, `g(t) = t^{-1/2} (dilate of G(log t))`.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- Mild solutions of `∂_t z = Δz - P div g` in physical variables. -/
structure MildPh (g : ℝ → Ten) (a b : ℝ) (z : ℝ → L2Field) : Prop where
  cont : ContinuousOn z (Icc a b)
  eq : ∀ s t, a ≤ s → s ≤ t → t ≤ b → z t = heatV (t - s) (z s) - ∫ r in Ioo s t, driftT (t - r) (g r)

theorem MildPh.mono {g : ℝ → Ten} {a b a' b' : ℝ} {z : ℝ → L2Field} (h : MildPh g a b z) (ha : a ≤ a') (hb : b' ≤ b) :
    MildPh g a' b' z :=
  ⟨h.cont.mono (Icc_subset_Icc ha hb), fun s t h1 h2 h3 => h.eq s t (ha.trans h1) h2 (h3.trans hb)⟩

theorem MildPh.congr {g g' : ℝ → Ten} {a b : ℝ} {z z' : ℝ → L2Field} (h : MildPh g a b z) (hz : ∀ t ∈ Icc a b, z' t = z t)
    (hg : ∀ t ∈ Icc a b, g' t = g t) : MildPh g' a b z' := by
  refine ⟨h.cont.congr hz, fun s t h1 h2 h3 => ?_⟩
  rw [hz t ⟨h1.trans h2, h3⟩, hz s ⟨h1, h2.trans h3⟩, h.eq s t h1 h2 h3]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by
    simp only [hg r ⟨h1.trans hr.1.le, hr.2.le.trans h3⟩]

/-- Dilation of tensors. -/
noncomputable def dlT (c : ℝ) (g : Ten) : Ten := fun j k => dl c (g j k)

theorem driftT_dlT {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (g : Ten) : driftT t (dlT c g) = c • dl c (driftT (c ^ 2 * t) g) := by
  rw [driftT_apply, driftT_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => driftJK_dil ht hc j k (g j k)

/-- The field in physical variables. -/
noncomputable def toPh (f : ℝ → EnergySpace) (t : ℝ) : L2Field := dl (ce (Real.log t)) (f (Real.log t)).1

/-- The source in physical variables. -/
noncomputable def toPhT (G : ℝ → Ten) (t : ℝ) : Ten := ce (Real.log t) • dlT (ce (Real.log t)) (G (Real.log t))

theorem continuousOn_log' {σ τ : ℝ} : ContinuousOn Real.log (Icc (Real.exp σ) (Real.exp τ)) :=
  Real.continuousOn_log.mono fun _ hs => ((Real.exp_pos σ).trans_le hs.1).ne'

theorem log_mem {σ τ s : ℝ} (hs : s ∈ Icc (Real.exp σ) (Real.exp τ)) : Real.log s ∈ Icc σ τ := by
  have h0 := (Real.exp_pos σ).trans_le hs.1
  exact ⟨(Real.le_log_iff_exp_le h0).2 hs.1, (Real.log_le_iff_le_exp h0).2 hs.2⟩

/-- Dilations by a continuous factor act continuously. -/
theorem continuousOn_dl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {l : X → ℝ} {v : X → Lp E 2 (volume : Measure Space3)} (hl : ContinuousOn l S) (hv : ContinuousOn v S) :
    ContinuousOn (fun x => dl (ce (l x)) (v x)) S := by
  intro x hx
  have h1 : ∀ᶠ y in 𝓝[S] x, l y < l x + 1 := (hl x hx).eventually_lt_const (by linarith)
  refine tendsto_clm_apply_of_bdd (A := fun y => (dl (ce (l y)) : Lp E 2 (volume : Measure Space3) →L[ℝ] _))
    (M := Real.sqrt (Real.exp ((l x + 1) / 2))) ?_ (tendsto_dil (ce_pos _) ((continuous_ce.tendsto _).comp (hl x hx)) _) (hv x hx)
  filter_upwards [h1] with y hy
  refine (norm_dil_le _).trans (Real.sqrt_le_sqrt ?_)
  rw [abs_of_pos (ce_pos _), ce, ← Real.exp_neg, neg_neg]
  exact Real.exp_le_exp.2 (by linarith)

theorem continuousOn_toPh {f : ℝ → EnergySpace} {σ τ : ℝ} (hf : ContinuousOn f (Icc σ τ)) :
    ContinuousOn (toPh f) (Icc (Real.exp σ) (Real.exp τ)) :=
  continuousOn_dl continuousOn_log' (continuous_subtype_val.comp_continuousOn (hf.comp continuousOn_log' fun _ hs => log_mem hs))

theorem continuousOn_toPhT {G : ℝ → Ten} {σ τ : ℝ} (hG : ContinuousOn G (Icc σ τ)) :
    ContinuousOn (toPhT G) (Icc (Real.exp σ) (Real.exp τ)) := by
  refine (continuous_ce.comp_continuousOn continuousOn_log').smul ?_
  refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
  refine continuousOn_dl continuousOn_log' ?_
  exact (cmp j k).continuous.comp_continuousOn (hG.comp continuousOn_log' fun _ hs => log_mem hs)

/-- One layer of the Duhamel integral. -/
theorem dl_KT {t r : ℝ} (hr : r < t) (g : Ten) : dl (ce t) (KT (t - r) g).1 =
    Real.exp r • driftT (Real.exp t - Real.exp r) (ce r • dlT (ce r) g) := by
  have h1 : 0 < Real.exp t - Real.exp r := sub_pos.2 (Real.exp_lt_exp.2 hr)
  have e1 : ce t * Real.exp ((t - r) / 2) = ce r := by unfold ce; rw [← Real.exp_add]; congr 1; ring
  have e2 : ce r ^ 2 * (Real.exp t - Real.exp r) = Real.exp (t - r) - 1 := by
    unfold ce; rw [← Real.exp_nat_mul, mul_sub, ← Real.exp_add, ← Real.exp_add]
    rw [show ((2 : ℕ) : ℝ) * -(r / 2) + t = t - r by push_cast; ring, show ((2 : ℕ) : ℝ) * -(r / 2) + r = 0 by push_cast; ring, Real.exp_zero]
  have e3 : Real.exp r * (ce r * ce r) = 1 := by unfold ce; rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  rw [KT_coe (sub_pos.2 hr), dil_dil (ce_pos t).ne', e1, map_smul, driftT_dlT h1 (ce_pos r), e2, smul_smul, smul_smul, mul_assoc, e3, one_smul]

/-- Mild solutions in similarity variables are mild in physical variables. -/
theorem mild_toPh {G : ℝ → Ten} {σ τ : ℝ} {f : ℝ → EnergySpace} (h : freeSys.Mild G σ τ f) (hG : ContinuousOn G (Icc σ τ)) :
    MildPh (toPhT G) (Real.exp σ) (Real.exp τ) (toPh f) := by
  refine ⟨continuousOn_toPh h.cont, fun s' t' h1 h2 h3 => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, Real.exp s = s' := ⟨Real.log s', Real.exp_log ((Real.exp_pos σ).trans_le h1)⟩
  obtain ⟨t, rfl⟩ : ∃ t, Real.exp t = t' := ⟨Real.log t', Real.exp_log ((Real.exp_pos s).trans_le h2)⟩
  rw [Real.exp_le_exp] at h1 h2 h3
  have h' := h.restrictLeft hG h1
  have hG' : ContinuousOn G (Icc s t) := hG.mono (Icc_subset_Icc h1 h3)
  have h4 := h'.eq t ⟨h2, h3⟩
  set L : EnergySpace →L[ℝ] L2Field := (dl (ce t)).comp SolenoidalSubmodule.subtypeL with hL
  have hi := freeSys.integrableOn_K hG'
  have h5 := congrArg L h4
  rw [map_sub, ← L.integral_comp_comm hi] at h5
  have e1 : L (f t) = toPh f (Real.exp t) := by rw [toPh, Real.log_exp]; rfl
  have e2 : L (freeSys.S (t - s) (f s)) = heatV (Real.exp t - Real.exp s) (toPh f (Real.exp s)) := by
    rw [toPh, Real.log_exp, heatV_dil (sub_nonneg.2 (Real.exp_le_exp.2 h2)) (ce_pos s)]
    change dl (ce t) (freeT (t - s) (f s)).1 = _
    rw [freeT_coe (sub_nonneg.2 h2), dil_dil (ce_pos t).ne']
    have e3 : ce t * Real.exp ((t - s) / 2) = ce s := by unfold ce; rw [← Real.exp_add]; congr 1; ring
    have e4 : ce s ^ 2 * (Real.exp t - Real.exp s) = Real.exp (t - s) - 1 := by
      unfold ce; rw [← Real.exp_nat_mul, mul_sub, ← Real.exp_add, ← Real.exp_add]
      rw [show ((2 : ℕ) : ℝ) * -(s / 2) + t = t - s by push_cast; ring, show ((2 : ℕ) : ℝ) * -(s / 2) + s = 0 by push_cast; ring, Real.exp_zero]
    rw [e3, e4]
  rw [e1, e2] at h5
  rw [h5]
  congr 1
  -- the substitution
  have h6 := integral_image_eq_integral_abs_deriv_smul (s := Ioo s t) (f := Real.exp) (f' := Real.exp) measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => driftT (Real.exp t - r) (toPhT G r))
  have h7 : Real.exp '' Ioo s t = Ioo (Real.exp s) (Real.exp t) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨Real.exp_lt_exp.2 hy.1, Real.exp_lt_exp.2 hy.2⟩
    · intro hx
      have h0 := (Real.exp_pos s).trans hx.1
      exact ⟨Real.log x, ⟨(Real.lt_log_iff_exp_lt h0).2 hx.1, (Real.log_lt_iff_lt_exp h0).2 hx.2⟩, Real.exp_log h0⟩
  rw [h7] at h6
  rw [h6]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [abs_of_pos (Real.exp_pos r), toPhT, Real.log_exp]
  exact dl_KT hr.2 (G r)

/-- The background in physical variables. -/
noncomputable def uPh (U : ℝ → Space3 → Space3) (t : ℝ) (x : Space3) : Space3 := ce (Real.log t) • U (Real.log t) (ce (Real.log t) • x)

theorem Bdd.dil {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) {c : ℝ} (hc : 0 ≤ c) : Bdd (fun x => c • V (c • x)) (c * C) :=
  ⟨(hV.meas.comp (measurable_const_smul c)).const_smul c, fun x => by
    rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hV.bound _) hc⟩

/-- The flux of the linearized equation in physical variables. -/
theorem toPhT_flux {U : ℝ → Space3 → Space3} {C : ℝ} (hU : ∀ τ, Bdd (U τ) C) (f : ℝ → EnergySpace) (t : ℝ) :
    toPhT (fun r => coef U r (f r)) t = fluxT (uPh U t) (toPh f t) := by
  set c := ce (Real.log t) with hc
  have hc0 : 0 < c := ce_pos _
  funext j k
  refine Lp.ext ?_
  change ((c • dl c (fluxT (U (Real.log t)) (f (Real.log t)).1 j k) : L2Scalar) : Space3 → ℝ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul c (dl c (fluxT (U (Real.log t)) (f (Real.log t)).1 j k)),
    dil_ae c (fluxT (U (Real.log t)) (f (Real.log t)).1 j k), ae_comp_smul hc0.ne' (fluxT_ae (hU (Real.log t)) (f (Real.log t)).1 j k),
    fluxT_ae ((hU (Real.log t)).dil hc0.le) (toPh f t) j k, dil_ae c (f (Real.log t)).1] with x h1 h2 h3 h4 h5
  have h6 : toPh f t x = c • (f (Real.log t)).1 (c • x) := h5
  rw [h1, Pi.smul_apply, h2, h3]
  refine Eq.trans ?_ h4.symm
  rw [h6]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

end NoFeller.Spectral
