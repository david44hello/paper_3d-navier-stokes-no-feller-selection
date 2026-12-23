-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundGamma

@[expose] public section

/-!
# Section 6: the energy identity at one time, the algebra
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- The weak gradient as a relation between inner products. -/
theorem isWeakGrad_iff (u : D.L2) (G : Fin 3 → D.L2) : D.IsWeakGrad u G ↔
    ∀ (φ : E3 → E3) (h : D.IsTest φ) (i : Fin 3),
      (inner ℝ (G i) (tL h) : ℝ) = -inner ℝ u (tL (isTest_fderiv h (ej i))) := by
  simp only [inner_tL]
  exact Iff.rfl

theorem weakGrad_sub {u v : D.L2} {G H : Fin 3 → D.L2} (hu : D.IsWeakGrad u G)
    (hv : D.IsWeakGrad v H) : D.IsWeakGrad (u - v) fun i => G i - H i := by
  rw [isWeakGrad_iff] at hu hv ⊢
  intro φ h i
  rw [inner_sub_left, inner_sub_left, hu φ h i, hv φ h i]
  ring

theorem weakGrad_VH (hρ' : ρ < 1 / 8) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) :
    D.IsWeakGrad (F.VH b q).1
      fun j => tL (isTest_fderiv (vb_solTest F hρ' hb hq).1 (ej j)) := by
  have hv := (vb_solTest F hρ' hb hq).1
  rw [isWeakGrad_iff]
  intro φ h i
  rw [inner_eq_integral _ _ (tL_ae (isTest_fderiv hv (ej i))) (tL_ae h),
    inner_eq_integral _ _ (VH_ae F hb hq) (tL_ae (isTest_fderiv h (ej i))), integral_parts hv h.per,
    neg_neg]

theorem sum_enorm_lt_top (v : Fin 3 → D.L2) : ∑ j, ‖v j‖ₑ ^ 2 < ⊤ :=
  ENNReal.sum_lt_top.2 fun _ _ => ENNReal.pow_lt_top enorm_lt_top

theorem sum_enorm_toReal (v : Fin 3 → D.L2) : (∑ j, ‖v j‖ₑ ^ 2).toReal = ∑ j, ‖v j‖ ^ 2 := by
  rw [ENNReal.toReal_sum fun _ _ => (ENNReal.pow_lt_top enorm_lt_top).ne]
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.toReal_pow, toReal_enorm]

theorem enorm_sq_coords (v : E3) : ‖v‖ₑ ^ 2 = ∑ j, ‖v j‖ₑ ^ 2 := by
  have h : ∀ {E : Type} [NormedAddCommGroup E] (x : E), ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) :=
    fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h, EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun j _ => (h _).symm

theorem KeyCoef.pot_eq {b q : ℝ} (c : KeyCoef F f b q) (w : D.H) :
    pot F f b q w = ∑ j, ‖c.N j w.1‖ₑ ^ 2 := by
  have h1 : ∀ j, ‖c.N j w.1‖ₑ ^ 2 = ∫⁻ x, ‖c.N j w.1 x‖ₑ ^ 2 ∂D.vol := fun j => enorm_sq_L2 _
  simp only [h1]
  rw [← lintegral_finsetSum' _ fun j _ => (Lp.aestronglyMeasurable _).enorm.pow_const 2, pot]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun j => c.N_ae j w.1] with x hx
  simp only [hx, enorm_smul, mul_pow]
  rw [← Finset.sum_mul, ← enorm_sq_coords, mul_comm]

theorem KeyCoef.res2_eq {b q : ℝ} (c : KeyCoef F f b q) : res2 F f b q = ∑ j, ‖c.R j‖ₑ ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [enorm_sq_L2]
  refine lintegral_congr_ae ?_
  filter_upwards [c.R_ae j] with x hx
  rw [hx]

/-- The energy identity and Young's inequality, in terms of inner products. -/
theorem young_sum (G dV N R : Fin 3 → D.L2) {X : ℝ}
    (h : ∑ j, inner ℝ (dV j) (G j - dV j) + X + ∑ j, inner ℝ (N j) (G j - dV j)
      + ∑ j, inner ℝ (R j) (G j - dV j) = 0) :
    ∑ j, ‖G j - dV j‖ ^ 2 ≤ 2 * ∑ j, ‖G j‖ ^ 2 + 2 * (X - ∑ j, inner ℝ (G j) (dV j))
      + 2 * ∑ j, ‖N j‖ ^ 2 + 2 * ∑ j, ‖R j‖ ^ 2 := by
  have h1 : ∑ j, ‖G j - dV j‖ ^ 2 = ∑ j, ‖G j‖ ^ 2 - ∑ j, inner ℝ (G j) (dV j)
      - (∑ j, inner ℝ (dV j) (G j - dV j) : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (dV j)]
    ring
  have hy : ∀ a v : D.L2, (inner ℝ v a : ℝ) ≤ ‖v‖ ^ 2 + 1 / 4 * ‖a‖ ^ 2 := fun a v =>
    (real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖v‖ - 1 / 2 * ‖a‖)])
  have h2 : ∀ v : Fin 3 → D.L2, (∑ j, inner ℝ (v j) (G j - dV j) : ℝ)
      ≤ ∑ j, ‖v j‖ ^ 2 + 1 / 4 * ∑ j, ‖G j - dV j‖ ^ 2 := fun v => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hy _ _
  linarith [h2 N, h2 R]

theorem key_bound' (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ, D.IsSolTest ψ ∧ eLpNorm (fun x => g.1 x - ψ x) 2 D.vol ≤ ENNReal.ofReal δ ∧
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, ∀ u : D.H, D.dissip u < ⊤ →
        D.dissip (dev F g b q u) < ⊤ ∧ pot F f b q (dev F g b q u) < ⊤ ∧
        (D.dissip (dev F g b q u)).toReal ≤ 2 * (D.dissip u).toReal
          + 2 * (D.drift u (vb F b q) + D.drift u ψ + D.pair (dev F g b q u) (dvb F b q))
          + 2 * (pot F f b q (dev F g b q u)).toReal + 2 * (res2 F f b q).toReal
          + δ * (1 + ‖u‖ ^ 2 + (D.dissip u).toReal) := by
  obtain ⟨ψ, hψ, hψg, hΓ⟩ := exists_psi hf hδ
  refine ⟨ψ, hψ, hψg, fun b hb q hq u hu => ?_⟩
  have hq' : q ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hv := (vb_solTest F hρ' hb hq').1
  obtain ⟨G, hG, hGd⟩ := exists_weakGrad hu
  obtain ⟨c, hcV, hcd⟩ := exists_coef (F := F) hρ' hf hb hq
  have hcd' : ∀ j, c.dV j = tL (isTest_fderiv hv (ej j)) + hf.dL j := fun j => congrFun hcd j
  set w : D.H := dev F g b q u with hw
  have hwu : w.1 + c.V = u.1 := by
    rw [hcV]
    change u.1 - (F.VH b q).1 - g.1 + ((F.VH b q).1 + g.1) = u.1
    abel
  have hwG : D.IsWeakGrad w.1 fun j => G j - c.dV j := by
    have h1 := weakGrad_sub (weakGrad_sub hG (weakGrad_VH (F := F) hρ' hb hq')) hf.weakGrad
    have h2 : (fun j => G j - c.dV j)
        = fun j => G j - tL (isTest_fderiv hv (ej j)) - hf.dL j := by
      funext j
      rw [hcd', sub_sub]
    rw [h2]
    exact h1
  have hform := c.form_zero hρ' hf hb hq w hwG
  rw [KeyCoef.form, hwu] at hform
  have hdw := dissip_eq hwG
  refine ⟨hdw ▸ sum_enorm_lt_top _, c.pot_eq w ▸ sum_enorm_lt_top _, ?_⟩
  have hM : (inner ℝ u.1 (c.M u.1) : ℝ) = ∫ x, inner ℝ (u.1 x) (fderiv ℝ (vb F b q) x (u.1 x)) ∂D.vol
      + ∫ x, inner ℝ (u.1 x) (fderiv ℝ f x (u.1 x)) ∂D.vol := by
    obtain ⟨K, -, hK⟩ := (isTest_fd hv).bdd
    rw [← integral_add (integrable_quad (memLp_top_of_cont (isTest_fd hv).smooth.continuous hK) u.1)
      (integrable_quad (memLp_top_of_cont hf.cont_fderiv hf.dbound) u.1),
      inner_eq_integral _ _ (Eventually.of_forall fun _ => rfl) (c.M_ae u.1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [vt_fderiv hρ' hf hb hq', add_apply, inner_add_right]
  have hpair : D.pair w (dvb F b q) = inner ℝ w.1 c.dt :=
    (inner_eq_integral _ _ (Eventually.of_forall fun _ => rfl) c.dt_ae).symm
  have hdr := drift_parts u hG hv
  have hsum : ∑ j, (inner ℝ (G j) (c.dV j) : ℝ)
      = ∑ j, inner ℝ (G j) (tL (isTest_fderiv hv (ej j))) + ∑ j, inner ℝ (G j) (hf.dL j) := by
    simp only [hcd', inner_add_right, Finset.sum_add_distrib]
  have hy := young_sum G c.dV (fun j => c.N j w.1) c.R (X := inner ℝ u.1 (c.M u.1) + inner ℝ w.1 c.dt)
    (by linarith)
  have hg := hΓ u G hG
  rw [gam] at hg
  rw [hdw, hGd, c.pot_eq w, c.res2_eq, sum_enorm_toReal, sum_enorm_toReal, sum_enorm_toReal,
    sum_enorm_toReal, hpair, hdr]
  rw [hsum, hM] at hy
  linarith

end NoFeller.Stp
