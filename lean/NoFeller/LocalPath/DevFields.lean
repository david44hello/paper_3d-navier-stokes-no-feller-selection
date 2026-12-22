-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevRaw
import Mathlib

@[expose] public section

/-!
# The fields of the deviation at almost every time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {lam : ℝ} {Q : Profile lam} {ρ : ℝ} {ι : Type}

open Classical in
/-- The gradient of the background, zero for the times outside `(0, 1)`. -/
noncomputable def gVm (F : CutFamily Q D ρ) (b s : ℝ) (j : Fin 3) (x : E3) : E3 := if s ∈ Ioo (0 : ℝ) 1 then pdv (F.V b s) j x else 0

theorem gVm_eq (F : CutFamily Q D ρ) (b : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (j : Fin 3) : gVm F b s j = pdv (F.V b s) j := by
  funext x
  rw [gVm, ite_eq_left hs]

theorem gVm_meas (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (j : Fin 3) : Measurable fun q : ℝ × E3 => gVm F b q.1 j q.2 := by
  have hJ := V_jt F hρ' hb
  have h1 : ContinuousOn (fun q : ℝ × E3 => fderiv ℝ (Function.uncurry (F.V b)) q (0, ej j)) (Ioo 0 1 ×ˢ univ) := (hJ.dir (0, ej j)).smooth.continuousOn
  have hm : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)) := measurableSet_Ioo.prod MeasurableSet.univ
  classical
  have h2 : (fun q : ℝ × E3 => gVm F b q.1 j q.2) = (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)).piecewise
      (fun q : ℝ × E3 => fderiv ℝ (Function.uncurry (F.V b)) q (0, ej j)) fun _ => 0 := by
    funext q
    by_cases hq : q.1 ∈ Ioo (0 : ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ (show q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3) from ⟨hq, mem_univ _⟩), gVm_eq F b hq]
      exact hJ.fderiv_slice hq q.2 (ej j)
    · rw [piecewise_eq_of_notMem _ _ _ fun h => hq h.1, gVm, ite_eq_right hq]
  rw [h2]
  exact h1.measurable_piecewise continuousOn_const hm

/-- The norm near the center is at most the norm on the domain. -/
theorem norm_near {F : Type*} [NormedAddCommGroup F] {v : E3 → F} {w : E3 → F} (hw : w =ᵐ[volume] onB (1 / 4) v) (hv : AEStronglyMeasurable v D.vol) :
    (∫⁻ x, ‖w x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ eLpNorm v 2 D.vol := by
  rw [← sqrt_sq' (eLpNorm v 2 D.vol), lint_sq hv]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (onB_lint (D := D) v two_ne_zero)
  filter_upwards [hw] with x hx
  rw [hx]

/-- The size of the pressure of the background. -/
theorem pressV_le (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ‖pressD D (tenT F hρ' hb s)‖ₑ ≤ 9 * (x4 D (VH' F b s).1 + ∑ j, ‖F.defect b s j‖ₑ) := by
  refine pressD_enorm _ fun ik => ?_
  have hVt := Vc_test F hρ' hb s
  have hVm : AEStronglyMeasurable (Vc F b s) D.vol := hVt.1.continuous.aestronglyMeasurable
  have e1 : x4 D (VH' F b s).1 = x4 D (Vc F b s) := x4_congr (by rw [VH'_eq F hs]; exact VH_Vc F hb hs)
  have m1 := VcVc_mem F hρ' hb s ik.1 ik.2
  have m2 : MemLp (fun x => F.defect b s ik.2 x ik.1) 2 D.vol := coordD (Lp.memLp (F.defect b s ik.2)) ik.1
  change ‖(tenB_mem F hρ' hb s ik).toLp _‖ₑ ≤ _
  rw [Lp.enorm_toLp, e1]
  have h1 : eLpNorm (tenB F b s ik) 2 D.vol ≤ eLpNorm (fun x => Vc F b s x ik.1 * Vc F b s x ik.2) 2 D.vol + eLpNorm (fun x => F.defect b s ik.2 x ik.1) 2 D.vol :=
    eLpNorm_sub_le (f := fun x => Vc F b s x ik.1 * Vc F b s x ik.2) (g := fun x => F.defect b s ik.2 x ik.1) (μ := D.vol) (p := 2) (by norm_num)
  refine h1.trans (add_le_add (prod_le hVm ik.1 ik.2) ?_)
  have h2 : eLpNorm (fun x => F.defect b s ik.2 x ik.1) 2 D.vol ≤ ‖F.defect b s ik.2‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_mono_ae m2.aestronglyMeasurable (Eventually.of_forall fun x => PiLp.norm_apply_le _ _)
  exact h2.trans (Finset.single_le_sum (f := fun j => ‖F.defect b s j‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ ik.2))

namespace Raw

variable {F : CutFamily Q D ρ} {Φ : Diffusion D ι} {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ}
    {Dm : ℝ → Fin 3 → E3 → E3} (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm)

include R in
/-- **The fields at almost every time.** -/
theorem slices : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (ε : ℝ) T)),
    (Slice (Vc F b s) (fun x => uL s x - Vc F b s x) (Dm s) (fun x => pL s x - pV s x) ∧
      (∀ j, MemLp (fun x => gL s j x - gVm F b s j x) 2 (volume : Measure E3)) ∧
      WG (1 / 4) (fun x => uL s x - Vc F b s x) fun j x => gL s j x - gVm F b s j x) ∧
    topS (fun x => uL s x - Vc F b s x) (fun x => pL s x - pV s x)
      ≤ 9 * x4 D (UD ε u s).1 + 9 * (x4 D (VH' F b s).1 + ∑ j, ‖F.defect b s j‖ₑ) + x4 D (WD F b ε u s).1 ∧
    ∑ j, ∫⁻ x, ‖gL s j x - gVm F b s j x‖ₑ ^ 2 ≤ D.dissip (WD F b ε u s) := by
  have hsub : Ioo (ε : ℝ) T ⊆ Ioo 0 1 := fun s hs => R.time (Ioo_subset_Icc_self hs)
  have k1 := ae_restrict_of_ae_restrict_of_subset hsub R.link
  have k2 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self (a := (ε : ℝ)) (b := T)) (R.solT R.ε_le).slice
  have k3 := ae_shift ε (R.pd.good (T - ε).toNNReal)
  rw [R.end_eq R.ε_le] at k3
  have k3' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self (a := (ε : ℝ)) (b := T)) k3
  filter_upwards [k1, k2, k3', ae_restrict_mem measurableSet_Ioo] with s h1 h2 h3 hsI
  have hs := hsub hsI
  have hs' := Ioo_subset_Ioc_self hs
  have hV := V_bgf F hρ' hb hs'
  have hVc := Vc_eq F b hs'
  have hgV := gVm_eq F b hs
  obtain ⟨⟨h4, hpr⟩, hdis⟩ := h3
  refine ⟨⟨slice_dev F hρ' hb hs h1.2 h1.1 hpr (R.near.u_ae s) (Eventually.of_forall fun x => by rw [R.near.p_eq s]) (R.near.u_zero s) h2.1 h2.2.1 h2.2.2, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    rw [hgV]
    exact (h2.1.sub hV).gmem j
  · simp only [hgV, hVc]
    exact (h2.1.sub hV).wg
  · -- the pressure and the fourth power
    have m1 : MemLp (pL s) 2 (volume : Measure E3) := h2.2.2
    have m2 : MemLp (pV s) 2 (volume : Measure E3) := (beq_of F hρ' hb hs h1.2 h1.1).pV_mem
    have q1 : (∫⁻ x, ‖pL s x - pV s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ (∫⁻ x, ‖pL s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) + (∫⁻ x, ‖pV s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      have e : ∀ {f : E3 → ℝ}, AEStronglyMeasurable f (volume : Measure E3) → (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := fun hf => by
        rw [← lint_sq hf, sqrt_sq']
      have hsm : AEStronglyMeasurable (fun x => pL s x - pV s x) (volume : Measure E3) := (m1.sub m2).aestronglyMeasurable
      rw [e hsm, e m1.aestronglyMeasurable, e m2.aestronglyMeasurable]
      exact eLpNorm_sub_le (f := pL s) (g := pV s) (p := 2) (by norm_num)
    have q2 : (∫⁻ x, ‖pL s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 9 * x4 D (UD ε u s).1 :=
      (norm_near (D := D) (v := p (s - ε).toNNReal) (Eventually.of_forall fun x => by rw [R.near.p_eq s]) hpr.mem.aestronglyMeasurable).trans (press_le hpr h4)
    have q3 : (∫⁻ x, ‖pV s x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 9 * (x4 D (VH' F b s).1 + ∑ j, ‖F.defect b s j‖ₑ) := by
      refine (norm_near (D := D) h1.2 (Lp.aestronglyMeasurable _)).trans ?_
      rw [← Lp.enorm_def]
      exact pressV_le F hρ' hb hs'
    have q4 : (∫⁻ x, ‖uL s x - Vc F b s x‖ₑ ^ 4) ^ (1 / 2 : ℝ) ≤ x4 D (WD F b ε u s).1 :=
      ENNReal.rpow_le_rpow (lint_near (D := D) (R.w_ae (Ioo_subset_Icc_self hsI)) (by norm_num)) (by norm_num)
    rw [topS]
    exact add_le_add (q1.trans (add_le_add q2 q3)) q4
  · -- the gradient
    obtain ⟨G, hG, -⟩ := exists_weakGrad hdis
    have hH := weakGrad_VH (F := F) hρ' hb hs'
    have hW : D.IsWeakGrad (WD F b ε u s).1 fun j => G j - tL (isTest_fderiv (vb_solTest F hρ' hb hs').1 (ej j)) := by
      have := weakGrad_sub hG hH
      rw [← VH'_eq F hs'] at this
      exact this
    rw [dissip_eq hW]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [enorm_sq_L2]
    refine lint_near (D := D) ?_ two_ne_zero
    have e1 := R.near.g_ae s j
    rw [wgrad_eq hG] at e1
    have e2 : ∀ᵐ x ∂D.vol, (G j - tL (isTest_fderiv (vb_solTest F hρ' hb hs').1 (ej j)) : D.L2) x = G j x - pdv (F.V b s) j x := by
      filter_upwards [Lp.coeFn_sub (G j) (tL (isTest_fderiv (vb_solTest F hρ' hb hs').1 (ej j))), tL_ae (isTest_fderiv (vb_solTest F hρ' hb hs').1 (ej j)),
        ae_mem_cell D] with x h5 h6 h7
      rw [h5, Pi.sub_apply, h6, vb, fderiv_ext (V_tsupport F hρ' hb hs') h7]
      rfl
    filter_upwards [e1, onB_ae (D := D) e2] with x h5 h6
    rw [h6, h5, hgV]
    by_cases hx : x ∈ Metric.ball (0 : E3) (1 / 4)
    · rw [onB_in _ hx, onB_in _ hx]
    · have h7 : pdv (F.V b s) j x = 0 := by
        rw [pdv, fderiv_zero_of_supp hV.supp fun h => hx (Metric.ball_subset_ball (by norm_num) h)]
        rfl
      rw [onB_out _ hx, onB_out _ hx, h7, sub_zero]

end Raw

end NoFeller.Pth
