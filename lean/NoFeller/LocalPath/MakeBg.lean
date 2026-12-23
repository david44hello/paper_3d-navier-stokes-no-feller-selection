-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.MakeSol
import Mathlib

@[expose] public section

/-!
# The background near the center, from the family on the domain
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ}

theorem separable_S2 (D : Dom) : SecondCountableTopology (S2 D) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

theorem V_jt (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) : JT (Ioo 0 1) (Metric.closedBall 0 (1 / 8)) (Function.uncurry (F.V b)) where
  isOpen := isOpen_Ioo
  compact := isCompact_closedBall _ _
  smooth := (F.smooth b hb).mono (prod_mono Ioo_subset_Ioc_self le_rfl)
  zero := fun q hq y hy => V_zero F hb (Ioo_subset_Ioc_self hq) (by
    rw [mem_closedBall_zero_iff, not_le] at hy
    linarith)

theorem V_bgf (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Bgf (F.V b s) where
  smooth := V_contDiff F hb hs
  supp := (F.support b hb s hs).trans (Metric.ball_subset_ball hρ'.le)
  div := F.div_free b hb s hs

theorem dtV_eq (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x : E3) : dtV (F.V b) s x = deriv (fun r => F.V b r x) s :=
  (dV_eq F hb hs x).deriv.symm

/-- The equation of the background near the center. -/
theorem beq_of (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {pV : E3 → ℝ} {Dm : Fin 3 → E3 → E3}
    (hp : pV =ᵐ[volume] onB (1 / 4) (pressD D (tenT F hρ' hb s))) (hD : ∀ j, Dm j =ᵐ[volume] onB (1 / 4) (F.defect b s j)) :
    Beq (F.V b s) (dtV (F.V b) s) pV Dm where
  dV_mem := by
    have h1 : dtV (F.V b) s = fun x => deriv (fun r => F.V b r x) s := funext fun x => dtV_eq F hb hs x
    rw [h1]
    exact (dV_contDiff F hb hs).continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_ball (dV_tsupport F hρ' hb hs))
  pV_mem := (memLp_congr_ae hp).2 (onB_memLp (by norm_num) (Lp.memLp _))
  D_mem := fun j => (memLp_congr_ae (hD j)).2 (onB_memLp (by norm_num) (Lp.memLp _))
  eqn := fun φ hφ => by
    have hs' := Ioo_subset_Ioc_self hs
    rw [← back_all (F := F) hρ' hb hs (hφ.test (D := D))]
    refine (int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_).symm
    · obtain ⟨h1, h2, h3, h4⟩ := hφ.on hx
      obtain ⟨k1, k2, k3, k4⟩ := hφ.off hb
      rw [h1, h2, h4, k1, k2, k4]
      simp
    · obtain ⟨k1, k2, k3, k4⟩ := hφ.off hb
      rw [k1, k2, k4]
      simp
    · have h5 : ∀ᵐ x ∂D.vol, x ∈ Metric.ball (0 : E3) (1 / 4) → pV x = pressD D (tenT F hρ' hb s) x ∧ ∀ j, Dm j x = F.defect b s j x := by
        refine ae_mono (vol_le D) ?_
        filter_upwards [hp, ae_all_iff.2 hD] with x h1 h2 hb
        refine ⟨by rw [h1, onB_in _ hb], fun j => by rw [h2 j, onB_in _ hb]⟩
      filter_upwards [h5, ae_mem_cell D] with x h6 hc hbx
      obtain ⟨h1, h2, h3, h4⟩ := hφ.on hc
      obtain ⟨k1, k2⟩ := h6 hbx
      have e1 : vb F b s x = F.V b s x := by rw [vb, ext_apply_cell D _ hc]
      have e2 : lap3 (vb F b s) x = lap3 (F.V b s) x := lap3_congr (ext_eventuallyEq D (V_tsupport F hρ' hb hs') hc)
      have e3 : dvb F b s x = dtV (F.V b) s x := by rw [dvb, ext_apply_cell D _ hc, dtV_eq F hb hs]
      rw [h1, h2, h4, k1, e1, e2, e3]
      simp only [k2]

/-- **The background near the center.** -/
theorem exists_bgp (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) : ∃ (pV : ℝ → E3 → ℝ) (Dm : ℝ → Fin 3 → E3 → E3),
    BgP (F.V b) pV Dm ∧ Measurable (Function.uncurry pV) ∧ (∀ j, Measurable fun q : ℝ × E3 => Dm q.1 j q.2) ∧
      ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 1)), (∀ j, Dm s j =ᵐ[volume] onB (1 / 4) (F.defect b s j)) ∧
        pV s =ᵐ[volume] onB (1 / 4) (pressD D (tenT F hρ' hb s)) := by
  have h2c := separable_L2 D
  have h2s := separable_S2 D
  letI : MeasurableSpace (S2 D) := borel _
  haveI : BorelSpace (S2 D) := ⟨rfl⟩
  have hm : ∀ j, AEStronglyMeasurable (fun r => F.defect b r j) ((volume : Measure ℝ).restrict (Ioo 0 1)) := fun j =>
    (F.defect_meas b hb j).mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  choose d hd hdU using fun j => joint_version (U := (hm j).mk _) fun v => ((hm j).stronglyMeasurable_mk.dist stronglyMeasurable_const).measurable
  have hae : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 1)), ∀ j, d j s =ᵐ[D.vol] F.defect b s j := by
    filter_upwards [ae_all_iff.2 fun j => (hm j).ae_eq_mk] with s hs j
    rw [hs j]
    exact hdU j s
  -- the tensor
  have hVm := Vc_meas F hb
  have hco : ∀ {f : ℝ → E3 → E3}, Measurable (Function.uncurry f) → ∀ i : Fin 3, Measurable fun q : ℝ × E3 => f q.1 q.2 i := fun hf i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.comp hf
  set f : Fin 3 × Fin 3 → ℝ → E3 → ℝ := fun ik s x => Vc F b s x ik.1 * Vc F b s x ik.2 - d ik.2 s x ik.1 with hf
  have hfm : ∀ ik, Measurable (Function.uncurry (f ik)) := fun ik => ((hco hVm ik.1).mul (hco hVm ik.2)).sub (hco (hd ik.2) ik.1)
  have hfL : ∀ ik s, MemLp (f ik s) 2 D.vol := fun ik s =>
    (VcVc_mem F hρ' hb s ik.1 ik.2).sub (coordD ((memLp_congr_ae (hdU ik.2 s)).2 (Lp.memLp _)) ik.1)
  have hUm : ∀ ik, Measurable fun s => (hfL ik s).toLp (f ik s) := fun ik => meas_of_dist fun v => curve_meas (hfm ik) (hfL ik) v
  have hPm : ∀ v : S2 D, Measurable fun s => dist (pressD D (WithLp.toLp 2 fun ik => (hfL ik s).toLp (f ik s))) v := fun v => by
    have h1 : Continuous fun c : Fin 3 × Fin 3 → S2 D => dist (pressD D (WithLp.toLp 2 c)) v :=
      ((pressD D).continuous.comp (PiLp.continuous_toLp 2 _)).dist continuous_const
    exact h1.measurable.comp (measurable_pi_iff.2 hUm)
  obtain ⟨q, hq, hqU⟩ := joint_version hPm
  have key : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 1)), (∀ j, onB (1 / 4) (d j s) =ᵐ[volume] onB (1 / 4) (F.defect b s j)) ∧
      onB (1 / 4) (q s) =ᵐ[volume] onB (1 / 4) (pressD D (tenT F hρ' hb s)) := by
    filter_upwards [hae] with s hs
    refine ⟨fun j => onB_ae (D := D) (hs j), onB_ae (D := D) ?_⟩
    have h1 : (WithLp.toLp 2 fun ik => (hfL ik s).toLp (f ik s) : T2 D) = tenT F hρ' hb s := by
      rw [tenT]
      congr 1
      funext ik
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [hs ik.2] with x hx
      simp only [hf, tenB, hx]
    rw [← h1]
    exact hqU s
  have e0 : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] {k : ℝ → E3 → F}, Measurable (Function.uncurry k) →
      Measurable (Function.uncurry fun s x => onB (1 / 4) (k s) x) := fun hk => by
    have := onB_joint hk 0
    simpa only [sub_zero] using this
  refine ⟨fun s => onB (1 / 4) (q s), fun s j => onB (1 / 4) (d j s), ⟨V_jt F hρ' hb, fun s hs => V_bgf F hρ' hb (Ioo_subset_Ioc_self hs), ?_⟩,
    e0 hq, fun j => e0 (hd j), key⟩
  filter_upwards [key, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  exact beq_of F hρ' hb hsI hs.2 hs.1

end NoFeller.Pth
