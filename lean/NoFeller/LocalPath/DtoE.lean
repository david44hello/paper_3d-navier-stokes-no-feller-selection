-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.SolAll
import Mathlib

@[expose] public section

/-!
# From the domain to `ℝ³` near the center: one time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- Integrals of functions that agree near the center and vanish elsewhere. -/
theorem int_dom {f f' : E3 → ℝ} (h0 : ∀ x ∈ Stp.cell D, x ∉ Metric.ball (0 : E3) (1 / 4) → f x = 0) (h0' : ∀ x, x ∉ Metric.ball (0 : E3) (1 / 4) → f' x = 0)
    (h : ∀ᵐ x ∂D.vol, x ∈ Metric.ball (0 : E3) (1 / 4) → f x = f' x) : ∫ x, f x ∂D.vol = ∫ x, f' x := by
  rw [integral_ball_dom (by norm_num) h0, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0']
  have h1 : ∀ᵐ x ∂D.vol.restrict (Metric.ball (0 : E3) (1 / 4)), f x = f' x := (ae_restrict_iff' measurableSet_ball).2 h
  rw [vol_restrict_ball (by norm_num)] at h1
  exact integral_congr_ae h1

theorem ae_ball {P : E3 → Prop} (h : ∀ᵐ x ∂D.vol, P x) : ∀ᵐ x : E3, x ∈ Metric.ball (0 : E3) (1 / 4) → P x := by
  have h1 : ∀ᵐ x ∂D.vol.restrict (Metric.ball (0 : E3) (1 / 4)), P x := ae_restrict_of_ae h
  rw [vol_restrict_ball (by norm_num)] at h1
  exact (ae_restrict_iff' measurableSet_ball).1 h1

theorem onB_ae {F : Type*} [NormedAddCommGroup F] {f g : E3 → F} (h : f =ᵐ[D.vol] g) : onB (1 / 4) f =ᵐ[volume] onB (1 / 4) g := by
  filter_upwards [ae_ball h] with x hx
  by_cases hb : x ∈ Metric.ball (0 : E3) (1 / 4)
  · rw [onB, onB, indicator_of_mem hb, indicator_of_mem hb, hx hb]
  · rw [onB, onB, indicator_of_notMem hb, indicator_of_notMem hb]

theorem onB_in {F : Type*} [NormedAddCommGroup F] (f : E3 → F) {x : E3} (hx : x ∈ Metric.ball (0 : E3) (1 / 4)) : onB (1 / 4) f x = f x :=
  indicator_of_mem hx _

theorem onB_out {F : Type*} [NormedAddCommGroup F] (f : E3 → F) {x : E3} (hx : x ∉ Metric.ball (0 : E3) (1 / 4)) : onB (1 / 4) f x = 0 :=
  indicator_of_notMem hx _

theorem onB_lint {F : Type*} [NormedAddCommGroup F] (f : E3 → F) {n : ℕ} (hn : n ≠ 0) : ∫⁻ x, ‖onB (1 / 4) f x‖ₑ ^ n ≤ ∫⁻ x, ‖f x‖ₑ ^ n ∂D.vol := by
  have h1 : ∀ x, ‖onB (1 / 4) f x‖ₑ ^ n = (Metric.ball (0 : E3) (1 / 4)).indicator (fun x => ‖f x‖ₑ ^ n) x := fun x => by
    by_cases hx : x ∈ Metric.ball (0 : E3) (1 / 4)
    · rw [onB_in f hx, indicator_of_mem hx]
    · rw [onB_out f hx, indicator_of_notMem hx, enorm_zero, zero_pow hn]
  simp only [h1]
  rw [lintegral_indicator measurableSet_ball, ← lintegral_ball_dom (D := D) (by norm_num)]
  exact setLIntegral_le_lintegral _ _

/-- A test near the center and its periodic extension. -/
theorem CTest.test {φ : E3 → E3} (h : CTest φ) : D.IsTest (D.ext φ) := isTest_ext D h.1.1 (h.2.trans (Metric.ball_subset_ball (by norm_num)))

theorem CTest.on {φ : E3 → E3} (h : CTest φ) {x : E3} (hx : x ∈ Stp.cell D) :
    D.ext φ x = φ x ∧ fderiv ℝ (D.ext φ) x = fderiv ℝ φ x ∧ lap3 (D.ext φ) x = lap3 φ x ∧ div3 (D.ext φ) x = div3 φ x := by
  have hs : tsupport φ ⊆ Metric.ball 0 (1 / 2) := h.2.trans (Metric.ball_subset_ball (by norm_num))
  exact ⟨ext_cell φ hx, fderiv_ext hs hx, lap3_congr (ext_eventuallyEq D hs hx), div3_congr (ext_eventuallyEq D hs hx)⟩

theorem CTest.off {φ : E3 → E3} (h : CTest φ) {x : E3} (hx : x ∉ Metric.ball (0 : E3) (1 / 4)) :
    φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ lap3 φ x = 0 ∧ div3 φ x = 0 := by
  have h1 : φ =ᶠ[𝓝 x] fun _ => 0 := by
    have h2 : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds fun h' => hx (h.2 h')
    filter_upwards [h2] with y hy using image_eq_zero_of_notMem_tsupport hy
  refine ⟨h1.eq_of_nhds, by rw [h1.fderiv_eq]; simp, ?_, ?_⟩
  · rw [lap3_congr h1]
    simp [lap3]
  · rw [div3_congr h1]
    simp [div3]

/-- Pairings with tests near the center. -/
theorem pair_loc {v : E3 → E3} {w : E3 → E3} (hw : w =ᵐ[volume] onB (1 / 4) v) {φ : E3 → E3} (h : CTest φ) :
    ∫ x, (inner ℝ (v x) (D.ext φ x) : ℝ) ∂D.vol = ∫ x, inner ℝ (w x) (φ x) := by
  rw [pair_onB (by norm_num) v (fun x hx => (h.off hx).1) fun x hx => (h.on hx).1]
  refine integral_congr_ae ?_
  filter_upwards [hw] with x hx
  rw [hx]

/-- The weak gradient near the center, for equal fields. -/
theorem WG.congr {R : ℝ} {u v : E3 → E3} {g k : Fin 3 → E3 → E3} (h : WG R u g) (hu : v =ᵐ[volume] u) (hg : ∀ j, k j =ᵐ[volume] g j) : WG R v k :=
  fun i η h1 h2 => by
    have e1 : ∫ x, (inner ℝ (k i x) (η x) : ℝ) = ∫ x, inner ℝ (g i x) (η x) := integral_congr_ae (by
      filter_upwards [hg i] with x hx
      rw [hx])
    have e2 : ∫ x, (inner ℝ (v x) (fderiv ℝ η x (ej i)) : ℝ) = ∫ x, inner ℝ (u x) (fderiv ℝ η x (ej i)) := integral_congr_ae (by
      filter_upwards [hu] with x hx
      rw [hx])
    rw [e1, e2, h i η h1 h2]

/-- A solenoidal field with a gradient on the domain is a field of the class near the center. -/
theorem fld_of_dom (v : D.H) {G : Fin 3 → D.L2} (hG : D.IsWeakGrad v.1 G) {w : E3 → E3} {g : Fin 3 → E3 → E3} (hw : w =ᵐ[volume] onB (1 / 4) v.1)
    (hg : ∀ j, g j =ᵐ[volume] onB (1 / 4) (G j)) : Fld w g where
  mem := (memLp_congr_ae hw).2 (onB_memLp (by norm_num) (Lp.memLp v.1))
  gmem := fun j => (memLp_congr_ae (hg j)).2 (onB_memLp (by norm_num) (Lp.memLp (G j)))
  wg := (WG_of_dom (by norm_num) hG).congr hw hg
  div := fun φ h1 h2 h3 => by
    have hs : tsupport φ ⊆ Metric.ball 0 (1 / 2) := h3.trans (Metric.ball_subset_ball (by norm_num))
    have h4 := pair_grad v (isTest_ext D h1 hs)
    rw [Dom.pair] at h4
    rw [← h4]
    refine (int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_).symm
    · rw [inner_gradient_right, fderiv_ext hs hx, fderiv_zero_of_supp h3 hb]
      simp
    · rw [fderiv_zero_of_supp h3 hb]
      rfl
    · have h5 : ∀ᵐ x : E3, x ∈ Metric.ball (0 : E3) (1 / 4) → w x = v.1 x := by
        filter_upwards [hw] with x hx hb
        rw [hx, onB_in _ hb]
      have h6 : ∀ᵐ x ∂D.vol, x ∈ Metric.ball (0 : E3) (1 / 4) → w x = v.1 x := ae_mono (vol_le D) h5
      filter_upwards [h6, ae_mem_cell D] with x hx hc hb
      rw [inner_gradient_right, fderiv_ext hs hc, hx hb]
      simp
  dens := fun δ hδ => by
    obtain ⟨φ, hφ, h1, h2⟩ := exists_sol_approx D v G hG hδ
    have hc5 : ContDiff ℝ ∞ (cutR (1 / 5)) := contDiff_cutR _
    have hone : ∀ x : E3, ‖x‖ < 1 / 10 → (fun x => cutR (1 / 5) x • φ x) =ᶠ[𝓝 x] φ := fun x hx => by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [cutR_one (by norm_num) (by change ‖y‖ < 1 / 10 at hy; linarith), one_smul]
    have hsm : ∀ {f : E3 → E3} {f' : E3 → E3} {k : E3 → E3} {k' : E3 → E3}, f =ᵐ[volume] onB (1 / 4) f' → (∀ x, ‖x‖ < 1 / 10 → k x = k' x) →
        AEStronglyMeasurable (fun x => f' x - k' x) D.vol → eLpNorm (fun x => f' x - k' x) 2 D.vol < δ → mss (1 / 10) (fun x => f x - k x) ^ (1 / 2 : ℝ) ≤ δ := by
      intro f f' k k' hf hk hm hlt
      refine le_trans ?_ hlt.le
      rw [← sqrt_sq' (eLpNorm _ 2 D.vol), lint_sq hm]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      refine le_trans (le_of_eq ?_) (mss_le_dom (D := D) (R := 1 / 10) (by norm_num) fun x => f' x - k' x)
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem measurableSet_ball] with x h3 h4
      rw [mem_ball_zero_iff] at h4
      rw [h3, onB_in _ (by rw [mem_ball_zero_iff]; linarith), hk x h4]
    refine ⟨fun x => cutR (1 / 5) x • φ x, ⟨⟨hc5.smul hφ.1.smooth, cpt_smul' _ (compact_cutR (by norm_num))⟩, ?_⟩, fun x hx => ?_, ?_, fun j => ?_⟩
    · exact (supp_smul _ _).trans ((tsupport_cutR (by norm_num)).trans (Metric.closedBall_subset_ball (by norm_num)))
    · rw [div3_congr (hone x hx)]
      exact hφ.2 x
    · exact hsm hw (fun x hx => (hone x hx).eq_of_nhds) ((Lp.aestronglyMeasurable v.1).sub (hφ.1.memLp 2).aestronglyMeasurable) h1
    · exact hsm (hg j) (fun x hx => by rw [(hone x hx).fderiv_eq]) ((Lp.aestronglyMeasurable (G j)).sub ((isTest_fderiv hφ.1 (ej j)).memLp 2).aestronglyMeasurable) (h2 j)

/-- The right side of the equation near the center. -/
theorem rhs_loc {u : D.H} {p : E3 → ℝ} (hg : Good u p) {w : E3 → E3} {q : E3 → ℝ} (hw : w =ᵐ[volume] onB (1 / 4) u.1) (hq : q =ᵐ[volume] onB (1 / 4) p)
    {φ : E3 → E3} (h : CTest φ) : rhsP D u p (D.ext φ) = driftP w q φ := by
  rw [rhsP, Dom.drift, ← integral_add (drift_integrable h.test u) (p_int hg.press.mem (isTest_div3 h.test)), driftP]
  refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
  · obtain ⟨h1, h2, h3, h4⟩ := h.on hx
    obtain ⟨k1, k2, k3, k4⟩ := h.off hb
    rw [h2, h3, h4, k2, k3, k4]
    simp
  · obtain ⟨k1, k2, k3, k4⟩ := h.off hb
    rw [k2, k3, k4]
    simp
  · have h5 : ∀ᵐ x ∂D.vol, x ∈ Metric.ball (0 : E3) (1 / 4) → w x = u.1 x ∧ q x = p x := by
      refine ae_mono (vol_le D) ?_
      filter_upwards [hw, hq] with x h1 h2 hb
      rw [h1, h2, onB_in _ hb, onB_in _ hb]
      exact ⟨rfl, rfl⟩
    filter_upwards [h5, ae_mem_cell D] with x h6 hc hb
    obtain ⟨h1, h2, h3, h4⟩ := h.on hc
    obtain ⟨k1, k2⟩ := h6 hb
    rw [h2, h3, h4, k1, k2]

end NoFeller.Pth
