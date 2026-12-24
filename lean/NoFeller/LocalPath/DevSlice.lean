-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevTime
public import NoFeller.LocalPath.Dev
import Mathlib

@[expose] public section

/-!
# The deviation at one time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- A real function with support near the center and its extension. -/
theorem scal_on {φ : E3 → ℝ} (h : tsupport φ ⊆ Metric.ball 0 (1 / 4)) {x : E3} (hx : x ∈ Stp.cell D) :
    D.ext φ x = φ x ∧ fderiv ℝ (D.ext φ) x = fderiv ℝ φ x ∧ (∀ i k, pd2 (D.ext φ) i k x = pd2 φ i k x) ∧ lapS (D.ext φ) x = lapS φ x := by
  have hs : tsupport φ ⊆ Metric.ball 0 (1 / 2) := h.trans (Metric.ball_subset_ball (by norm_num))
  have h1 := ext_eventuallyEq D hs hx
  have h2 : ∀ i k, pd2 (D.ext φ) i k x = pd2 φ i k x := fun i k => by
    have h3 : (fun z => fderiv ℝ (D.ext φ) z (ej i)) =ᶠ[𝓝 x] fun z => fderiv ℝ φ z (ej i) := by
      filter_upwards [h1.eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq]
    rw [pd2, pd2, h3.fderiv_eq]
  exact ⟨ext_cell φ hx, fderiv_ext hs hx, h2, by rw [lapS_eq_pd2, lapS_eq_pd2]; exact Finset.sum_congr rfl fun i _ => h2 i i⟩

theorem scal_off {φ : E3 → ℝ} (h : tsupport φ ⊆ Metric.ball 0 (1 / 4)) {x : E3} (hx : x ∉ Metric.ball (0 : E3) (1 / 4)) :
    φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ (∀ i k, pd2 φ i k x = 0) ∧ lapS φ x = 0 := by
  have h1 : φ =ᶠ[𝓝 x] fun _ => 0 := by
    have h2 : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds fun h' => hx (h h')
    filter_upwards [h2] with y hy using image_eq_zero_of_notMem_tsupport hy
  have h2 : ∀ i k, pd2 φ i k x = 0 := fun i k => by
    have h3 : (fun z => fderiv ℝ φ z (ej i)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h1.eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq]
      simp
    rw [pd2, h3.fderiv_eq]
    simp
  exact ⟨h1.eq_of_nhds, by rw [h1.fderiv_eq]; simp, h2, by rw [lapS_eq_pd2]; exact Finset.sum_eq_zero fun i _ => h2 i i⟩

/-- Local values of a field near the center. -/
theorem loc_ae {F : Type*} [NormedAddCommGroup F] {v : E3 → F} {w : E3 → F} (hw : w =ᵐ[volume] onB (1 / 4) v) :
    ∀ᵐ x ∂D.vol, x ∈ Metric.ball (0 : E3) (1 / 4) → v x = w x := by
  refine ae_mono (vol_le D) ?_
  filter_upwards [hw] with x hx hb
  rw [hx, onB_in _ hb]

theorem pd2_cs {φ : E3 → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (i k : Fin 3) : Continuous (pd2 φ i k) ∧ HasCompactSupport (pd2 φ i k) :=
  ⟨(contDiff_pd (contDiff_pd h1 (ej i)) (ej k)).continuous, (h2.fderiv_apply ℝ (ej i)).fderiv_apply ℝ (ej k)⟩

/-- The pressure of `u` near the center. -/
theorem press_u {u : D.H} {p : E3 → ℝ} (hp : D.IsPressure u p) {uL : E3 → E3} {pL : E3 → ℝ} (hu : uL =ᵐ[volume] onB (1 / 4) u.1) (hpL : pL =ᵐ[volume] onB (1 / 4) p)
    (um : MemLp uL 2 (volume : Measure E3)) {φ : E3 → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ Metric.ball 0 (1 / 4)) :
    ∫ x, pL x * lapS φ x = -∑ i, ∑ k, ∫ x, uL x i * uL x k * pd2 φ i k x := by
  have hs : tsupport φ ⊆ Metric.ball 0 (1 / 2) := h3.trans (Metric.ball_subset_ball (by norm_num))
  have h4 := hp.equation (D.ext φ) (isTest_ext D h1 hs)
  have e1 : ∫ x, p x * lapS (D.ext φ) x ∂D.vol = ∫ x, pL x * lapS φ x := by
    refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
    · rw [(scal_on h3 hx).2.2.2, (scal_off h3 hb).2.2.2, mul_zero]
    · rw [(scal_off h3 hb).2.2.2, mul_zero]
    · filter_upwards [loc_ae (D := D) hpL, ae_mem_cell D] with x hx hc hb
      rw [(scal_on h3 hc).2.2.2, hx hb]
  have e2 : ∫ x, ∑ i, ∑ j, u.1 x i * u.1 x j * fderiv ℝ (fun z => fderiv ℝ (D.ext φ) z (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) ∂D.vol
      = ∫ x, ∑ i, ∑ k, uL x i * uL x k * pd2 φ i k x := by
    refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have := (scal_on h3 hx).2.2.1 j i
      rw [(scal_off h3 hb).2.2.1 j i] at this
      change _ * pd2 (D.ext φ) j i x = 0
      rw [this, mul_zero]
    · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [(scal_off h3 hb).2.2.1 i j, mul_zero]
    · filter_upwards [loc_ae (D := D) hu, ae_mem_cell D] with x hx hc hb
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := (scal_on h3 hc).2.2.1 j i
      change _ * pd2 (D.ext φ) j i x = _
      rw [this, hx hb, pd2_comm h1 j i]
  have hi : ∀ i k, Integrable fun x => uL x i * uL x k * pd2 φ i k x := fun i k => by
    refine (mul_int (coord_mem um i) (cs_smul (coord_mem um k) (pd2_cs h1 h2 i k).1 (pd2_cs h1 h2 i k).2)).congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring
  rw [← e1, h4, e2, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hi i k

variable {lam : ℝ} {Q : Profile lam} {ρ : ℝ} (F : CutFamily Q D ρ) {b : ℝ}

/-- The pressure of the background near the center. -/
theorem press_V (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} {pV : E3 → ℝ} {Dm : Fin 3 → E3 → E3}
    (hp : pV =ᵐ[volume] onB (1 / 4) (pressD D (tenT F hρ' hb s))) (hD : ∀ j, Dm j =ᵐ[volume] onB (1 / 4) (F.defect b s j))
    {φ : E3 → ℝ} (h1 : ContDiff ℝ ∞ φ) (h3 : tsupport φ ⊆ Metric.ball 0 (1 / 4)) :
    ∫ x, pV x * lapS φ x = -∑ i, ∑ k, ∫ x, (Vc F b s x i * Vc F b s x k - Dm k x i) * pd2 φ i k x := by
  have hs : tsupport φ ⊆ Metric.ball 0 (1 / 2) := h3.trans (Metric.ball_subset_ball (by norm_num))
  have h4 := pressD_eq (tenT F hρ' hb s) (isTest_ext D h1 hs)
  have e1 : ∫ x, pressD D (tenT F hρ' hb s) x * lapS (D.ext φ) x ∂D.vol = ∫ x, pV x * lapS φ x := by
    refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
    · rw [(scal_on h3 hx).2.2.2, (scal_off h3 hb).2.2.2, mul_zero]
    · rw [(scal_off h3 hb).2.2.2, mul_zero]
    · filter_upwards [loc_ae (D := D) hp, ae_mem_cell D] with x hx hc hb
      rw [(scal_on h3 hc).2.2.2, hx hb]
  rw [← e1, h4]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  refine int_dom (fun x hx hb => ?_) (fun x hb => ?_) ?_
  · rw [(scal_on h3 hx).2.2.1, (scal_off h3 hb).2.2.1, mul_zero]
  · rw [(scal_off h3 hb).2.2.1, mul_zero]
  · filter_upwards [loc_ae (D := D) (hD k), tenT_ae F hρ' hb s (i, k), ae_mem_cell D] with x hx ht hc hb
    rw [(scal_on h3 hc).2.2.1, ht, tenB, hx hb]

/-- **The data at one time.** -/
theorem slice_dev (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {pV : E3 → ℝ} {Dm : Fin 3 → E3 → E3}
    (hp : pV =ᵐ[volume] onB (1 / 4) (pressD D (tenT F hρ' hb s))) (hD : ∀ j, Dm j =ᵐ[volume] onB (1 / 4) (F.defect b s j))
    {u : D.H} {p : E3 → ℝ} (hpr : D.IsPressure u p) {uL : E3 → E3} {pL : E3 → ℝ} {gL : Fin 3 → E3 → E3} (hu : uL =ᵐ[volume] onB (1 / 4) u.1)
    (hpL : pL =ᵐ[volume] onB (1 / 4) p) (hz : ∀ x, 1 / 4 ≤ ‖x‖ → uL x = 0) (hF : Fld uL gL) (h4 : ∫⁻ x, ‖uL x‖ₑ ^ 4 < ⊤)
    (hpm : MemLp pL 2 (volume : Measure E3)) :
    Slice (Vc F b s) (fun x => uL x - Vc F b s x) Dm (fun x => pL x - pV x) := by
  have hs' := Ioo_subset_Ioc_self hs
  have hV := V_bgf F hρ' hb hs'
  rw [← Vc_eq F b hs'] at hV
  have hB := beq_of F hρ' hb hs hp hD
  have mw : MemLp (fun x => uL x - Vc F b s x) 2 (volume : Measure E3) := hF.mem.sub hV.fld.mem
  constructor
  · exact mw
  · have := four_add hF.mem h4 hV.smooth.continuous.neg hV.compact.neg
    simpa only [Pi.neg_apply, ← sub_eq_add_neg] using this
  · intro x hx
    rw [hz x hx, show Vc F b s x = 0 from zero_of_supp hV.supp (by rw [mem_ball_zero_iff]; linarith), sub_zero]
  · exact hB.D_mem
  · exact hpm.sub hB.pV_mem
  · exact hV.smooth.continuous.aestronglyMeasurable
  · obtain ⟨C, hC⟩ := hV.smooth.continuous.bounded_above_of_compact_support hV.compact
    calc ∫⁻ x in Metric.ball (0 : E3) (1 / 4), ‖Vc F b s x‖ₑ ^ 2 * ‖uL x - Vc F b s x‖ₑ ^ 2
        ≤ ∫⁻ x, ENNReal.ofReal C ^ 2 * ‖uL x - Vc F b s x‖ₑ ^ 2 := (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x =>
          mul_le_mul_left (pow_le_pow_left₀ zero_le (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC x)) 2) _)
      _ < ⊤ := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), ← lint_sq mw.aestronglyMeasurable]
          exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top mw.eLpNorm_lt_top)
  · intro φ h1 h2 h3
    have e1 := press_u hpr hu hpL hF.mem h1 h2 h3
    have e2 := press_V F hρ' hb hp hD h1 h3
    have hl := isTest_lapS (D := Dom.space) (φ := φ) ⟨h1, fun _ => h2, fun h => absurd rfl h⟩
    have i1 : Integrable fun x => pL x * lapS φ x := mul_int hpm (hl.memLp 2)
    have i2 : Integrable fun x => pV x * lapS φ x := mul_int hB.pV_mem (hl.memLp 2)
    simp only [sub_mul (pL _)]
    rw [integral_sub i1 i2, e1, e2, neg_sub_neg, ← neg_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := pd2_cs h1 h2 i k
    have j1 : ∀ {f : E3 → E3}, MemLp f 2 (volume : Measure E3) → Integrable fun x => f x i * f x k * pd2 φ i k x := fun {f} hf => by
      refine (mul_int (coord_mem hf i) (cs_smul (coord_mem hf k) hc.1 hc.2)).congr (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    have j2 : Integrable fun x => (Vc F b s x i * Vc F b s x k - Dm k x i) * pd2 φ i k x := by
      refine ((j1 hV.fld.mem).sub (mul_int (coord_mem (hB.D_mem k) i) (hc.1.memLp_of_hasCompactSupport hc.2))).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [← integral_sub (j1 hF.mem) j2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.sub_apply]
    ring

/-- The right side of the equation of the deviation. -/
theorem fluxT_dev {V dV uL : E3 → E3} {pL pV : E3 → ℝ} {Dm : Fin 3 → E3 → E3} (hV : Bgf V) (hB : Beq V dV pV Dm) (hu : MemLp uL 2 (volume : Measure E3))
    (hpm : MemLp pL 2 (volume : Measure E3)) {φ : E3 → E3} (hφ : CTest φ) :
    fluxT V (fun x => uL x - V x) Dm (fun x => pL x - pV x) φ = driftP uL pL φ - ∫ x, inner ℝ (dV x) (φ x) := by
  have h0 : Dom.space.IsTest φ := isTest_space_vec.2 hφ.1
  have hV0 : Dom.space.IsTest V := isTest_space_vec.2 ⟨hV.smooth, hV.compact⟩
  have a1 := IV.of (driftP_int hu hpm hφ.1)
  have a2 := IV.of (int_inner hB.dV_mem (h0.memLp 2))
  have a3 := IV.of (int_inner ((isTest_lap3 hV0).memLp 2) (h0.memLp 2))
  have a4 := IV.of (int_inner hV.fld.mem ((isTest_lap3 h0).memLp 2))
  have e1 : ∫ x, (inner ℝ (lap3 V x) (φ x) : ℝ) = ∫ x, inner ℝ (V x) (lap3 φ x) := integral_lap_comm (D := Dom.space) hV0 h0
  have i5 : Integrable fun x => (inner ℝ (V x) (fderiv ℝ φ x (V x)) : ℝ) := test_quad (D := Dom.space) hV0 hV0.per h0.per
  have i6 : Integrable fun x => ∑ j, (inner ℝ (Dm j x) (fderiv ℝ φ x (ej j)) : ℝ) :=
    integrable_finsetSum _ fun j _ => int_inner (hB.D_mem j) ((isTest_fderiv h0 (ej j)).memLp 2)
  have i7 : Integrable fun x => pV x * div3 φ x := mul_int hB.pV_mem ((isTest_div3 h0).memLp 2)
  have i8 : Integrable fun x => (inner ℝ (dV x - lap3 V x) (φ x) : ℝ) := int_inner (hB.dV_mem.sub ((isTest_lap3 hV0).memLp 2)) (h0.memLp 2)
  have a5 : IV (fun x => (inner ℝ (dV x - lap3 V x) (φ x) : ℝ) - inner ℝ (V x) (fderiv ℝ φ x (V x))
      + (∑ j, inner ℝ (Dm j x) (fderiv ℝ φ x (ej j))) - pV x * div3 φ x) 0 := ⟨((i8.sub i5).add i6).sub i7, hB.eqn φ hφ⟩
  have key := ((a1.sub a2).add a5).add (a3.sub a4)
  rw [fluxT]
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (key.val.trans ?_)
  · simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  · rw [e1]
    change driftP uL pL φ - _ + 0 + _ = _
    ring

end NoFeller.Pth
