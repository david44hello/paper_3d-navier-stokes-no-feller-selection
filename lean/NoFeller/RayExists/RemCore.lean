-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RemDiff
public import NoFeller.RayExists.RemHeat
public import NoFeller.RayExists.Upgrade
import Mathlib

@[expose] public section

/-!
# The difference from the heat flow of the datum, in physical variables

`Q(t) = v(t) - e^{tΔ} A` solves the mild equation with the source of `v`. The source is in `L²`, because `v` is
in `L⁴`. So `Q` with all its derivatives in space is bounded in `L²` after every positive time, and `Q` is
Lipschitz in time with values in `L²`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-! ### Products -/

/-- The Cauchy--Schwarz inequality. -/
theorem two_mul_four {aa bb : E3 → ℝ≥0∞} (ha : Measurable aa) (hb : Measurable bb) :
    twoN (fun x => aa x * bb x) ≤ fourN aa * fourN bb := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E3) Real.HolderConjugate.two_two
    (f := fun x => aa x ^ (2 : ℝ)) (g := fun x => bb x ^ (2 : ℝ)) (ha.pow_const _).aemeasurable (hb.pow_const _).aemeasurable
  have e1 : ∀ y : ℝ≥0∞, (y ^ (2 : ℝ)) ^ (2 : ℝ) = y ^ (4 : ℝ) := fun y => by rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e1] at h
  have e2 : ∀ x, (aa x * bb x) ^ (2 : ℝ) = aa x ^ (2 : ℝ) * bb x ^ (2 : ℝ) := fun x => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have e3 : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = y ^ (1 / 4 : ℝ) := fun y => by rw [← ENNReal.rpow_mul]; norm_num
  simp only [lpN, e2]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e3, e3]

/-- Differences keep the mild formula. -/
theorem Rep.dfs {aa bb : ℝ} (l : List E3) : ∀ {ww : ℝ → E3 → E3} {HH : E3 → ℝ → E3 → E3}, Rep aa bb ww HH →
    Rep aa bb (fun t => Ray.dfs l (ww t)) fun z r => Ray.dfs l (HH z r) := by
  induction l with
  | nil => intro ww HH h; exact h
  | cons y l ih => intro ww HH h; exact ih ((h.shift_space y).sub h)

/-- What is known about the physical field and its datum. -/
structure Phy (KK : E3 → Bil E3) (kk : E3 → ℝ) (vv : ℝ → E3 → E3) (At : E3 → E3) (sn : ℕ → ℝ) (B : ℝ≥0∞) (C : ℝ) : Prop where
  ker : Ker KK kk
  mild : ∀ s0, 0 < s0 → s0 < 1 → ∃ M, 0 ≤ M ∧ Mild KK s0 1 M vv
  fin : B ≠ ⊤
  four : ∀ t ∈ Ioo (0 : ℝ) 1, fourN (fun x => ‖vv t x‖ₑ) ^ 2 ≤ B * ENNReal.ofReal (√t)⁻¹
  sgA : Sg At C
  sn_mem : ∀ n, sn n ∈ Ioo (0 : ℝ) 1
  sn_lim : Tendsto sn atTop (𝓝 0)
  lim : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : E3, Tendsto (fun n => ht (t - sn n) (vv (sn n)) x) atTop (𝓝 (ht t At x))

variable {KK : E3 → Bil E3} {kk : E3 → ℝ} {vv : ℝ → E3 → E3} {At : E3 → E3} {sn : ℕ → ℝ} {B : ℝ≥0∞} {C : ℝ}

/-- The difference from the heat flow of the datum. -/
noncomputable def Qf (vv : ℝ → E3 → E3) (At : E3 → E3) (t : ℝ) (x : E3) : E3 := vv t x - ht t At x

/-- The source. -/
def Sr (KK : E3 → Bil E3) (vv : ℝ → E3 → E3) (z : E3) (r : ℝ) (x : E3) : E3 := KK z (vv r x) (vv r x)

variable (h : Phy KK kk vv At sn B C)
include h

theorem Phy.cont {t : ℝ} (ht0 : t ∈ Ioo (0 : ℝ) 1) : Continuous (vv t) := by
  obtain ⟨M, -, hm⟩ := h.mild (t / 2) (by linarith [ht0.1]) (by linarith [ht0.2, ht0.1])
  exact (hm.slice ⟨by linarith [ht0.1], ht0.2⟩).cont

/-- The norm of a product. -/
theorem Phy.prod_le (z : E3) {a b : E3 → E3} (ca : Continuous a) (cb : Continuous b) :
    twoN (fun x => ‖KK z (a x) (b x)‖ₑ) ≤ ENNReal.ofReal (kk z) * (fourN (fun x => ‖a x‖ₑ) * fourN fun x => ‖b x‖ₑ) := by
  have b1 : ∀ x, ‖KK z (a x) (b x)‖ₑ ≤ ENNReal.ofReal (kk z) * (‖a x‖ₑ * ‖b x‖ₑ) := fun x => by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (h.ker.nonneg z)]
    exact ENNReal.ofReal_le_ofReal ((bil_le' (h.ker.le z) _ _).trans (le_of_eq (by ring)))
  have mm : Measurable fun x => ‖a x‖ₑ * ‖b x‖ₑ := ca.enorm.measurable.mul cb.enorm.measurable
  refine (isNorm_two.mono b1).trans ?_
  rw [isNorm_two.smul _ mm]
  gcongr
  exact two_mul_four ca.enorm.measurable cb.enorm.measurable

/-- The source is in `L²`. -/
theorem Phy.source_le (z : E3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    twoN (fun x => ‖Sr KK vv z r x‖ₑ) ≤ ENNReal.ofReal (kk z) * (B * ENNReal.ofReal (√r)⁻¹) := by
  refine (h.prod_le z (h.cont hr) (h.cont hr)).trans ?_
  refine mul_le_mul' le_rfl ?_
  rw [← sq]; exact h.four r hr

/-- **The difference is bounded in `L²`** up to the time zero. -/
theorem Phy.two_le {t : ℝ} (ht0 : t ∈ Ioo (0 : ℝ) 1) : twoN (fun x => ‖Qf vv At t x‖ₑ) ≤ mass kk * (B * 6) := by
  have hN := isNorm_two
  -- shift the sequence below `t`
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.sn_lim.eventually_lt_const ht0.1)
  let rn : ℕ → ℝ := fun n => sn (n + n0)
  have r1 : ∀ n, rn n < t := fun n => hn0 _ (Nat.le_add_left _ _)
  have r0 : ∀ n, 0 < rn n := fun n => (h.sn_mem _).1
  have rI : ∀ n, rn n ∈ Ioo (0 : ℝ) 1 := fun n => h.sn_mem _
  have rl : Tendsto rn atTop (𝓝 0) := h.sn_lim.comp (tendsto_add_atTop_nat n0)
  let PP : ℕ → E3 → E3 := fun n x => pot (Sr KK vv) (t - rn n) t x
  have eP : ∀ n x, PP n x = vv t x - ht (t - rn n) (vv (rn n)) x := fun n x => by
    obtain ⟨M, -, hm⟩ := h.mild (rn n / 2) (by linarith [r0 n]) (by linarith [(rI n).2, r0 n])
    rw [hm.eq (rn n) t (by linarith [r0 n]) (r1 n) ht0.2 x, add_sub_cancel_left]; rfl
  refine hN.lim_le (FF := PP) (fun n => ?_) (fun n => ?_) fun x => ?_
  · have c2 : Continuous (ht (t - rn n) (vv (rn n))) := by
      obtain ⟨M, -, hm⟩ := h.mild (rn n / 2) (by linarith [r0 n]) (by linarith [(rI n).2, r0 n])
      have cs := continuous_ht (hm.slice ⟨by linarith [r0 n], (rI n).2⟩)
      exact cs.comp (g := fun pp : ℝ × E3 => ht pp.1 (vv (rn n)) pp.2) (continuous_const.prodMk continuous_id)
    exact ((h.cont ht0).sub c2).congr fun x => (eP n x).symm
  · obtain ⟨M, hM, hm⟩ := h.mild (rn n) (r0 n) (rI n).2
    have hD := dom1_bil h.ker hm.sm hm.sm hM hm.le hm.le
    refine (hN.pot_le (HH := Sr KK vv) hD.sm measurableSet_Ioo (kk := fun z => ENNReal.ofReal (kk z)) h.ker.meas.ennreal_ofReal
      (beta := fun r => B * ENNReal.ofReal (√r)⁻¹) (by fun_prop) fun z c hc => ?_).trans ?_
    · exact h.source_le z ⟨by linarith [hc.2, r0 n], by linarith [hc.1, ht0.2]⟩
    · change mass kk * _ ≤ _
      gcongr
      calc _ ≤ ∫⁻ c in Ioo (0 : ℝ) t, ENNReal.ofReal (√c)⁻¹ * (B * ENNReal.ofReal (√(t - c))⁻¹) :=
            lintegral_mono_set (Ioo_subset_Ioo_right (by linarith [r0 n]))
        _ = B * ∫⁻ c in Ioo (0 : ℝ) t, ENNReal.ofReal (√c)⁻¹ * ENNReal.ofReal (√(t - c))⁻¹ := by
            rw [← lintegral_const_mul' _ _ h.fin]
            exact lintegral_congr fun c => by ring
        _ ≤ _ := by gcongr; exact lintegral_beta ht0.1
  · have h1 := (h.lim t ht0 x).comp (tendsto_add_atTop_nat n0)
    exact (tendsto_const_nhds.sub h1).congr fun n => (eP n x).symm

/-- The heat flow of the datum, continuous in time and space. -/
theorem Phy.cont_heat {s0 : ℝ} (h0 : 0 < s0) : ContinuousOn (fun p : ℝ × E3 => ht p.1 At p.2) (Ioo s0 1 ×ˢ univ) := by
  exact h.sgA.cont_heat h0

/-- The difference solves the mild equation. -/
theorem Phy.rep {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1) : Rep s0 1 (Qf vv At) (Sr KK vv) := by
  obtain ⟨M, hM, hm⟩ := h.mild s0 h0 h1
  have hR := hm.rep h.ker hM
  refine ⟨hm.cont.sub (h.cont_heat h0), ⟨M + (ck s0 * C) * cw (1 / 4) (by norm_num), fun t ht0 x => ?_⟩, hR.dom, fun s t hs hst ht1 x => ?_⟩
  · exact (norm_sub_le _ _).trans (add_le_add (hm.le t ht0 x) (h.sgA.ht_le h0 ht0.1.le ht0.2.le x))
  · have s00 : 0 < s := h0.trans hs
    have s1 : s < 1 := hst.trans ht1
    have e : ht (t - s) (Qf vv At s) x = ht (t - s) (vv s) x - ht (t - s) (ht s At) x :=
      ht_sub (hm.slice ⟨hs, s1⟩) (h.sgA.cb s00 s1.le) (t - s) x
    rw [e, h.sgA.semigroup s00 hst ht1.le x, Qf, hR.eq s t hs hst ht1 x]
    change _ + pot (Sr KK vv) (t - s) t x - _ = _
    abel

/-! ### Smoothness -/

theorem Phy.smooth_v {t : ℝ} (ht0 : t ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (vv t) := by
  obtain ⟨M, hM, hm⟩ := h.mild (t / 3) (by linarith [ht0.1]) (by linarith [ht0.2, ht0.1])
  rw [contDiff_infty]
  intro n
  obtain ⟨L, -, hL⟩ := exists_smooth n E3 (aa' := t / 2) h.ker hM (by linarith [ht0.1] : t / 3 < t / 2)
  have h1 := (hL 1 vv hm).1
  have h2 : ContDiffOn ℝ n (fun x : E3 => Function.uncurry vv (t, x)) univ :=
    h1.comp (contDiff_prodMk_right t).contDiffOn fun x _ => ⟨⟨by linarith [ht0.1], ht0.2⟩, mem_univ _⟩
  exact contDiffOn_univ.1 h2

omit h in
theorem ker_zero : Ker (fun _ : E3 => (0 : Bil E3)) fun _ => 0 where
  sm _ _ _ := stronglyMeasurable_const (b := (0 : E3))
  int := integrable_zero _ _ _
  meas := measurable_const
  le _ := ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by simp

theorem Phy.smooth_heat {t : ℝ} (ht0 : t ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (ht t At) := by
  set s0 := t / 3 with hs0
  have h0 : 0 < s0 := by linarith [ht0.1]
  let gg : ℝ → E3 → E3 := fun r x => (Ioo s0 1).indicator (fun r => ht r At x) r
  have eg : ∀ r ∈ Ioo s0 1, ∀ x, gg r x = ht r At x := fun r hr x => indicator_of_mem hr _
  have hc := h.cont_heat h0
  set MM := (ck s0 * C) * cw (1 / 4) (by norm_num) with hMM
  have b0 : ∀ r ∈ Ioo s0 1, ∀ x, ‖gg r x‖ ≤ MM := fun r hr x => by rw [eg r hr]; exact h.sgA.ht_le h0 hr.1.le hr.2.le x
  have hM : 0 ≤ MM := (norm_nonneg _).trans (b0 t ⟨by linarith [ht0.1], ht0.2⟩ 0)
  have hm : Mild (fun _ : E3 => (0 : Bil E3)) s0 1 MM gg := by
    refine ⟨sm_strip hc, hc.congr fun p hp => eg p.1 hp.1 p.2, b0, fun s r hs hsr hr x => ?_⟩
    have e1 : gg s = ht s At := funext fun x => eg s ⟨hs, hsr.trans hr⟩ x
    have e2 : pot (fun (z : E3) r x => (0 : Bil E3) (gg r x) (gg r x)) (r - s) r x = 0 := by simp [pot]
    rw [e2, add_zero, e1, eg r ⟨hs.trans hsr, hr⟩, h.sgA.semigroup (h0.trans hs) hsr hr.le]
  rw [contDiff_infty]
  intro n
  obtain ⟨L, -, hL⟩ := exists_smooth n E3 (aa' := t / 2) ker_zero hM (by linarith [ht0.1] : s0 < t / 2)
  have h1 := (hL 1 gg hm).1
  have h2 : ContDiffOn ℝ n (fun x : E3 => Function.uncurry gg (t, x)) univ :=
    h1.comp (contDiff_prodMk_right t).contDiffOn fun x _ => ⟨⟨by linarith [ht0.1], ht0.2⟩, mem_univ _⟩
  have e : (fun x : E3 => Function.uncurry gg (t, x)) = ht t At := funext fun x => eg t ⟨by linarith [ht0.1], ht0.2⟩ x
  rw [e] at h2
  exact contDiffOn_univ.1 h2

theorem Phy.smooth_Q {t : ℝ} (ht0 : t ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (Qf vv At t) := (h.smooth_v ht0).sub (h.smooth_heat ht0)

/-! ### Derivatives of the source -/

/-- A bound in `L⁴` after a positive time. -/
theorem Phy.four_after {s0 : ℝ} (h0 : 0 < s0) : ∃ B4 : ℝ≥0∞, B4 ≠ ⊤ ∧ ∀ t ∈ Ioo s0 1, fourN (fun x => ‖vv t x‖ₑ) ≤ B4 := by
  refine ⟨1 + B * ENNReal.ofReal (√s0)⁻¹, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top h.fin ENNReal.ofReal_ne_top⟩, fun t ht0 => ?_⟩
  set y := fourN fun x => ‖vv t x‖ₑ with hy
  have h1 : y ≤ 1 + y ^ 2 := by
    rcases le_total y 1 with hh | hh
    · exact hh.trans le_self_add
    · exact (le_self_pow₀ hh two_ne_zero).trans le_add_self
  refine h1.trans (add_le_add le_rfl ((h.four t ⟨h0.trans ht0.1, ht0.2⟩).trans ?_))
  gcongr
  exact ht0.1.le

theorem Phy.deriv_four {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1) (n : ℕ) : ∃ S : ℝ≥0∞, S ≠ ⊤ ∧ ∀ i ≤ n, ∀ t ∈ Ioo s0 1,
    fourN (fun x => ‖iteratedFDeriv ℝ i (vv t) x‖ₑ) ≤ S := by
  obtain ⟨M, hM, hm⟩ := h.mild (s0 / 2) (by linarith) (by linarith)
  obtain ⟨B4, hB, hB4⟩ := h.four_after (half_pos h0)
  obtain ⟨L, hL0, hL⟩ := exists_smooth n E3 (aa' := s0) h.ker hM (by linarith : s0 / 2 < s0)
  obtain ⟨c1, c2⟩ := hL 1 vv hm
  refine ⟨L * B4, ENNReal.mul_ne_top hL0 hB, fun i hi t ht0 => ?_⟩
  refine (isNorm_four.mono fun x => ?_).trans (c2 fourN isNorm_four B4 hB hB4 i hi t ht0)
  have hS : IsOpen (Ioo s0 1 ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  have h2 := norm_iter_slice hS c1 (t, 0) (ContinuousLinearMap.inr ℝ ℝ E3) (fun y => ⟨by simpa using ht0, mem_univ _⟩) x hi
  have e : ∀ y : E3, ((t, 0) : ℝ × E3) + ContinuousLinearMap.inr ℝ ℝ E3 y = (t, y) := fun y => by simp
  simp only [e, Function.uncurry_apply_pair] at h2
  have h3 : ‖ContinuousLinearMap.inr ℝ ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ E3
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h3)

theorem Phy.source_dfs {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1) (n : ℕ) : ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ l : List E3, l.length = n →
    ∀ z, ∀ r ∈ Ioo s0 1, twoN (fun x => ‖dfs l (Sr KK vv z r) x‖ₑ) ≤ ENNReal.ofReal (kk z) * (T * pn l) := by
  obtain ⟨S, hS0, hS⟩ := h.deriv_four h0 h1 n
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ≥0∞) * (S * S), ?_, fun l hl z r hr => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hS0 hS0)
  have r0 : r ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans hr.1, hr.2⟩
  have cv := h.smooth_v r0
  have cS : ContDiff ℝ ∞ (Sr KK vv z r) := ((KK z).contDiff.comp cv).clm_apply cv
  have mi : ∀ i, Measurable fun x => ‖iteratedFDeriv ℝ i (vv r) x‖ₑ := fun i =>
    (cv.continuous_iteratedFDeriv (by exact_mod_cast le_top)).enorm.measurable
  refine (dfs_le isNorm_two l cS).trans ?_
  rw [hl, mul_comm (pn l), ← mul_assoc]
  gcongr
  have b1 : ∀ x, ‖iteratedFDeriv ℝ n (Sr KK vv z r) x‖ₑ ≤ ENNReal.ofReal (kk z) *
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ≥0∞) * (‖iteratedFDeriv ℝ i (vv r) x‖ₑ * ‖iteratedFDeriv ℝ (n - i) (vv r) x‖ₑ) := fun x => by
    have h2 := (KK z).norm_iteratedFDeriv_le_of_bilinear cv cv x (n := n) (by exact_mod_cast le_top)
    have h3 : ‖iteratedFDeriv ℝ n (Sr KK vv z r) x‖ ≤ kk z * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i (vv r) x‖ * ‖iteratedFDeriv ℝ (n - i) (vv r) x‖) := by
      refine h2.trans ?_
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.ker.le z) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (h.ker.nonneg z), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_natCast, ofReal_norm, ofReal_norm]
  have m2 : ∀ i, Measurable fun x => (n.choose i : ℝ≥0∞) * (‖iteratedFDeriv ℝ i (vv r) x‖ₑ * ‖iteratedFDeriv ℝ (n - i) (vv r) x‖ₑ) :=
    fun i => ((mi i).mul (mi (n - i))).const_mul _
  refine (isNorm_two.mono b1).trans ?_
  rw [isNorm_two.smul _ (Finset.measurable_fun_sum _ fun i _ => m2 i)]
  gcongr
  have sum_le : ∀ s : Finset ℕ, s ⊆ Finset.range (n + 1) → twoN (fun x => ∑ i ∈ s, (n.choose i : ℝ≥0∞) *
      (‖iteratedFDeriv ℝ i (vv r) x‖ₑ * ‖iteratedFDeriv ℝ (n - i) (vv r) x‖ₑ)) ≤ ∑ i ∈ s, (n.choose i : ℝ≥0∞) * (S * S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [lpN]
    | insert i s hi ih =>
      intro hs
      simp only [Finset.sum_insert hi]
      refine (isNorm_two.add (m2 i) (Finset.measurable_fun_sum _ fun i _ => m2 i)).trans
        (add_le_add ?_ (ih ((Finset.subset_insert _ _).trans hs)))
      have mm : Measurable fun x => ‖iteratedFDeriv ℝ i (vv r) x‖ₑ * ‖iteratedFDeriv ℝ (n - i) (vv r) x‖ₑ := (mi i).mul (mi (n - i))
      rw [isNorm_two.smul _ mm]
      gcongr
      refine (two_mul_four (mi i) (mi (n - i))).trans ?_
      have : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hs (Finset.mem_insert_self _ _)))
      exact mul_le_mul' (hS i this r hr) (hS (n - i) (Nat.sub_le _ _) r hr)
  exact sum_le _ subset_rfl

/-! ### Bounds in `L²` -/

/-- **Differences of every order**, after a positive time. -/
theorem Phy.dfs_two (n : ℕ) : ∀ s1, 0 < s1 → s1 < 1 → ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ l : List E3, l.length = n → ∀ t ∈ Ioo s1 1,
    twoN (fun x => ‖dfs l (Qf vv At t) x‖ₑ) ≤ D * pn l := by
  induction n with
  | zero =>
    intro s1 h0 _
    refine ⟨mass kk * (B * 6), ENNReal.mul_ne_top h.ker.mass_lt.ne (ENNReal.mul_ne_top h.fin (by simp)), fun l hl t ht0 => ?_⟩
    rw [List.length_eq_zero_iff.1 hl, pn_nil, mul_one]
    exact h.two_le ⟨h0.trans ht0.1, ht0.2⟩
  | succ n ih =>
    intro s1 h0 h1
    obtain ⟨D, hD0, hD⟩ := ih (s1 / 2) (by linarith) (by linarith)
    obtain ⟨T, hT0, hT⟩ := h.source_dfs (half_pos h0) (by linarith) (n + 1)
    set ss := 3 * s1 / 4 with hss
    refine ⟨ENNReal.ofReal (√(s1 / 4))⁻¹ * cg * D + mass kk * (ENNReal.ofReal 2 * T), ?_, fun l hl t ht0 => ?_⟩
    · have a1 := cg_lt.ne
      have a2 := h.ker.mass_lt.ne
      finiteness
    obtain ⟨y, l, rfl⟩ : ∃ y l', l = y :: l' := List.exists_cons_of_ne_nil (by rintro rfl; simp at hl)
    have hl' : l.length = n := by simpa using hl
    have hR := (h.rep (half_pos h0) (by linarith : s1 / 2 < 1)).dfs l
    have h2 := hR.space_le isNorm_two (kk := fun z => ENNReal.ofReal (kk z)) h.ker.meas.ennreal_ofReal
      (beta := fun _ => T * pn (y :: l)) measurable_const y (ss := ss) (tt := t) (by linarith) (by linarith [ht0.1]) ht0.2
      (fun z r hr => by
        have := hT (y :: l) hl z r ⟨by linarith [hr.1], hr.2⟩
        simpa only [dfs_cons] using this)
    simp only [dfs_cons]
    refine h2.trans ?_
    rw [pn_cons, add_mul]
    have t1 : s1 / 4 ≤ t - ss := by linarith [ht0.1]
    refine add_le_add ?_ ?_
    · have e1 : ENNReal.ofReal (‖y‖ / √(t - ss)) ≤ ENNReal.ofReal (√(s1 / 4))⁻¹ * ‖y‖ₑ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv, mul_comm]
        gcongr
      calc _ ≤ ENNReal.ofReal (√(s1 / 4))⁻¹ * ‖y‖ₑ * cg * (D * pn l) := by
            gcongr
            exact hD l hl' ss ⟨by linarith, by linarith⟩
        _ = _ := by ring
    · change mass kk * _ ≤ _
      have fin : T * (‖y‖ₑ * pn l) ≠ ⊤ := ENNReal.mul_ne_top hT0 (ENNReal.mul_ne_top enorm_ne_top (pn_ne_top l))
      rw [lintegral_inv_sqrt_const (by linarith [ht0.1]) _ fin]
      calc _ ≤ mass kk * (ENNReal.ofReal 2 * (T * (‖y‖ₑ * pn l))) := by
            gcongr
            have : √(t - ss) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht0.2])
            linarith
        _ = _ := by ring

/-- **Derivatives of every order in `L²`**, after a positive time. -/
theorem Phy.deriv_two (n : ℕ) {s1 : ℝ} (h0 : 0 < s1) (h1 : s1 < 1) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ t ∈ Ioo s1 1,
    twoN (fun x => ‖iteratedFDeriv ℝ n (Qf vv At t) x‖ₑ) ≤ D := by
  obtain ⟨D, hD0, hD⟩ := h.dfs_two n s1 h0 h1
  exact ⟨3 ^ n * D, by finiteness, fun t ht0 =>
    iter_le_of_dfs isNorm_two n (h.smooth_Q ⟨h0.trans ht0.1, ht0.2⟩) fun l hl => hD l hl t ht0⟩

/-- **The difference is Lipschitz in time** with values in `L²`, after a positive time. -/
theorem Phy.time_two {s1 : ℝ} (h0 : 0 < s1) (h1 : s1 < 1) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ hh, 0 < hh → ∀ t ∈ Ioo s1 1, t + hh < 1 →
    twoN (fun x => ‖Qf vv At (t + hh) x - Qf vv At t x‖ₑ) ≤ D * ENNReal.ofReal hh := by
  obtain ⟨M, hM, hm⟩ := h.mild (s1 / 4) (by linarith) (by linarith)
  obtain ⟨B4, hB0, hB4⟩ := h.four_after (by linarith : 0 < s1 / 4)
  obtain ⟨L, hL0, hL⟩ := exists_time_lip h.ker hM (by linarith : s1 / 4 < s1 / 2)
  obtain ⟨D2, hD0, hD2⟩ := h.dfs_two 2 (s1 / 2) (by linarith) (by linarith)
  set ss := 3 * s1 / 4 with hss
  have hR := h.rep (half_pos h0) (by linarith : s1 / 2 < 1)
  have pk : ∀ r ∈ Ioo ss 1, r ∈ Ioo (s1 / 4) 1 := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have src : ∀ hh, 0 < hh → ∀ z, ∀ r ∈ Ioo ss (1 - hh), twoN (fun x => ‖Sr KK vv z (r + hh) x - Sr KK vv z r x‖ₑ)
      ≤ ENNReal.ofReal (kk z) * (2 * (L * B4 * B4) * ENNReal.ofReal hh) := fun hh hh0 z r hr => by
    have r1 : r ∈ Ioo ss 1 := ⟨hr.1, by linarith [hr.2]⟩
    have r2 : r + hh ∈ Ioo ss 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have c1 := (hm.slice (pk r r1)).cont
    have c2 := (hm.slice (pk _ r2)).cont
    have hd := hL 1 vv hm fourN isNorm_four B4 hB0 hB4 hh hh0 r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by linarith [hr.2])
    have b1 := hB4 _ (pk _ r2)
    have b2 := hB4 _ (pk _ r1)
    have e3 : ∀ x, Sr KK vv z (r + hh) x - Sr KK vv z r x
        = KK z (vv (r + hh) x - vv r x) (vv (r + hh) x) + KK z (vv r x) (vv (r + hh) x - vv r x) := fun x => quad_sub (KK z) _ _
    have cd : Continuous fun x => vv (r + hh) x - vv r x := c2.sub c1
    have m1 : Continuous fun x => KK z (vv (r + hh) x - vv r x) (vv (r + hh) x) := ((KK z).continuous.comp cd).clm_apply c2
    have m2 : Continuous fun x => KK z (vv r x) (vv (r + hh) x - vv r x) := ((KK z).continuous.comp c1).clm_apply cd
    simp only [e3]
    refine (isNorm_two.mono fun x => enorm_add_le _ _).trans ((isNorm_two.add m1.enorm.measurable m2.enorm.measurable).trans ?_)
    calc _ ≤ ENNReal.ofReal (kk z) * ((L * B4 * ENNReal.ofReal hh) * B4) + ENNReal.ofReal (kk z) * (B4 * (L * B4 * ENNReal.ofReal hh)) :=
          add_le_add ((h.prod_le z cd c2).trans (mul_le_mul' le_rfl (mul_le_mul' hd b1)))
            ((h.prod_le z c1 cd).trans (mul_le_mul' le_rfl (mul_le_mul' b2 hd)))
      _ = _ := by ring
  have src0 : ∀ z, ∀ r ∈ Ioo ss 1, twoN (fun x => ‖Sr KK vv z r x‖ₑ) ≤ ENNReal.ofReal (kk z) * (B4 * B4) := fun z r hr => by
    have c1 := (hm.slice (pk r hr)).cont
    exact (h.prod_le z c1 c1).trans (mul_le_mul' le_rfl (mul_le_mul' (hB4 r (pk r hr)) (hB4 r (pk r hr))))
  have two : ∀ y z : E3, twoN (fun x => ‖Qf vv At ss (x + y + z) - Qf vv At ss (x + y) - Qf vv At ss (x + z) + Qf vv At ss x‖ₑ)
      ≤ D2 * ENNReal.ofReal (‖y‖ * ‖z‖) := fun y z => by
    have h3 := hD2 [y, z] rfl ss ⟨by linarith, by linarith⟩
    have e2 : pn [y, z] = ENNReal.ofReal (‖y‖ * ‖z‖) := by
      rw [pn_cons, pn_cons, pn_nil, mul_one, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [e2] at h3
    refine (le_of_eq (congrArg twoN (funext fun x => ?_))).trans h3
    simp only [dfs]
    congr 1
    rw [add_right_comm x z y]; abel
  set G := ENNReal.ofReal (√(s1 / 4))⁻¹ with hG
  refine ⟨D2 * momTwo + mass kk * (B4 * B4 * G) + mass kk * (ENNReal.ofReal 2 * (2 * (L * B4 * B4))), ?_, fun hh hh0 t ht0 ht1 => ?_⟩
  · have a1 := momTwo_lt.ne
    have a2 := h.ker.mass_lt.ne
    finiteness
  have t1 : s1 / 4 ≤ t - ss := by linarith [ht0.1]
  have hT := hR.time_le isNorm_two (kk := fun z => ENNReal.ofReal (kk z)) h.ker.meas.ennreal_ofReal
    (beta := fun _ => 2 * (L * B4 * B4) * ENNReal.ofReal hh) measurable_const hh0 (ss := ss) (tt := t) (by linarith)
    (by linarith [ht0.1]) ht1 (CC := D2) (b1 := B4 * B4)
    two src0 (src hh hh0)
  refine hT.trans ?_
  have fin : 2 * (L * B4 * B4) * ENNReal.ofReal hh ≠ ⊤ := by finiteness
  rw [lintegral_inv_sqrt_const (by linarith [ht0.1]) _ fin]
  change _ + mass kk * _ + mass kk * _ ≤ _
  have g1 : ENNReal.ofReal (hh * (√(t - ss))⁻¹) ≤ ENNReal.ofReal hh * G := by
    rw [hG, ← ENNReal.ofReal_mul hh0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  have g2 : ENNReal.ofReal (2 * √(t - ss)) ≤ ENNReal.ofReal 2 := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : √(t - ss) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht0.2])
    linarith
  calc _ ≤ D2 * ENNReal.ofReal hh * momTwo + mass kk * (B4 * B4 * (ENNReal.ofReal hh * G))
        + mass kk * (ENNReal.ofReal 2 * (2 * (L * B4 * B4) * ENNReal.ofReal hh)) := by gcongr
    _ = _ := by ring

end NoFeller.Ray
