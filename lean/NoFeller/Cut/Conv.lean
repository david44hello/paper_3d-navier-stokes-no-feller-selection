-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Field
public import NoFeller.Cut.Point

@[expose] public section

/-!
# Convolution with the smooth truncated kernel, and the bound of its second derivatives
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {R : ℝ} {k f g : E3 → ℝ}

theorem intOn_cc (hk : Cc k) : IntegrableOn k (closedBall 0 R) := hk.integrable.integrableOn

theorem cvs_eq_integral (hoff : ∀ z, R < ‖z‖ → k z = 0) (x : E3) :
    cvs R k f x = ∫ z, k z * f (x - z) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [hoff z (by simpa using hz), zero_mul]

theorem cvs_off (hoff : ∀ x, R < ‖x‖ → f x = 0) (x : E3) (hx : 2 * R < ‖x‖) : cvs R k f x = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  rw [mem_closedBall_zero_iff] at hz
  have := norm_sub_norm_le x z
  rw [hoff (x - z) (by linarith), mul_zero]

theorem cc_cvs (hk : Cc k) (hf : ContDiff ℝ ∞ f) (hoff : ∀ x, R < ‖x‖ → f x = 0) :
    Cc (cvs R k f) := ⟨smooth_cvs (intOn_cc hk) hf, compact_of_ball (cvs_off hoff)⟩

/-- A derivative may be put on the kernel. -/
theorem dd_cvs_kernel (hk : Cc k) (hkoff : ∀ z, R < ‖z‖ → k z = 0) (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (x : E3) : dd i (cvs R k f) x = cvs R (dd i k) f x := by
  have hF : ContDiff ℝ ∞ fun z => f (x - z) := hf.comp (contDiff_const.sub contDiff_id)
  rw [dd_cvs (intOn_cc hk) hf, cvs_eq_integral hkoff, cvs_eq_integral (dd_zero_off hkoff i)]
  have h := ibp' hk hF i
  simp only [dd_sub_left hf, mul_neg, integral_neg] at h
  linarith

theorem lap_cvs (hk : Cc k) (hkoff : ∀ z, R < ‖z‖ → k z = 0) (hf : ContDiff ℝ ∞ f) (x : E3) :
    lap (cvs R k f) x = cvs R (lap k) f x := by
  have e : ∀ i, dd i (dd i (cvs R k f)) x = cvs R (dd i (dd i k)) f x := fun i => by
    have h1 : dd i (cvs R k f) = cvs R (dd i k) f := funext (dd_cvs_kernel hk hkoff hf i)
    rw [h1, dd_cvs_kernel (hk.dd i) (dd_zero_off hkoff i) hf]
  simp only [lap, e, cvs]
  rw [← integral_finsetSum _ fun i _ => int_cvs (intOn_cc ((hk.dd i).dd i)) hf.continuous x]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Finset.sum_mul])

/-- Convolution with an even kernel is symmetric. -/
theorem cvs_symm (hk : Cc k) (hkoff : ∀ z, R < ‖z‖ → k z = 0) (hev : ∀ z, k (-z) = k z) (hf : Cc f)
    (hg : Continuous g) : ∫ x, f x * cvs R k g x = ∫ y, cvs R k f y * g y := by
  have hF : Continuous fun p : E3 × E3 => f p.1 * (k p.2 * g (p.1 - p.2)) :=
    (hf.smooth.continuous.comp continuous_fst).mul ((hk.smooth.continuous.comp continuous_snd).mul
      (hg.comp (continuous_fst.sub continuous_snd)))
  have hc : HasCompactSupport fun p : E3 × E3 => f p.1 * (k p.2 * g (p.1 - p.2)) := by
    refine HasCompactSupport.intro (hf.compact.isCompact.prod hk.compact.isCompact) fun p hp => ?_
    by_cases h1 : p.1 ∈ tsupport f
    · have h2 : p.2 ∉ tsupport k := fun h => hp ⟨h1, h⟩
      rw [image_eq_zero_of_notMem_tsupport h2]; ring
    · rw [image_eq_zero_of_notMem_tsupport h1]; ring
  have hi : Integrable (fun p : E3 × E3 => f p.1 * (k p.2 * g (p.1 - p.2)))
      ((volume : Measure E3).prod volume) := hF.integrable_of_hasCompactSupport hc
  simp only [cvs_eq_integral hkoff]
  calc ∫ x, f x * ∫ z, k z * g (x - z) = ∫ x, ∫ z, f x * (k z * g (x - z)) := by
        simp only [integral_const_mul]
    _ = ∫ z, ∫ x, f x * (k z * g (x - z)) := integral_integral_swap hi
    _ = ∫ z, ∫ y, f (y + z) * (k z * g y) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        have := integral_sub_right_eq_self (fun y => f (y + z) * (k z * g y)) z (μ := volume)
        simp only [sub_add_cancel] at this
        exact this
    _ = ∫ y, ∫ z, f (y + z) * (k z * g y) := by
        refine integral_integral_swap ?_
        have hF2 : Continuous fun p : E3 × E3 => f (p.2 + p.1) * (k p.1 * g p.2) :=
          (hf.smooth.continuous.comp (continuous_snd.add continuous_fst)).mul
            ((hk.smooth.continuous.comp continuous_fst).mul (hg.comp continuous_snd))
        refine hF2.integrable_of_hasCompactSupport ?_
        have c1 : IsCompact (tsupport f) := hf.compact
        have c2 : IsCompact (tsupport k) := hk.compact
        have c3 : IsCompact ((fun p : E3 × E3 => p.1 - p.2) '' (tsupport f ×ˢ tsupport k)) :=
          (c1.prod c2).image (by fun_prop)
        refine HasCompactSupport.intro (c2.prod c3) fun p hp => ?_
        by_cases h1 : p.1 ∈ tsupport k
        · by_cases h2 : p.2 + p.1 ∈ tsupport f
          · exact absurd ⟨h1, ⟨(p.2 + p.1, p.1), ⟨h2, h1⟩, by simp⟩⟩ hp
          · simp only [image_eq_zero_of_notMem_tsupport h2, zero_mul]
        · simp only [image_eq_zero_of_notMem_tsupport h1, zero_mul, mul_zero]
    _ = ∫ y, (∫ z, k z * f (y - z)) * g y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_mul_const, ← integral_neg_eq_self]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hev, ← sub_eq_add_neg]; ring

/-- The transpose of a convolution with a derivative of the kernel. -/
theorem cvs_dd_transpose (hk : Cc k) (hkoff : ∀ z, R < ‖z‖ → k z = 0) (hev : ∀ z, k (-z) = k z)
    (hf : Cc f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ∫ x, f x * cvs R (dd i k) g x = -∫ y, g y * dd i (cvs R k f) y := by
  have e1 : ∀ x, cvs R (dd i k) g x = dd i (cvs R k g) x := fun x =>
    (dd_cvs_kernel hk hkoff hg i x).symm
  have e2 : dd i (cvs R k f) = cvs R k (dd i f) := funext (dd_cvs (intOn_cc hk) hf.smooth i)
  simp only [e1, e2]
  rw [ibp' hf (smooth_cvs (intOn_cc hk) hg), cvs_symm hk hkoff hev (hf.dd i) hg.continuous]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-! ### Second derivatives in `L²` -/

/-- The second derivatives are bounded by the Laplacian in `L²`. -/
theorem hessian_L2 {w : E3 → ℝ} (hw : Cc w) (l k : Fin 3) :
    ∫ x, dd l (dd k w) x ^ 2 ≤ ∫ x, lap w x ^ 2 := by
  have e : ∀ l k, ∫ x, dd l (dd k w) x ^ 2 = ∫ x, dd l (dd l w) x * dd k (dd k w) x := by
    intro l k
    have h1 := ibp (smooth_dd (hw.dd k).smooth l) (hw.dd k) l
    have h2 := ibp (smooth_dd (hw.dd l).smooth l) (hw.dd k) k
    have e1 : ∀ x, dd l (dd k w) x ^ 2 = dd l (dd k w) x * dd l (dd k w) x := fun x => pow_two _
    have e2 : dd l (dd l (dd k w)) = dd k (dd l (dd l w)) := by
      rw [dd_comm_fun hw.smooth l k, dd_comm_fun (hw.dd l).smooth l k]
    simp only [e1]
    rw [h1, e2, h2]
  have hint : ∀ l k, Integrable fun x => dd l (dd l w) x * dd k (dd k w) x := fun l k =>
    integrable_mul_cc ((hw.dd l).dd l).smooth.continuous ((hw.dd k).dd k)
  have h3 : ∫ x, lap w x ^ 2 = ∑ l, ∑ k, ∫ x, dd l (dd k w) x ^ 2 := by
    simp only [e]
    have e3 : ∀ x, lap w x ^ 2 = ∑ l, ∑ k, dd l (dd l w) x * dd k (dd k w) x := fun x => by
      rw [pow_two, lap, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    simp only [e3]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hint l k]
    exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun k _ => hint l k
  have hn : ∀ l k, 0 ≤ ∫ x, dd l (dd k w) x ^ 2 := fun l k => integral_nonneg fun x => sq_nonneg _
  rw [h3]
  exact (Finset.single_le_sum (fun k _ => hn l k) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, ∫ x, dd l (dd k w) x ^ 2)
      (fun l _ => Finset.sum_nonneg fun k _ => hn l k) (Finset.mem_univ l))

theorem cc_sq_integrable {w : E3 → ℝ} (hw : Cc w) : Integrable fun x => w x ^ 2 := by
  simpa only [pow_two] using integrable_mul_cc hw.smooth.continuous hw

theorem cc_eL {w : E3 → ℝ} (hw : Cc w) {N : ℝ} (hN : 0 ≤ N) (h : ∫ x, w x ^ 2 ≤ N ^ 2) :
    eLpNorm w 2 volume ≤ ENNReal.ofReal N :=
  eLpNorm_of_integral hw.smooth.continuous.aestronglyMeasurable hN
    (by simpa only [Real.norm_eq_abs, sq_abs] using cc_sq_integrable hw)
    (by simpa only [Real.norm_eq_abs, sq_abs] using h)

theorem nk_dd_odd (R T : ℝ) (i : Fin 3) (z : E3) : dd i (nk R T) (-z) = -dd i (nk R T) z := by
  rw [dd_nk, dd_nk, Wk_neg, Wk_neg, cutR_neg, PiLp.neg_apply]
  have h : dd i (cutR R) (-z) = -dd i (cutR R) z := by
    have h1 := congrFun (dd_sub_left (smooth_cutR R) 0 i) z
    simp only [zero_sub, cutR_neg] at h1
    rw [show (fun y => cutR R y) = cutR R from rfl] at h1
    linarith
  rw [h]; ring

/-- The `L¹` norm of the Laplacian of the kernel. -/
theorem lap_nk_L1 {C2 : ℝ} (h2 : KapB C2) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (hRT : 1 ≤ R * T) :
    ∫ z in closedBall 0 R, |lap (nk R T) z| ≤ 1 + C2 * vB := by
  have i1 : IntegrableOn (Gk T) (closedBall 0 R) := (integrable_Gk hT).integrableOn
  have i2 : IntegrableOn (fun z => |kap R T z|) (closedBall 0 R) :=
    intOn_ball (smooth_kap R T).continuous.abs
  calc ∫ x in closedBall (0 : E3) R, |lap (nk R T) x|
      ≤ ∫ x in closedBall (0 : E3) R, (Gk T x + |kap R T x|) := by
        refine integral_mono (intOn_ball (cc_nk hR T).lap.smooth.continuous.abs) (i1.add i2)
          fun z => ?_
        simp only [lap_nk]
        refine (abs_sub _ _).trans ?_
        rw [add_comm]
        refine add_le_add ?_ le_rfl
        rw [abs_of_nonneg (mul_nonneg (cutR_nonneg R z) (Gk_nonneg hT.le z))]
        exact mul_le_of_le_one_left (Gk_nonneg hT.le z) (cutR_le_one R z)
    _ = (∫ x in closedBall (0 : E3) R, Gk T x) + ∫ x in closedBall (0 : E3) R, |kap R T x| :=
        integral_add i1 i2
    _ ≤ 1 + C2 * vB := by
        refine add_le_add ?_ (kap_L1 h2 hR hT hRT)
        rw [← integral_Gk hT]
        exact setIntegral_le_integral (integrable_Gk hT)
          (Eventually.of_forall fun z => Gk_nonneg hT.le z)

/-! ### Pairings on a ball -/

theorem pair_sup {p G : E3 → ℝ} (hR : 0 < R) {P c : ℝ} (hP : 0 ≤ P)
    (hp : ∀ x, x ≠ 0 → ‖x‖ ≤ R → |p x| ≤ P * ‖x‖⁻¹ ^ 2) (hG : ∀ x, ‖x‖ ≤ R → |G x| ≤ c) :
    |∫ x in closedBall 0 R, p x * G x| ≤ P * c * (cN2 * R) := by
  have h2 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
    (f := fun x => p x * G x) ((intOn_inv_sq R).const_mul (P * c)) (by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E3)),
        ae_restrict_mem isClosed_closedBall.measurableSet] with x hx hx2
      rw [mem_closedBall_zero_iff] at hx2
      rw [Real.norm_eq_abs, abs_mul]
      calc |p x| * |G x| ≤ (P * ‖x‖⁻¹ ^ 2) * c :=
            mul_le_mul (hp x hx hx2) (hG x hx2) (abs_nonneg _) (by positivity)
        _ = P * c * ‖x‖⁻¹ ^ 2 := by ring)
  rwa [integral_const_mul, integral_inv_sq hR] at h2

/-- The pairing of a field of size `1/|x|²` with second derivatives of a potential of a function
that is supported in the shell. -/
theorem cz_bound {R : ℝ} (hR : 0 < R) : ∃ K, 0 < K ∧ ∀ {T P N : ℝ} {p h : E3 → ℝ}, 0 < T →
    1 ≤ R * T → 0 ≤ P → 0 ≤ N → Continuous p →
    (∀ x, x ≠ 0 → ‖x‖ ≤ 2 * R → |p x| ≤ P * ‖x‖⁻¹ ^ 2) → Cc h → (∀ x, R < ‖x‖ → h x = 0) →
    (∀ x, ‖x‖ < R / 2 → h x = 0) → eLpNorm h 2 volume ≤ ENNReal.ofReal N → ∀ l k,
    |∫ x, p x * dd l (dd k (cvs R (nk R T) h)) x| ≤ K * (P * N) := by
  obtain ⟨C1, hC1, h1⟩ := nk_bounds
  obtain ⟨C2, h2⟩ := kap_bounds
  have hC2 := h2.1
  have hv := vB_nonneg
  have hN2 := cN2_nonneg
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  set A := C1 * (4 * R⁻¹) ^ 3 * √(R ^ 3 * vB) with hA
  set B := 16 * R⁻¹ ^ 2 * (1 + C2 * vB) * √((2 * R) ^ 3 * vB) with hB
  refine ⟨A * (cN2 * (R / 4)) + B + 1, by positivity, ?_⟩
  intro T P N p h hT hRT hP hN hpc hp hh hoff hin hL l k
  have hn := cc_nk hR T
  have hnoff := nk_off hR T
  set w := cvs R (nk R T) h with hw
  have hwc : Cc w := cc_cvs hn hh.smooth hoff
  set G := dd l (dd k w) with hG
  have hGc : Continuous G := ((hwc.dd k).dd l).smooth.continuous
  have hGoff : ∀ x, 2 * R < ‖x‖ → G x = 0 := dd_zero_off (dd_zero_off (cvs_off hoff) k) l
  have eG : ∀ x, G x = cvs R (dd l (dd k (nk R T))) h x := fun x => by
    have e1 : dd k w = cvs R (dd k (nk R T)) h := funext (dd_cvs_kernel hn hnoff hh.smooth k)
    rw [hG, e1, dd_cvs_kernel (hn.dd k) (dd_zero_off hnoff k) hh.smooth]
  -- near the origin
  have near : ∀ x, ‖x‖ ≤ R / 4 → |G x| ≤ A * N := by
    intro x hx
    rw [eG, cvs]
    have i1 : IntegrableOn (fun z => |h (x - z)|) (closedBall 0 R) :=
      intOn_ball (hh.smooth.continuous.comp (by fun_prop)).abs
    have h3 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
      (f := fun z => dd l (dd k (nk R T)) z * h (x - z)) (i1.const_mul (C1 * (4 * R⁻¹) ^ 3))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        rcases lt_or_ge ‖x - z‖ (R / 2) with h4 | h4
        · rw [hin _ h4]; simp
        · refine mul_le_mul_of_nonneg_right (((h1 R T hR hT hRT z).2.2.1 l k).trans ?_)
            (abs_nonneg _)
          have h5 : R / 4 ≤ ‖z‖ := by have := norm_sub_le x z; linarith
          have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
          have h6 : wt T z ≤ 4 * R⁻¹ := by
            refine (wt_le_inv hz0).trans ?_
            have := inv_anti₀ (by positivity) h5
            rwa [inv_div, div_eq_mul_inv] at this
          have := (wt_pos hT z).le
          gcongr)
    rw [integral_const_mul] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_left (ball_L2 hR hh.smooth.continuous hN hL x)
      (by positivity)).trans (le_of_eq ?_))
    rw [hA]; ring
  -- the `L²` norm
  have lapL2 : ∫ x, lap w x ^ 2 ≤ ((1 + C2 * vB) * N) ^ 2 := by
    have e1 : lap w = cvs R (lap (nk R T)) h := funext (lap_cvs hn hnoff hh.smooth)
    have h3 := young (hn.lap.smooth.continuous.measurable) (intOn_cc hn.lap) hh.smooth.continuous hN
      (lap_nk_L1 h2 hR hT hRT) hL
    have h4 := integral_sq_le (by positivity) h3
    simpa only [e1, Real.norm_eq_abs, sq_abs] using h4
  have GL2 : ∫ x, G x ^ 2 ≤ ((1 + C2 * vB) * N) ^ 2 := (hessian_L2 hwc l k).trans lapL2
  -- the splitting
  have e0 : ∫ x, p x * G x = ∫ x in closedBall 0 (2 * R), p x * G x := off_ball hGoff
  have i0 : IntegrableOn (fun x => p x * G x) (closedBall 0 (2 * R)) := intOn_ball (hpc.mul hGc)
  have hsub : closedBall (0 : E3) (R / 4) ⊆ closedBall 0 (2 * R) :=
    closedBall_subset_closedBall (by linarith)
  have e1 := integral_inter_add_sdiff (s := closedBall (0 : E3) (2 * R))
    (t := closedBall (0 : E3) (R / 4)) (f := fun x => p x * G x) (μ := volume)
    isClosed_closedBall.measurableSet i0
  rw [inter_eq_right.2 hsub] at e1
  have b1 : |∫ x in closedBall 0 (R / 4), p x * G x| ≤ P * (A * N) * (cN2 * (R / 4)) :=
    pair_sup (by positivity) hP (fun x hx hx2 => hp x hx (by linarith)) near
  have b2 : |∫ x in closedBall 0 (2 * R) \ closedBall 0 (R / 4), p x * G x| ≤ P * N * B := by
    have i1 : IntegrableOn (fun x => |G x|) (closedBall 0 (2 * R)) := intOn_ball hGc.abs
    have hms : MeasurableSet (closedBall (0 : E3) (2 * R) \ closedBall 0 (R / 4)) :=
      isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
    have h3 := norm_integral_le_of_norm_le
      (μ := volume.restrict (closedBall (0 : E3) (2 * R) \ closedBall 0 (R / 4)))
      (f := fun x => p x * G x) ((i1.mono_set sdiff_subset).const_mul (P * (16 * R⁻¹ ^ 2))) (by
        filter_upwards [ae_restrict_mem hms] with x hx
        have hx1 := mem_closedBall_zero_iff.1 hx.1
        have hx2 : R / 4 < ‖x‖ := by
          have := hx.2; rwa [mem_closedBall_zero_iff, not_le] at this
        have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ((hp x hx0 hx1).trans ?_) (abs_nonneg _)
        have h6 : ‖x‖⁻¹ ≤ 4 * R⁻¹ := by
          have := inv_anti₀ (by positivity) hx2.le
          rwa [inv_div, div_eq_mul_inv] at this
        calc P * ‖x‖⁻¹ ^ 2 ≤ P * (4 * R⁻¹) ^ 2 := by gcongr
          _ = P * (16 * R⁻¹ ^ 2) := by ring)
    rw [integral_const_mul] at h3
    refine h3.trans ?_
    have h4 : ∫ x in closedBall (0 : E3) (2 * R) \ closedBall 0 (R / 4), |G x|
        ≤ ∫ x in closedBall (0 : E3) (2 * R), |G x| :=
      setIntegral_mono_set i1 (Eventually.of_forall fun x => abs_nonneg _)
        (Eventually.of_forall fun x hx => hx.1)
    have h5 : ∫ x in closedBall (0 : E3) (2 * R), |G x|
        ≤ (1 + C2 * vB) * N * √((2 * R) ^ 3 * vB) := by
      refine (abs_ball (by positivity) hGc).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans ?_ GL2⟩
      exact setIntegral_le_integral (cc_sq_integrable ((hwc.dd k).dd l))
        (Eventually.of_forall fun x => sq_nonneg _)
    calc P * (16 * R⁻¹ ^ 2) * ∫ x in closedBall (0 : E3) (2 * R) \ closedBall 0 (R / 4), |G x|
        ≤ P * (16 * R⁻¹ ^ 2) * ((1 + C2 * vB) * N * √((2 * R) ^ 3 * vB)) := by
          gcongr; exact h4.trans h5
      _ = P * N * B := by rw [hB]; ring
  rw [e0, ← e1]
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have : 0 ≤ P * N := by positivity
  nlinarith

end NoFeller.Cut
