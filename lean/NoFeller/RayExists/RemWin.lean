-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Ray
public import NoFeller.RayExists.RemSim
public import NoFeller.RayExists.RemCorr
public import NoFeller.RayExists.RemConv
import Mathlib

@[expose] public section

/-!
# The remainder in similarity variables on one window of times
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {nu per MM CA : ℝ} {Us : ℝ → E3 → E3} {A : E3 → E3}

/-- The datum at viscosity one. -/
noncomputable def Atf (nu : ℝ) (A : E3 → E3) (x : E3) : E3 := (√nu)⁻¹ • A (√nu • x)

/-- The remainder. -/
noncomputable def wf (nu : ℝ) (Us : ℝ → E3 → E3) (A : E3 → E3) (tau : ℝ) (y : E3) : E3 := Us tau y - heatVisc nu (zoom A tau) y

/-- The heat evolution of the datum through the heat flow at viscosity one. -/
theorem heat_zoom (hn : 0 < nu) (A : E3 → E3) (tau : ℝ) (y : E3) :
    heatVisc nu (zoom A tau) y = (nu * lam nu tau) • ht (Real.exp tau) (Atf nu A) (lam nu tau • y) := by
  have s0 := Real.sqrt_pos.2 hn
  have p4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have e1 : heatVisc nu (zoom A tau) y = ht nu (zoom A tau) y := by
    rw [heatVisc, ht_kernel hn]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    congr 1
    rw [hk_eq hn, ck, show 4 * Real.pi * nu = nu * (4 * Real.pi) by ring, Real.mul_rpow hn.le p4.le]
    congr 2
    · rw [Real.rpow_neg hn.le, rpow_three_half hn.le, inv_pow]
    · field_simp
  have e2 : √(Real.exp tau) = Real.exp (tau / 2) := by rw [Real.exp_half]
  have e3 : (nu * lam nu tau) * (√nu)⁻¹ = Real.exp (tau / 2) := by
    rw [lam]
    have : nu = √nu * √nu := (Real.mul_self_sqrt hn.le).symm
    calc _ = (nu * ((√nu)⁻¹ * (√nu)⁻¹)) * Real.exp (tau / 2) := by ring
      _ = _ := by rw [← mul_inv, ← this, mul_inv_cancel₀ hn.ne', one_mul]
  rw [e1, ht, ht, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zoom, Atf]
  rw [smul_comm (nu * lam nu tau), smul_smul (nu * lam nu tau), e3, e2]
  congr 3
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, lam, ← mul_assoc, mul_inv_cancel₀ s0.ne', one_mul, mul_comm (√nu)]

theorem wf_periodic (hper : ∀ tau, Us (tau + per) = Us tau) (hA : ∀ x, A (Real.exp (per / 2) • x) = Real.exp (-(per / 2)) • A x) :
    Function.Periodic (wf nu Us A) per := fun tau => by
  have e : zoom A (tau + per) = zoom A tau := by
    funext y
    simp only [zoom]
    rw [show (tau + per) / 2 = per / 2 + tau / 2 by ring, Real.exp_add, ← smul_smul, ← smul_smul, hA, smul_comm (Real.exp (tau / 2)),
      smul_smul (Real.exp (per / 2)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  funext y
  simp only [wf]
  rw [hper, e]

/-- The remainder at a negative time. -/
theorem wf_eq (hn : 0 < nu) {tau : ℝ} (ht0 : tau < 0) (y : E3) :
    wf nu Us A tau y = (nu * lam nu tau) • Qf (vsf nu Us) (Atf nu A) (Real.exp tau) (lam nu tau • y) := by
  have tI : Real.exp tau ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht0⟩
  have l0 := lam_pos hn tau
  rw [wf, heat_zoom hn, Qf, smul_sub, vsf_of_mem tI, pf]
  congr 1
  simp only
  rw [Real.log_exp, ← lam_sqrt hn, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (mul_pos hn (Real.exp_pos _))).ne', one_smul, smul_smul,
    lam_log hn (Real.exp_pos _), Real.log_exp, inv_mul_cancel₀ l0.ne', one_smul]

/-- **The physical field and its datum** satisfy everything that the estimates need. -/
theorem exists_phy (hn : 0 < nu) (hP : 0 < per) (hP1 : per ≤ 1) (hs : ContDiff ℝ ∞ (Function.uncurry Us))
    (hper : ∀ tau, Us (tau + per) = Us tau) (hw : SimWeak nu per MM fun i tau y => Us tau y i) {tau1 : ℝ}
    {V1 : E3 → E3} (hV : AEStronglyMeasurable V1 volume) (hdom : ∀ y, ‖V1 y‖ * cylRad y ≤ CA)
    (hcor : MemLp (fun y => Us tau1 y - V1 y) (11 / 4) (volume : Measure E3))
    (hlim : ∀ᵐ x : E3, Tendsto (fun n : ℕ => Real.exp (-((tau1 - n * per) / 2)) •
      V1 (Real.exp (-((tau1 - n * per) / 2)) • x)) atTop (𝓝 (A x))) :
    ∃ (sn : ℕ → ℝ) (B : ℝ≥0∞), Phy KO kO (vsf nu Us) (Atf nu A) sn B (CA / nu) := by
  obtain ⟨B, hB, hB4⟩ := four_vsf hn hP hP1 hs hper hw
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, tau1 < n0 * per := by
    obtain ⟨n0, h⟩ := exists_nat_gt (tau1 / per)
    exact ⟨n0, (div_lt_iff₀ hP).1 h⟩
  have sq0 := Real.sqrt_pos.2 hn
  let ta : ℕ → ℝ := fun n => tau1 - (n + n0 : ℕ) * per
  have ta0 : ∀ n, ta n < 0 := fun n => by
    simp only [ta]; push_cast
    have : 0 ≤ (n : ℝ) * per := by positivity
    nlinarith
  let LL : ℕ → ℝ := fun n => Real.exp (-(ta n / 2))
  let sn : ℕ → ℝ := fun n => Real.exp (ta n)
  let Rn : ℕ → ℝ := fun n => √nu * LL n
  have L0 : ∀ n, 0 < LL n := fun n => Real.exp_pos _
  have R0 : ∀ n, 0 < Rn n := fun n => mul_pos sq0 (L0 n)
  have sI : ∀ n, sn n ∈ Ioo (0 : ℝ) 1 := fun n => ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (ta0 n)⟩
  have tl : Tendsto ta atTop atBot := by
    have h1 : Tendsto (fun n : ℕ => ((n + n0 : ℕ) : ℝ) * per) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n0)).atTop_mul_const hP
    exact (tendsto_const_nhds (x := tau1)).add_atBot (tendsto_neg_atTop_atBot.comp h1) |>.congr fun n => by simp only [ta, Function.comp]; ring
  have sl : Tendsto sn atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tl
  have Rl : Tendsto Rn atTop atTop := by
    refine Tendsto.const_mul_atTop sq0 (Real.tendsto_exp_atTop.comp ?_)
    exact (tendsto_neg_atBot_atTop.comp (tl.atBot_div_const (by norm_num : (0 : ℝ) < 2)))
  have eR : ∀ n, Rn n / nu = (√nu)⁻¹ * LL n := fun n => by
    simp only [Rn]
    rw [div_eq_iff hn.ne']
    calc √nu * LL n = (√nu)⁻¹ * (√nu * √nu) * LL n := by rw [← mul_assoc, inv_mul_cancel₀ sq0.ne', one_mul]
      _ = _ := by rw [Real.mul_self_sqrt hn.le]; ring
  -- the physical field at the times of the sequence
  have hPm : ∀ (m : ℕ) tau, Us (tau - m * per) = Us tau := by
    intro m
    induction m with
    | zero => intro tau; simp
    | succ m ih => intro tau; rw [← ih tau, ← hper (tau - ((m + 1 : ℕ) : ℝ) * per)]; congr 1; push_cast; ring
  have ev : ∀ n, vsf nu Us (sn n) = fun x => (Rn n / nu) • Us tau1 (Rn n • x) := fun n => by
    funext x
    have s1 : 0 < sn n := (sI n).1
    have e1 : √(nu / sn n) = Rn n := by
      simp only [sn, Rn, LL]
      rw [Real.sqrt_div hn.le, ← Real.exp_half, Real.exp_neg, div_eq_mul_inv]
    have e2 : (√(nu * sn n))⁻¹ = Rn n / nu := by
      rw [eR, Real.sqrt_mul hn.le, mul_inv]
      simp only [sn, LL]
      rw [← Real.exp_half, Real.exp_neg]
    rw [vsf_of_mem (sI n), pf]
    simp only
    rw [e1, e2, show Real.log (sn n) = tau1 - ((n + n0 : ℕ) : ℝ) * per from Real.log_exp _, hPm]
  -- the limit of the smooth part
  have hl' : ∀ᵐ x : E3, Tendsto (fun n => (Rn n / nu) • V1 (Rn n • x)) atTop (𝓝 (Atf nu A x)) := by
    filter_upwards [(qmp_smul sq0).ae hlim] with x hx
    have h1 := (hx.comp (tendsto_add_atTop_nat n0)).const_smul (√nu)⁻¹
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [eR, smul_smul, smul_smul]
    congr 3
    simp only [Rn]; rw [mul_comm]
  have hsg : ∀ n, Sg (fun x => (Rn n / nu) • V1 (Rn n • x)) (CA / nu) := fun n => sg_scale hV hdom hn (R0 n)
  have sA : Sg (Atf nu A) (CA / nu) := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hsg n).sm) hl', (hsg 0).nonneg, ?_⟩
    filter_upwards [hl', ae_all_iff.2 fun n => (hsg n).le] with x h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have hU : ∃ M, CB (Us tau1) M := by
    refine ⟨3 * MM, hs.continuous.comp (by fun_prop : Continuous fun y : E3 => (tau1, y)), fun y => ?_⟩
    refine (norm_le_sum3 _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [hw.bd 0 tau1 y, hw.bd 1 tau1 y, hw.bd 2 tau1 y]
  obtain ⟨M, hU⟩ := hU
  refine ⟨sn, B, ker_KO, fun s0 h0 h1 => mild_vsf hn hP hs hw h0 h1, hB, hB4, sA, sI, sl, fun t ht x => ?_⟩
  simp only [ev]
  exact tendsto_start hn hU hV hdom hcor R0 Rl hl' (fun n => (sI n).1) sl ht.1 ht.2.le x

/-! ### One window -/

section

variable {sn : ℕ → ℝ} {B : ℝ≥0∞} {C : ℝ} (hn : 0 < nu) (h : Phy KO kO (vsf nu Us) (Atf nu A) sn B C)
include hn h

theorem exp_window {tau : ℝ} (ht0 : tau ∈ Ioo (-3 : ℝ) 0) : Real.exp tau ∈ Ioo (Real.exp (-3)) 1 :=
  ⟨Real.exp_lt_exp.2 ht0.1, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht0.2⟩

theorem wf_smooth {tau : ℝ} (ht0 : tau < 0) : ContDiff ℝ ∞ (wf nu Us A tau) := by
  have tI : Real.exp tau ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht0⟩
  have e : wf nu Us A tau = fun y => (nu * lam nu tau) • Qf (vsf nu Us) (Atf nu A) (Real.exp tau) (lam nu tau • y) := funext (wf_eq hn ht0)
  rw [e]
  exact ((h.smooth_Q tI).comp (contDiff_const_smul (lam nu tau))).const_smul (nu * lam nu tau)

omit h hn in
/-- Dilations in `L²`. -/
theorem two_smul {ff : E3 → ℝ≥0∞} (hf : Measurable ff) {R : ℝ} (hR : 0 < R) :
    twoN (fun y => ff (R • y)) = ENNReal.ofReal ((R ^ 3)⁻¹) ^ (1 / 2 : ℝ) * twoN ff := by
  simp only [lpN]
  have m1 : Measurable fun y => ff y ^ (2 : ℝ) := hf.pow_const _
  rw [lintegral_comp_smul3 (ff := fun y => ff y ^ (2 : ℝ)) m1 hR, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- **Uniform bounds in the window.** -/
theorem wf_two (k : ℕ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ tau ∈ Ioo (-3 : ℝ) 0, twoN (fun y => ‖iteratedFDeriv ℝ k (wf nu Us A tau) y‖ₑ) ≤ D := by
  have a1 : Real.exp (-3) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨D, hD0, hD⟩ := h.deriv_two k (Real.exp_pos (-3)) a1
  set l3 := lam nu (-3) with hl3
  set l0 := lam nu 0 with hl0
  have p3 : 0 < l3 := lam_pos hn _
  have p0 : 0 < l0 := lam_pos hn _
  have mono : ∀ a b : ℝ, a ≤ b → lam nu a ≤ lam nu b := fun a b hab => by
    unfold lam
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  refine ⟨ENNReal.ofReal (nu * l0 * l0 ^ k) * (ENNReal.ofReal ((l3 ^ 3)⁻¹) ^ (1 / 2 : ℝ) * D), by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ?_ hD0)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, fun tau ht0 => ?_⟩
  set l := lam nu tau with hl
  have pl : 0 < l := lam_pos hn _
  have l1 : l3 ≤ l := mono _ _ ht0.1.le
  have l2 : l ≤ l0 := mono _ _ ht0.2.le
  have tI := exp_window (nu := nu) (Us := Us) (A := A) hn h ht0
  have tI0 : Real.exp tau ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, tI.2⟩
  have cQ := h.smooth_Q tI0
  set QQ := Qf (vsf nu Us) (Atf nu A) (Real.exp tau) with hQQ
  let Lm : E3 →L[ℝ] E3 := l • ContinuousLinearMap.id ℝ E3
  have nL : ‖Lm‖ ≤ l0 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ pl.le fun y => ?_).trans l2
    simp only [Lm, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg pl.le, le_refl]
  have cQL : ContDiff ℝ ∞ fun y => QQ (Lm y) := cQ.comp Lm.contDiff
  have e : wf nu Us A tau = (nu * l) • fun y => QQ (Lm y) := funext fun y => wf_eq hn ht0.2 y
  have b1 : ∀ y, ‖iteratedFDeriv ℝ k (wf nu Us A tau) y‖ₑ ≤ ENNReal.ofReal (nu * l0 * l0 ^ k) * ‖iteratedFDeriv ℝ k QQ (l • y)‖ₑ := fun y => by
    rw [e, iteratedFDeriv_const_smul_apply (cQL.of_le (by exact_mod_cast le_top)).contDiffAt]
    have h1 := Lm.iteratedFDeriv_comp_right (f := QQ) (n := k) (cQ.of_le (by exact_mod_cast le_top)) y (i := k) le_rfl
    have h2 : iteratedFDeriv ℝ k (fun y => QQ (Lm y)) y = (iteratedFDeriv ℝ k QQ (Lm y)).compContinuousLinearMap fun _ => Lm := h1
    rw [h2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := (iteratedFDeriv ℝ k QQ (Lm y)).norm_compContinuousLinearMap_le fun _ => Lm
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    calc _ ≤ (nu * l0) * (‖iteratedFDeriv ℝ k QQ (Lm y)‖ * l0 ^ k) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left l2 hn.le) (h3.trans ?_) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nL k) (norm_nonneg _)
      _ = _ := by simp only [Lm, smul_apply, ContinuousLinearMap.id_apply]; ring
  have mQ : Measurable fun y => ‖iteratedFDeriv ℝ k QQ y‖ₑ := (cQ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).enorm.measurable
  have mQ' : Measurable fun y => ‖iteratedFDeriv ℝ k QQ (l • y)‖ₑ := mQ.comp (measurable_const_smul l)
  refine (isNorm_two.mono b1).trans ?_
  rw [isNorm_two.smul _ mQ', two_smul mQ pl]
  gcongr
  exact hD _ tI

/-- The norm of the remainder is continuous in the window. -/
theorem norm_cont {tau0 : ℝ} (ht0 : tau0 ∈ Ioo (-3 : ℝ) 0) :
    Tendsto (fun tau => ∫⁻ y, ‖wf nu Us A tau y‖ₑ ^ 2) (𝓝 tau0) (𝓝 (∫⁻ y, ‖wf nu Us A tau0 y‖ₑ ^ 2)) := by
  have a1 : Real.exp (-3) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨D, hD0, hD⟩ := h.time_two (Real.exp_pos (-3)) a1
  obtain ⟨E, hE0, hE⟩ := h.deriv_two 0 (Real.exp_pos (-3)) a1
  let qq : ℝ → ℝ≥0∞ := fun t => twoN fun x => ‖Qf (vsf nu Us) (Atf nu A) t x‖ₑ
  have mq : ∀ t ∈ Ioo (Real.exp (-3)) 1, Continuous (Qf (vsf nu Us) (Atf nu A) t) := fun t ht =>
    (h.smooth_Q ⟨(Real.exp_pos _).trans ht.1, ht.2⟩).continuous
  -- the norm is Lipschitz
  have lip : ∀ s t, s ∈ Ioo (Real.exp (-3)) 1 → t ∈ Ioo (Real.exp (-3)) 1 → qq t ≤ qq s + D * ENNReal.ofReal |t - s| := by
    intro s t hs ht
    have tri : qq t ≤ qq s + twoN fun x => ‖Qf (vsf nu Us) (Atf nu A) t x - Qf (vsf nu Us) (Atf nu A) s x‖ₑ := by
      refine (isNorm_two.mono fun x => ?_).trans (isNorm_two.add (mq s hs).enorm.measurable ((mq t ht).sub (mq s hs)).enorm.measurable)
      calc _ = ‖Qf (vsf nu Us) (Atf nu A) s x + (Qf (vsf nu Us) (Atf nu A) t x - Qf (vsf nu Us) (Atf nu A) s x)‖ₑ := by congr 1; abel
        _ ≤ _ := enorm_add_le _ _
    refine tri.trans (add_le_add le_rfl ?_)
    rcases lt_trichotomy s t with hh | hh | hh
    · have := hD (t - s) (by linarith) s hs (by linarith [ht.2])
      rw [add_sub_cancel] at this
      rwa [abs_of_pos (by linarith)]
    · subst hh; simp [lpN]
    · have := hD (s - t) (by linarith) t ht (by linarith [hs.2])
      rw [add_sub_cancel] at this
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      refine (le_of_eq (congrArg twoN (funext fun x => ?_))).trans this
      rw [enorm_sub_rev]
  have t0I := exp_window (nu := nu) (Us := Us) (A := A) hn h ht0
  have ev : ∀ᶠ tau in 𝓝 tau0, tau ∈ Ioo (-3 : ℝ) 0 := isOpen_Ioo.mem_nhds ht0
  have qfin : qq (Real.exp tau0) ≠ ⊤ := by
    have h1 := hE _ t0I
    refine ne_top_of_le_ne_top hE0 ((le_of_eq (congrArg twoN (funext fun x => ?_))).trans h1)
    exact en_congr norm_iteratedFDeriv_zero.symm
  have small : Tendsto (fun tau => D * ENNReal.ofReal |Real.exp tau - Real.exp tau0|) (𝓝 tau0) (𝓝 0) := by
    have c1 : Continuous fun tau => |Real.exp tau - Real.exp tau0| := by fun_prop
    have c2 := (ENNReal.continuous_ofReal.comp c1).tendsto tau0
    simp only [Function.comp, sub_self, abs_zero, ENNReal.ofReal_zero] at c2
    have := ENNReal.Tendsto.const_mul (a := D) c2 (Or.inr hD0)
    rwa [mul_zero] at this
  have qc : Tendsto (fun tau => qq (Real.exp tau)) (𝓝 tau0) (𝓝 (qq (Real.exp tau0))) := by
    have up := small.const_add (qq (Real.exp tau0))
    have lo := ENNReal.Tendsto.sub (tendsto_const_nhds (x := qq (Real.exp tau0)) (f := 𝓝 tau0)) small (Or.inl qfin)
    rw [add_zero] at up
    rw [tsub_zero] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [ev] with tau htau
      rw [tsub_le_iff_right, abs_sub_comm]
      exact lip _ _ (exp_window (nu := nu) (Us := Us) (A := A) hn h htau) t0I
    · filter_upwards [ev] with tau htau
      exact lip _ _ t0I (exp_window (nu := nu) (Us := Us) (A := A) hn h htau)
  -- the formula
  let cc : ℝ → ℝ≥0∞ := fun tau => ENNReal.ofReal ((nu * lam nu tau) ^ 2 * (lam nu tau ^ 3)⁻¹)
  have form : ∀ tau ∈ Ioo (-3 : ℝ) 0, ∫⁻ y, ‖wf nu Us A tau y‖ₑ ^ 2 = cc tau * qq (Real.exp tau) ^ 2 := fun tau htau => by
    have pl := lam_pos hn tau
    have tI := exp_window (nu := nu) (Us := Us) (A := A) hn h htau
    have m1 : Measurable fun x => ‖Qf (vsf nu Us) (Atf nu A) (Real.exp tau) x‖ₑ ^ 2 := (mq _ tI).enorm.measurable.pow_const _
    have e1 : qq (Real.exp tau) ^ 2 = ∫⁻ x, ‖Qf (vsf nu Us) (Atf nu A) (Real.exp tau) x‖ₑ ^ 2 := by
      have := lpN_pow (pp := 2) (by norm_num) fun x => ‖Qf (vsf nu Us) (Atf nu A) (Real.exp tau) x‖ₑ
      simpa only [ENNReal.rpow_two] using this
    have e2 : ∀ y, ‖wf nu Us A tau y‖ₑ ^ 2 = ENNReal.ofReal ((nu * lam nu tau) ^ 2)
        * (fun x => ‖Qf (vsf nu Us) (Atf nu A) (Real.exp tau) x‖ₑ ^ 2) (lam nu tau • y) := fun y => by
      rw [wf_eq hn htau.2, enorm_smul, mul_pow, Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity)]
    rw [e1, lintegral_congr e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_smul3 m1 pl, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
  have cl : ContinuousAt (fun tau => (nu * lam nu tau) ^ 2 * (lam nu tau ^ 3)⁻¹) tau0 := by
    have c1 : Continuous (lam nu) := contDiff_lam.continuous
    exact ((continuous_const.mul c1).pow 2).continuousAt.mul ((c1.pow 3).continuousAt.inv₀ (pow_pos (lam_pos hn tau0) 3).ne')
  have ccl : Tendsto cc (𝓝 tau0) (𝓝 (cc tau0)) := (ENNReal.continuous_ofReal.tendsto _).comp cl.tendsto
  rw [form tau0 ht0]
  refine (ENNReal.Tendsto.mul ccl (Or.inr (by finiteness)) (ENNReal.Tendsto.pow (n := 2) qc) (Or.inr ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [ev] with tau htau using (form tau htau).symm

/-- The remainder is continuous at every point. -/
theorem pt_cont (hs : ContDiff ℝ ∞ (Function.uncurry Us)) {tau0 : ℝ} (ht0 : tau0 ∈ Ioo (-3 : ℝ) 0) (y : E3) :
    Tendsto (fun tau => wf nu Us A tau y) (𝓝 tau0) (𝓝 (wf nu Us A tau0 y)) := by
  have t0I := exp_window (nu := nu) (Us := Us) (A := A) hn h ht0
  have c1 : Continuous fun tau => Us tau y := hs.continuous.comp (by fun_prop : Continuous fun tau : ℝ => (tau, y))
  have cl : Continuous (lam nu) := contDiff_lam.continuous
  have oS : IsOpen (Ioo (Real.exp (-3)) 1 ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  have c2 : ContinuousAt (fun p : ℝ × E3 => ht p.1 (Atf nu A) p.2) (Real.exp tau0, lam nu tau0 • y) :=
    (h.sgA.cont_heat (Real.exp_pos (-3))).continuousAt (oS.mem_nhds ⟨t0I, mem_univ _⟩)
  have c3 : ContinuousAt (fun tau => ht (Real.exp tau) (Atf nu A) (lam nu tau • y)) tau0 :=
    ContinuousAt.comp (f := fun tau : ℝ => (Real.exp tau, lam nu tau • y)) (g := fun p : ℝ × E3 => ht p.1 (Atf nu A) p.2) c2 (by fun_prop)
  have c5 : ContinuousAt (fun tau => nu * lam nu tau) tau0 := (continuous_const.mul cl).continuousAt
  have c4 : ContinuousAt (fun tau => Us tau y - (nu * lam nu tau) • ht (Real.exp tau) (Atf nu A) (lam nu tau • y)) tau0 :=
    c1.continuousAt.sub (c5.smul c3)
  have e : ∀ tau, wf nu Us A tau y = Us tau y - (nu * lam nu tau) • ht (Real.exp tau) (Atf nu A) (lam nu tau • y) := fun tau => by
    rw [wf, heat_zoom hn]
  simp only [e]
  exact c4.tendsto

end

end NoFeller.Ray
