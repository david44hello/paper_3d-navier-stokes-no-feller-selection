-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Phys
public import NoFeller.RayExists.ContRep
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# The physical field is a weak solution in `L⁴` of space and time
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {nu per MM : ℝ} {UU : Fin 3 → ℝ → E3 → ℝ}

theorem measurable_phys (h : ∀ i, Measurable (Function.uncurry (UU i))) (i : Fin 3) :
    Measurable (Function.uncurry (phys nu UU i)) := by
  have m1 : Measurable fun p : ℝ × E3 => (√(nu * p.1))⁻¹ * UU i (Real.log p.1) (√(nu / p.1) • p.2) := by
    have := (h i).comp (by fun_prop : Measurable fun p : ℝ × E3 => (Real.log p.1, √(nu / p.1) • p.2))
    exact (by fun_prop : Measurable fun p : ℝ × E3 => (√(nu * p.1))⁻¹).mul this
  have e : Function.uncurry (phys nu UU i) = (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator
      fun p : ℝ × E3 => (√(nu * p.1))⁻¹ * UU i (Real.log p.1) (√(nu / p.1) • p.2) := by
    funext p
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem (show p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3) from ⟨hp, mem_univ _⟩)]
      simp only [Function.uncurry, phys, indicator_of_mem hp]
    · rw [indicator_of_notMem fun h' => hp h'.1]
      simp only [Function.uncurry, phys, indicator_of_notMem hp]
  rw [e]
  exact m1.indicator (measurableSet_Ioo.prod MeasurableSet.univ)

/-- The change of variables for a test that lives in `(0, 1)`. -/
theorem integral_Phi' (hn : 0 < nu) {FF : ℝ × E3 → ℝ} (h0 : ∀ p : ℝ × E3, p.1 ∉ Ioo (0 : ℝ) 1 → FF p = 0) :
    ∫ tau, ∫ y, Real.exp tau * lam nu tau ^ 3 * FF (Phi nu (tau, y)) = ∫ t, ∫ x, FF (t, x) := by
  rw [integral_Phi hn]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero E3 ℝ)
  exact h0 (t, x) fun h' => ht h'.1

/-- The divergence condition against tests in time and space. -/
theorem SimWeak.phys_div (h : SimWeak nu per MM UU) (hn : 0 < nu) (hP : 0 < per) {gg : ℝ × E3 → ℝ}
    (hg : Cc gg) (hs : tsupport gg ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∫ t, ∫ x, ∑ i, phys nu UU i t x * dX i gg (t, x) = 0 := by
  have hw : ContDiff ℝ ∞ fun tau => Real.exp tau * lam nu tau := Real.contDiff_exp.mul contDiff_lam
  have key := h.div_free' hP (hg.tl hn hs hw)
  have out : ∀ i, ∀ p : ℝ × E3, p.1 ∉ Ioo (0 : ℝ) 1 → dX i gg p = 0 := fun i p hp =>
    dX_zero (fun h' => hp (hs h').1) i
  have e : ∀ tau y, ∑ i, UU i tau y * dX i (tl nu (fun tau => Real.exp tau * lam nu tau) gg) (tau, y)
      = nu * (Real.exp tau * lam nu tau ^ 3 * (fun p : ℝ × E3 => ∑ i, phys nu UU i p.1 p.2 * dX i gg p)
        (Phi nu (tau, y))) := by
    intro tau y
    simp only [dX_tl hg hw]
    simp only [tl]
    by_cases ht : tau < 0
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [phys_Phi hn UU i ht y]
      simp only [Phi]; ring
    · have hn1 : (Phi nu (tau, y)).1 ∉ Ioo (0 : ℝ) 1 := fun h' => by
        have := h'.2
        simp only [Phi] at this
        rw [← Real.exp_zero] at this
        exact ht (Real.exp_lt_exp.1 this)
      simp only [out _ _ hn1, mul_zero, Finset.sum_const_zero]
  simp only [e] at key
  simp only [integral_const_mul] at key
  have h2 := (mul_eq_zero.1 key).resolve_left hn.ne'
  rw [← integral_Phi' hn (FF := fun p : ℝ × E3 => ∑ i, phys nu UU i p.1 p.2 * dX i gg p) fun p hp => by
    simp only [out _ _ hp, mul_zero, Finset.sum_const_zero]]
  simp only [← integral_const_mul] at h2 ⊢
  exact h2

/-- The equation in physical variables. -/
theorem SimWeak.phys_equation (h : SimWeak nu per MM UU) (hn : 0 < nu) (hP : 0 < per)
    {et : Fin 3 → ℝ × E3 → ℝ} (he : ∀ i, Cc (et i)) (hs : ∀ i, tsupport (et i) ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hd : ∀ p, ∑ i, dX i (et i) p = 0) :
    ∫ t, ∫ x, ∑ i, phys nu UU i t x * adjH (et i) (t, x)
      = -∫ t, ∫ x, ∑ j, ∑ k, phys nu UU j t x * phys nu UU k t x * dX k (et j) (t, x) := by
  have hdt : ∀ p, ∑ i, dX i (tl nu Real.exp (et i)) p = 0 := fun p => by
    simp only [fun i => dX_tl (nu := nu) (he i) Real.contDiff_exp i]
    simp only [tl]
    rw [← Finset.mul_sum, hd, mul_zero]
  have key := h.equation' hP (fun i => (he i).tl hn (hs i) Real.contDiff_exp) hdt
  have o1 : ∀ i, ∀ p : ℝ × E3, p.1 ∉ Ioo (0 : ℝ) 1 → adjH (et i) p = 0 := fun i p hp =>
    adjH_zero fun h' => hp (hs i h').1
  have o2 : ∀ j k, ∀ p : ℝ × E3, p.1 ∉ Ioo (0 : ℝ) 1 → dX k (et j) p = 0 := fun j k p hp =>
    dX_zero (fun h' => hp (hs j h').1) k
  have nmem : ∀ {tau : ℝ} {y : E3}, ¬ tau < 0 → (Phi nu (tau, y)).1 ∉ Ioo (0 : ℝ) 1 := by
    intro tau y ht h'
    have := h'.2
    simp only [Phi] at this
    rw [← Real.exp_zero] at this
    exact ht (Real.exp_lt_exp.1 this)
  have e1 : ∀ tau y, ∑ i, UU i tau y * Lst nu (tl nu Real.exp (et i)) (tau, y)
      = -nu ^ 2 * (Real.exp tau * lam nu tau ^ 3 * (fun p : ℝ × E3 => ∑ i, phys nu UU i p.1 p.2 * adjH (et i) p)
        (Phi nu (tau, y))) := by
    intro tau y
    simp only [Lst_tl hn (he _)]
    by_cases ht : tau < 0
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [phys_Phi hn UU i ht y]
      have h3 := lam_sq hn tau
      simp only [Phi]
      rw [← h3]; ring
    · simp only [o1 _ _ (nmem ht), mul_zero, neg_zero, Finset.sum_const_zero]
  have e2 : ∀ tau y, ∑ j, ∑ k, UU j tau y * UU k tau y * dX k (tl nu Real.exp (et j)) (tau, y)
      = nu ^ 2 * (Real.exp tau * lam nu tau ^ 3 * (fun p : ℝ × E3 =>
        ∑ j, ∑ k, phys nu UU j p.1 p.2 * phys nu UU k p.1 p.2 * dX k (et j) p) (Phi nu (tau, y))) := by
    intro tau y
    simp only [dX_tl (he _) Real.contDiff_exp]
    simp only [tl]
    by_cases ht : tau < 0
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [phys_Phi hn UU j ht y, phys_Phi hn UU k ht y]
      simp only [Phi]; ring
    · simp only [o2 _ _ _ (nmem ht), mul_zero, Finset.sum_const_zero]
  have c1 := integral_Phi' hn (FF := fun p : ℝ × E3 => ∑ i, phys nu UU i p.1 p.2 * adjH (et i) p) fun p hp => by
    simp only [o1 _ _ hp, mul_zero, Finset.sum_const_zero]
  have c2 := integral_Phi' hn (FF := fun p : ℝ × E3 =>
      ∑ j, ∑ k, phys nu UU j p.1 p.2 * phys nu UU k p.1 p.2 * dX k (et j) p) fun p hp => by
    simp only [o2 _ _ _ hp, mul_zero, Finset.sum_const_zero]
  have k1 : ∫ t, ∫ y, ∑ i, UU i t y * Lst nu (tl nu Real.exp (et i)) (t, y)
      = -nu ^ 2 * ∫ t, ∫ x, ∑ i, phys nu UU i t x * adjH (et i) (t, x) := by
    rw [← c1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun tau => ?_)
    beta_reduce
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => e1 tau y)
  have k2 : ∫ t, ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * dX k (tl nu Real.exp (et j)) (t, y)
      = nu ^ 2 * ∫ t, ∫ x, ∑ j, ∑ k, phys nu UU j t x * phys nu UU k t x * dX k (et j) (t, x) := by
    rw [← c2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun tau => ?_)
    beta_reduce
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => e2 tau y)
  rw [k1, k2] at key
  have n2 : nu ^ 2 ≠ 0 := by positivity
  have : nu ^ 2 * (∫ t, ∫ x, ∑ i, phys nu UU i t x * adjH (et i) (t, x))
      = nu ^ 2 * -∫ t, ∫ x, ∑ j, ∑ k, phys nu UU j t x * phys nu UU k t x * dX k (et j) (t, x) := by
    linarith
  exact mul_left_cancel₀ n2 this

/-- The pairing with a gradient vanishes on every time interval. -/
theorem SimWeak.phys_div_int (h : SimWeak nu per MM UU) (hn : 0 < nu) (hP : 0 < per)
    (h4 : ∀ i, STL (phys nu UU i)) {phi : E3 → ℝ} (hp : Cc phi) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∫ t in Ioo a b, ∫ x, ∑ i, phys nu UU i t x * fderiv ℝ phi x (ue i) = 0 := by
  have hh := fun i => hp.deriv (ue i)
  choose rho MM' r0 hb' using fun i => (hh i).tb
  have ii := fun i => (h4 i).integrable_mul (ZZ := fun p => fderiv ℝ phi p.2 (ue i))
    ((hb' i).cont.measurable.comp measurable_snd) (r0 i) (fun p => (hb' i).bd _) (fun t x hx => (hb' i).supp x hx)
  have iS := integrable_finsetSum Finset.univ fun i _ => ii i
  set pp : ℝ → ℝ := fun t => ∫ x, ∑ i, phys nu UU i t x * fderiv ℝ phi x (ue i)
  have ip : Integrable pp := iS.integral_prod_left
  -- the function of time vanishes almost everywhere on (0, 1)
  have z : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → pp t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (ip.locallyIntegrable.locallyIntegrableOn _)
      fun g hg hc hs => ?_
    let gg : ℝ × E3 → ℝ := fun p => g p.1 * phi p.2
    have cg : Cc gg := by
      refine ⟨(hg.comp contDiff_fst).mul (hp.smooth.comp contDiff_snd), ?_⟩
      refine HasCompactSupport.intro (hc.isCompact.prod hp.compact.isCompact) fun p hp' => ?_
      by_cases h1 : p.1 ∈ tsupport g
      · have h2 : p.2 ∉ tsupport phi := fun h2 => hp' ⟨h1, h2⟩
        simp only [gg]; rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
      · simp only [gg]; rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    have sg : tsupport gg ⊆ Ioo (0 : ℝ) 1 ×ˢ univ := by
      intro p hp'
      have : p ∈ (Prod.fst ⁻¹' tsupport g : Set (ℝ × E3)) :=
        closure_minimal (s := Function.support gg) (t := Prod.fst ⁻¹' tsupport g) (fun q hq => subset_tsupport _ (left_ne_zero_of_mul hq))
          ((isClosed_tsupport g).preimage continuous_fst) hp'
      exact ⟨hs this, mem_univ _⟩
    have dg : ∀ i p, dX i gg p = g p.1 * fderiv ℝ phi p.2 (ue i) := by
      intro i p
      have := fderiv_slice cg p.1 p.2 i
      rw [← this]
      have e : (fun x => gg (p.1, x)) = fun x => g p.1 * phi x := rfl
      rw [e, fderiv_const_mul (hp.smooth.differentiable (by simp) _)]; rfl
    have key := h.phys_div hn hP cg sg
    rw [← key]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [pp, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [z] with t ht hm
  exact ht ⟨ha.trans_lt hm.1, hm.2.trans_le hb⟩

/-- The integral of the fourth power over `(0, 1)`. -/
theorem SimWeak.phys_four (h : SimWeak nu per MM UU) (hn : 0 < nu) (hP : 0 < per) (i : Fin 3) :
    ∫⁻ t, ∫⁻ x, ‖phys nu UU i t x‖ₑ ^ (4 : ℝ) < ⊤ := by
  have mp := measurable_phys (nu := nu) h.meas i
  let NN : ℝ → ℝ≥0∞ := fun tau => ∫⁻ y, ‖UU i tau y‖ₑ ^ (4 : ℝ)
  have mN : Measurable NN := ((h.meas i).enorm.pow_const _).lintegral_prod_right'
  set KK := ∫⁻ t in Ioc 0 per, NN t
  have hK : KK < ⊤ := h.four i
  -- the change of variables
  have e1 : ∫⁻ t, ∫⁻ x, ‖phys nu UU i t x‖ₑ ^ (4 : ℝ)
      = ∫⁻ t in Ioi 0, ∫⁻ x, ‖phys nu UU i t x‖ₑ ^ (4 : ℝ) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have : ∀ x, phys nu UU i t x = 0 := fun x => indicator_of_notMem (fun h' => ht h'.1) _
      simp [this]
  have e2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t => ∫⁻ x, ‖phys nu UU i t x‖ₑ ^ (4 : ℝ))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at e2
  rw [e1, e2]
  set C0 : ℝ := nu⁻¹ ^ 4 * √nu
  have e3 : ∀ tau, ENNReal.ofReal |Real.exp tau| * ∫⁻ x, ‖phys nu UU i (Real.exp tau) x‖ₑ ^ (4 : ℝ)
      ≤ (Iio (0 : ℝ)).indicator (fun tau => ENNReal.ofReal (C0 * Real.exp (tau / 2)) * NN tau) tau := by
    intro tau
    have l0 := lam_pos hn tau
    by_cases ht : tau < 0
    · rw [indicator_of_mem (show tau ∈ Iio (0 : ℝ) from ht)]
      have m1 : Measurable fun x => ‖phys nu UU i (Real.exp tau) x‖ₑ ^ (4 : ℝ) :=
        (mp.comp measurable_prodMk_left).enorm.pow_const _
      have s1 := lintegral_comp_smul3 m1 l0
      have s2 : ∀ y, ‖phys nu UU i (Real.exp tau) (lam nu tau • y)‖ₑ ^ (4 : ℝ)
          = ENNReal.ofReal ((nu * lam nu tau)⁻¹ ^ 4) * ‖UU i tau y‖ₑ ^ (4 : ℝ) := by
        intro y
        have : phys nu UU i (Real.exp tau) (lam nu tau • y) = (nu * lam nu tau)⁻¹ * UU i tau y := by
          rw [phys_Phi hn UU i ht y, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        rw [this, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.enorm_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        norm_cast
      simp only [s2] at s1
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at s1
      have s3 : ∫⁻ x, ‖phys nu UU i (Real.exp tau) x‖ₑ ^ (4 : ℝ)
          = ENNReal.ofReal (lam nu tau ^ 3 * (nu * lam nu tau)⁻¹ ^ 4) * NN tau := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc, s1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      rw [s3, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine le_of_eq (congrArg (fun a => ENNReal.ofReal a * NN tau) ?_)
      have h3 := lam_sq hn tau
      rw [← h3]
      have h4 : √nu ^ 2 = nu := Real.sq_sqrt hn.le
      have h5 : 0 < √nu := Real.sqrt_pos.2 hn
      have h6 : lam nu tau = (√nu)⁻¹ * Real.exp (tau / 2) := rfl
      simp only [C0]
      rw [show Real.exp (tau / 2) = √nu * lam nu tau by rw [h6]; field_simp]
      field_simp
      linear_combination (-1 : ℝ) * h4
    · rw [indicator_of_notMem (show tau ∉ Iio (0 : ℝ) from ht)]
      have : ∀ x, phys nu UU i (Real.exp tau) x = 0 := fun x => indicator_of_notMem (fun h' => ht (by
        have := h'.2; rw [← Real.exp_zero] at this; exact Real.exp_lt_exp.1 this)) _
      simp [this]
  refine (lintegral_mono e3).trans_lt ?_
  rw [lintegral_indicator measurableSet_Iio]
  -- a geometric series over the periods
  set q := Real.exp (-(per / 2))
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  let II : ℕ → Set ℝ := fun n => Ioc (-((n : ℝ) + 1) * per) (-(n : ℝ) * per)
  have cov : Iio (0 : ℝ) ⊆ ⋃ n, II n := by
    intro t ht
    have ht0 : 0 < -t := neg_pos.2 ht
    refine mem_iUnion.2 ⟨⌊-t / per⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one (-t / per)
      rw [div_lt_iff₀ hP] at this
      linarith
    · have := Nat.floor_le (show 0 ≤ -t / per by positivity)
      rw [le_div_iff₀ hP] at this
      linarith
  have each : ∀ n, ∫⁻ t in II n, ENNReal.ofReal (C0 * Real.exp (t / 2)) * NN t
      ≤ ENNReal.ofReal C0 * KK * ENNReal.ofReal q ^ n := by
    intro n
    have C00 : 0 ≤ C0 := by positivity
    have b1 : ∀ t ∈ II n, ENNReal.ofReal (C0 * Real.exp (t / 2)) * NN t
        ≤ ENNReal.ofReal C0 * ENNReal.ofReal q ^ n * NN t := by
      intro t ht
      gcongr
      rw [← ENNReal.ofReal_pow q0.le, ← ENNReal.ofReal_mul C00]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ C00)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have := ht.2
      linarith
    refine (setLIntegral_mono' measurableSet_Ioc b1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    have sh : ∫⁻ t in II n, NN t = KK := by
      have per1 : ∀ t, NN (t + (-((n : ℝ) + 1) * per)) = NN t := by
        intro t
        simp only [NN]
        refine lintegral_congr fun y => ?_
        have := h.periodic_int i (-((n : ℤ) + 1)) t y
        push_cast at this
        rw [this]
      have kk : KK = ∫⁻ t, (Ioc 0 per).indicator NN t := (lintegral_indicator measurableSet_Ioc _).symm
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_add_right_eq_self _ (-((n : ℝ) + 1) * per), kk]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc 0 per
      · rw [indicator_of_mem ht, indicator_of_mem, per1]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [indicator_of_notMem ht, indicator_of_notMem]
        exact fun h' => ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [sh]
    exact le_of_eq (by ring)
  calc ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (C0 * Real.exp (t / 2)) * NN t
      ≤ ∫⁻ t in ⋃ n, II n, ENNReal.ofReal (C0 * Real.exp (t / 2)) * NN t := lintegral_mono_set cov
    _ ≤ ∑' n, ∫⁻ t in II n, ENNReal.ofReal (C0 * Real.exp (t / 2)) * NN t := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal C0 * KK * ENNReal.ofReal q ^ n := ENNReal.tsum_le_tsum each
    _ = ENNReal.ofReal C0 * KK * (1 - ENNReal.ofReal q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := by
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK) (ENNReal.inv_lt_top.2 ?_)
      rw [tsub_pos_iff_lt, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 q1

theorem SimWeak.physWeak (h : SimWeak nu per MM UU) (hn : 0 < nu) (hP : 0 < per) :
    PhysWeak (phys nu UU) := by
  have hz : ∀ i t, t ∉ Ioo (0 : ℝ) 1 → ∀ x, phys nu UU i t x = 0 := fun i t ht x => indicator_of_notMem ht _
  have mm := measurable_phys (nu := nu) h.meas
  -- a first copy without the divergence condition gives local integrability
  have loc : ∀ i, STL (phys nu UU i) := fun i => by
    refine ⟨mm i, fun R hR => ?_⟩
    have h2 := strip_two_of_four (mm i) (hz i) hR
    have := strip_holder (gg := fun t x => (Metric.ball (0 : E3) R).indicator (fun x => ‖phys nu UU i t x‖ₑ) x)
      ((mm i).enorm.indicator (measurable_snd measurableSet_ball)) (fun t ht x => by
        by_cases hx : x ∈ Metric.ball (0 : E3) R
        · rw [indicator_of_mem hx, hz i t ht x, enorm_zero]
        · rw [indicator_of_notMem hx]) hR
    have e1 : ∀ t, ∫⁻ x in Metric.ball (0 : E3) R, (Metric.ball (0 : E3) R).indicator
        (fun x => ‖phys nu UU i t x‖ₑ) x = ∫⁻ x in Metric.ball (0 : E3) R, ‖phys nu UU i t x‖ₑ := fun t =>
      setLIntegral_congr_fun measurableSet_ball fun x hx => indicator_of_mem hx _
    have e2 : ∀ t, ∫⁻ x, (Metric.ball (0 : E3) R).indicator (fun x => ‖phys nu UU i t x‖ₑ) x ^ (2 : ℝ)
        = ∫⁻ x in Metric.ball (0 : E3) R, ‖phys nu UU i t x‖ₑ ^ (2 : ℝ) := fun t => by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : E3) R
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num)]
    simp only [e1, e2] at this
    refine this.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (h2.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (h.phys_four hn hP i).ne) ENNReal.ofReal_lt_top)).ne) ENNReal.ofReal_lt_top)
  exact ⟨mm, hz, h.phys_four hn hP, fun phi hp a b ha _ hb => h.phys_div_int hn hP loc hp ha hb,
    fun et he hs hd => h.phys_equation hn hP he hs hd⟩

end

end NoFeller.Ray
