-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.TimeStep
import Mathlib

@[expose] public section

/-!
# Iterated differences and derivatives, in a norm
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

omit [NormedSpace ℝ VV] in
theorem en_congr {WW : Type} [NormedAddCommGroup WW] {a : VV} {b : WW} (h : ‖a‖ = ‖b‖) : ‖a‖ₑ = ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, h]

/-- Iterated differences. -/
def dfs : List E3 → (E3 → VV) → E3 → VV
  | [], ff => ff
  | y :: l, ff => dfs l fun x => ff (x + y) - ff x

/-- The product of the norms of the steps. -/
noncomputable def pn (l : List E3) : ℝ≥0∞ := (l.map fun y => ‖y‖ₑ).prod

theorem pn_nil : pn [] = 1 := rfl

theorem pn_cons (y : E3) (l : List E3) : pn (y :: l) = ‖y‖ₑ * pn l := by simp [pn]

theorem pn_ne_top (l : List E3) : pn l ≠ ⊤ := by
  induction l with
  | nil => simp [pn_nil]
  | cons y l ih => rw [pn_cons]; exact ENNReal.mul_ne_top enorm_ne_top ih

/-- One more difference, from the outside. -/
theorem dfs_shift (l : List E3) : ∀ (ff : E3 → VV) (y x : E3),
    dfs l (fun x => ff (x + y) - ff x) x = dfs l ff (x + y) - dfs l ff x := by
  induction l with
  | nil => intro ff y x; rfl
  | cons z l ih =>
    intro ff y x
    simp only [dfs]
    rw [← ih]
    congr 1
    funext x
    rw [add_right_comm x z y]; abel

theorem dfs_cons (y : E3) (l : List E3) (ff : E3 → VV) (x : E3) :
    dfs (y :: l) ff x = dfs l ff (x + y) - dfs l ff x := dfs_shift l ff y x

theorem continuous_dfs (l : List E3) : ∀ {ff : E3 → VV}, Continuous ff → Continuous (dfs l ff) := by
  induction l with
  | nil => intro ff h; exact h
  | cons z l ih => intro ff h; exact ih ((h.comp (continuous_id.add continuous_const)).sub h)

theorem dfs_smul (l : List E3) (c : ℝ) : ∀ (ff : E3 → VV) (x : E3), dfs l (fun x => c • ff x) x = c • dfs l ff x := by
  induction l with
  | nil => intro ff x; rfl
  | cons z l ih =>
    intro ff x
    simp only [dfs]
    rw [← ih]
    congr 1; funext x; rw [smul_sub]

theorem dfs_sub (l : List E3) : ∀ (ff gg : E3 → VV) (x : E3), dfs l (fun x => ff x - gg x) x = dfs l ff x - dfs l gg x := by
  induction l with
  | nil => intro ff gg x; rfl
  | cons z l ih =>
    intro ff gg x
    simp only [dfs]
    rw [← ih]
    congr 1; funext x; abel

theorem dfs_tendsto (l : List E3) : ∀ {FF : ℕ → E3 → VV} {gg : E3 → VV},
    (∀ x, Tendsto (fun n => FF n x) atTop (𝓝 (gg x))) → ∀ x, Tendsto (fun n => dfs l (FF n) x) atTop (𝓝 (dfs l gg x)) := by
  induction l with
  | nil => intro FF gg h x; exact h x
  | cons z l ih => intro FF gg h x; exact ih (fun x => (h (x + z)).sub (h x)) x

variable {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN)
include hN

/-- A difference costs one derivative. -/
theorem one_diff [CompleteSpace VV] {gg : E3 → VV} (hg : ContDiff ℝ 1 gg) (y : E3) :
    NN (fun x => ‖gg (x + y) - gg x‖ₑ) ≤ ‖y‖ₑ * NN fun x => ‖fderiv ℝ gg x‖ₑ := by
  have cd : Continuous (fderiv ℝ gg) := hg.continuous_fderiv one_ne_zero
  have p1 : ∀ x, ‖gg (x + y) - gg x‖ₑ ≤ ∫⁻ th in Icc (0 : ℝ) 1, ‖y‖ₑ * ‖fderiv ℝ gg (x + th • y)‖ₑ := fun x => by
    have := enorm_sub_le_lintegral (gg := fun th : ℝ => gg (x + th • y)) (gd := fun th => fderiv ℝ gg (x + th • y) y)
      (fun th => ?_) ((cd.comp (by fun_prop)).clm_apply continuous_const)
    · refine (le_of_eq ?_).trans (this.trans (lintegral_mono fun th => ?_))
      · simp only [one_smul, zero_smul, add_zero]
      · rw [mul_comm]; exact ContinuousLinearMap.le_opENorm _ _
    · have l2 : HasDerivAt (fun th : ℝ => x + th • y) y th := by
        simpa using ((hasDerivAt_id th).smul_const y).const_add x
      exact ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt th l2
  have mF : Measurable (Function.uncurry fun (th : ℝ) (x : E3) => ‖y‖ₑ * ‖fderiv ℝ gg (x + th • y)‖ₑ) :=
    ((cd.comp (by fun_prop : Continuous fun q : ℝ × E3 => q.2 + q.1 • y)).enorm.measurable).const_mul _
  refine (hN.mono p1).trans ((hN.mink _ _ (fun _ => ‖y‖ₑ * NN fun x => ‖fderiv ℝ gg x‖ₑ) mF measurable_const
    fun th => ?_).trans (le_of_eq ?_))
  · have m1 : Measurable fun x : E3 => ‖fderiv ℝ gg (x + th • y)‖ₑ :=
      (cd.comp (by fun_prop : Continuous fun x : E3 => x + th • y)).enorm.measurable
    rw [hN.smul _ m1, hN.shift_add (fun x => ‖fderiv ℝ gg x‖ₑ) (th • y)]
  · rw [lintegral_const]; simp

theorem iter_diff [CompleteSpace VV] {ff : E3 → VV} (hf : ContDiff ℝ ∞ ff) (n : ℕ) (y : E3) :
    NN (fun x => ‖iteratedFDeriv ℝ n ff (x + y) - iteratedFDeriv ℝ n ff x‖ₑ)
      ≤ ‖y‖ₑ * NN fun x => ‖iteratedFDeriv ℝ (n + 1) ff x‖ₑ := by
  have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ n ff) := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
  refine (one_diff hN h1 y).trans (le_of_eq ?_)
  congr 2; funext x
  rw [← ofReal_norm, norm_fderiv_iteratedFDeriv, ofReal_norm]

/-- **Differences are bounded by derivatives.** -/
theorem dfs_le [CompleteSpace VV] (l : List E3) : ∀ {ff : E3 → VV}, ContDiff ℝ ∞ ff →
    NN (fun x => ‖dfs l ff x‖ₑ) ≤ pn l * NN fun x => ‖iteratedFDeriv ℝ l.length ff x‖ₑ := by
  induction l with
  | nil =>
    intro ff _
    rw [pn_nil, one_mul]
    refine le_of_eq (congrArg NN (funext fun x => ?_))
    rw [← ofReal_norm, ← ofReal_norm, List.length_nil, norm_iteratedFDeriv_zero]; rfl
  | cons y l ih =>
    intro ff hf
    have hs : ContDiff ℝ ∞ fun x => ff (x + y) := hf.comp (contDiff_id.add contDiff_const)
    refine (ih (hs.sub hf)).trans ?_
    have e : ∀ x, iteratedFDeriv ℝ l.length (fun x => ff (x + y) - ff x) x
        = iteratedFDeriv ℝ l.length ff (x + y) - iteratedFDeriv ℝ l.length ff x := fun x => by
      have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := l.length) (x := x) (f := fun x => ff (x + y)) (g := ff)
        (hs.of_le (by exact_mod_cast le_top)).contDiffAt (hf.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [← iteratedFDeriv_comp_add_right]
      exact h1
    simp only [e]
    rw [pn_cons, List.length_cons]
    calc _ ≤ pn l * (‖y‖ₑ * NN fun x => ‖iteratedFDeriv ℝ (l.length + 1) ff x‖ₑ) := by gcongr; exact iter_diff hN hf _ y
      _ = _ := by ring

omit hN in
/-- The norm of a derivative through the directional derivatives. -/
theorem iter_succ_le {ff : E3 → VV} (hf : ContDiff ℝ ∞ ff) (n : ℕ) (x : E3) :
    ‖iteratedFDeriv ℝ (n + 1) ff x‖ₑ
      ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ ff x (EuclideanSpace.single i 1)) x‖ₑ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ ff) := hf.fderiv_right (by exact_mod_cast le_top)
  set DD := iteratedFDeriv ℝ n (fderiv ℝ ff) x with hDD
  have e : ∀ v : E3, iteratedFDeriv ℝ n (fun x => fderiv ℝ ff x v) x
      = (ContinuousLinearMap.apply ℝ VV v).compContinuousMultilinearMap DD := fun v =>
    (ContinuousLinearMap.apply ℝ VV v).iteratedFDeriv_comp_left (n := n) (i := n)
      (hd.of_le (by exact_mod_cast le_top)).contDiffAt le_rfl
  have real : ‖DD‖ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ ff x (EuclideanSpace.single i 1)) x‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
    have h1 := enorm_clm_le (DD m)
    simp only [← ofReal_norm] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e]
    exact ((ContinuousLinearMap.apply ℝ VV (EuclideanSpace.single i 1)).compContinuousMultilinearMap DD).le_opNorm m
  rw [← ofReal_norm, ← norm_iteratedFDeriv_fderiv]
  refine (ENNReal.ofReal_le_ofReal real).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp only [ofReal_norm]

theorem norm_sum3 {F : Fin 3 → E3 → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) {B : ℝ≥0∞} (hB : ∀ i, NN (F i) ≤ B) :
    NN (fun x => ∑ i, F i x) ≤ 3 * B := by
  simp only [Fin.sum_univ_three]
  refine (hN.add ((hF 0).add (hF 1)) (hF 2)).trans ?_
  calc _ ≤ B + B + B := add_le_add ((hN.add (hF 0) (hF 1)).trans (add_le_add (hB 0) (hB 1))) (hB 2)
    _ = _ := by ring

/-- **Derivatives are bounded by differences.** -/
theorem iter_le_of_dfs (n : ℕ) : ∀ {ff : E3 → VV} {C : ℝ≥0∞}, ContDiff ℝ ∞ ff →
    (∀ l : List E3, l.length = n → NN (fun x => ‖dfs l ff x‖ₑ) ≤ C * pn l) →
    NN (fun x => ‖iteratedFDeriv ℝ n ff x‖ₑ) ≤ 3 ^ n * C := by
  induction n with
  | zero =>
    intro ff C _ h
    have := h [] rfl
    rw [pn_nil, mul_one] at this
    rw [pow_zero, one_mul]
    refine (le_of_eq (congrArg NN (funext fun x => ?_))).trans this
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]; rfl
  | succ n ih =>
    intro ff C hf h
    have hdir : ∀ v : E3, ContDiff ℝ ∞ fun x => fderiv ℝ ff x v := fun v =>
      (hf.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    have key : ∀ v : E3, NN (fun x => ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ ff x v) x‖ₑ) ≤ 3 ^ n * (C * ‖v‖ₑ) := fun v => by
      refine ih (hdir v) fun l hl => ?_
      let c : ℕ → ℝ := fun m => (m : ℝ) + 1
      have c0 : ∀ m, 0 < c m := fun m => by positivity
      refine hN.lim_le (FF := fun m x => c m • dfs ((c m)⁻¹ • v :: l) ff x)
        (fun m => (continuous_dfs _ hf.continuous).const_smul _) (fun m => ?_) fun x => ?_
      · simp only [enorm_smul]
        rw [hN.smul _ (continuous_dfs _ hf.continuous).enorm.measurable]
        have h1 := h ((c m)⁻¹ • v :: l) (by simp [hl])
        rw [pn_cons, enorm_smul] at h1
        have e1 : ‖c m‖ₑ * ‖(c m)⁻¹‖ₑ = 1 := by
          rw [← enorm_mul, mul_inv_cancel₀ (c0 m).ne', enorm_one]
        calc _ ≤ ‖c m‖ₑ * (C * (‖(c m)⁻¹‖ₑ * ‖v‖ₑ * pn l)) := by gcongr
          _ = (‖c m‖ₑ * ‖(c m)⁻¹‖ₑ) * (C * ‖v‖ₑ * pn l) := by ring
          _ = _ := by rw [e1, one_mul]
      · have h2 : ∀ x, Tendsto (fun m => c m • (ff (x + (c m)⁻¹ • v) - ff x)) atTop (𝓝 (fderiv ℝ ff x v)) := fun x => by
          refine ((hf.differentiable (by simp)) x).hasFDerivAt.lim v ?_
          have : (fun m => ‖c m‖) = c := funext fun m => Real.norm_of_nonneg (c0 m).le
          rw [this]
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        refine (dfs_tendsto l h2 x).congr fun m => ?_
        rw [dfs_smul]; rfl
    have hm : ∀ i : Fin 3, Measurable fun x =>
        ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ ff x (EuclideanSpace.single i 1)) x‖ₑ := fun i =>
      ((hdir _).continuous_iteratedFDeriv (by exact_mod_cast le_top)).enorm.measurable
    refine (hN.mono (iter_succ_le hf n)).trans ((norm_sum3 hN hm (B := 3 ^ n * C) fun i => (key _).trans (le_of_eq ?_)).trans
      (le_of_eq (by ring)))
    have : ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ₑ = 1 := by rw [← ofReal_norm]; simp
    rw [this, mul_one]

/-- Interpolation of the first derivative between the function and the differences of the derivative. -/
theorem landau_one [CompleteSpace VV] {GG : E3 → VV} (hG : ContDiff ℝ 1 GG) {N2 : ℝ≥0∞}
    (d1 : ∀ y, NN (fun x => ‖fderiv ℝ GG (x + y) - fderiv ℝ GG x‖ₑ) ≤ ‖y‖ₑ * N2) {h : ℝ} (h0 : 0 < h) :
    NN (fun x => ‖fderiv ℝ GG x‖ₑ) ≤ 3 * (ENNReal.ofReal h⁻¹ * (2 * NN fun x => ‖GG x‖ₑ) + ENNReal.ofReal h * N2) := by
  have cd : Continuous (fderiv ℝ GG) := hG.continuous_fderiv one_ne_zero
  have hd : ∀ x, HasFDerivAt GG (fderiv ℝ GG x) x := fun x => ((hG.differentiable one_ne_zero) x).hasFDerivAt
  have eh : ‖h‖ₑ = ENNReal.ofReal h := Real.enorm_of_nonneg h0.le
  let ee : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
  have ne : ∀ i, ‖ee i‖ₑ = 1 := fun i => by rw [← ofReal_norm]; simp [ee]
  have cs : ∀ i, Continuous fun q : ℝ × E3 => fderiv ℝ GG (q.2 + (q.1 * h) • ee i) - fderiv ℝ GG q.2 := fun i =>
    (cd.comp (by fun_prop : Continuous fun q : ℝ × E3 => q.2 + (q.1 * h) • ee i)).sub (cd.comp continuous_snd)
  let RR : Fin 3 → E3 → ℝ≥0∞ := fun i x => ∫⁻ th in Icc (0 : ℝ) 1, ENNReal.ofReal h * ‖fderiv ℝ GG (x + (th * h) • ee i) - fderiv ℝ GG x‖ₑ
  have p1 : ∀ i x, ‖GG (x + h • ee i) - GG x - h • fderiv ℝ GG x (ee i)‖ₑ ≤ RR i x := fun i x => by
    have c1 : Continuous fun th : ℝ => h • (fderiv ℝ GG (x + (th * h) • ee i) - fderiv ℝ GG x) (ee i) :=
      (((cs i).comp (by fun_prop : Continuous fun th : ℝ => (th, x))).clm_apply continuous_const).const_smul h
    have := enorm_sub_le_lintegral (gg := fun th : ℝ => GG (x + (th * h) • ee i) - (th * h) • fderiv ℝ GG x (ee i))
      (gd := fun th => h • (fderiv ℝ GG (x + (th * h) • ee i) - fderiv ℝ GG x) (ee i)) (fun th => ?_) c1
    · refine (le_of_eq ?_).trans (this.trans (lintegral_mono fun th => ?_))
      · simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero]; congr 1; abel
      · rw [enorm_smul, eh]
        gcongr
        have := ContinuousLinearMap.le_opENorm (fderiv ℝ GG (x + (th * h) • ee i) - fderiv ℝ GG x) (ee i)
        rwa [ne, mul_one] at this
    · have l1 : HasDerivAt (fun th : ℝ => (th * h) • ee i) (h • ee i) th := by
        simpa using ((hasDerivAt_id th).mul_const h).smul_const (ee i)
      have l2 : HasDerivAt (fun th : ℝ => x + (th * h) • ee i) (h • ee i) th := by simpa using l1.const_add x
      have l3 : HasDerivAt (fun th : ℝ => (th * h) • fderiv ℝ GG x (ee i)) (h • fderiv ℝ GG x (ee i)) th := by
        simpa using ((hasDerivAt_id th).mul_const h).smul_const (fderiv ℝ GG x (ee i))
      have l4 := ((hd _).comp_hasDerivAt th l2).sub l3
      exact l4.congr_deriv (by rw [map_smul, sub_apply, smul_sub])
  have mR : ∀ i, Measurable (Function.uncurry fun (th : ℝ) (x : E3) =>
      ENNReal.ofReal h * ‖fderiv ℝ GG (x + (th * h) • ee i) - fderiv ℝ GG x‖ₑ) := fun i =>
    (cs i).enorm.measurable.const_mul _
  have mR' : ∀ i, Measurable (RR i) := fun i => (mR i).lintegral_prod_left'
  have p2 : ∀ i, NN (RR i) ≤ ENNReal.ofReal h * (ENNReal.ofReal h * N2) := fun i => by
    refine (hN.mink _ _ (fun th => ENNReal.ofReal h * (‖(th * h) • ee i‖ₑ * N2)) (mR i) (by fun_prop) fun th => ?_).trans ?_
    · have m1 : Measurable fun x : E3 => ‖fderiv ℝ GG (x + (th * h) • ee i) - fderiv ℝ GG x‖ₑ :=
        ((cs i).comp (by fun_prop : Continuous fun x : E3 => (th, x))).enorm.measurable
      rw [hN.smul _ m1]
      gcongr
      exact d1 _
    · calc _ ≤ ∫⁻ _th in Icc (0 : ℝ) 1, ENNReal.ofReal h * (ENNReal.ofReal h * N2) := by
            refine setLIntegral_mono measurable_const fun th hth => ?_
            gcongr
            rw [enorm_smul, ne, mul_one, Real.enorm_of_nonneg (mul_nonneg hth.1 h0.le)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [hth.2])
        _ = _ := by rw [lintegral_const]; simp
  have mG : Measurable fun x => ‖GG x‖ₑ := hG.continuous.enorm.measurable
  have hh : ENNReal.ofReal h⁻¹ * ENNReal.ofReal h = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one]
  -- one direction
  have p3 : ∀ i, NN (fun x => ‖fderiv ℝ GG x (ee i)‖ₑ) ≤ ENNReal.ofReal h⁻¹ * (2 * NN fun x => ‖GG x‖ₑ) + ENNReal.ofReal h * N2 := fun i => by
    have mS : Measurable fun x => ‖GG (x + h • ee i)‖ₑ :=
      (hG.continuous.comp (by fun_prop : Continuous fun x : E3 => x + h • ee i)).enorm.measurable
    have b1 : ∀ x, ‖fderiv ℝ GG x (ee i)‖ₑ ≤ ENNReal.ofReal h⁻¹ * (‖GG (x + h • ee i)‖ₑ + ‖GG x‖ₑ + RR i x) := fun x => by
      have e1 : h • fderiv ℝ GG x (ee i) = GG (x + h • ee i) - GG x - (GG (x + h • ee i) - GG x - h • fderiv ℝ GG x (ee i)) := by abel
      have e2 : ENNReal.ofReal h * ‖fderiv ℝ GG x (ee i)‖ₑ ≤ ‖GG (x + h • ee i)‖ₑ + ‖GG x‖ₑ + RR i x := by
        rw [← eh, ← enorm_smul, e1]
        exact (enorm_sub_le).trans (add_le_add enorm_sub_le (p1 i x))
      calc _ = ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h * ‖fderiv ℝ GG x (ee i)‖ₑ) := by rw [← mul_assoc, hh, one_mul]
        _ ≤ _ := by gcongr
    refine (hN.mono b1).trans ?_
    have ms : Measurable fun x => ‖GG (x + h • ee i)‖ₑ + ‖GG x‖ₑ + RR i x := (mS.add mG).add (mR' i)
    rw [hN.smul _ ms]
    calc _ ≤ ENNReal.ofReal h⁻¹ * (NN (fun x => ‖GG x‖ₑ) + NN (fun x => ‖GG x‖ₑ) + ENNReal.ofReal h * (ENNReal.ofReal h * N2)) := by
          gcongr
          refine (hN.add (mS.add mG) (mR' i)).trans (add_le_add ((hN.add mS mG).trans (add_le_add (le_of_eq ?_) le_rfl)) (p2 i))
          exact hN.shift_add (fun x => ‖GG x‖ₑ) (h • ee i)
      _ = ENNReal.ofReal h⁻¹ * (2 * NN fun x => ‖GG x‖ₑ) + (ENNReal.ofReal h⁻¹ * ENNReal.ofReal h) * (ENNReal.ofReal h * N2) := by ring
      _ = _ := by rw [hh, one_mul]
  exact (hN.mono fun x => enorm_clm_le (fderiv ℝ GG x)).trans
    (norm_sum3 hN (fun i => (cd.clm_apply continuous_const).enorm.measurable) p3)

/-- **Interpolation of a derivative** between the function and the second derivative. -/
theorem landau [CompleteSpace VV] {ff : E3 → VV} (hf : ContDiff ℝ ∞ ff) (k : ℕ) {h : ℝ} (h0 : 0 < h) :
    NN (fun x => ‖iteratedFDeriv ℝ (k + 1) ff x‖ₑ) ≤ 3 * (ENNReal.ofReal h⁻¹ * (2 * NN fun x => ‖iteratedFDeriv ℝ k ff x‖ₑ)
      + ENNReal.ofReal h * NN fun x => ‖iteratedFDeriv ℝ (k + 2) ff x‖ₑ) := by
  have hG : ContDiff ℝ 1 (iteratedFDeriv ℝ k ff) := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
  refine le_trans (le_of_eq (congrArg NN (funext fun x => ?_))) (landau_one hN hG (fun y => ?_) h0)
  · exact en_congr norm_fderiv_iteratedFDeriv.symm
  · refine (le_of_eq (congrArg NN (funext fun x => ?_))).trans (iter_diff hN hf (k + 1) y)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply, ← ofReal_norm, ← ofReal_norm,
      ← dist_eq_norm, ← dist_eq_norm, LinearIsometryEquiv.dist_map]

end NoFeller.Ray
