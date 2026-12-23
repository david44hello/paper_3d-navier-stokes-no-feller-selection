-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Parametrix

@[expose] public section

/-!
# Solenoidal solutions of a forced heat equation, tested with solenoidal fields
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

/-- `u` is a smooth solenoidal field for positive times, and `∂_t u = Δu - div q` holds against
solenoidal tests. -/
structure Flow (u : Fin 3 → ℝ → E3 → ℝ) (q : Fin 3 → Fin 3 → ℝ → E3 → ℝ) : Prop where
  smooth : ∀ i, JS (Ioi 0) (u i)
  qsmooth : ∀ i l, JS (Ioi 0) (q i l)
  div : ∀ t ∈ Ioi (0 : ℝ), ∀ x, ∑ i, dd i (u i t) x = 0
  eq : ∀ t ∈ Ioi (0 : ℝ), ∀ Φ : Fin 3 → E3 → ℝ, (∀ i, Cc (Φ i)) → (∀ x, ∑ i, dd i (Φ i) x = 0) →
    ∑ i, ∫ x, dt (u i) t x * Φ i x = (∑ i, ∫ x, u i t x * lap (Φ i) x)
      + ∑ i, ∑ l, ∫ x, q i l t x * dd l (Φ i) x

/-- A solenoidal field is orthogonal to gradients. -/
theorem orth_grad {v : Fin 3 → E3 → ℝ} (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hd : ∀ x, ∑ i, dd i (v i) x = 0) {m : E3 → ℝ} (hm : Cc m) :
    ∑ i, ∫ x, v i x * dd i m x = 0 := by
  simp only [ibp (hv _) hm]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ =>
    integrable_mul_cc (smooth_dd (hv i) i).continuous hm]
  simp only [← Finset.sum_mul, hd, zero_mul, integral_zero, neg_zero]

variable {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}

theorem Flow.dt_smooth (h : Flow u q) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (dt (u i) t) := ((h.smooth i).dt isOpen_Ioi).slice ht

theorem Flow.dt_div (h : Flow u q) {t : ℝ} (ht : 0 < t) (x : E3) :
    ∑ i, dd i (dt (u i) t) x = 0 := by
  have e : ∀ i, HasDerivAt (fun r => dd i (u i r) x) (dd i (dt (u i) t) x) t := fun i => by
    have := ((h.smooth i).dd isOpen_Ioi i).hasDerivAt isOpen_Ioi (show t ∈ Ioi (0 : ℝ) from ht) x
    rwa [(h.smooth i).dt_dd isOpen_Ioi ht i x] at this
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => e i
  have h2 : (fun r => ∑ i, dd i (u i r) x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht)] with r hr
    exact h.div r hr x
  exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2)

/-- The solenoidal test field `-curl curl (m e_k)`. -/
noncomputable def cct (k : Fin 3) (m : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  dd i (dd k m) x - (if i = k then 1 else 0) * lap m x

theorem Cc.cct {m : E3 → ℝ} (hm : Cc m) (k i : Fin 3) : Cc (cct k m i) :=
  ((hm.dd k).dd i).sub (hm.lap.const_mul _)

theorem sum_dd_lap {m : E3 → ℝ} (hm : ContDiff ℝ ∞ m) (k : Fin 3) (x : E3) :
    ∑ i, dd i (cct k m i) x = 0 := by
  have h : ∀ i, dd i (cct k m i) x
      = dd i (dd i (dd k m)) x - (if i = k then 1 else 0) * dd i (lap m) x := fun i => by
    have h1 := congrFun (dd_sub (smooth_dd (smooth_dd hm k) i)
      ((contDiff_const (c := if i = k then (1 : ℝ) else 0)).mul (smooth_lap hm)) i) x
    have h2 := congrFun (dd_const_mul (smooth_lap hm) (if i = k then (1 : ℝ) else 0) i) x
    change dd i (fun y => _) x = _
    rw [← h2]; exact h1
  simp only [h, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [dd_lap hm k]
  exact sub_self _

/-- The equation tested with `curl curl (m e_k)`. -/
theorem Flow.test (h : Flow u q) {t : ℝ} (ht : 0 < t) (k : Fin 3) {m : E3 → ℝ} (hm : Cc m) :
    -∫ x, dt (u k) t x * lap m x = -(∫ x, u k t x * lap (lap m) x)
      + ∑ i, ∑ l, ∫ x, q i l t x * dd l (cct k m i) x := by
  have h1 := h.eq t ht (cct k m) (hm.cct k) (sum_dd_lap hm.smooth k)
  have a1 : ∑ i, ∫ x, dt (u i) t x * cct k m i x = -∫ x, dt (u k) t x * lap m x := by
    have e : ∀ i, ∫ x, dt (u i) t x * cct k m i x = (∫ x, dt (u i) t x * dd i (dd k m) x)
        - (if i = k then 1 else 0) * ∫ x, dt (u i) t x * lap m x := fun i => by
      rw [← integral_const_mul, ← integral_sub (integrable_mul_cc
        (h.dt_smooth i ht).continuous ((hm.dd k).dd i)) ((integrable_mul_cc
        (h.dt_smooth i ht).continuous hm.lap).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [cct]; ring
    simp only [e, Finset.sum_sub_distrib, orth_grad (fun i => h.dt_smooth i ht) (h.dt_div ht)
      (hm.dd k), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub]
  have hs : ∀ i, ContDiff ℝ ∞ (u i t) := fun i => (h.smooth i).slice ht
  have a2 : ∑ i, ∫ x, u i t x * lap (cct k m i) x = -∫ x, u k t x * lap (lap m) x := by
    have e : ∀ i, ∫ x, u i t x * lap (cct k m i) x = (∫ x, u i t x * dd i (lap (dd k m)) x)
        - (if i = k then 1 else 0) * ∫ x, u i t x * lap (lap m) x := fun i => by
      rw [← integral_const_mul, ← integral_sub (integrable_mul_cc
        (hs i).continuous ((hm.dd k).lap.dd i)) ((integrable_mul_cc
        (hs i).continuous hm.lap.lap).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e1 := congrFun (lap_sub (smooth_dd (smooth_dd hm.smooth k) i)
        ((contDiff_const (c := if i = k then (1 : ℝ) else 0)).mul (smooth_lap hm.smooth))) x
      have e2 := congrFun (lap_const_mul (smooth_lap hm.smooth) (if i = k then (1 : ℝ) else 0)) x
      have e3 : lap (cct k m i) x = lap (dd i (dd k m)) x
          - (if i = k then 1 else 0) * lap (lap m) x := by rw [← e2]; exact e1
      simp only [e3, dd_lap (smooth_dd hm.smooth k)]; ring
    simp only [e, Finset.sum_sub_distrib, orth_grad hs (h.div t ht) (hm.dd k).lap, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub]
  rw [a1, a2] at h1
  exact h1

/-! ### Translations of the tests, and time-dependent kernels -/

theorem cct_sub_right {m : E3 → ℝ} (k i : Fin 3) (x₀ : E3) :
    cct k (fun y => m (y - x₀)) i = fun x => cct k m i (x - x₀) := by
  funext x
  simp only [cct, dd_sub_right, lap_sub_right]

theorem JS.comp_time {I J : Set ℝ} {F : ℝ → E3 → ℝ} (hF : JS J F) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a I) (hIJ : MapsTo a I J) : JS I fun t => F (a t) :=
  ContDiffOn.comp (g := uncurry F) hF (f := fun p : ℝ × E3 => (a p.1, p.2))
    ((ha.comp contDiffOn_fst fun _ hp => hp.1).prodMk contDiffOn_snd)
    fun _ hp => ⟨hIJ hp.1, mem_univ _⟩

theorem js_nk (R : ℝ) : JS univ (nk R) := (JS.of_space (smooth_cutR R)).mul (js_Wk 0)

theorem dt_nk (R T : ℝ) (z : E3) :
    dt (nk R) T z = cutR R z * (cW * Real.exp (-(T ^ 2 * ‖z‖ ^ 2) / 4)) := by
  rw [← dt_Wk]
  exact (((js_Wk 0).hasDerivAt isOpen_univ (mem_univ T) z).const_mul _).deriv

/-- The scale `T = (H - s)^{-1/2}` of the backward heat flow. -/
noncomputable def bT (H s : ℝ) : ℝ := (√(H - s))⁻¹

theorem smooth_bT (H : ℝ) : ContDiffOn ℝ ∞ (bT H) (Iio H) := by
  intro s hs
  have h : 0 < H - s := sub_pos.2 hs
  exact (((contDiffAt_const.sub contDiffAt_id).sqrt h.ne').inv
    (Real.sqrt_pos.2 h).ne').contDiffWithinAt

theorem bT_pos {H s : ℝ} (hs : s < H) : 0 < bT H s := inv_pos.2 (Real.sqrt_pos.2 (sub_pos.2 hs))

theorem hasDerivAt_bT {H s : ℝ} (hs : s < H) : HasDerivAt (bT H) (bT H s ^ 3 / 2) s := by
  have h : 0 < H - s := sub_pos.2 hs
  have h2 : 0 < √(H - s) := Real.sqrt_pos.2 h
  have h1 : HasDerivAt (fun s => (√(H - s))⁻¹) (-(-1 / (2 * √(H - s))) / √(H - s) ^ 2) s :=
    (((hasDerivAt_id s).const_sub H).sqrt h.ne').inv h2.ne'
  refine h1.congr_deriv ?_
  rw [bT, inv_pow]
  field_simp

/-- The kernel solves the backward heat equation up to the shell part. -/
theorem dt_nk_bT {R H s : ℝ} (hs : s < H) (z : E3) :
    dt (fun s => nk R (bT H s)) s z = kap R (bT H s) z - lap (nk R (bT H s)) z := by
  have h1 := ((js_nk R).hasDerivAt isOpen_univ (mem_univ (bT H s)) z).comp s (hasDerivAt_bT hs)
  have h2 : dt (fun s => nk R (bT H s)) s z = _ := h1.deriv
  rw [h2, dt_nk, lap_nk, Gk]; ring

end NoFeller.Cut
