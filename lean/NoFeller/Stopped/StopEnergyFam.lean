-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyMeas

@[expose] public section

/-!
# Section 6: the tested terms with the moving test `V_b(q)` are smooth in `q`
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- Smooth families of fields for `0 < q < 1`, with support in a fixed ball. -/
structure Fam (ρ : ℝ) (W : ℝ → E3 → E3) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry W) (Ioo 0 1 ×ˢ univ)
  zero : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ x, ρ < ‖x‖ → W q x = 0

variable {ρ : ℝ} {W : ℝ → E3 → E3} {D : Dom}

theorem isOpen_strip : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ

namespace Fam

theorem contDiffAt (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    ContDiffAt ℝ ∞ (Function.uncurry W) (q, x) :=
  h.smooth.contDiffAt (isOpen_strip.mem_nhds ⟨hq, mem_univ x⟩)

theorem hasFDerivAt_space (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    HasFDerivAt (W q) ((fderiv ℝ (Function.uncurry W) (q, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E3)) x :=
  ((h.contDiffAt hq x).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right q x)

theorem hasDerivAt_time' (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    HasDerivAt (fun r => W r x) (fderiv ℝ (Function.uncurry W) (q, x) (1, 0)) q := by
  have h2 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E3)) q :=
    (hasDerivAt_id q).prodMk (hasDerivAt_const q x)
  exact ((h.contDiffAt hq x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q h2

theorem hasDerivAt_time (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    HasDerivAt (fun r => W r x) (deriv (fun r => W r x) q) q :=
  (h.hasDerivAt_time' hq x).differentiableAt.hasDerivAt

theorem smooth_dir (h : Fam ρ W) (v : ℝ × E3) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ (Function.uncurry W) p v) (Ioo 0 1 ×ˢ univ) :=
  (h.smooth.fderiv_of_isOpen isOpen_strip (m := ∞) (by simp)).clm_apply contDiffOn_const

/-- The derivative in a direction of space. -/
theorem dx (h : Fam ρ W) (v : E3) : Fam ρ fun q x => fderiv ℝ (W q) x v where
  smooth := (h.smooth_dir (0, v)).congr fun p hp => by
    change fderiv ℝ (W p.1) p.2 v = _
    rw [(h.hasFDerivAt_space hp.1 p.2).fderiv]
    simp
  zero := fun q hq x hx => by
    have h1 : W q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact h.zero q hq y hy
    rw [h1.fderiv_eq]; simp

/-- The time derivative. -/
theorem dt (h : Fam ρ W) : Fam ρ fun q x => deriv (fun r => W r x) q where
  smooth := (h.smooth_dir (1, 0)).congr fun p hp => (h.hasDerivAt_time' hp.1 p.2).deriv
  zero := fun q hq x hx => by
    have h1 : (fun r => W r x) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
      exact h.zero r hr x hx
    rw [h1.deriv_eq]; simp

/-- Derivatives in space and time commute. -/
theorem comm (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x v : E3) :
    HasDerivAt (fun r => fderiv ℝ (W r) x v) (fderiv ℝ (fun y => deriv (fun r => W r y) q) x v) q := by
  set U := Function.uncurry W with hU
  have hc := h.contDiffAt hq x
  have hd : DifferentiableAt ℝ (fderiv ℝ U) (q, x) :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y => deriv (fun r => W r y) q)
      ((ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E3))).comp
        ((fderiv ℝ (fderiv ℝ U) (q, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3))) x := by
    have h2 : (fun y => deriv (fun r => W r y) q) = fun y => fderiv ℝ U (q, y) (1, 0) :=
      funext fun y => (h.hasDerivAt_time' hq y).deriv
    rw [h2]
    exact (ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E3))).hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right q x))
  have h3 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E3)) q :=
    (hasDerivAt_id q).prodMk (hasDerivAt_const q x)
  have h4 : HasDerivAt (fun r => fderiv ℝ U (r, x) (0, v))
      (fderiv ℝ (fderiv ℝ U) (q, x) (1, 0) (0, v)) q :=
    (ContinuousLinearMap.apply ℝ E3 ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt q
      (hd.hasFDerivAt.comp_hasDerivAt q h3)
  have h5 : (fun r => fderiv ℝ (W r) x v) =ᶠ[𝓝 q] fun r => fderiv ℝ U (r, x) (0, v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
    rw [(h.hasFDerivAt_space hr x).fderiv]
    simp [hU]
  have h6 : fderiv ℝ (fderiv ℝ U) (q, x) (1, 0) (0, v) = fderiv ℝ (fderiv ℝ U) (q, x) (0, v) (1, 0) :=
    (hc.isSymmSndFDerivAt (by simp)) _ _
  rw [h1.fderiv]
  refine (h4.congr_of_eventuallyEq h5).congr_deriv ?_
  rw [h6]
  simp

theorem lap (h : Fam ρ W) : Fam ρ fun q => lap3 (W q) where
  smooth := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E3 => ∑ i : Fin 3,
        fderiv ℝ (fun y => fderiv ℝ (W p.1) y (ej i)) p.2 (ej i)) (Ioo 0 1 ×ˢ univ) :=
      ContDiffOn.sum fun i _ => ((h.dx (ej i)).dx (ej i)).smooth
    exact h1
  zero := fun q hq x hx => by
    rw [lap3]
    exact Finset.sum_eq_zero fun i _ => ((h.dx (ej i)).dx (ej i)).zero q hq x hx

theorem comm_lap (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) :
    HasDerivAt (fun r => lap3 (W r) x) (lap3 (fun y => deriv (fun r => W r y) q) x) q := by
  have h1 : ∀ i : Fin 3, HasDerivAt
      (fun r => fderiv ℝ (fun y => fderiv ℝ (W r) y (ej i)) x (ej i))
      (fderiv ℝ (fun y => fderiv ℝ (fun z => deriv (fun r => W r z) q) y (ej i)) x (ej i)) q := by
    intro i
    have h2 := (h.dx (ej i)).comm hq x (ej i)
    have h3 : (fun y => deriv (fun r => fderiv ℝ (W r) y (ej i)) q)
        = fun y => fderiv ℝ (fun z => deriv (fun r => W r z) q) y (ej i) :=
      funext fun y => (h.comm hq y (ej i)).deriv
    rw [h3] at h2
    exact h2
  exact HasDerivAt.fun_sum fun i _ => h1 i

/-- Families are bounded on compact time intervals. -/
theorem bdd (h : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hc : c < 1) : ∃ M, 0 ≤ M ∧ ∀ q ∈ Icc a c, ∀ x,
    ‖W q x‖ ≤ (Metric.closedBall (0 : E3) ρ).indicator (fun _ => M) x := by
  have h1 : ContinuousOn (Function.uncurry W) (Icc a c ×ˢ Metric.closedBall 0 ρ) :=
    h.smooth.continuousOn.mono (prod_mono (Icc_subset_Ioo ha hc) (subset_univ _))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3) ρ)).exists_bound_of_continuousOn h1
  refine ⟨max C 0, le_max_right _ _, fun q hq x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E3) ρ
  · rw [indicator_of_mem hx]
    exact (hC (q, x) ⟨hq, hx⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx]
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [h.zero q (Icc_subset_Ioo ha hc hq) x hx, norm_zero]

theorem bdd_grad (h : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hc : c < 1) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ Icc a c, ∀ x, ‖fderiv ℝ (W q) x‖ ≤ M := by
  choose M hM0 hM using fun i => (h.dx (ej i)).bdd ha hc
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ => hM0 i, fun q hq x => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => hM0 i) fun v => ?_
  rw [clm_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  have h1 := (hM i q hq x).trans (indicator_le_self' (fun _ _ => hM0 i) x)
  exact mul_le_mul h1 (by simpa using abs_coord_le v i) (norm_nonneg _) (hM0 i)

theorem contDiff (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (W q) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (h.contDiffAt hq x).comp x (contDiff_prodMk_right q).contDiffAt

end Fam

/-! ### Differentiation of the quadratic functionals -/

theorem hasDerivAt_quad {a a' : ℝ → E3 → E3} {B B' : ℝ → E3 → E3 →L[ℝ] E3} {I : Set ℝ} {q : ℝ}
    (hI : I ∈ 𝓝 q) {M : ℝ} {S : Set E3} (hM : 0 ≤ M) (hS : MeasurableSet S) (hSf : D.vol S < ⊤)
    (ha : ∀ r ∈ I, Continuous (a r)) (hB : ∀ r ∈ I, Continuous (B r))
    (ha' : ∀ r ∈ I, Continuous (a' r)) (hB' : ∀ r ∈ I, Continuous (B' r))
    (hab : ∀ r ∈ I, ∀ x, ‖a r x‖ ≤ S.indicator (fun _ => M) x) (hBb : ∀ r ∈ I, ∀ x, ‖B r x‖ ≤ M)
    (hab' : ∀ r ∈ I, ∀ x, ‖a' r x‖ ≤ S.indicator (fun _ => M) x) (hBb' : ∀ r ∈ I, ∀ x, ‖B' r x‖ ≤ M)
    (hda : ∀ r ∈ I, ∀ x, HasDerivAt (fun s => a s x) (a' r x) r)
    (hdB : ∀ r ∈ I, ∀ x v, HasDerivAt (fun s => B s x v) (B' r x v) r) (u : D.H) :
    HasDerivAt (fun r => quad D u (a r) (B r)) (quad D u (a' q) (B' q)) q := by
  have hqI := mem_of_mem_nhds hI
  have hu : AEStronglyMeasurable u.1 D.vol := Lp.aestronglyMeasurable _
  have hm : ∀ (α : E3 → E3) (β : E3 → E3 →L[ℝ] E3), Continuous α → Continuous β →
      AEStronglyMeasurable (fun x => (inner ℝ (u.1 x) (α x) + inner ℝ (u.1 x) (β x (u.1 x)) : ℝ))
        D.vol := by
    intro α β hα hβ
    refine (hu.inner hα.aestronglyMeasurable).add (hu.inner ?_)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hβ.aestronglyMeasurable.prodMk hu)
  set bd : E3 → ℝ := fun x => S.indicator (fun _ => M) x + 2 * M * ‖u.1 x‖ ^ 2 with hbd
  have hi : Integrable bd D.vol :=
    ((integrable_indicator_iff hS).2 (integrableOn_const hSf.ne)).add
      ((integrable_norm_sq u.1).const_mul _)
  have hb : ∀ (x : E3) (α : E3) (β : E3 →L[ℝ] E3), ‖α‖ ≤ S.indicator (fun _ => M) x → ‖β‖ ≤ M →
      ‖(inner ℝ (u.1 x) α + inner ℝ (u.1 x) (β (u.1 x)) : ℝ)‖ ≤ bd x := by
    intro x α β h1 h2
    have h3 : ‖(inner ℝ (u.1 x) α : ℝ)‖ ≤ ‖u.1 x‖ * ‖α‖ := norm_inner_le_norm _ _
    have h4 : ‖(inner ℝ (u.1 x) (β (u.1 x)) : ℝ)‖ ≤ ‖u.1 x‖ * (M * ‖u.1 x‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (β.le_of_opNorm_le h2 _) (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖u.1 x‖ * ‖α‖ ≤ S.indicator (fun _ => M) x + M * ‖u.1 x‖ ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (u.1 x))
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx] at h6 ⊢
        nlinarith [mul_nonneg hM (sq_nonneg (‖u.1 x‖ - 1)), mul_nonneg hM (sq_nonneg (‖u.1 x‖))]
      · rw [indicator_of_notMem hx] at h6 ⊢
        nlinarith [mul_nonneg hM (sq_nonneg (‖u.1 x‖))]
    simp only [hbd]
    nlinarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.vol) (bound := bd) (s := I)
    (F := fun r x => (inner ℝ (u.1 x) (a r x) + inner ℝ (u.1 x) (B r x (u.1 x)) : ℝ))
    (F' := fun r x => (inner ℝ (u.1 x) (a' r x) + inner ℝ (u.1 x) (B' r x (u.1 x)) : ℝ))
    hI ?_ ?_ ?_ ?_ hi ?_).2
  · filter_upwards [hI] with r hr
    exact hm _ _ (ha r hr) (hB r hr)
  · exact hi.mono' (hm _ _ (ha q hqI) (hB q hqI))
      (Eventually.of_forall fun x => hb x _ _ (hab q hqI x) (hBb q hqI x))
  · exact hm _ _ (ha' q hqI) (hB' q hqI)
  · exact Eventually.of_forall fun x r hr => hb x _ _ (hab' r hr x) (hBb' r hr x)
  · refine Eventually.of_forall fun x r hr => ?_
    exact ((hasDerivAt_const r (u.1 x)).inner ℝ (hda r hr x)).add
      ((hasDerivAt_const r (u.1 x)).inner ℝ (hdB r hr x _)) |>.congr_deriv (by simp)

theorem exists_Icc_nhds {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ a c, 0 < a ∧ c < 1 ∧ Icc a c ∈ 𝓝 q :=
  ⟨q / 2, (q + 1) / 2, by linarith [hq.1], by linarith [hq.2],
    Icc_mem_nhds (by linarith [hq.1]) (by linarith [hq.2])⟩

theorem Fam.hasDerivAt_drift (h : Fam ρ W) (u : D.H) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => D.drift u (W r)) (D.drift u fun x => deriv (fun r => W r x) q) q := by
  obtain ⟨a, c, ha, hc, hI⟩ := exists_Icc_nhds hq
  have hs : ∀ r ∈ Icc a c, r ∈ Ioo (0 : ℝ) 1 := fun r hr => Icc_subset_Ioo ha hc hr
  obtain ⟨M1, h10, h1⟩ := h.lap.bdd ha hc
  obtain ⟨M2, h20, h2⟩ := h.bdd_grad ha hc
  obtain ⟨M3, h30, h3⟩ := h.dt.lap.bdd ha hc
  obtain ⟨M4, h40, h4⟩ := h.dt.bdd_grad ha hc
  set M := M1 + M2 + M3 + M4 with hM
  have hi : ∀ {m : ℝ}, m ≤ M → ∀ x, (Metric.closedBall (0 : E3) ρ).indicator (fun _ => m) x
      ≤ (Metric.closedBall (0 : E3) ρ).indicator (fun _ => M) x :=
    fun hm x => indicator_le_indicator hm
  exact hasDerivAt_quad (D := D) (a := fun r => lap3 (W r)) (B := fun r => fderiv ℝ (W r))
    (a' := fun r => lap3 fun x => deriv (fun s => W s x) r)
    (B' := fun r => fderiv ℝ fun x => deriv (fun s => W s x) r) hI
    (M := M) (by positivity) (measurableSet_closedBall (x := (0 : E3)) (ε := ρ)) (vol_closedBall_lt D ρ)
    (fun r hr => (h.lap.contDiff (hs r hr)).continuous)
    (fun r hr => (h.contDiff (hs r hr)).continuous_fderiv (by simp))
    (fun r hr => (h.dt.lap.contDiff (hs r hr)).continuous)
    (fun r hr => (h.dt.contDiff (hs r hr)).continuous_fderiv (by simp))
    (fun r hr x => (h1 r hr x).trans (hi (by linarith) x))
    (fun r hr x => (h2 r hr x).trans (by linarith))
    (fun r hr x => (h3 r hr x).trans (hi (by linarith) x))
    (fun r hr x => (h4 r hr x).trans (by linarith))
    (fun r hr x => h.comm_lap (hs r hr) x) (fun r hr x v => h.comm (hs r hr) x v) u

theorem Fam.hasDerivAt_pair (h : Fam ρ W) (u : D.H) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => D.pair u (W r)) (D.pair u fun x => deriv (fun r => W r x) q) q := by
  obtain ⟨a, c, ha, hc, hI⟩ := exists_Icc_nhds hq
  have hs : ∀ r ∈ Icc a c, r ∈ Ioo (0 : ℝ) 1 := fun r hr => Icc_subset_Ioo ha hc hr
  obtain ⟨M1, h10, h1⟩ := h.bdd ha hc
  obtain ⟨M3, h30, h3⟩ := h.dt.bdd ha hc
  have hi : ∀ {m : ℝ}, m ≤ M1 + M3 → ∀ x, (Metric.closedBall (0 : E3) ρ).indicator (fun _ => m) x
      ≤ (Metric.closedBall (0 : E3) ρ).indicator (fun _ => M1 + M3) x :=
    fun hm x => indicator_le_indicator hm
  have := hasDerivAt_quad (D := D) (a := fun r => W r) (B := fun _ _ => 0)
    (a' := fun r x => deriv (fun s => W s x) r) (B' := fun _ _ => 0) hI
    (M := M1 + M3) (by positivity) (measurableSet_closedBall (x := (0 : E3)) (ε := ρ))
    (vol_closedBall_lt D ρ) (fun r hr => (h.contDiff (hs r hr)).continuous)
    (fun r hr => continuous_const) (fun r hr => (h.dt.contDiff (hs r hr)).continuous)
    (fun r hr => continuous_const) (fun r hr x => (h1 r hr x).trans (hi (by linarith) x))
    (fun r hr x => by simp only [norm_zero]; positivity)
    (fun r hr x => (h3 r hr x).trans (hi (by linarith) x))
    (fun r hr x => by simp only [norm_zero]; positivity)
    (fun r hr x => h.hasDerivAt_time (hs r hr) x)
    (fun r hr x v => by simpa using hasDerivAt_const r (0 : E3)) u
  simpa only [pair_eq_quad] using this

/-- Uniform bounds of the tested terms on compact time intervals. -/
theorem Fam.bound (h : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hc : c < 1) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ Icc a c, ∀ u : D.H,
      |D.pair u (W q)| ≤ M * (1 + ‖u‖ ^ 2) ∧ |D.drift u (W q)| ≤ M * (1 + ‖u‖ ^ 2) := by
  obtain ⟨M0, h00, h0⟩ := h.bdd ha hc
  obtain ⟨M1, h10, h1⟩ := h.lap.bdd ha hc
  obtain ⟨M2, h20, h2⟩ := h.bdd_grad ha hc
  set K := M0 + M1 + M2 with hK
  set m : ℝ := (D.vol (Metric.closedBall 0 ρ)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ K := by positivity
  have hi : ∀ {m : ℝ}, m ≤ K → ∀ x, (Metric.closedBall (0 : E3) ρ).indicator (fun _ => m) x
      ≤ (Metric.closedBall (0 : E3) ρ).indicator (fun _ => K) x :=
    fun hm x => indicator_le_indicator hm
  have hfin : ∀ u : D.H, K * (m + 2 * ‖u‖ ^ 2) ≤ K * (m + 2) * (1 + ‖u‖ ^ 2) := by
    intro u
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    nlinarith [sq_nonneg ‖u‖, mul_nonneg hm0 (sq_nonneg ‖u‖)]
  refine ⟨K * (m + 2), by positivity, fun q hq u => ⟨?_, ?_⟩⟩
  · rw [pair_eq_quad]
    exact (quad_abs_le (D := D) hK0 (measurableSet_closedBall (x := (0 : E3)) (ε := ρ))
      (vol_closedBall_lt D ρ) (Eventually.of_forall fun x => (h0 q hq x).trans (hi (by linarith) x))
      (Eventually.of_forall fun x => by simpa only [norm_zero] using hK0) u).trans (hfin u)
  · rw [drift_eq_quad]
    exact (quad_abs_le (D := D) hK0 (measurableSet_closedBall (x := (0 : E3)) (ε := ρ))
      (vol_closedBall_lt D ρ) (Eventually.of_forall fun x => (h1 q hq x).trans (hi (by linarith) x))
      (Eventually.of_forall fun x => (h2 q hq x).trans (by linarith)) u).trans (hfin u)

end NoFeller.Stp
