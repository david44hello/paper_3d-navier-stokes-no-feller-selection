-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Center.Shift
public import NoFeller.Stopped.DomGrad
public import NoFeller.Stopped.DomInt
import Mathlib

@[expose] public section

/-!
# Weak derivatives as derivatives of translations

A field `u` in `L²` has the weak derivative `g` in direction `v` exactly when the curve `s ↦ u(· + s v)`
has the derivative `g` at `0` in `L²`. So a weak derivative passes through every bounded operator that
commutes with translations, and integration by parts is the unitarity of translations.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {G G' : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup G'] [InnerProductSpace ℝ G']

/-- Translation of square integrable functions with values in `G`. -/
noncomputable def trG (D : Dom) (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] (y : E3) :
    Lp G 2 D.vol →ₗᵢ[ℝ] Lp G 2 D.vol :=
  Lp.compMeasurePreservingₗᵢ ℝ (D.shift y) (D.measurePreserving_shift y)

theorem trG_eq_tr (y : E3) (u : D.L2) : trG D E3 y u = D.tr y u := rfl

theorem trG_ae (y : E3) (u : Lp G 2 D.vol) : ∀ᵐ x ∂D.vol, trG D G y u x = u (D.shift y x) :=
  Lp.coeFn_compMeasurePreserving u (D.measurePreserving_shift y)

theorem trG_zero (u : Lp G 2 D.vol) : trG D G 0 u = u := by
  apply Lp.ext
  filter_upwards [trG_ae 0 u, D.shift_zero] with x h1 h2
  rw [h1, h2]

/-- `w` is the derivative of `u` in direction `v`, in the sense of `L²`. -/
def TDer (v : E3) (u w : Lp G 2 D.vol) : Prop := HasDerivAt (fun s : ℝ => trG D G (s • v) u) w 0

theorem TDer.unique {v : E3} {u w w' : Lp G 2 D.vol} (h : TDer v u w) (h' : TDer v u w') : w = w' :=
  HasDerivAt.unique h h'

theorem TDer.add {v : E3} {u w u' w' : Lp G 2 D.vol} (h : TDer v u w) (h' : TDer v u' w') :
    TDer v (u + u') (w + w') := by
  refine (HasDerivAt.add h h').congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (trG D G (s • v)).map_add u u'

theorem TDer.smul {v : E3} {u w : Lp G 2 D.vol} (c : ℝ) (h : TDer v u w) : TDer v (c • u) (c • w) := by
  refine (HasDerivAt.const_smul c h).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (trG D G (s • v)).map_smul c u

theorem TDer.zero (v : E3) : TDer v (0 : Lp G 2 D.vol) 0 := by
  refine (hasDerivAt_const (0 : ℝ) (0 : Lp G 2 D.vol)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  exact (trG D G (s • v)).map_zero

theorem TDer.sum {J : Type*} (S : Finset J) {v : E3} {u w : J → Lp G 2 D.vol} (h : ∀ j ∈ S, TDer v (u j) (w j)) :
    TDer v (∑ j ∈ S, u j) (∑ j ∈ S, w j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TDer.zero v
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A bounded operator that commutes with translations maps derivatives to derivatives. -/
theorem TDer.clm {v : E3} {u w : Lp G 2 D.vol} (h : TDer v u w) (L : Lp G 2 D.vol →L[ℝ] Lp G' 2 D.vol)
    (hL : ∀ y, L (trG D G y u) = trG D G' y (L u)) : TDer v (L u) (L w) := by
  refine (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (hL _).symm

/-- **Integration by parts.** -/
theorem TDer.parts {v : E3} {u w u' w' : Lp G 2 D.vol} (h : TDer v u w) (h' : TDer v u' w') :
    (inner ℝ w u' : ℝ) = -inner ℝ u w' := by
  have h1 := HasDerivAt.inner ℝ h h'
  simp only [zero_smul, trG_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => (inner ℝ (trG D G (s • v) u) (trG D G (s • v) u') : ℝ)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (inner ℝ u u' : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    exact (trG D G (s • v)).inner_map_map u u'
  have h3 := h1.unique h2
  linarith

/-- A pointwise linear map commutes with translations. -/
theorem compLp_trG (L : G →L[ℝ] G') (y : E3) (u : Lp G 2 D.vol) :
    L.compLpL 2 D.vol (trG D G y u) = trG D G' y (L.compLpL 2 D.vol u) := by
  apply Lp.ext
  have h1 := L.coeFn_compLpL (p := 2) (μ := D.vol) (trG D G y u)
  have h2 := (D.measurePreserving_shift y).quasiMeasurePreserving.ae
    (L.coeFn_compLpL (p := 2) (μ := D.vol) u)
  filter_upwards [h1, h2, trG_ae y u, trG_ae y (L.compLpL 2 D.vol u)] with x a b c d
  rw [a, c, d, b]

theorem TDer.comp {v : E3} {u w : Lp G 2 D.vol} (h : TDer v u w) (L : G →L[ℝ] G') :
    TDer v (L.compLpL 2 D.vol u) (L.compLpL 2 D.vol w) := h.clm _ fun y => compLp_trG L y u

/-! ### Tests -/

theorem inner_test (w : D.L2) {φ : E3 → E3} (h : D.IsTest φ) :
    (inner ℝ w ((h.memLp 2).toLp φ) : ℝ) = ∫ x, inner ℝ (w x) (φ x) ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp 2).coeFn_toLp] with x hx
  rw [hx]

/-- The tests as a subspace of `L²`. -/
noncomputable def testS (D : Dom) : Submodule ℝ D.L2 where
  carrier := {w | ∃ (φ : E3 → E3) (h : D.IsTest φ), w = (h.memLp 2).toLp φ}
  zero_mem' := ⟨fun _ => 0, ⟨contDiff_const, fun _ => HasCompactSupport.zero, fun _ _ _ => rfl⟩,
    ((MemLp.toLp_zero _).symm : (0 : D.L2) = _)⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, ⟨hφ.smooth.add hψ.smooth, fun h => (hφ.support h).add (hψ.support h),
      fun h k x => by simp [hφ.periodic h k x, hψ.periodic h k x]⟩, (MemLp.toLp_add _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, ⟨contDiff_const.smul hφ.smooth, fun h => (hφ.support h).smul_left (f := fun _ => c),
      fun h k x => by simp [hφ.periodic h k x]⟩, (MemLp.toLp_const_smul c _).symm⟩

theorem testS_dense (D : Dom) : (testS D).topologicalClosure = ⊤ := by
  haveI : CompleteSpace (testS D).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  refine D.eq_zero_of_tests w fun φ hφ => ?_
  rw [← inner_test w hφ, real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 hw _ ⟨φ, hφ, rfl⟩

/-- A bound that is known on tests. -/
theorem norm_le_of_tests {w : D.L2} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ (φ : E3 → E3) (h : D.IsTest φ),
    |(inner ℝ w ((h.memLp 2).toLp φ) : ℝ)| ≤ c * ‖(h.memLp 2).toLp φ‖) : ‖w‖ ≤ c := by
  have h1 : |(inner ℝ w w : ℝ)| ≤ c * ‖w‖ := by
    have hcl : IsClosed {x : D.L2 | |(inner ℝ w x : ℝ)| ≤ c * ‖x‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hx : w ∈ (testS D).topologicalClosure := by rw [testS_dense]; trivial
    have hsub : ((testS D : Submodule ℝ D.L2) : Set D.L2) ⊆ {x : D.L2 | |(inner ℝ w x : ℝ)| ≤ c * ‖x‖} := by
      rintro _ ⟨φ, hφ, rfl⟩
      exact hc φ hφ
    exact closure_minimal hsub hcl hx
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · rw [← hw]; exact hc0
  · nlinarith

theorem test_inner_integrable (u : D.L2) {φ : E3 → E3} (h : D.IsTest φ) :
    Integrable (fun x => (inner ℝ (u x) (φ x) : ℝ)) D.vol := by
  refine (L2.integrable_inner u ((h.memLp 2).toLp φ)).congr ?_
  filter_upwards [(h.memLp 2).coeFn_toLp] with x hx
  rw [hx]

/-- The pairing with a moving test. -/
theorem hasDerivAt_pair (u : D.L2) {φ : E3 → E3} (h : D.IsTest φ) (v : E3) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, (inner ℝ (u x) (φ (x - s • v)) : ℝ) ∂D.vol)
      (-∫ x, (inner ℝ (u x) (fderiv ℝ φ (x - s₀ • v) v) : ℝ) ∂D.vol) s₀ := by
  obtain ⟨C, hC0, hC⟩ := (h.fderiv_apply v).bdd
  obtain ⟨R, hR0, hR⟩ := (h.fderiv_apply v).zero_far
  set B : Set E3 := Metric.closedBall (0 : E3) (R + (|s₀| + 1) * ‖v‖) with hB
  have hline : ∀ (x : E3) (s : ℝ), HasDerivAt (fun s : ℝ => (inner ℝ (u x) (φ (x - s • v)) : ℝ))
      (-inner ℝ (u x) (fderiv ℝ φ (x - s • v) v)) s := by
    intro x s
    have h1 : HasDerivAt (fun s : ℝ => x - s • v) (-v) s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_sub x
    have h2 := ((h.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1
    have h3 := (hasDerivAt_const s (u x)).inner ℝ h2
    simpa [inner_neg_right] using h3
  have hind : MemLp (B.indicator fun _ : E3 => C) 2 D.vol :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet C (Or.inr (vol_closedBall_lt D _).ne)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.vol) (x₀ := s₀)
    (s := Metric.ball s₀ 1) (F := fun s x => (inner ℝ (u x) (φ (x - s • v)) : ℝ))
    (F' := fun s x => -(inner ℝ (u x) (fderiv ℝ φ (x - s • v) v) : ℝ))
    (bound := fun x => ‖u x‖ * B.indicator (fun _ => C) x)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s => (test_inner_integrable u (h.sub (s • v))).aestronglyMeasurable)
    (test_inner_integrable u (h.sub (s₀ • v)))
    ((test_inner_integrable u ((h.fderiv_apply v).sub (s₀ • v))).aestronglyMeasurable.neg)
    (by
      filter_upwards [ae_mem_cell D] with x hx s hs
      rw [norm_neg]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB]; exact hC _
      · rw [indicator_of_notMem hxB]
        rw [hB, mem_closedBall_zero_iff, not_le] at hxB
        have hs1 : |s| ≤ |s₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have := abs_sub_abs_le_abs_sub s s₀
          linarith
        have h4 := hR x (-(s • v)) hx (by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
          exact lt_of_le_of_lt (by gcongr) hxB)
        rw [← sub_eq_add_neg] at h4
        rw [h4, norm_zero])
    ((Lp.memLp u).norm.integrable_mul hind)
    (Eventually.of_forall fun x s _ => hline x s)
  simpa only [integral_neg] using key.2

theorem inner_tr_test (u : D.L2) {φ : E3 → E3} (h : D.IsTest φ) (y : E3) :
    (inner ℝ (D.tr y u) ((h.memLp 2).toLp φ) : ℝ) = ∫ x, inner ℝ (u x) (φ (x - y)) ∂D.vol := by
  rw [inner_test _ h, ← D.integral_tr y u (K := fun x v => (inner ℝ v (φ x) : ℝ))
    (fun hD k x => by funext v; simp only [h.periodic hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [D.tr_shift y u] with x hx
  rw [hx]

/-- **Weak derivatives are strong derivatives of translations.** -/
theorem tder_of_weakGrad {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (i : Fin 3) :
    TDer (ej i) u (g i) := by
  rw [TDer, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : Tendsto (fun s : ℝ => D.tr (s • ej i) (g i)) (𝓝 0) (𝓝 (g i)) := by
    have h1 : Continuous fun s : ℝ => D.tr (s • ej i) (g i) :=
      (D.continuous_tr (g i)).comp (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rwa [zero_smul, D.tr_zero] at h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hcont c hc)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  simp only [zero_smul, sub_zero, trG_zero]
  change ‖D.tr (s • ej i) u - u - s • g i‖ ≤ _
  refine norm_le_of_tests (by positivity) fun φ hφ => ?_
  set t := (hφ.memLp 2).toLp φ
  set F : ℝ → ℝ := fun r => inner ℝ (D.tr (r • ej i) u) t - r * inner ℝ (g i) t with hF
  have hder : ∀ r : ℝ, HasDerivAt F (inner ℝ (D.tr (r • ej i) (g i) - g i) t) r := by
    intro r
    have h1 := hasDerivAt_pair u hφ (ej i) r
    have h2 := h _ (hφ.sub (r • ej i)) i
    simp only [fderiv_translate] at h2
    rw [← h2, ← inner_tr_test (g i) hφ] at h1
    have h3 : HasDerivAt (fun r : ℝ => (inner ℝ (D.tr (r • ej i) u) t : ℝ))
        (inner ℝ (D.tr (r • ej i) (g i)) t) r := by
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      exact inner_tr_test u hφ _
    rw [inner_sub_left]
    have h5 := h3.sub ((hasDerivAt_id r).mul_const (inner ℝ (g i) t))
    rw [one_mul] at h5
    exact h5
  have hs' : |s| < δ := by simpa [Real.dist_eq] using hs
  have hbound : ∀ r ∈ uIcc (0 : ℝ) s, ‖(inner ℝ (D.tr (r • ej i) (g i) - g i) t : ℝ)‖ ≤ c * ‖t‖ := by
    intro r hr
    have hr1 : |r| ≤ |s| := by
      have := abs_sub_left_of_mem_uIcc hr
      simpa using this
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := hball (y := r) (by simpa [Real.dist_eq] using hr1.trans_lt hs')
    rw [dist_eq_norm] at this
    exact this.le
  have hmv := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hder r).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  have e1 : F s - F 0 = inner ℝ (D.tr (s • ej i) u - u - s • g i) t := by
    simp only [hF, zero_smul, D.tr_zero, inner_sub_left, real_inner_smul_left]
    ring
  rw [e1, Real.norm_eq_abs, sub_zero] at hmv
  calc _ ≤ _ := hmv
    _ = _ := by ring

theorem weakGrad_of_tder {u : D.L2} {g : Fin 3 → D.L2} (h : ∀ i, TDer (ej i) u (g i)) :
    D.IsWeakGrad u g := by
  intro φ hφ i
  have h1 := hasDerivAt_pair u hφ (ej i) 0
  have h2 := (h i).inner ℝ (hasDerivAt_const (0 : ℝ) ((hφ.memLp 2).toLp φ))
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun s : ℝ => ∫ x, (inner ℝ (u x) (φ (x - s • ej i)) : ℝ) ∂D.vol)
    (Eventually.of_forall fun s => (inner_tr_test u hφ _).symm)
  have h4 := h1.unique h3
  simp only [zero_smul, sub_zero, inner_zero_right, zero_add] at h4
  rw [← inner_test _ hφ, ← h4]

theorem weakGrad_iff {u : D.L2} {g : Fin 3 → D.L2} : D.IsWeakGrad u g ↔ ∀ i, TDer (ej i) u (g i) :=
  ⟨tder_of_weakGrad, weakGrad_of_tder⟩

theorem weakGrad_parts {u v : D.L2} {g k : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hv : D.IsWeakGrad v k)
    (i : Fin 3) : (inner ℝ (g i) v : ℝ) = -inner ℝ u (k i) :=
  (tder_of_weakGrad hu i).parts (tder_of_weakGrad hv i)

theorem weakGrad_add {u v : D.L2} {g k : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hv : D.IsWeakGrad v k) :
    D.IsWeakGrad (u + v) (g + k) :=
  weakGrad_of_tder fun i => (tder_of_weakGrad hu i).add (tder_of_weakGrad hv i)

theorem weakGrad_smul {u : D.L2} {g : Fin 3 → D.L2} (c : ℝ) (hu : D.IsWeakGrad u g) :
    D.IsWeakGrad (c • u) (c • g) :=
  weakGrad_of_tder fun i => (tder_of_weakGrad hu i).smul c

theorem weakGrad_zero : D.IsWeakGrad 0 0 := weakGrad_of_tder fun i => TDer.zero (ej i)

theorem weakGrad_sub {u v : D.L2} {g k : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hv : D.IsWeakGrad v k) :
    D.IsWeakGrad (u - v) (g - k) := by
  have := weakGrad_add hu (weakGrad_smul (-1) hv)
  simpa [sub_eq_add_neg] using this

theorem weakGrad_sum {J : Type*} (S : Finset J) {u : J → D.L2} {g : J → Fin 3 → D.L2}
    (h : ∀ j ∈ S, D.IsWeakGrad (u j) (g j)) : D.IsWeakGrad (∑ j ∈ S, u j) (∑ j ∈ S, g j) := by
  refine weakGrad_of_tder fun i => ?_
  rw [Finset.sum_apply]
  exact TDer.sum S fun j hj => tder_of_weakGrad (h j hj) i

/-- A bounded operator that commutes with translations maps weak gradients to weak gradients. -/
theorem weakGrad_clm {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (L : D.L2 →L[ℝ] D.L2)
    (hL : ∀ y, L (D.tr y u) = D.tr y (L u)) : D.IsWeakGrad (L u) fun i => L (g i) :=
  weakGrad_of_tder fun i => (tder_of_weakGrad h i).clm L hL

theorem isClosed_sol (D : Dom) : IsClosed (D.sol : Set D.L2) := Submodule.isClosed_orthogonal _

instance (D : Dom) : CompleteSpace D.sol := (isClosed_sol D).completeSpace_coe

instance (D : Dom) : D.sol.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The projection on `H` commutes with translations. -/
theorem proj_tr (y : E3) (u : D.L2) : D.sol.starProjection (D.tr y u) = D.tr y (D.sol.starProjection u) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (D.tr_mem_sol y (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  have h1 := Submodule.starProjection_inner_eq_zero (K := D.sol) u (D.tr (-y) w) (D.tr_mem_sol (-y) hw)
  rw [← h1, ← map_sub, ← (D.tr y).inner_map_map _ (D.tr (-y) w), D.tr_tr, add_neg_cancel, D.tr_zero]

/-- The projection on `H` maps weak gradients to weak gradients. -/
theorem weakGrad_proj {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) :
    D.IsWeakGrad (D.sol.starProjection u) fun i => D.sol.starProjection (g i) :=
  weakGrad_clm h _ fun y => proj_tr y u

/-- The weak gradient of a field in `H` has components in `H`. -/
theorem weakGrad_mem_sol {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (hu : u ∈ D.sol) (i : Fin 3) :
    g i ∈ D.sol := by
  have h1 := weakGrad_proj h
  rw [Submodule.starProjection_eq_self_iff.2 hu] at h1
  have h2 := congrFun (h.unique h1) i
  rw [h2]
  exact Submodule.starProjection_apply_mem _ _

end NoFeller.Sch
