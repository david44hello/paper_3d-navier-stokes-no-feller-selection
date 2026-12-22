-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Density
public import NoFeller.Defs.Suitable

@[expose] public section

/-!
# Translation of integrals, gradients, pressures and energies
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Translation on `H`, `(τ_y u)(x) = u(x + y)`. -/
noncomputable def Dom.trH (D : Dom) (y : E3) (u : D.H) : D.H := ⟨D.tr y u.1, D.tr_mem_sol y u.2⟩

theorem Dom.trH_trH (D : Dom) (y z : E3) (u : D.H) : D.trH y (D.trH z u) = D.trH (y + z) u :=
  Subtype.ext (D.tr_tr y z u.1)

theorem Dom.trH_zero (D : Dom) (u : D.H) : D.trH 0 u = u := Subtype.ext (D.tr_zero u.1)

theorem Dom.trH_neg_self (D : Dom) (y : E3) (u : D.H) : D.trH (-y) (D.trH y u) = u := by
  rw [D.trH_trH, neg_add_cancel, D.trH_zero]

theorem Dom.trH_self_neg (D : Dom) (y : E3) (u : D.H) : D.trH y (D.trH (-y) u) = u := by
  rw [D.trH_trH, add_neg_cancel, D.trH_zero]

theorem Dom.trH_add (D : Dom) (y : E3) (u v : D.H) : D.trH y (u + v) = D.trH y u + D.trH y v :=
  Subtype.ext ((D.tr y).map_add u.1 v.1)

theorem Dom.trH_sub (D : Dom) (y : E3) (u v : D.H) : D.trH y (u - v) = D.trH y u - D.trH y v :=
  Subtype.ext ((D.tr y).map_sub u.1 v.1)

theorem Dom.norm_trH (D : Dom) (y : E3) (u : D.H) : ‖D.trH y u‖ = ‖u‖ := (D.tr y).norm_map u.1

theorem Dom.inner_trH (D : Dom) (y : E3) (u v : D.H) :
    inner ℝ (D.trH y u) (D.trH y v) = inner ℝ u v := (D.tr y).inner_map_map u.1 v.1

theorem Dom.inner_trH_neg (D : Dom) (y : E3) (u v : D.H) :
    inner ℝ (D.trH (-y) u) v = inner ℝ u (D.trH y v) := by
  rw [← D.inner_trH y, D.trH_self_neg]

theorem Dom.continuous_trH (D : Dom) (y : E3) : Continuous (D.trH y) :=
  ((D.tr y).continuous.comp continuous_subtype_val).subtype_mk _

/-! ### Integrals -/

/-- The integral over the domain is invariant under translation, for every function. -/
theorem Dom.integral_shift (D : Dom) (y : E3) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E3 → G) : ∫ x, g (D.shift y x) ∂D.vol = ∫ x, g x ∂D.vol := by
  by_cases hg : AEStronglyMeasurable g D.vol
  · have h := D.measurePreserving_shift y
    rw [← integral_map h.measurable.aemeasurable (by rwa [h.map_eq]), h.map_eq]
  · have h2 : ¬ AEStronglyMeasurable (fun x => g (D.shift y x)) D.vol := by
      intro h3
      refine hg ?_
      have h4 := h3.comp_quasiMeasurePreserving (D.measurePreserving_shift (-y)).quasiMeasurePreserving
      refine h4.congr ?_
      filter_upwards [D.shift_zero] with x hx
      simp only [Function.comp_apply, D.shift_shift, neg_add_cancel, hx]
    rw [integral_non_aestronglyMeasurable hg, integral_non_aestronglyMeasurable h2]

/-- Functions on the domain, given on all of `ℝ³`: periodic on the torus. -/
def Dom.Per (D : Dom) {G : Type*} (f : E3 → G) : Prop :=
  D ≠ .space → ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x

theorem latt_neg (k : Fin 3 → ℤ) : latt (-k) = -latt k := by ext i; simp [latt]

theorem Dom.Per.shift {D : Dom} {G : Type*} {f : E3 → G} (hf : D.Per f) (y x : E3) :
    f (D.shift y x - y) = f x := by
  have tor : ∀ (hD : D ≠ .space), f (wrap3 (x + y) - y) = f x := fun hD => by
    obtain ⟨k, hk⟩ := wrap3_eq (x + y)
    rw [hk, show x + y + latt k - y = x + latt k by abel, hf hD]
  cases D
  · exact congrArg f (add_sub_cancel_right x y)
  · exact tor (by simp)
  · exact tor (by simp)

theorem Dom.Per.sub {D : Dom} {G : Type*} {f : E3 → G} (hf : D.Per f) (y : E3) :
    D.Per fun x => f (x - y) := fun hD k x => by
  change f (x + latt k - y) = f (x - y)
  rw [show x + latt k - y = x - y + latt k by abel]; exact hf hD k _

/-- The rule for all functionals below: a density that depends on the value of a field and, periodically,
on the point. -/
theorem Dom.integral_tr (D : Dom) (y : E3) {V G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : E3 → V) {K : E3 → V → G} (hK : D.Per K) :
    ∫ x, K x (v (D.shift y x)) ∂D.vol = ∫ x, K (x - y) (v x) ∂D.vol := by
  rw [← D.integral_shift y fun x => K (x - y) (v x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hK.shift]

theorem Dom.tr_shift (D : Dom) (y : E3) (u : D.L2) : ∀ᵐ x ∂D.vol, D.tr y u x = u (D.shift y x) :=
  Lp.coeFn_compMeasurePreserving u (D.measurePreserving_shift y)

/-! ### Translated tests -/

theorem fderiv_translate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : E3 → G) (y x : E3) :
    fderiv ℝ (fun z => φ (z - y)) x = fderiv ℝ φ (x - y) := by
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) (-y)
  simpa [sub_eq_add_neg] using this

theorem Dom.IsTest.sub {D : Dom} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E3 → G}
    (h : D.IsTest φ) (y : E3) : D.IsTest fun x => φ (x - y) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  support hD := (h.support hD).comp_homeomorph (Homeomorph.subRight y)
  periodic := fun hD k x => Dom.Per.sub (D := D) (fun hD k x => h.periodic hD k x) y hD k x

theorem Dom.IsTest.toPer {D : Dom} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E3 → G}
    (h : D.IsTest φ) : D.Per φ := h.periodic

theorem Dom.Per.fderiv {D : Dom} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E3 → G}
    (h : D.Per φ) : D.Per (fderiv ℝ φ) := fun hD k x => by
  have h1 : (fun z => φ (z + latt k)) = φ := funext fun z => h hD k z
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) (latt k)
  rw [← h2, h1]

theorem lap3_translate (φ : E3 → E3) (y x : E3) :
    lap3 (fun z => φ (z - y)) x = lap3 φ (x - y) := by
  simp only [lap3, fderiv_translate]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fderiv_translate (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1))]

theorem lapS_translate (φ : E3 → ℝ) (y x : E3) :
    lapS (fun z => φ (z - y)) x = lapS φ (x - y) := by
  simp only [lapS, fderiv_translate]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fderiv_translate (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1))]

theorem Dom.Per.lap3 {D : Dom} {φ : E3 → E3} (h : D.Per φ) : D.Per (lap3 φ) := fun hD k x => by
  have h1 : (fun z => φ (z - -latt k)) = φ := funext fun z => by rw [sub_neg_eq_add]; exact h hD k z
  have h2 := lap3_translate φ (-latt k) x
  rw [h1, sub_neg_eq_add] at h2
  exact h2.symm

theorem Dom.Per.lapS {D : Dom} {φ : E3 → ℝ} (h : D.Per φ) : D.Per (lapS φ) := fun hD k x => by
  have h1 : (fun z => φ (z - -latt k)) = φ := funext fun z => by rw [sub_neg_eq_add]; exact h hD k z
  have h2 := lapS_translate φ (-latt k) x
  rw [h1, sub_neg_eq_add] at h2
  exact h2.symm

theorem Dom.IsSolTest.sub {D : Dom} {φ : E3 → E3} (h : D.IsSolTest φ) (y : E3) :
    D.IsSolTest fun x => φ (x - y) :=
  ⟨h.1.sub y, fun x => by
    have := h.2 (x - y)
    simp only [div3, fderiv_translate] at this ⊢
    exact this⟩

theorem Dom.IsWeight.per {D : Dom} {χ : E3 → ℝ} (h : D.IsWeight χ) : D.Per χ := by
  rcases h with h | rfl
  · exact h.1.toPer
  · exact fun _ _ _ => rfl

theorem Dom.IsWeight.sub {D : Dom} {χ : E3 → ℝ} (h : D.IsWeight χ) (y : E3) :
    D.IsWeight fun x => χ (x - y) := by
  rcases h with h | rfl
  · exact Or.inl ⟨h.1.sub y, fun x => h.2 _⟩
  · exact Or.inr rfl

/-! ### Functionals -/

theorem Dom.pair_trH (D : Dom) (y : E3) (u : D.H) {φ : E3 → E3} (hφ : D.Per φ) :
    D.pair (D.trH y u) φ = D.pair u fun x => φ (x - y) := by
  unfold Dom.pair
  rw [← D.integral_tr y u.1 (K := fun x v => (inner ℝ v (φ x) : ℝ))
    (fun hD k x => by funext v; simp only [hφ hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [D.tr_shift y u.1] with x hx
  exact congrArg (fun v => (inner ℝ v (φ x) : ℝ)) hx

theorem Dom.drift_trH (D : Dom) (y : E3) (u : D.H) {φ : E3 → E3} (hφ : D.Per φ) :
    D.drift (D.trH y u) φ = D.drift u fun x => φ (x - y) := by
  unfold Dom.drift
  simp only [lap3_translate, fderiv_translate]
  rw [← D.integral_tr y u.1
    (K := fun x v => (inner ℝ v (lap3 φ x) + inner ℝ v (fderiv ℝ φ x v) : ℝ))
    (fun hD k x => by funext v; simp only [hφ.lap3 hD k x, hφ.fderiv hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [D.tr_shift y u.1] with x hx
  exact congrArg (fun v => (inner ℝ v (lap3 φ x) + inner ℝ v (fderiv ℝ φ x v) : ℝ)) hx

theorem Dom.energyOn_trH (D : Dom) (y : E3) (u : D.H) {χ : E3 → ℝ} (hχ : D.Per χ) :
    D.energyOn χ (D.trH y u) = D.energyOn (fun x => χ (x - y)) u := by
  unfold Dom.energyOn
  rw [← D.integral_tr y u.1 (K := fun x v => χ x * (‖v‖ ^ 2 / 2))
    (fun hD k x => by funext v; simp only [hχ hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [D.tr_shift y u.1] with x hx
  exact congrArg (fun v => χ x * (‖v‖ ^ 2 / 2)) hx

theorem Dom.weighted_inner_trH (D : Dom) (y : E3) (u v : D.H) {χ : E3 → ℝ} (hχ : D.Per χ) :
    ∫ x, χ x * inner ℝ ((D.trH y u).1 x) ((D.trH y v).1 x) ∂D.vol
      = ∫ x, χ (x - y) * inner ℝ (u.1 x) (v.1 x) ∂D.vol := by
  rw [← D.integral_tr y (fun x => (u.1 x, v.1 x)) (K := fun x w => χ x * (inner ℝ w.1 w.2 : ℝ))
    (fun hD k x => by funext v; simp only [hχ hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [D.tr_shift y u.1, D.tr_shift y v.1] with x hx hy
  exact congrArg₂ (fun a b => χ x * (inner ℝ a b : ℝ)) hx hy

theorem Dom.fluxOn_trH (D : Dom) (y : E3) (u : D.H) (p : E3 → ℝ) {χ : E3 → ℝ} (hχ : D.Per χ) :
    D.fluxOn χ (D.trH y u) (fun x => p (D.shift y x)) = D.fluxOn (fun x => χ (x - y)) u p := by
  unfold Dom.fluxOn
  simp only [lapS_translate, fderiv_translate]
  rw [← D.integral_tr y (fun x => (u.1 x, p x)) (K := fun x w =>
      (‖w.1‖ ^ 2 / 2 * lapS χ x + (‖w.1‖ ^ 2 / 2 + w.2) * fderiv ℝ χ x w.1))
    (fun hD k x => by funext v; simp only [hχ.lapS hD k x, hχ.fderiv hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [D.tr_shift y u.1] with x hx
  exact congrArg (fun v => ‖v‖ ^ 2 / 2 * lapS χ x + (‖v‖ ^ 2 / 2 + p (D.shift y x)) * fderiv ℝ χ x v) hx

/-! ### Weak gradients -/

theorem Dom.IsWeakGrad.tr {D : Dom} {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (y : E3) :
    D.IsWeakGrad (D.tr y u) fun i => D.tr y (g i) := by
  intro φ hφ i
  have h1 := h _ (hφ.sub y) i
  simp only [fderiv_translate] at h1
  have e1 : ∫ x, inner ℝ (D.tr y (g i) x) (φ x) ∂D.vol = ∫ x, inner ℝ (g i x) (φ (x - y)) ∂D.vol := by
    rw [← D.integral_tr y (g i) (K := fun x v => (inner ℝ v (φ x) : ℝ))
      (fun hD k x => by funext v; simp only [hφ.toPer hD k x])]
    refine integral_congr_ae ?_
    filter_upwards [D.tr_shift y (g i)] with x hx
    rw [hx]
  have e2 : ∫ x, inner ℝ (D.tr y u x) (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol
      = ∫ x, inner ℝ (u x) (fderiv ℝ φ (x - y) (EuclideanSpace.single i 1)) ∂D.vol := by
    rw [← D.integral_tr y u
      (K := fun x v => (inner ℝ v (fderiv ℝ φ x (EuclideanSpace.single i 1)) : ℝ))
      (fun hD k x => by funext v; simp only [hφ.toPer.fderiv hD k x])]
    refine integral_congr_ae ?_
    filter_upwards [D.tr_shift y u] with x hx
    rw [hx]
  rw [e1, e2, h1]

/-- A field that is orthogonal to all tests is zero. -/
theorem Dom.eq_zero_of_tests (D : Dom) (w : D.L2)
    (h : ∀ φ : E3 → E3, D.IsTest φ → ∫ x, inner ℝ (w x) (φ x) ∂D.vol = 0) : w = 0 := by
  have tor : ∀ (hD : D ≠ .space), w = 0 := by
    intro hD
    have h1 : ∀ n, inner ℝ w (D.moll (bump n) w) = 0 := fun n => by
      rw [L2.inner_def, ← h (D.mollRep (bump n) w) ⟨D.mollRep_contDiff _ _, fun h => absurd h hD,
        fun hD => D.mollRep_periodic hD _ _⟩]
      refine integral_congr_ae ?_
      filter_upwards [D.moll_ae (bump_lt n) w] with x hx
      rw [hx]
    have h2 : Tendsto (fun n => D.moll (bump n) w) atTop (𝓝 w) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (D.tendsto_moll w)
      rw [ENNReal.toReal_zero] at h3
      exact h3.congr fun n => by simp
    have h3 : Tendsto (fun n => inner ℝ w (D.moll (bump n) w)) atTop (𝓝 (inner ℝ w w)) :=
      ((continuous_const.inner continuous_id).tendsto w).comp h2
    simp only [h1] at h3
    exact inner_self_eq_zero.1 (tendsto_nhds_unique h3 tendsto_const_nhds)
  cases D
  · have loc : LocallyIntegrable w (volume : Measure E3) := Dom.space.locallyIntegrable_ext w
    have h1 : ∀ᵐ x ∂(volume : Measure E3), w x = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero loc fun g hg hs => ?_
      refine ext_inner_right ℝ fun e => ?_
      have int : Integrable (fun x => g x • w x) (volume : Measure E3) :=
        loc.integrable_smul_left_of_hasCompactSupport hg.continuous hs
      rw [inner_zero_left, ← integral_inner' int]
      have h2 := h (fun x => g x • e) ⟨hg.smul contDiff_const, fun _ => hs.smul_right,
        fun hD => absurd rfl hD⟩
      rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_smul_left, inner_smul_right]; rfl
    have h2 : ∀ᵐ x ∂Dom.space.vol, (0 : Dom.space.L2) x = 0 := Lp.coeFn_zero _ _ _
    refine Lp.ext ?_
    filter_upwards [h1, h2] with x a b
    rw [a, b]
  · exact tor (by simp)
  · exact tor (by simp)
where
  integral_inner' {f : E3 → E3} {e : E3} (hf : Integrable f (volume : Measure E3)) :
      ∫ x, inner ℝ (f x) e = inner ℝ (∫ x, f x) e := by
    have h : ∫ x, (inner ℝ e (f x) : ℝ) = inner ℝ e (∫ x, f x) := integral_inner hf e
    rw [real_inner_comm, ← h]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)

theorem Dom.IsWeakGrad.unique {D : Dom} {u : D.L2} {g g' : Fin 3 → D.L2} (h : D.IsWeakGrad u g)
    (h' : D.IsWeakGrad u g') : g = g' := by
  funext i
  refine sub_eq_zero.1 (D.eq_zero_of_tests _ fun φ hφ => ?_)
  have hm : ∀ v : D.L2, Integrable (fun x => (inner ℝ (v x) (φ x) : ℝ)) D.vol := by
    intro v
    have m : MemLp φ 2 D.vol := by
      cases D
      · exact (hφ.smooth.continuous.memLp_of_hasCompactSupport (hφ.support rfl) :
          MemLp φ 2 (volume : Measure E3))
      · have := isFiniteMeasure_cube
        obtain ⟨C, hC⟩ := bounded_of_periodic (by simp) hφ
        exact (MemLp.of_bound hφ.smooth.continuous.aestronglyMeasurable C (Eventually.of_forall hC) :
          MemLp φ 2 (volume.restrict cube : Measure E3))
      · have := isFiniteMeasure_cube
        obtain ⟨C, hC⟩ := bounded_of_periodic (by simp) hφ
        exact (MemLp.of_bound hφ.smooth.continuous.aestronglyMeasurable C (Eventually.of_forall hC) :
          MemLp φ 2 (volume.restrict cube : Measure E3))
    refine (L2.integrable_inner v (m.toLp φ)).congr ?_
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
  have e : ∀ᵐ x ∂D.vol, (inner ℝ ((g i - g' i) x) (φ x) : ℝ)
      = inner ℝ (g i x) (φ x) - inner ℝ (g' i x) (φ x) := by
    filter_upwards [Lp.coeFn_sub (g i) (g' i)] with x hx
    rw [hx, Pi.sub_apply, inner_sub_left]
  rw [integral_congr_ae e, integral_sub (hm _) (hm _), h φ hφ i, h' φ hφ i, sub_self]
where
  bounded_of_periodic {D : Dom} (hD : D ≠ .space) {φ : E3 → E3} (hφ : D.IsTest φ) :
      ∃ C, ∀ x, ‖φ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
      hφ.smooth.continuous.continuousOn
    refine ⟨C, fun x => ?_⟩
    obtain ⟨k, hk⟩ := wrap3_eq x
    rw [← hφ.periodic hD k x, ← hk]
    refine hC _ ?_
    have h1 := wrap3_mem x
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.2 ?_
    have : ∀ i, ‖wrap3 x i‖ ^ 2 ≤ 1 / 4 := fun i => by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(h1 i).1, (h1 i).2]
    rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]

theorem Dom.wgrad_eq {D : Dom} {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) :
    D.wgrad u = g := by
  have ex : ∃ g, D.IsWeakGrad u g := ⟨g, h⟩
  rw [Dom.wgrad, dite_eq_left ex]
  exact ex.choose_spec.unique h

theorem Dom.wgrad_tr (D : Dom) (y : E3) (u : D.L2) (i : Fin 3) :
    D.wgrad (D.tr y u) i = D.tr y (D.wgrad u i) := by
  by_cases h : ∃ g, D.IsWeakGrad u g
  · obtain ⟨g, hg⟩ := h
    rw [Dom.wgrad_eq hg, Dom.wgrad_eq (hg.tr y)]
  · have h2 : ¬ ∃ g, D.IsWeakGrad (D.tr y u) g := fun ⟨g, hg⟩ => h ⟨_, by
      have := hg.tr (-y)
      rwa [D.tr_tr, neg_add_cancel, D.tr_zero] at this⟩
    rw [Dom.wgrad, Dom.wgrad, dite_eq_right h, dite_eq_right h2]
    simp

theorem Dom.dissipOn_trH (D : Dom) (y : E3) (u : D.H) {χ : E3 → ℝ} (hχ : D.Per χ) :
    D.dissipOn χ (D.trH y u) = D.dissipOn (fun x => χ (x - y)) u := by
  unfold Dom.dissipOn
  rw [← D.integral_tr y (fun x i => D.wgrad u.1 i x) (K := fun x (v : Fin 3 → E3) => χ x * ∑ i, ‖v i‖ ^ 2)
    (fun hD k x => by funext v; simp only [hχ hD k x])]
  refine integral_congr_ae ?_
  have h : ∀ᵐ x ∂D.vol, ∀ i, D.tr y (D.wgrad u.1 i) x = D.wgrad u.1 i (D.shift y x) :=
    ae_all_iff.2 fun i => D.tr_shift y _
  filter_upwards [h] with x hx
  have e : ∀ i, D.wgrad (D.trH y u).1 i x = D.wgrad u.1 i (D.shift y x) := fun i => by
    rw [show (D.trH y u).1 = D.tr y u.1 from rfl, D.wgrad_tr]; exact hx i
  simp only [e]

theorem Dom.dissip_trH_le (D : Dom) (y : E3) (u : D.H) : D.dissip (D.trH y u) ≤ D.dissip u := by
  unfold Dom.dissip
  refine le_iInf₂ fun g hg => ?_
  refine (iInf₂_le (fun i => D.tr y (g i)) (hg.tr y)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm_eq_enorm, (D.tr y).norm_map, ofReal_norm_eq_enorm]

theorem Dom.IsPressure.trH {D : Dom} {u : D.H} {p : E3 → ℝ} (h : D.IsPressure u p) (y : E3) :
    D.IsPressure (D.trH y u) fun x => p (D.shift y x) where
  mem := h.mem.comp_measurePreserving (D.measurePreserving_shift y)
  equation φ hφ := by
    have h1 := h.equation _ (hφ.sub y)
    have d2 : ∀ (i j : Fin 3) x, fderiv ℝ (fun z => fderiv ℝ (fun w => φ (w - y)) z
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)
        = fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1)) (x - y)
          (EuclideanSpace.single i 1) := fun i j x => by
      simp only [fderiv_translate]
      rw [fderiv_translate (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))]
    simp only [lapS_translate, d2] at h1
    have per2 : ∀ j : Fin 3, D.Per fun z => fderiv ℝ φ z (EuclideanSpace.single j 1) :=
      fun j hD k x => by simp only [hφ.toPer.fderiv hD k x]
    rw [D.integral_tr y p (K := fun x (v : ℝ) => v * lapS φ x)
      (fun hD k x => by funext v; simp only [hφ.toPer.lapS hD k x]), h1,
      ← D.integral_tr y u.1 (K := fun x (v : E3) => ∑ i, ∑ j, v i * v j
        * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))
      (fun hD k x => by funext v; simp only [(per2 _).fderiv hD k x])]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [D.tr_shift y u.1] with x hx
    exact congrArg (fun v : E3 => ∑ i, ∑ j, v i * v j
      * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) hx.symm
  mean hD := by rw [D.integral_shift y p]; exact h.mean hD

end NoFeller
