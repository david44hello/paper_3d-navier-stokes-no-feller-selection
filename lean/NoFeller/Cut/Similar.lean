-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Flow

@[expose] public section

/-!
# From similarity variables to physical variables
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

/-- `∂_τ F = ΔF + (y·∇ + 1) F / 2 - div p` against solenoidal tests. -/
structure SimSol (F : Fin 3 → ℝ → E3 → ℝ) (p : Fin 3 → Fin 3 → ℝ → E3 → ℝ) : Prop where
  smooth : ∀ i, JS univ (F i)
  psmooth : ∀ i l, JS univ (p i l)
  div : ∀ τ x, ∑ i, dd i (F i τ) x = 0
  eq : ∀ τ, ∀ Φ : Fin 3 → E3 → ℝ, (∀ i, Cc (Φ i)) → (∀ x, ∑ i, dd i (Φ i) x = 0) →
    ∑ i, ∫ y, dt (F i) τ y * Φ i y
      = (∑ i, ∫ y, F i τ y * (lap (Φ i) y - 2⁻¹ * ∑ j, y j * dd j (Φ i) y - Φ i y))
        + ∑ i, ∑ l, ∫ y, p i l τ y * dd l (Φ i) y

/-- `t^{-1/2}`. -/
noncomputable def ai (t : ℝ) : ℝ := (√t)⁻¹

theorem ai_pos {t : ℝ} (ht : 0 < t) : 0 < ai t := inv_pos.2 (Real.sqrt_pos.2 ht)

theorem ai_sq {t : ℝ} (ht : 0 < t) : ai t ^ 2 = t⁻¹ := by rw [ai, inv_pow, Real.sq_sqrt ht.le]

theorem smooth_ai : ContDiffOn ℝ ∞ ai (Ioi 0) := fun _ ht =>
  ((contDiffAt_id.sqrt (ne_of_gt ht)).inv (Real.sqrt_pos.2 ht).ne').contDiffWithinAt

theorem hasDerivAt_ai {t : ℝ} (ht : 0 < t) : HasDerivAt ai (-(ai t * t⁻¹) / 2) t := by
  have h2 : 0 < √t := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun s => (√s)⁻¹) (-(1 / (2 * √t)) / √t ^ 2) t :=
    ((hasDerivAt_id t).sqrt ht.ne').inv h2.ne'
  refine h1.congr_deriv ?_
  rw [Real.sq_sqrt ht.le, ai]
  field_simp

/-- The field `t^{-1/2} F(θ + log t, x/√t)`. -/
noncomputable def phys (θ : ℝ) (F : ℝ → E3 → ℝ) (t : ℝ) (x : E3) : ℝ :=
  ai t * F (θ + Real.log t) (ai t • x)

/-- The flux `t^{-1} p(θ + log t, x/√t)`. -/
noncomputable def physQ (θ : ℝ) (p : ℝ → E3 → ℝ) (t : ℝ) (x : E3) : ℝ :=
  ai t ^ 2 * p (θ + Real.log t) (ai t • x)

theorem js_scaled {F : ℝ → E3 → ℝ} (hF : JS univ F) (θ : ℝ) :
    JS (Ioi 0) fun t x => F (θ + Real.log t) (ai t • x) := by
  refine ContDiffOn.comp (g := uncurry F) hF
    (f := fun p : ℝ × E3 => (θ + Real.log p.1, ai p.1 • p.2)) ?_ fun _ _ => ⟨mem_univ _, mem_univ _⟩
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E3 => Real.log p.1) (Ioi 0 ×ˢ univ) :=
    contDiffOn_fst.log fun p hp => ne_of_gt hp.1
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E3 => ai p.1) (Ioi 0 ×ˢ univ) :=
    smooth_ai.comp contDiffOn_fst fun p hp => hp.1
  exact (contDiffOn_const.add h1).prodMk (h2.smul contDiffOn_snd)

theorem js_phys {F : ℝ → E3 → ℝ} (hF : JS univ F) (θ : ℝ) : JS (Ioi 0) (phys θ F) :=
  (JS.of_time smooth_ai).mul (js_scaled hF θ)

theorem js_physQ {F : ℝ → E3 → ℝ} (hF : JS univ F) (θ : ℝ) : JS (Ioi 0) (physQ θ F) :=
  (JS.of_time (smooth_ai.pow 2)).mul (js_scaled hF θ)

theorem dd_smul {f : E3 → ℝ} (a : ℝ) (i : Fin 3) (x : E3) :
    dd i (fun y => f (a • y)) x = a * dd i f (a • x) := by
  have := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := x) a
  rw [dd, this]; rfl

theorem lap_smul {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : E3) :
    lap (fun y => f (a • y)) x = a ^ 2 * lap f (a • x) := by
  rw [lap, lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : dd i (fun y => f (a • y)) = fun y => a * dd i f (a • y) := funext (dd_smul a i)
  have h2 : ContDiff ℝ ∞ fun y => dd i f (a • y) := (smooth_dd hf i).comp (contDiff_const_smul a)
  rw [h1, dd_const_mul h2]
  simp only [dd_smul]; ring

theorem dd_phys {F : ℝ → E3 → ℝ} (hF : JS univ F) (θ : ℝ) {t : ℝ} (i : Fin 3) (x : E3) :
    dd i (phys θ F t) x = ai t ^ 2 * dd i (F (θ + Real.log t)) (ai t • x) := by
  have h : dd i (phys θ F t) x = _ := congrFun (dd_const_mul
    ((hF.slice (mem_univ (θ + Real.log t))).comp (contDiff_const_smul (ai t))) (ai t) i) x
  rw [h]
  have h2 := dd_smul (f := F (θ + Real.log t)) (ai t) i x
  change ai t * dd i (fun y => F (θ + Real.log t) (ai t • y)) x = _
  rw [h2]; ring

theorem dt_phys {F : ℝ → E3 → ℝ} (hF : JS univ F) (θ : ℝ) {t : ℝ} (ht : 0 < t) (x : E3) :
    dt (phys θ F) t x = ai t * t⁻¹ * (dt F (θ + Real.log t) (ai t • x)
      - 2⁻¹ * F (θ + Real.log t) (ai t • x)
      - 2⁻¹ * ∑ j, (ai t • x) j * dd j (F (θ + Real.log t)) (ai t • x)) := by
  set τ := θ + Real.log t
  set y := ai t • x with hy
  have h1 := (hF.hasFDerivAt isOpen_univ (mem_univ τ) y)
  have h2 : HasDerivAt (fun r => (θ + Real.log r, ai r • x)) (t⁻¹, (-(ai t * t⁻¹) / 2) • x) t :=
    ((Real.hasDerivAt_log ht.ne').const_add θ).prodMk ((hasDerivAt_ai ht).smul_const x)
  have h3 := h1.comp_hasDerivAt t h2
  have h4 : fderiv ℝ (uncurry F) (τ, y) (t⁻¹, (-(ai t * t⁻¹) / 2) • x)
      = t⁻¹ * dt F τ y - 2⁻¹ * t⁻¹ * ∑ j, y j * dd j (F τ) y := by
    have e1 : ((t⁻¹, (-(ai t * t⁻¹) / 2) • x) : ℝ × E3)
        = t⁻¹ • ((1, 0) : ℝ × E3) + (-(t⁻¹ / 2)) • ((0, y) : ℝ × E3) := by
      refine Prod.ext (by simp) ?_
      simp only [hy, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, smul_smul]
      congr 1; ring
    have e2 : fderiv ℝ (uncurry F) (τ, y) (0, y) = ∑ j, y j * dd j (F τ) y := by
      have h5 := h1.comp y (hasFDerivAt_prodMk_right τ y)
      have h6 : fderiv ℝ (F τ) y = _ := h5.fderiv
      rw [← fderiv_eq_sum, h6]; simp
    rw [e1, map_add, map_smul, map_smul, e2, ← hF.dt_eq isOpen_univ (mem_univ τ)]
    simp only [smul_eq_mul]; ring
  have h7 : HasDerivAt (fun r => phys θ F r x) _ t := (hasDerivAt_ai ht).mul h3
  rw [dt, h7.deriv, h4]
  change _ * F τ y + ai t * _ = _
  ring

theorem integral_smul_var (G : E3 → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x, G (a • x) = (a ^ 3)⁻¹ * ∫ y, G y := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity)]

theorem int_change {g G : E3 → ℝ} {a : ℝ} (ha : 0 < a) (e : ∀ x, g x = G (a • x)) :
    ∫ x, g x = (a ^ 3)⁻¹ * ∫ y, G y := by
  rw [← integral_smul_var G ha]; exact integral_congr_ae (Eventually.of_forall e)

theorem int_sub3 {f g h : E3 → ℝ} (b c : ℝ) (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) : ∫ y, (f y - b * g y - c * h y) = (∫ y, f y) - b * (∫ y, g y)
      - c * ∫ y, h y := by
  have h1 : Integrable fun y => f y - b * g y := hf.sub (hg.const_mul b)
  rw [integral_sub h1 (hh.const_mul c), integral_sub hf (hg.const_mul b),
    integral_const_mul, integral_const_mul]

theorem integrable_sub2 {f g : E3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun y => f y - g y := hf.sub hg

theorem integrable_sub3 {f g h : E3 → ℝ} (b c : ℝ) (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) : Integrable fun y => f y - b * g y - c * h y :=
  integrable_sub2 (integrable_sub2 hf (hg.const_mul b)) (hh.const_mul c)

theorem Cc.smul {f : E3 → ℝ} (hf : Cc f) {a : ℝ} (ha : a ≠ 0) : Cc fun x => f (a • x) :=
  ⟨hf.smooth.comp (contDiff_const_smul a), hf.compact.comp_smul ha⟩

/-- **Similarity solutions are flows**, for every phase `θ`. -/
theorem SimSol.flow {F : Fin 3 → ℝ → E3 → ℝ} {p : Fin 3 → Fin 3 → ℝ → E3 → ℝ} (h : SimSol F p)
    (θ : ℝ) : Flow (fun i => phys θ (F i)) (fun i l => physQ θ (p i l)) where
  smooth i := js_phys (h.smooth i) θ
  qsmooth i l := js_physQ (h.psmooth i l) θ
  div t _ x := by
    simp only [dd_phys (h.smooth _) θ, ← Finset.mul_sum, h.div, mul_zero]
  eq t ht Φ hΦ hd := by
    have ht0 : 0 < t := ht
    set a := ai t with ha
    set τ := θ + Real.log t with hτ
    have ha0 : 0 < a := ai_pos ht0
    have hasq : a ^ 2 = t⁻¹ := ai_sq ht0
    set Ψ : Fin 3 → E3 → ℝ := fun i y => Φ i (a⁻¹ • y) with hΨ
    have hc : ∀ i, Cc (Ψ i) := fun i => (hΦ i).smul (inv_ne_zero ha0.ne')
    have hdΨ : ∀ i j y, dd j (Ψ i) y = a⁻¹ * dd j (Φ i) (a⁻¹ • y) := fun i j y => dd_smul _ j y
    have hlΨ : ∀ i y, lap (Ψ i) y = a⁻¹ ^ 2 * lap (Φ i) (a⁻¹ • y) := fun i y =>
      lap_smul (hΦ i).smooth _ y
    have hdiv : ∀ y, ∑ i, dd i (Ψ i) y = 0 := fun y => by
      simp only [hdΨ, ← Finset.mul_sum, hd, mul_zero]
    have h1 := h.eq τ Ψ hc hdiv
    have back : ∀ x : E3, a⁻¹ • (a • x) = x := fun x => inv_smul_smul₀ ha0.ne' x
    have hs : ∀ i, ContDiff ℝ ∞ (F i τ) := fun i => (h.smooth i).slice (mem_univ τ)
    have hdt : ∀ i, Continuous (dt (F i) τ) := fun i =>
      (((h.smooth i).dt isOpen_univ).slice (mem_univ τ)).continuous
    -- the three changes of variables
    have c1 : ∀ i, ∫ x, dt (phys θ (F i)) t x * Φ i x
        = a * t⁻¹ * (a ^ 3)⁻¹ * ((∫ y, dt (F i) τ y * Ψ i y) - 2⁻¹ * (∫ y, F i τ y * Ψ i y)
          - 2⁻¹ * ∫ y, (∑ j, y j * dd j (F i τ) y) * Ψ i y) := by
      intro i
      have i1 : Integrable fun y => dt (F i) τ y * Ψ i y := integrable_mul_cc (hdt i) (hc i)
      have i2 : Integrable fun y => F i τ y * Ψ i y := integrable_mul_cc (hs i).continuous (hc i)
      have i3 : Integrable fun y => (∑ j, y j * dd j (F i τ) y) * Ψ i y := by
        refine integrable_mul_cc ?_ (hc i)
        exact continuous_finsetSum _ fun j _ =>
          (smooth_coord j).continuous.mul (smooth_dd (hs i) j).continuous
      refine (int_change ha0 (G := fun y => a * t⁻¹ * (dt (F i) τ y * Ψ i y
        - 2⁻¹ * (F i τ y * Ψ i y) - 2⁻¹ * ((∑ j, y j * dd j (F i τ) y) * Ψ i y)))
        fun x => ?_).trans ?_
      · simp only [dt_phys (h.smooth i) θ ht0 x, hΨ, back]
        ring
      · rw [integral_const_mul, int_sub3 _ _ i1 i2 i3]; ring
    have c2 : ∀ i, ∫ x, phys θ (F i) t x * lap (Φ i) x
        = a * t⁻¹ * (a ^ 3)⁻¹ * ∫ y, F i τ y * lap (Ψ i) y := by
      intro i
      refine (int_change ha0 (G := fun y => a * t⁻¹ * (F i τ y * lap (Ψ i) y))
        fun x => ?_).trans ?_
      · simp only [phys, hlΨ, back, ← hasq]
        change a * F i τ (a • x) * lap (Φ i) x = _
        field_simp
      · rw [integral_const_mul]; ring
    have c3 : ∀ i l, ∫ x, physQ θ (p i l) t x * dd l (Φ i) x
        = a * t⁻¹ * (a ^ 3)⁻¹ * ∫ y, p i l τ y * dd l (Ψ i) y := by
      intro i l
      refine (int_change ha0 (G := fun y => a * t⁻¹ * (p i l τ y * dd l (Ψ i) y))
        fun x => ?_).trans ?_
      · simp only [physQ, hdΨ, back, ← hasq]
        change a ^ 2 * p i l τ (a • x) * dd l (Φ i) x = _
        field_simp
      · rw [integral_const_mul]; ring
    -- integration by parts for the dilation
    have ib : ∀ i, ∫ y, (∑ j, y j * dd j (F i τ) y) * Ψ i y
        = -(∫ y, F i τ y * ∑ j, y j * dd j (Ψ i) y) - 3 * ∫ y, F i τ y * Ψ i y := by
      intro i
      have e1 : ∀ j, ∫ y, dd j (F i τ) y * (y j * Ψ i y)
          = -(∫ y, F i τ y * (y j * dd j (Ψ i) y)) - ∫ y, F i τ y * Ψ i y := fun j => by
        have hm : Cc fun y : E3 => y j * Ψ i y := Cc.mul_left (smooth_coord j) (hc i)
        have e2 := ibp (hs i) hm j
        rw [dd_mul (smooth_coord j) (hc i).smooth] at e2
        simp only [dd_coord, ite_true, one_mul, mul_add] at e2
        rw [integral_add (integrable_mul_cc (hs i).continuous (hc i))
          (integrable_mul_cc (hs i).continuous (Cc.mul_left (smooth_coord j) ((hc i).dd j)))] at e2
        linarith
      have e3 : ∀ y : E3, (∑ j, y j * dd j (F i τ) y) * Ψ i y
          = ∑ j, dd j (F i τ) y * (y j * Ψ i y) := fun y => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      simp only [e3, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => integrable_mul_cc (smooth_dd (hs i) j).continuous
        (Cc.mul_left (smooth_coord j) (hc i)), integral_finsetSum _ fun j _ => integrable_mul_cc
        (hs i).continuous (Cc.mul_left (smooth_coord j) ((hc i).dd j))]
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      simp
    have sp : ∀ i, ∫ y, F i τ y * (lap (Ψ i) y - 2⁻¹ * ∑ j, y j * dd j (Ψ i) y - Ψ i y)
        = (∫ y, F i τ y * lap (Ψ i) y) - 2⁻¹ * (∫ y, F i τ y * ∑ j, y j * dd j (Ψ i) y)
          - ∫ y, F i τ y * Ψ i y := by
      intro i
      have i1 := integrable_mul_cc (hs i).continuous (hc i).lap
      have i2 := integrable_mul_cc (hs i).continuous (Cc.sum Finset.univ fun j =>
        Cc.mul_left (smooth_coord j) ((hc i).dd j))
      have i3 := integrable_mul_cc (hs i).continuous (hc i)
      have e1 := int_sub3 2⁻¹ 1 i1 i2 i3
      rw [one_mul] at e1
      rw [← e1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only; ring
    simp only [c1, c2, c3, ib]
    simp only [sp] at h1
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1 ⊢
    rw [← mul_add]
    congr 1
    linarith

end NoFeller.Cut
