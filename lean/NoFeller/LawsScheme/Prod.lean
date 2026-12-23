-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.TransCalc
import Mathlib

@[expose] public section

/-!
# Products with bounded weights

Multiplication by a bounded continuous function on `L²`, and the product rule for weak derivatives.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Bounded continuous functions. -/
structure Bd (χ : E3 → ℝ) : Prop where
  cont : Continuous χ
  bdd : ∃ C, ∀ x, ‖χ x‖ ≤ C

theorem Bd.add {χ ψ : E3 → ℝ} (h : Bd χ) (h' : Bd ψ) : Bd fun x => χ x + ψ x := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  exact ⟨h.cont.add h'.cont, C + C', fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem Bd.mul {χ ψ : E3 → ℝ} (h : Bd χ) (h' : Bd ψ) : Bd fun x => χ x * ψ x := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  exact ⟨h.cont.mul h'.cont, C * C', fun x => by
    rw [norm_mul]
    exact mul_le_mul (hC x) (hC' x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩

theorem Bd.const (c : ℝ) : Bd fun _ => c := ⟨continuous_const, ‖c‖, fun _ => le_rfl⟩

theorem Bd.shift {χ : E3 → ℝ} (h : Bd χ) (y : E3) : Bd fun x => χ (x + y) := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨h.cont.comp (continuous_add_const y), C, fun x => hC _⟩

theorem Bd.memLp {χ : E3 → ℝ} (h : Bd χ) (u : Lp G 2 D.vol) : MemLp (fun x => χ x • u x) 2 D.vol := by
  obtain ⟨C, hC⟩ := h.bdd
  refine MemLp.of_le_mul (c := C) (Lp.memLp u) (h.cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem norm_toLp_smul_le {χ : E3 → ℝ} (h : Bd χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) (u : Lp G 2 D.vol) :
    ‖(h.memLp u).toLp‖ ≤ C * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(h.memLp u).coeFn_toLp] with x hx
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Multiplication by a bounded continuous function. -/
noncomputable def mulB (D : Dom) (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] {χ : E3 → ℝ}
    (h : Bd χ) : Lp G 2 D.vol →L[ℝ] Lp G 2 D.vol :=
  LinearMap.mkContinuous
    { toFun := fun u => (h.memLp u).toLp
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_comm] }
    h.bdd.choose fun u => norm_toLp_smul_le h h.bdd.choose_spec u

theorem mulB_ae {χ : E3 → ℝ} (h : Bd χ) (u : Lp G 2 D.vol) :
    mulB D G h u =ᵐ[D.vol] fun x => χ x • u x := (h.memLp u).coeFn_toLp

theorem norm_mulB_le {χ : E3 → ℝ} (h : Bd χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) (u : Lp G 2 D.vol) :
    ‖mulB D G h u‖ ≤ C * ‖u‖ := norm_toLp_smul_le h hC u

theorem inner_mulB {χ : E3 → ℝ} (h : Bd χ) (u v : Lp G 2 D.vol) :
    (inner ℝ (mulB D G h u) v : ℝ) = ∫ x, χ x * inner ℝ (u x) (v x) ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulB_ae h u] with x hx
  rw [hx, real_inner_smul_left]

theorem mulB_symm {χ : E3 → ℝ} (h : Bd χ) (u v : Lp G 2 D.vol) :
    (inner ℝ (mulB D G h u) v : ℝ) = inner ℝ u (mulB D G h v) := by
  rw [inner_mulB, real_inner_comm, inner_mulB]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_comm])

theorem mulB_mulB {χ ψ : E3 → ℝ} (h : Bd χ) (h' : Bd ψ) (u : Lp G 2 D.vol) :
    mulB D G h (mulB D G h' u) = mulB D G (h.mul h') u := by
  apply Lp.ext
  filter_upwards [mulB_ae h (mulB D G h' u), mulB_ae h' u, mulB_ae (h.mul h') u] with x a b c
  rw [a, b, c, smul_smul]

theorem mulB_sub_apply {χ ψ ξ : E3 → ℝ} (h : Bd χ) (h' : Bd ψ) (h'' : Bd ξ) (hs : ∀ x, ξ x = χ x - ψ x)
    (u : Lp G 2 D.vol) : mulB D G h u - mulB D G h' u = mulB D G h'' u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (mulB D G h u) (mulB D G h' u), mulB_ae h u, mulB_ae h' u, mulB_ae h'' u]
    with x a b c d
  rw [a, Pi.sub_apply, b, c, d, hs, sub_smul]

theorem mulB_add_apply {χ ψ ξ : E3 → ℝ} (h : Bd χ) (h' : Bd ψ) (h'' : Bd ξ) (hs : ∀ x, ξ x = χ x + ψ x)
    (u : Lp G 2 D.vol) : mulB D G h u + mulB D G h' u = mulB D G h'' u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (mulB D G h u) (mulB D G h' u), mulB_ae h u, mulB_ae h' u, mulB_ae h'' u]
    with x a b c d
  rw [a, Pi.add_apply, b, c, d, hs, add_smul]

theorem mulB_congr {χ ψ : E3 → ℝ} (h : Bd χ) (h' : Bd ψ) (hs : ∀ x, χ x = ψ x) (u : Lp G 2 D.vol) :
    mulB D G h u = mulB D G h' u := by
  have e : χ = ψ := funext hs
  subst e; rfl

theorem mulB_one (u : Lp G 2 D.vol) : mulB D G (Bd.const 1) u = u := by
  apply Lp.ext
  filter_upwards [mulB_ae (Bd.const 1) u] with x a
  rw [a, one_smul]

/-! ### Weights and the product rule -/

/-- Weights: bounded, with bounded continuous first derivatives, periodic on the torus. -/
structure Wt (D : Dom) (χ : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  bdd : ∃ C, ∀ x, ‖χ x‖ ≤ C
  bdd' : ∃ C, ∀ x, ‖fderiv ℝ χ x‖ ≤ C
  per : D.Per χ

theorem Wt.bd {χ : E3 → ℝ} (h : Wt D χ) : Bd χ := ⟨h.smooth.continuous, h.bdd⟩

theorem Wt.bd' {χ : E3 → ℝ} (h : Wt D χ) (v : E3) : Bd fun x => fderiv ℝ χ x v := by
  obtain ⟨C, hC⟩ := h.bdd'
  exact ⟨(h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const, C * ‖v‖,
    fun x => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))⟩

theorem Wt.mul {χ ψ : E3 → ℝ} (h : Wt D χ) (h' : Wt D ψ) : Wt D fun x => χ x * ψ x where
  smooth := h.smooth.mul h'.smooth
  bdd := (h.bd.mul h'.bd).bdd
  bdd' := by
    obtain ⟨C, hC⟩ := h.bdd
    obtain ⟨C1, hC1⟩ := h.bdd'
    obtain ⟨E, hE⟩ := h'.bdd
    obtain ⟨E1, hE1⟩ := h'.bdd'
    refine ⟨C * E1 + E * C1, fun x => ?_⟩
    have e : fderiv ℝ (fun x => χ x * ψ x) x = χ x • fderiv ℝ ψ x + ψ x • fderiv ℝ χ x :=
      fderiv_fun_mul (h.smooth.differentiable (by simp) x) (h'.smooth.differentiable (by simp) x)
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (hC x) (hE1 x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
    · rw [norm_smul]
      exact mul_le_mul (hE x) (hC1 x) (norm_nonneg _) ((norm_nonneg _).trans (hE x))
  per := fun hD k x => by simp only [h.per hD k x, h'.per hD k x]

theorem Per_shift_add {F : Type*} {χ : E3 → F} (h : D.Per χ) (y x : E3) : χ (D.shift y x) = χ (x + y) := by
  have h1 : D.Per fun z => χ (z + y) := fun hD k z => by
    change χ (z + latt k + y) = χ (z + y)
    rw [show z + latt k + y = z + y + latt k by abel]; exact h hD k _
  have := h1.shift y x
  simpa using this

/-- Translation of a product. -/
theorem trG_mulB {χ : E3 → ℝ} (h : Bd χ) (hp : D.Per χ) (y : E3) (u : Lp G 2 D.vol) :
    trG D G y (mulB D G h u) = mulB D G (h.shift y) (trG D G y u) := by
  apply Lp.ext
  have h2 := (D.measurePreserving_shift y).quasiMeasurePreserving.ae (mulB_ae h u)
  filter_upwards [trG_ae y (mulB D G h u), h2, mulB_ae (h.shift y) (trG D G y u), trG_ae y u] with x a b c d
  rw [a, b, c, d, Per_shift_add hp]

/-- The difference quotients of a weight. -/
noncomputable def quot (χ : E3 → ℝ) (v : E3) (t : ℝ) (x : E3) : ℝ := t⁻¹ * (χ (x + t • v) - χ x)

theorem Wt.lip {χ : E3 → ℝ} (h : Wt D χ) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) (x y : E3) :
    ‖χ (x + y) - χ x‖ ≤ C * ‖y‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := χ)
    (fun z _ => h.smooth.differentiable (by simp) z) (fun z _ => hC z) (mem_univ x) (mem_univ (x + y))
  simpa using this

theorem quot_le {χ : E3 → ℝ} (h : Wt D χ) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) (v : E3) (t : ℝ) (x : E3) :
    ‖quot χ v t x‖ ≤ C * ‖v‖ := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rcases eq_or_ne t 0 with ht | ht
  · simp only [quot, ht, inv_zero, zero_mul, norm_zero]; positivity
  · rw [quot, norm_mul, norm_inv]
    have h1 := h.lip hC x (t • v)
    rw [norm_smul] at h1
    have h2 : 0 < ‖t‖ := norm_pos_iff.2 ht
    rw [inv_mul_le_iff₀ h2]
    linarith

theorem bd_quot {χ : E3 → ℝ} (h : Wt D χ) (v : E3) (t : ℝ) : Bd (quot χ v t) := by
  obtain ⟨C, hC⟩ := h.bdd'
  refine ⟨?_, C * ‖v‖, fun x => quot_le h hC v t x⟩
  have := h.smooth.continuous
  unfold quot; fun_prop

theorem tendsto_quot {χ : E3 → ℝ} (h : Wt D χ) (v x : E3) :
    Tendsto (fun t => quot χ v t x) (𝓝[≠] 0) (𝓝 (fderiv ℝ χ x v)) := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasDerivAt (fun s : ℝ => χ (x + s • v)) (fderiv ℝ χ x v) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => χ (x + s • v)) (fderiv ℝ χ (x + (0 : ℝ) • v) v) 0 :=
      ((h.smooth.differentiable (by simp) (x + (0 : ℝ) • v)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
    rwa [zero_smul, add_zero] at h3
  have h4 := hasDerivAt_iff_tendsto_slope_zero.1 h2
  refine h4.congr fun t => ?_
  simp [quot]

/-- The difference quotients of the weight act strongly. -/
theorem tendsto_mulB_quot {χ : E3 → ℝ} (h : Wt D χ) (v : E3) (u : Lp G 2 D.vol) :
    Tendsto (fun t => mulB D G (bd_quot h v t) u) (𝓝[≠] 0) (𝓝 (mulB D G (h.bd' v) u)) := by
  obtain ⟨C, hC⟩ := h.bdd'
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hF : ∀ t, ‖mulB D G (bd_quot h v t) u - mulB D G (h.bd' v) u‖ₑ ^ 2
      = ∫⁻ x, ‖quot χ v t x - fderiv ℝ χ x v‖ₑ ^ 2 * ‖u x‖ₑ ^ 2 ∂D.vol := by
    intro t
    rw [Lp.enorm_def, ← ENNReal.rpow_natCast, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (Lp.aestronglyMeasurable _), ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      inv_mul_cancel₀, ENNReal.rpow_one]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulB D G (bd_quot h v t) u) (mulB D G (h.bd' v) u),
      mulB_ae (bd_quot h v t) u, mulB_ae (h.bd' v) u] with x a b c
    rw [a, Pi.sub_apply, b, c, ← sub_smul, enorm_smul, ENNReal.rpow_ofNat, mul_pow]
  have key : Tendsto (fun t => ∫⁻ x, ‖quot χ v t x - fderiv ℝ χ x v‖ₑ ^ 2 * ‖u x‖ₑ ^ 2 ∂D.vol)
      (𝓝[≠] 0) (𝓝 (∫⁻ _, 0 ∂D.vol)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun x => ENNReal.ofReal (2 * (C * ‖v‖)) ^ 2 * ‖u x‖ₑ ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      have m1 : Continuous fun x => quot χ v t x - fderiv ℝ χ x v := (bd_quot h v t).cont.sub (h.bd' v).cont
      exact (((ENNReal.continuous_pow 2).comp m1.enorm).measurable).mul
        ((Lp.stronglyMeasurable u).enorm.pow_const 2)
    · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
      gcongr
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
      have a := quot_le h hC v t x
      have b : ‖fderiv ℝ χ x v‖ ≤ C * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
      linarith
    · have h1 : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂D.vol < ⊤ := by
        have := (Lp.memLp u).eLpNorm_lt_top
        have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by simp) (by simp) this
        simpa using h2
      rw [lintegral_const_mul' _ _ (by finiteness)]
      exact ENNReal.mul_ne_top (by finiteness) h1.ne
    · refine Eventually.of_forall fun x => ?_
      have a : Tendsto (fun t => ‖quot χ v t x - fderiv ℝ χ x v‖ₑ) (𝓝[≠] 0) (𝓝 0) := by
        have := ((tendsto_quot h v x).sub_const (fderiv ℝ χ x v)).enorm
        simpa using this
      have b := (ENNReal.Tendsto.pow (n := 2) a)
      have c := ENNReal.Tendsto.mul_const (b := ‖u x‖ₑ ^ 2) b (Or.inr (by finiteness))
      simpa using c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun t => ‖mulB D G (bd_quot h v t) u - mulB D G (h.bd' v) u‖ₑ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simp only [hF]
    simpa using key
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  have h5 := (Real.continuous_sqrt.tendsto _).comp h4
  simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h5
  refine h5.congr fun t => ?_
  simp [ENNReal.toReal_pow, Real.sqrt_sq]

/-- **The product rule.** -/
theorem TDer.mulW {v : E3} {u w : Lp G 2 D.vol} (hu : TDer v u w) {χ : E3 → ℝ} (h : Wt D χ) :
    TDer v (mulB D G h.bd u) (mulB D G h.bd w + mulB D G (h.bd' v) u) := by
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨C, hC⟩ := h.bdd'
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hu
  simp only [zero_add, zero_smul, trG_zero] at h1
  rw [TDer, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, trG_zero]
  have e : ∀ t : ℝ, t⁻¹ • (trG D G (t • v) (mulB D G h.bd u) - mulB D G h.bd u)
      = mulB D G (h.bd.shift (t • v)) (t⁻¹ • (trG D G (t • v) u - u)) + mulB D G (bd_quot h v t) u := by
    intro t
    rw [trG_mulB h.bd h.per]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul t⁻¹ (mulB D G (h.bd.shift (t • v)) (trG D G (t • v) u) - mulB D G h.bd u),
      Lp.coeFn_sub (mulB D G (h.bd.shift (t • v)) (trG D G (t • v) u)) (mulB D G h.bd u),
      mulB_ae (h.bd.shift (t • v)) (trG D G (t • v) u), mulB_ae h.bd u,
      Lp.coeFn_add (mulB D G (h.bd.shift (t • v)) (t⁻¹ • (trG D G (t • v) u - u))) (mulB D G (bd_quot h v t) u),
      mulB_ae (h.bd.shift (t • v)) (t⁻¹ • (trG D G (t • v) u - u)), mulB_ae (bd_quot h v t) u,
      Lp.coeFn_smul t⁻¹ (trG D G (t • v) u - u), Lp.coeFn_sub (trG D G (t • v) u) u]
      with x a1 a2 a3 a4 a5 a6 a7 a8 a9
    rw [a1, Pi.smul_apply, a2, Pi.sub_apply, a3, a4, a5, Pi.add_apply, a6, a7, a8, Pi.smul_apply, a9,
      Pi.sub_apply, quot]
    module
  simp only [e]
  refine Tendsto.add ?_ (tendsto_mulB_quot h v u)
  have h2 : ∀ t : ℝ, ‖mulB D G (h.bd.shift (t • v)) (t⁻¹ • (trG D G (t • v) u - u)) - mulB D G h.bd w‖
      ≤ B * ‖t⁻¹ • (trG D G (t • v) u - u) - w‖ + C * (|t| * ‖v‖) * ‖w‖ := by
    intro t
    have hd : Bd fun x => χ (x + t • v) - χ x := by
      have := (h.bd.shift (t • v)).add ((Bd.const (-1)).mul h.bd)
      refine ⟨by have := h.smooth.continuous; fun_prop, C * ‖t • v‖, fun x => h.lip hC x _⟩
    have h3 : mulB D G (h.bd.shift (t • v)) (t⁻¹ • (trG D G (t • v) u - u)) - mulB D G h.bd w
        = mulB D G (h.bd.shift (t • v)) (t⁻¹ • (trG D G (t • v) u - u) - w) + mulB D G hd w := by
      rw [map_sub, ← mulB_sub_apply (h.bd.shift (t • v)) h.bd hd (fun x => rfl) w]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add (norm_mulB_le _ (fun x => hB _) _) ?_)
    refine norm_mulB_le _ (fun x => ?_) _
    have := h.lip hC x (t • v)
    rwa [norm_smul, Real.norm_eq_abs] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) h2 ?_
  have a1 : Tendsto (fun t : ℝ => ‖t⁻¹ • (trG D G (t • v) u - u) - w‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 h1
  have a2 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have a3 := (a1.const_mul B).add (((a2.mul_const ‖v‖).const_mul C).mul_const ‖w‖)
  simpa using a3

/-- `2 ∫ ψ g_i · u = -∫ (∂_i ψ) |u|²`. -/
theorem half_parts {v : E3} {u w : Lp G 2 D.vol} (hu : TDer v u w) {ψ : E3 → ℝ} (h : Wt D ψ) :
    2 * (inner ℝ w (mulB D G h.bd u) : ℝ) = -inner ℝ u (mulB D G (h.bd' v) u) := by
  have h1 := hu.parts (hu.mulW h)
  have h2 : (inner ℝ u (mulB D G h.bd w) : ℝ) = inner ℝ w (mulB D G h.bd u) := by
    rw [← mulB_symm h.bd u w, real_inner_comm]
  rw [inner_add_right, h2] at h1
  linarith

end NoFeller.Sch
