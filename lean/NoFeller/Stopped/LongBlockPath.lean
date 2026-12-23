-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.LongBlockResc
import Mathlib

@[expose] public section

/-!
# Section 6, long blocks: the rescaled path as a path of fields on `ℝ³`
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {a : ℝ} {N : ℕ} {c : ℝ} {K : ℕ → ℝ} {η : ℝ}

/-- A support condition at a small scale. -/
theorem lb_small_supp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E3 → G} {T c R : ℝ} (hT : 0 < T)
    (h : tsupport φ ⊆ Metric.ball 0 R) (hR : √T * R ≤ 1 / 2) :
    tsupport (csc c (√T)⁻¹ φ) ⊆ Metric.ball 0 (1 / 2) := by
  refine (csc_tsupport (inv_pos.2 (Real.sqrt_pos.2 hT)) h).trans (Metric.ball_subset_ball ?_)
  rwa [inv_inv]

theorem lb_div (w : D.H) {q : E3 → ℝ} (hq : D.IsTest q) : ∫ x, inner ℝ (w.1 x) (gradient q x) ∂D.vol = 0 := by
  have hm := gradient_memLp hq
  have h1 := hm.coeFn_toLp
  rw [← inner_grad w.1 h1]
  exact (Submodule.mem_orthogonal _ _).1 w.2 _ (Submodule.subset_span (Or.inl ⟨q, hq, h1⟩))

/-- The enlarged field is orthogonal to gradients of tests with support in a large ball. -/
theorem lb_zL_div {T R : ℝ} (hT : 0 < T) (hR : √T * R ≤ 1 / 2) (w : D.H) {χ : E3 → ℝ} (hχ : IsSmoothCompactScalar χ)
    (hs : tsupport χ ⊆ Metric.ball 0 R) : ∫ y, inner ℝ (zL D hT w.1 y) (gradScalar χ y) = 0 := by
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  have h1 := lb_small_supp (c := (1 : ℝ)) hT hs hR
  have h2 := isTest_ext D (csc_contDiff hχ.1 1 (√T)⁻¹) h1
  rw [zL_inner hT]
  have h3 : ∀ᵐ x ∂D.vol, (inner ℝ (w.1 x) (csc (T ^ (-(3 / 4) : ℝ)) (√T)⁻¹ (gradScalar χ) x) : ℝ)
      = T ^ (-(3 / 4) : ℝ) * √T * inner ℝ (w.1 x) (gradient (D.ext (csc 1 (√T)⁻¹ χ)) x) := by
    filter_upwards [ae_mem_cell D] with x hx
    have h4 : gradient (D.ext (csc 1 (√T)⁻¹ χ)) x = (√T)⁻¹ • gradScalar χ ((√T)⁻¹ • x) := by
      refine ext_inner_right ℝ fun v => ?_
      rw [inner_gradient_left, (ext_eventuallyEq D h1 hx).fderiv_eq, csc_fderiv hχ.1, gradScalar_eq,
        inner_smul_left, inner_gradient_left, one_mul]
      rfl
    rw [h4, csc, inner_smul_right, inner_smul_right]
    field_simp
  rw [integral_congr_ae h3, integral_const_mul, lb_div w h2, mul_zero]

/-- The weak gradient of the enlarged field on tests with support in a large ball. -/
theorem lb_zL_grad {T R : ℝ} (hT : 0 < T) (hR : √T * R ≤ 1 / 2) (w : D.H) {G : Fin 3 → D.L2}
    (hG : D.IsWeakGrad w.1 G) (i : Fin 3) {ψ : E3 → E3} (hψ : IsSmoothCompactVec ψ)
    (hs : tsupport ψ ⊆ Metric.ball 0 R) :
    ∫ y, inner ℝ ((√T • zL D hT (G i) : L2Field) y) (ψ y) = -∫ y, inner ℝ (zL D hT w.1 y) (partialDerivVec i ψ y) := by
  have hr : 0 < √T := Real.sqrt_pos.2 hT
  have h1 := lb_small_supp (c := T ^ (-(3 / 4) : ℝ)) hT hs hR
  have h2 := isTest_ext D (csc_contDiff hψ.1 (T ^ (-(3 / 4) : ℝ)) (√T)⁻¹) h1
  have h3 : ∫ y, inner ℝ ((√T • zL D hT (G i) : L2Field) y) (ψ y) = √T * ∫ y, inner ℝ (zL D hT (G i) y) (ψ y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (√T) (zL D hT (G i))] with y hy
    rw [hy, Pi.smul_apply, inner_smul_left]; rfl
  have h4 : ∫ x, inner ℝ (G i x) (csc (T ^ (-(3 / 4) : ℝ)) (√T)⁻¹ ψ x) ∂D.vol
      = ∫ x, inner ℝ (G i x) (D.ext (csc (T ^ (-(3 / 4) : ℝ)) (√T)⁻¹ ψ) x) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cell D] with x hx
    rw [ext_apply_cell D _ hx]
  rw [h3, zL_inner hT, zL_inner hT, h4, hG _ h2 i, mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_cell D] with x hx
  rw [(ext_eventuallyEq D h1 hx).fderiv_eq, csc_fderiv hψ.1, csc, smul_apply, inner_smul_right, inner_smul_right]
  change _ = _ * inner ℝ _ (fderiv ℝ ψ _ (basis3 i))
  rw [basis3_eq]
  field_simp

namespace Resc

variable (X : Resc F f a N c K η)

/-- The rescaled path with values in `L²(ℝ³)`. -/
noncomputable def Z (s : ℝ) : L2Field := zL D X.T_pos (X.z s).1

/-- Its initial value. -/
noncomputable def Z0 : L2Field := zL D X.T_pos X.z0.1

theorem enorm_Z (s : ℝ) : ‖X.Z s‖ₑ = ‖X.z s‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Z, LinearIsometry.norm_map]; rfl

theorem Z_sq : ∫⁻ s, ‖X.Z s‖ₑ ^ 2 ≤ 1 := by simpa only [enorm_Z] using X.z_sq

theorem Z_off {s : ℝ} (hs : s ∉ Ioo X.σ X.h) : X.Z s = 0 := by
  rw [Z, X.z_off s hs]; exact map_zero _

theorem Z_meas : AEStronglyMeasurable X.Z volume :=
  (zL D X.T_pos).continuous.comp_aestronglyMeasurable
    (continuous_subtype_val.comp_aestronglyMeasurable X.z_meas)

theorem σ_pos : 0 < X.σ := (Real.exp_pos _).trans_le X.σ_ge

theorem σ_le_one : X.σ ≤ 1 := X.σ_le.trans X.h_le

theorem norm_Z0 : ‖X.Z0‖ = ‖X.z0‖ := by rw [Z0, LinearIsometry.norm_map]; rfl

theorem Z0_le (ha : 0 < a) : ‖X.Z0‖ ≤ 2 := by
  have h1 := X.z0_sq
  have h2 : X.σ ^ (1 / 2 + 2 * a) ≤ 1 := Real.rpow_le_one X.σ_pos.le X.σ_le_one (by positivity)
  rw [norm_Z0]
  nlinarith [norm_nonneg X.z0]

/-- The bound of the gradient. -/
noncomputable def Gr (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal X.T * D.dissip (X.z s)

theorem Gr_meas : AEMeasurable X.Gr volume :=
  ((measurable_dissip D).comp_aemeasurable X.z_meas.aemeasurable).const_mul _

theorem Z_pair (s : ℝ) (n : ℕ) : ∫ y, inner ℝ (X.Z s y) (testSeq n y) = D.pair (X.z s) (D.ext (rtest X.T n)) :=
  lb_pair_zoom X.T_pos _ n

theorem Z0_pair (n : ℕ) : ∫ y, inner ℝ (X.Z0 y) (testSeq n y) = D.pair X.z0 (D.ext (rtest X.T n)) :=
  lb_pair_zoom X.T_pos _ n

theorem grad {R : ℝ} (hR : √X.T * R ≤ 1 / 2) : ∀ᵐ s, ∃ G : Fin 3 → L2Field,
    ∑ i, ‖G i‖ₑ ^ 2 ≤ X.Gr s ∧ ∀ (i : Fin 3) (ψ : E3 → E3), IsSmoothCompactVec ψ →
      tsupport ψ ⊆ Metric.ball 0 R →
      ∫ y, inner ℝ (G i y) (ψ y) = -∫ y, inner ℝ (X.Z s y) (partialDerivVec i ψ y) := by
  have h1 : ∀ᵐ s, X.Gr s < ⊤ := ae_lt_top' X.Gr_meas (X.z_grad.trans_lt ENNReal.one_lt_top).ne
  filter_upwards [h1] with s hs
  have h2 : D.dissip (X.z s) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h3
    rw [Gr, h3, ENNReal.mul_top (by simpa using X.T_pos)] at hs
    exact lt_irrefl _ hs
  obtain ⟨G, hG, hGe⟩ := exists_weakGrad h2
  refine ⟨fun i => √X.T • zL D X.T_pos (G i), ?_, fun i ψ hψ hs => lb_zL_grad X.T_pos hR _ hG i hψ hs⟩
  rw [Gr, hGe, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  have h4 : ‖zL D X.T_pos (G i)‖ₑ = ‖G i‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, LinearIsometry.norm_map]
  rw [enorm_smul, mul_pow, h4, Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt X.T_pos.le]

/-- The coefficient field is bounded on the time interval. -/
theorem V_bdd (hf : NiceRep D g f C₀) {s : ℝ} (hs : s ∈ Icc (Real.exp (-N)) 1) (y : E3) :
    ‖Vr F f X.b X.T s y‖ ≤ F.C * Real.exp (N / 2) + C₀ := by
  have hT1 : X.T ≤ 1 := X.T_le.trans (by norm_num)
  refine (Vr_tail F hf (Nat.cast_nonneg N) X.hb X.T_pos hT1 hs y).trans (add_le_add ?_ ?_)
  · refine div_le_self (mul_nonneg (C_nonneg F) (Real.exp_pos _).le) ?_
    linarith [norm_nonneg y]
  · exact mul_le_of_le_one_left (lb_C0_nonneg hf) (Real.sqrt_le_one.2 hT1)

end Resc

end NoFeller.Stp
