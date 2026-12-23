-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Eigen
public import NoFeller.Defs.Suitable
public import NoFeller.Stopped.DomGrad
public import NoFeller.Stopped.PathEqCurve
public import NoFeller.Stopped.KeyBoundEnd

@[expose] public section

/-!
# The basis of eigenfunctions and the gradient

The three derivatives of a field are one vector of the Hilbert space `GradSp`. The gradients of the
eigenfunctions are orthogonal there, and the gradient of a field with finite dissipation is the sum of its series.
-/

namespace NoFeller.Rom

open MeasureTheory Set Filter NoFeller.Evt NoFeller.Stp
open scoped ENNReal NNReal Topology ContDiff

/-- An orthonormal basis of `H` on the mean-zero torus with smooth eigenfunctions of the Laplacian. -/
structure Basis {J : Set ℕ} (e : J → Dom.torusZero.H) (τ : J → testSpace Dom.torusZero) (μ : J → ℝ) : Prop where
  orth : Orthonormal ℝ e
  rep : ∀ i, qt (τ i) = e i
  eig : ∀ i, IsEig (μ i) (τ i)
  pos : ∀ i, 0 < μ i
  complete : (Submodule.span ℝ (range e))ᗮ = ⊥

/-- `∫ (u ⊗ u) : ∇φ`. -/
noncomputable def flux (u : Dom.torusZero.H) (φ : E3 → E3) : ℝ :=
  ∫ x, inner ℝ (u.1 x) (fderiv ℝ φ x (u.1 x)) ∂Dom.torusZero.vol

/-! ### Gradients as vectors -/

/-- Three square integrable fields. -/
abbrev GradSp (D : Dom) : Type := PiLp 2 fun _ : Fin 3 => D.L2

variable {D : Dom}

/-- Three fields as one vector. -/
noncomputable def gvec (g : Fin 3 → D.L2) : GradSp D := WithLp.toLp 2 g

/-- The gradient of a test. -/
noncomputable def gradT {φ : E3 → E3} (h : D.IsTest φ) : GradSp D := gvec fun j => tL (isTest_fderiv h (ej j))

theorem inner_gvec (g k : Fin 3 → D.L2) : (inner ℝ (gvec g) (gvec k) : ℝ) = ∑ j, inner ℝ (g j) (k j) :=
  PiLp.inner_apply _ _

theorem norm_gvec_sq (g : Fin 3 → D.L2) : ‖gvec g‖ ^ 2 = ∑ j, ‖g j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

theorem gvec_sub (g k : Fin 3 → D.L2) : gvec g - gvec k = gvec fun j => g j - k j := rfl

/-- The dissipation is the square of the norm of the gradient. -/
theorem dissip_gvec {w : D.H} {g : Fin 3 → D.L2} (h : D.IsWeakGrad w.1 g) : D.dissip w = ENNReal.ofReal (‖gvec g‖ ^ 2) := by
  rw [NoFeller.Stp.dissip_eq h, ← enorm_sq_piLp, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

theorem dissip_toReal {w : D.H} {g : Fin 3 → D.L2} (h : D.IsWeakGrad w.1 g) : (D.dissip w).toReal = ‖gvec g‖ ^ 2 := by
  rw [dissip_gvec h, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The gradient of a test is its weak gradient. -/
theorem weakGrad_test {φ : E3 → E3} (h : D.IsTest φ) : D.IsWeakGrad (tL h) fun j => tL (isTest_fderiv h (ej j)) := by
  rw [isWeakGrad_iff]
  intro ψ hψ i
  rw [inner_eq_integral _ _ (tL_ae (isTest_fderiv h (ej i))) (tL_ae hψ),
    inner_eq_integral _ _ (tL_ae h) (tL_ae (isTest_fderiv hψ (ej i)))]
  exact integral_inner_fderiv h hψ i

/-- A weak gradient against the gradient of a test. -/
theorem inner_gradT {w : D.L2} {g : Fin 3 → D.L2} (hg : D.IsWeakGrad w g) {φ : E3 → E3} (h : D.IsTest φ) :
    (inner ℝ (gvec g) (gradT h) : ℝ) = -∫ x, inner ℝ (w x) (lap3 φ x) ∂D.vol := by
  have h5 : ∫ x, (inner ℝ (w x) (lap3 φ x) : ℝ) ∂D.vol
      = ∑ i, ∫ x, inner ℝ (w x) (fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) ∂D.vol := by
    simp only [lap3, inner_sum]
    exact integral_finsetSum _ fun i _ =>
      integrable_inner_test w (isTest_fderiv (isTest_fderiv h _) _)
  rw [gradT, inner_gvec, h5, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_tL, hg _ (isTest_fderiv h (ej j)) j]

theorem inner_gradT_eig {w : D.H} {g : Fin 3 → D.L2} (hg : D.IsWeakGrad w.1 g) {μ : ℝ} {t : testSpace D} (ht : IsEig μ t) :
    (inner ℝ (gvec g) (gradT t.2.1) : ℝ) = μ * inner ℝ w (qt t) := by
  have h1 : ∀ x, lap3 t.1 x = (-μ) • t.1 x := ht
  rw [inner_gradT hg, ← pair_eq_qt, Dom.pair]
  simp only [h1, real_inner_smul_right, integral_const_mul]
  ring

/-! ### The series of a field -/

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}

theorem Basis.tL_eq (b : Basis e τ μ) (i : J) : tL (τ i).2.1 = (e i).1 := by
  rw [← b.rep i, qt_eig (by simp) (b.pos i).ne' (b.eig i)]

theorem Basis.weakGrad (b : Basis e τ μ) (i : J) :
    Dom.torusZero.IsWeakGrad (e i).1 fun j => tL (isTest_fderiv (τ i).2.1 (ej j)) := by
  rw [← b.tL_eq i]
  exact weakGrad_test _

/-- The gradients of the basis are orthogonal. -/
theorem Basis.inner_grad (b : Basis e τ μ) (i k : J) :
    (inner ℝ (gradT (τ i).2.1) (gradT (τ k).2.1) : ℝ) = μ k * inner ℝ (e i) (e k) := by
  rw [← b.rep k]
  exact inner_gradT_eig (b.weakGrad i) (b.eig k)

/-- The normalized gradients. -/
noncomputable def ngrad (τ : J → testSpace Dom.torusZero) (μ : J → ℝ) (i : J) : GradSp Dom.torusZero :=
  (√(μ i))⁻¹ • gradT (τ i).2.1

theorem Basis.ngrad_orth (b : Basis e τ μ) : Orthonormal ℝ (ngrad τ μ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i k
  have hi := Real.sqrt_pos.2 (b.pos i)
  rw [ngrad, ngrad, real_inner_smul_left, real_inner_smul_right, b.inner_grad, orthonormal_iff_ite.1 b.orth i k]
  split_ifs with h
  · subst h
    have h1 := Real.mul_self_sqrt (b.pos i).le
    field_simp
    nlinarith
  · simp

theorem Basis.smul_ngrad (b : Basis e τ μ) (c : ℝ) (i : J) :
    c • gradT (τ i).2.1 = (√(μ i) * c) • ngrad τ μ i := by
  have hi := Real.sqrt_pos.2 (b.pos i)
  rw [ngrad, smul_smul]
  congr 1
  field_simp

theorem Basis.inner_ngrad (b : Basis e τ μ) {w : Dom.torusZero.H} {g : Fin 3 → Dom.torusZero.L2}
    (hg : Dom.torusZero.IsWeakGrad w.1 g) (i : J) :
    (inner ℝ (ngrad τ μ i) (gvec g) : ℝ) = √(μ i) * inner ℝ (e i) w := by
  have hi := Real.sqrt_pos.2 (b.pos i)
  have h1 := Real.mul_self_sqrt (b.pos i).le
  rw [ngrad, real_inner_smul_left, real_inner_comm, inner_gradT_eig hg (b.eig i), b.rep, real_inner_comm w]
  field_simp
  rw [sq, h1]

theorem Basis.sq_coef (b : Basis e τ μ) (c : ℝ) (i : J) : (√(μ i) * c) ^ 2 = μ i * c ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (b.pos i).le]

/-- The norm of a partial sum of the gradients. -/
theorem Basis.norm_partial (b : Basis e τ μ) (c : J → ℝ) (F : Finset J) :
    ‖∑ i ∈ F, c i • gradT (τ i).2.1‖ ^ 2 = ∑ i ∈ F, μ i * c i ^ 2 := by
  simp only [b.smul_ngrad]
  rw [← real_inner_self_eq_norm_sq, b.ngrad_orth.inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.sq_coef]
  simp [sq]

/-- Bessel's inequality for the gradient. -/
theorem Basis.bessel (b : Basis e τ μ) {w : Dom.torusZero.H} {g : Fin 3 → Dom.torusZero.L2}
    (hg : Dom.torusZero.IsWeakGrad w.1 g) (F : Finset J) : ∑ i ∈ F, μ i * inner ℝ (e i) w ^ 2 ≤ ‖gvec g‖ ^ 2 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (b.ngrad_orth.sum_inner_products_le (gvec g) (s := F))
  rw [b.inner_ngrad hg, Real.norm_eq_abs, sq_abs, b.sq_coef]

/-- The series of a field in `H`. -/
theorem Basis.hasSum (b : Basis e τ μ) (w : Dom.torusZero.H) : HasSum (fun i => (inner ℝ (e i) w : ℝ) • e i) w := by
  have := completeSpace_H Dom.torusZero
  have h := (HilbertBasis.mkOfOrthogonalEqBot b.orth b.complete).hasSum_repr w
  simpa only [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot] using h

/-- If the weighted squares are summable then the gradients converge to a weak gradient. -/
theorem Basis.exists_grad (b : Basis e τ μ) (w : Dom.torusZero.H) (hs : Summable fun i => μ i * inner ℝ (e i) w ^ 2) :
    ∃ g, Dom.torusZero.IsWeakGrad w.1 g ∧ HasSum (fun i => (inner ℝ (e i) w : ℝ) • gradT (τ i).2.1) (gvec g) := by
  have h1 : Summable fun i => (inner ℝ (e i) w : ℝ) • gradT (τ i).2.1 := by
    have h2 := (b.ngrad_orth.orthogonalFamily.summable_iff_norm_sq_summable
      fun i => √(μ i) * inner ℝ (e i) w).2 (by
        refine hs.congr fun i => ?_
        rw [Real.norm_eq_abs, sq_abs, b.sq_coef])
    refine h2.congr fun i => ?_
    rw [b.smul_ngrad]
    rfl
  obtain ⟨G, hG⟩ := h1
  refine ⟨G.ofLp, ?_, hG⟩
  rw [isWeakGrad_iff]
  intro φ h j
  -- the component `j` of the series
  have h3 : HasSum (fun i => (inner ℝ (e i) w : ℝ) * inner ℝ (tL (isTest_fderiv (τ i).2.1 (ej j))) (tL h))
      (inner ℝ (G.ofLp j) (tL h) : ℝ) := by
    have hc : Continuous fun K : GradSp Dom.torusZero => (inner ℝ (K.ofLp j) (tL h) : ℝ) :=
      ((PiLp.continuous_apply 2 _ j).inner continuous_const)
    have h4 := hG.map (AddMonoidHom.mk' (fun K : GradSp Dom.torusZero => (inner ℝ (K.ofLp j) (tL h) : ℝ))
      fun a b => by simp only [PiLp.add_apply, inner_add_left]) hc
    refine h4.congr_fun fun i => ?_
    simp only [Function.comp_apply, AddMonoidHom.mk'_apply, PiLp.smul_apply, real_inner_smul_left]
    rfl
  have h5 : HasSum (fun i => (inner ℝ (e i) w : ℝ) * inner ℝ (e i).1 (tL (isTest_fderiv h (ej j))))
      (inner ℝ w.1 (tL (isTest_fderiv h (ej j))) : ℝ) := by
    have hc : Continuous fun v : Dom.torusZero.H => (inner ℝ v.1 (tL (isTest_fderiv h (ej j))) : ℝ) :=
      continuous_subtype_val.inner continuous_const
    have h4 := (b.hasSum w).map (AddMonoidHom.mk' (fun v : Dom.torusZero.H => (inner ℝ v.1 (tL (isTest_fderiv h (ej j))) : ℝ))
      fun a b => by simp only [Submodule.coe_add, inner_add_left]) hc
    refine h4.congr_fun fun i => ?_
    simp only [Function.comp_apply, AddMonoidHom.mk'_apply, Submodule.coe_smul, real_inner_smul_left]
  refine h3.unique ?_
  refine h5.neg.congr_fun fun i => ?_
  rw [(isWeakGrad_iff _ _).1 (b.weakGrad i) φ h j]
  ring

theorem Basis.summable (b : Basis e τ μ) {w : Dom.torusZero.H} {g : Fin 3 → Dom.torusZero.L2}
    (hg : Dom.torusZero.IsWeakGrad w.1 g) : Summable fun i => μ i * inner ℝ (e i) w ^ 2 :=
  summable_of_sum_le (fun i => mul_nonneg (b.pos i).le (sq_nonneg _)) (b.bessel hg)

/-- The series of the gradient. -/
theorem Basis.hasSum_grad (b : Basis e τ μ) {w : Dom.torusZero.H} {g : Fin 3 → Dom.torusZero.L2}
    (hg : Dom.torusZero.IsWeakGrad w.1 g) : HasSum (fun i => (inner ℝ (e i) w : ℝ) • gradT (τ i).2.1) (gvec g) := by
  obtain ⟨g', h1, h2⟩ := b.exists_grad w (b.summable hg)
  rwa [weakGrad_unique hg h1]

/-- Parseval's identity for the gradient. -/
theorem Basis.hasSum_sq (b : Basis e τ μ) {w : Dom.torusZero.H} {g : Fin 3 → Dom.torusZero.L2}
    (hg : Dom.torusZero.IsWeakGrad w.1 g) : HasSum (fun i => μ i * inner ℝ (e i) w ^ 2) (‖gvec g‖ ^ 2) := by
  have h1 : Tendsto (fun F : Finset J => ‖∑ i ∈ F, (inner ℝ (e i) w : ℝ) • gradT (τ i).2.1‖ ^ 2) atTop (𝓝 (‖gvec g‖ ^ 2)) :=
    ((b.hasSum_grad hg).norm).pow 2
  simp only [b.norm_partial] at h1
  exact h1

/-- The dissipation is the weighted sum of the squares of the coefficients. -/
theorem Basis.dissip_eq (b : Basis e τ μ) (w : Dom.torusZero.H) :
    Dom.torusZero.dissip w = ∑' i, ENNReal.ofReal (μ i * inner ℝ (e i) w ^ 2) := by
  have hnn : ∀ i, 0 ≤ μ i * inner ℝ (e i) w ^ 2 := fun i => mul_nonneg (b.pos i).le (sq_nonneg _)
  by_cases h : ∃ g, Dom.torusZero.IsWeakGrad w.1 g
  · obtain ⟨g, hg⟩ := h
    have h1 := b.hasSum_sq hg
    rw [dissip_gvec hg, ← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn h1.summable]
  · have h1 : Dom.torusZero.dissip w = ⊤ := by
      by_contra h2
      obtain ⟨g, hg, -⟩ := exists_weakGrad (lt_top_iff_ne_top.2 h2)
      exact h ⟨g, hg⟩
    rw [h1]
    by_contra h2
    have h3 : Summable fun i => μ i * inner ℝ (e i) w ^ 2 := by
      refine (ENNReal.summable_toReal (Ne.symm h2)).congr fun i => ?_
      rw [ENNReal.toReal_ofReal (hnn i)]
    obtain ⟨g, hg, -⟩ := b.exists_grad w h3
    exact h ⟨g, hg⟩

/-! ### The drift -/

theorem flux_integrable (u : D.H) {φ : E3 → E3} (h : D.IsTest φ) :
    Integrable (fun x => (inner ℝ (u.1 x) (fderiv ℝ φ x (u.1 x)) : ℝ)) D.vol :=
  integrable_inner_ae _ _ (Eventually.of_forall fun _ => rfl) (mulL2_ae ((path_isTest_fderiv h).memLp ⊤) u.1)

theorem Basis.drift_eq (b : Basis e τ μ) (u : Dom.torusZero.H) (i : J) :
    Dom.torusZero.drift u (τ i).1 = -μ i * inner ℝ (e i) u + flux u (τ i).1 := by
  have h1 : ∀ x, lap3 (τ i).1 x = (-μ i) • (τ i).1 x := b.eig i
  rw [Dom.drift, integral_add (integrable_inner_test _ (isTest_lap3 (τ i).2.1)) (flux_integrable u (τ i).2.1), flux,
    ← b.rep i, real_inner_comm u, ← pair_eq_qt, Dom.pair]
  simp only [h1, real_inner_smul_right, integral_const_mul]

end NoFeller.Rom
