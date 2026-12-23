-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.MollCalc
import Mathlib

@[expose] public section

/-!
# The pressure of a tensor with a gradient, and divergence-free fields

The pressure operator commutes with translations (uniqueness of the pressure), so the pressure of a tensor
with derivatives in `L²` has its gradient in `L²`. This gradient is orthogonal to `H`.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-! ### Components -/

/-- The component `i` of a field. -/
noncomputable def cmp (D : Dom) (i : Fin 3) : D.L2 →L[ℝ] S2 D :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).compLpL 2 D.vol

theorem cmp_ae (i : Fin 3) (u : D.L2) : cmp D i u =ᵐ[D.vol] fun x => u x i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).coeFn_compLpL u

/-- The field `q e_i`. -/
noncomputable def emb (D : Dom) (i : Fin 3) : S2 D →L[ℝ] D.L2 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (ej i)).compLpL 2 D.vol

theorem emb_ae (i : Fin 3) (q : S2 D) : emb D i q =ᵐ[D.vol] fun x => q x • ej i :=
  (ContinuousLinearMap.toSpanSingleton ℝ (ej i)).coeFn_compLpL q

theorem inner_emb (i : Fin 3) (q : S2 D) (v : D.L2) : (inner ℝ (emb D i q) v : ℝ) = inner ℝ q (cmp D i v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [emb_ae i q, cmp_ae i v] with x a b
  rw [a, b, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

theorem inner_cmp_sum (u v : D.L2) : (inner ℝ u v : ℝ) = ∑ i, inner ℝ (cmp D i u) (cmp D i v) := by
  have h : ∀ i, (inner ℝ (cmp D i u) (cmp D i v) : ℝ) = ∫ x, u x i * v x i ∂D.vol := fun i => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cmp_ae i u, cmp_ae i v] with x a b
    rw [a, b]; simp [mul_comm]
  have hi : ∀ i, Integrable (fun x => u x i * v x i) D.vol := fun i => by
    refine (L2.integrable_inner (cmp D i u) (cmp D i v)).congr ?_
    filter_upwards [cmp_ae i u, cmp_ae i v] with x a b
    rw [a, b]; simp [mul_comm]
  simp only [h]
  rw [← integral_finsetSum _ fun i _ => hi i, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem norm_cmp_le (i : Fin 3) (u : D.L2) : ‖cmp D i u‖ ≤ ‖u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cmp_ae i u] with x a
  rw [a]; exact PiLp.norm_apply_le _ i

/-! ### Translation of a pressure -/

theorem integral_trS (y : E3) (f : S2 D) {ψ : E3 → ℝ} (hψ : D.Per ψ) :
    ∫ x, trG D ℝ y f x * ψ x ∂D.vol = ∫ x, f x * ψ (x - y) ∂D.vol := by
  rw [← D.integral_tr y f (K := fun x v => v * ψ x) (fun hD k x => by funext v; simp only [hψ hD k x])]
  refine integral_congr_ae ?_
  filter_upwards [trG_ae y f] with x hx
  rw [hx]

/-- Translation of a tensor. -/
noncomputable def trT2 (y : E3) (T : T2 D) : T2 D := WithLp.toLp 2 fun p => trG D ℝ y (T p)

theorem pd2_translate (φ : E3 → ℝ) (y : E3) (i k : Fin 3) (x : E3) :
    pd2 (fun z => φ (z - y)) i k x = pd2 φ i k (x - y) := by
  simp only [pd2, fderiv_translate]
  rw [fderiv_translate (fun z => fderiv ℝ φ z (ej i))]

theorem pressD_tr (y : E3) (T : T2 D) : pressD D (trT2 y T) = trG D ℝ y (pressD D T) := by
  apply Lp.ext
  refine press_unique (Lp.memLp _) (Lp.memLp _) (fun φ hφ => ?_) fun hD => ?_
  · rw [pressD_eq _ hφ, integral_trS y _ (isTest_lapS hφ).toPer]
    have h1 := pressD_eq T (hφ.sub y)
    simp only [lapS_translate, pd2_translate] at h1
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    exact integral_trS y (T (i, k)) (isTest_pd2 hφ i k).toPer
  · rw [pressD_mean hD]
    have h1 := integral_trS y (pressD D T) (ψ := fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at h1
    rw [h1, pressD_mean hD]

/-- The pressure of a tensor with derivatives in `L²`. -/
theorem tder_press {v : E3} {T T' : T2 D} (h : ∀ p, TDer v (T p) (T' p)) :
    TDer v (pressD D T) (pressD D T') := by
  have h1 : HasDerivAt (fun s : ℝ => fun p => trG D ℝ (s • v) (T p)) (fun p => T' p) 0 :=
    hasDerivAt_pi.2 h
  have h2 := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 × Fin 3 => S2 D).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) h1
  have h3 := ((pressD D).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (pressD_tr (s • v) T).symm

/-! ### Divergence -/

/-- The divergence, from the weak gradient. -/
noncomputable def dv (k : Fin 3 → D.L2) : S2 D := ∑ i, cmp D i (k i)

/-- A field in `H` has divergence zero. -/
theorem dv_eq_zero {v : D.L2} {k : Fin 3 → D.L2} (hv : v ∈ D.sol) (h : D.IsWeakGrad v k) : dv k = 0 := by
  have key : ∀ ψ : E3 → ℝ, D.IsTest ψ → ∫ x, dv k x * ψ x ∂D.vol = 0 := by
    intro ψ hψ
    have e0 : ∫ x, dv k x * ψ x ∂D.vol = inner ℝ (dv k) ((hψ.memLp 2).toLp ψ) := (inner_S2 _ _).symm
    have ht : ∀ i : Fin 3, D.IsTest fun x => ψ x • ej i := fun i => hψ.smul ⟨contDiff_const, fun _ _ _ => rfl⟩
    have e1 : ∀ i, (inner ℝ (cmp D i (k i)) ((hψ.memLp 2).toLp ψ) : ℝ)
        = -∫ x, v x i * fderiv ℝ ψ x (ej i) ∂D.vol := by
      intro i
      have h1 := h _ (ht i) i
      have h2 : ∀ x, fderiv ℝ (fun x => ψ x • ej i) x (ej i) = fderiv ℝ ψ x (ej i) • ej i := fun x => by
        rw [fderiv_smul_const (hψ.smooth.differentiable (by simp) x)]; rfl
      simp only [h2, inner_smul_right, EuclideanSpace.inner_single_right] at h1
      rw [inner_S2]
      have e2 : ∫ x, cmp D i (k i) x * ψ x ∂D.vol = ∫ x, ψ x * (1 * (starRingEnd ℝ) (k i x i)) ∂D.vol := by
        refine integral_congr_ae ?_
        filter_upwards [cmp_ae i (k i)] with x hx
        rw [hx]; simp [mul_comm]
      rw [e2, h1]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
    have hg : ((isTest_gradient hψ).memLp 2).toLp (gradient ψ) ∈ D.gradients :=
      Or.inl ⟨ψ, hψ, ((isTest_gradient hψ).memLp 2).coeFn_toLp⟩
    have h3 := (D.mem_sol v).1 hv _ hg
    rw [real_inner_comm, inner_test _ (isTest_gradient hψ)] at h3
    have hi : ∀ i, Integrable (fun x => v x i * fderiv ℝ ψ x (ej i)) D.vol := fun i => by
      refine (MemLp.integrable_mul (p := 2) (q := 2) (Lp.memLp (cmp D i v)) ((hψ.fderiv_apply (ej i)).memLp 2)).congr ?_
      filter_upwards [cmp_ae i v] with x hx
      simp only [Pi.mul_apply, hx]
    rw [e0, dv, sum_inner]
    simp only [e1]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hi i, neg_eq_zero, ← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, gradient_coord]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hloc : LocallyIntegrable (dv k) D.vol := by
    intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    haveI : IsFiniteMeasure (D.vol.restrict (Metric.ball x 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (vol_le D _).trans_lt Metric.isBounded_ball.measure_lt_top⟩
    exact ((Lp.memLp (dv k)).restrict _).integrable one_le_two
  apply Lp.ext
  filter_upwards [ae_zero_real D hloc key, Lp.coeFn_zero ℝ 2 D.vol] with x a b
  rw [a, b]; rfl

/-! ### The gradient of a scalar function -/

/-- The field with components `q_i`. -/
noncomputable def gradF (q : Fin 3 → S2 D) : D.L2 := ∑ i, emb D i (q i)

/-- `⟨∇P, v⟩ = -⟨P, div v⟩`. -/
theorem inner_gradF {P : S2 D} {q : Fin 3 → S2 D} (hq : ∀ i, TDer (ej i) P (q i)) {v : D.L2} {k : Fin 3 → D.L2}
    (hv : D.IsWeakGrad v k) : (inner ℝ (gradF q) v : ℝ) = -inner ℝ P (dv k) := by
  rw [gradF, sum_inner, dv, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_emb]
  exact (hq i).parts ((tder_of_weakGrad hv i).comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ))

/-- A gradient in `L²` is orthogonal to `H`. -/
theorem gradF_orth {P : S2 D} {q : Fin 3 → S2 D} (hq : ∀ i, TDer (ej i) P (q i)) {w : D.L2} (hw : w ∈ D.sol) :
    (inner ℝ (gradF q) w : ℝ) = 0 := by
  have h1 : ∀ n, (inner ℝ (gradF q) (mollL D n w) : ℝ) = 0 := fun n => by
    obtain ⟨k, hk, -⟩ := exists_mollG n w
    rw [inner_gradF hq hk, dv_eq_zero (mollL_mem n hw) hk, inner_zero_right, neg_zero]
  have h2 : Tendsto (fun n => (inner ℝ (gradF q) (mollL D n w) : ℝ)) atTop (𝓝 (inner ℝ (gradF q) w)) :=
    ((continuous_const.inner continuous_id).tendsto w).comp (tendsto_mollL w)
  simp only [h1] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

/-! ### Weak gradients of tests and of constants -/

theorem test_weakGrad {φ : E3 → E3} (h : D.IsTest φ) :
    D.IsWeakGrad ((h.memLp 2).toLp φ) fun i => ((h.fderiv_apply (ej i)).memLp 2).toLp _ := by
  intro ψ hψ i
  have h1 := integral_parts hψ h.per (ej i)
  have e1 : ∫ x, inner ℝ (((h.fderiv_apply (ej i)).memLp 2).toLp _ x) (ψ x) ∂D.vol
      = ∫ x, inner ℝ (ψ x) (fderiv ℝ φ x (ej i)) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [((h.fderiv_apply (ej i)).memLp 2).coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  have e2 : ∫ x, inner ℝ ((h.memLp 2).toLp φ x) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol
      = ∫ x, inner ℝ (fderiv ℝ ψ x (ej i)) (φ x) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [(h.memLp 2).coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  rw [e1, e2, h1]

theorem const_weakGrad {f : D.L2} {c : E3} (h : f =ᵐ[D.vol] fun _ => c) : D.IsWeakGrad f 0 := by
  refine weakGrad_of_tder fun i => ?_
  refine (hasDerivAt_const (0 : ℝ) f).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  apply Lp.ext
  have h2 := (D.measurePreserving_shift (s • ej i)).quasiMeasurePreserving.ae h
  filter_upwards [trG_ae (s • ej i) f, h2, h] with x a b d
  rw [a, b, d]

end NoFeller.Sch
