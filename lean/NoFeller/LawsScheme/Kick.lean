-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.PressMap
import Mathlib

@[expose] public section

/-!
# The transport term

For a smooth bounded advecting field `b` without divergence and a field `u` in `H` with weak gradient `g`
let `F = b·∇u`. Then `P_H F = F + ∇p` with the pressure `p` of `u ⊗ b`, and `P_H F` is orthogonal to `u`.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- An advecting field: components that are weights, and divergence zero. -/
structure Adv (D : Dom) (b : Fin 3 → E3 → ℝ) : Prop where
  wt : ∀ i, Wt D (b i)
  div : ∀ᵐ x ∂D.vol, ∑ i, fderiv ℝ (b i) x (ej i) = 0

section

variable {b : Fin 3 → E3 → ℝ} (hb : Adv D b)

/-- `b·∇u` from the gradient `g` of `u`. -/
noncomputable def adv (g : Fin 3 → D.L2) : D.L2 := ∑ i, mulB D E3 (hb.wt i).bd (g i)

/-- The tensor `u ⊗ b`. -/
noncomputable def tens (u : D.L2) : T2 D := WithLp.toLp 2 fun p => mulB D ℝ (hb.wt p.2).bd (cmp D p.1 u)

/-- The derivatives of the tensor `u ⊗ b`. -/
noncomputable def tensD (u : D.L2) (g : Fin 3 → D.L2) (k : Fin 3) : T2 D :=
  WithLp.toLp 2 fun p => mulB D ℝ (hb.wt p.2).bd (cmp D p.1 (g k)) + mulB D ℝ ((hb.wt p.2).bd' (ej k)) (cmp D p.1 u)

/-- The pressure of `u ⊗ b`. -/
noncomputable def prs (u : D.L2) : S2 D := pressD D (tens hb u)

/-- The derivatives of the pressure. -/
noncomputable def prsD (u : D.L2) (g : Fin 3 → D.L2) (k : Fin 3) : S2 D := pressD D (tensD hb u g k)

theorem prs_tder {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (k : Fin 3) :
    TDer (ej k) (prs hb u) (prsD hb u g k) := by
  refine tder_press fun p => ?_
  exact TDer.mulW ((tder_of_weakGrad hu k).comp (EuclideanSpace.proj p.1 : E3 →L[ℝ] ℝ)) (hb.wt p.2)

/-- The transport is antisymmetric. -/
theorem inner_adv {u v : D.L2} {g k : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hv : D.IsWeakGrad v k) :
    (inner ℝ (adv hb g) v : ℝ) = -∑ i, inner ℝ (mulB D E3 (hb.wt i).bd u) (k i) := by
  have h1 : ∀ i, (inner ℝ (mulB D E3 (hb.wt i).bd (g i)) v : ℝ) + inner ℝ (mulB D E3 ((hb.wt i).bd' (ej i)) u) v
      = -inner ℝ (mulB D E3 (hb.wt i).bd u) (k i) := fun i => by
    rw [← inner_add_left]
    exact ((tder_of_weakGrad hu i).mulW (hb.wt i)).parts (tder_of_weakGrad hv i)
  have h2 : ∑ i, (inner ℝ (mulB D E3 ((hb.wt i).bd' (ej i)) u) v : ℝ) = 0 := by
    simp only [inner_mulB]
    have hi : ∀ i, Integrable (fun x => fderiv ℝ (b i) x (ej i) * (inner ℝ (u x) (v x) : ℝ)) D.vol := fun i => by
      refine (L2.integrable_inner (mulB D E3 ((hb.wt i).bd' (ej i)) u) v).congr ?_
      filter_upwards [mulB_ae ((hb.wt i).bd' (ej i)) u] with x hx
      rw [hx, real_inner_smul_left]
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb.div] with x hx
    rw [← Finset.sum_mul, hx, zero_mul]; rfl
  rw [adv, sum_inner, ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_add_distrib, h2, add_zero]

/-- `b·∇u + ∇p` is in `H`. -/
theorem adv_add_grad_mem {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) :
    adv hb g + gradF (prsD hb u g) ∈ D.sol := by
  rw [D.mem_sol]
  rintro f (⟨ψ, hψ, hf⟩ | ⟨-, c, hc⟩)
  · have ht := isTest_gradient hψ
    have hf' : f = (ht.memLp 2).toLp (gradient ψ) := by
      apply Lp.ext
      filter_upwards [hf, (ht.memLp 2).coeFn_toLp] with x a b
      rw [a, b]
    have hg := test_weakGrad ht
    rw [← hf'] at hg
    rw [real_inner_comm, inner_add_left, inner_adv hb hu hg, inner_gradF (prs_tder hb hu) hg]
    -- the divergence of the gradient is the Laplacian
    have co : ∀ (i k : Fin 3) (x : E3), fderiv ℝ (gradient ψ) x (ej i) k = pd2 ψ k i x := by
      intro i k x
      have h1 : DifferentiableAt ℝ (gradient ψ) x := ht.smooth.differentiable (by simp) x
      have h2 := ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp x h1.hasFDerivAt).fderiv
      have h3 : ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ) ∘ gradient ψ) = fun z => fderiv ℝ ψ z (ej k) :=
        funext fun z => gradient_coord ψ z k
      rw [h3] at h2
      rw [pd2, h2]; rfl
    have e1 : (inner ℝ (prs hb u) (dv fun i => ((ht.fderiv_apply (ej i)).memLp 2).toLp _) : ℝ)
        = ∫ x, pressD D (tens hb u) x * lapS ψ x ∂D.vol := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have h1 : ∀ᵐ x ∂D.vol, ∀ i : Fin 3, cmp D i (((ht.fderiv_apply (ej i)).memLp 2).toLp _) x = pd2 ψ i i x := by
        refine ae_all_iff.2 fun i => ?_
        filter_upwards [cmp_ae i (((ht.fderiv_apply (ej i)).memLp 2).toLp _),
          ((ht.fderiv_apply (ej i)).memLp 2).coeFn_toLp] with x a b
        rw [a, b, co]
      have h2 := Lp.coeFn_finsetSum Finset.univ fun i => cmp D i (((ht.fderiv_apply (ej i)).memLp 2).toLp _)
      filter_upwards [h1, h2] with x a b
      rw [dv, b, Finset.sum_apply]
      simp only [a, lapS_eq_pd2]
      simp [prs, mul_comm]
    have e2 : ∀ i, (inner ℝ (mulB D E3 (hb.wt i).bd u) (((ht.fderiv_apply (ej i)).memLp 2).toLp _) : ℝ)
        = ∑ k, ∫ x, tens hb u (k, i) x * pd2 ψ k i x ∂D.vol := by
      intro i
      rw [inner_cmp_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [cmp_ae k (mulB D E3 (hb.wt i).bd u), mulB_ae (hb.wt i).bd u,
        cmp_ae k (((ht.fderiv_apply (ej i)).memLp 2).toLp _), ((ht.fderiv_apply (ej i)).memLp 2).coeFn_toLp,
        mulB_ae (hb.wt i).bd (cmp D k u), cmp_ae k u] with x a b c d e f
      rw [a, b, c, d, co]
      change _ = mulB D ℝ (hb.wt i).bd (cmp D k u) x * _
      rw [e, f]
      simp [mul_comm]
    rw [e1, pressD_eq _ hψ]
    simp only [e2]
    rw [Finset.sum_comm]
    ring
  · have hg := const_weakGrad hc
    rw [real_inner_comm, inner_add_left, inner_adv hb hu hg, inner_gradF (prs_tder hb hu) hg]
    simp [dv]

/-- **The projection of the transport term.** -/
theorem proj_adv {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) :
    D.sol.starProjection (adv hb g) = adv hb g + gradF (prsD hb u g) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (adv_add_grad_mem hb hu) fun w hw => ?_
  rw [sub_add_cancel_left, inner_neg_left, gradF_orth (prs_tder hb hu) hw, neg_zero]

/-- The projected transport term tested with a field that has a weak gradient. -/
theorem inner_proj_adv {u v : D.L2} {g k : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hv : D.IsWeakGrad v k) :
    (inner ℝ (D.sol.starProjection (adv hb g)) v : ℝ)
      = -∑ i, inner ℝ (mulB D E3 (hb.wt i).bd u) (k i) - inner ℝ (prs hb u) (dv k) := by
  rw [proj_adv hb hu, inner_add_left, inner_adv hb hu hv, inner_gradF (prs_tder hb hu) hv]
  ring

/-- The projected transport term is orthogonal to the field. -/
theorem inner_proj_adv_self {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hs : u ∈ D.sol) :
    (inner ℝ (D.sol.starProjection (adv hb g)) u : ℝ) = 0 := by
  have h1 : (inner ℝ (D.sol.starProjection (adv hb g)) u : ℝ) = inner ℝ (adv hb g) u := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hs]
  have h2 := inner_adv hb hu hu
  have h3 : ∑ i, (inner ℝ (mulB D E3 (hb.wt i).bd u) (g i) : ℝ) = inner ℝ (adv hb g) u := by
    rw [adv, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [mulB_symm, real_inner_comm]
  rw [h3] at h2
  rw [h1]; linarith

/-- The size of the transport term. -/
theorem norm_proj_adv_le {B : ℝ} (hB : ∀ i x, ‖b i x‖ ≤ B) (g : Fin 3 → D.L2) :
    ‖D.sol.starProjection (adv hb g)‖ ^ 2 ≤ 3 * B ^ 2 * gsq g := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have h1 : ‖D.sol.starProjection (adv hb g)‖ ≤ ‖adv hb g‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _)
  have h2 : ‖adv hb g‖ ≤ B * ∑ i, ‖g i‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mulB_le _ (hB i) _)
  have h3 : (∑ i, ‖g i‖) ^ 2 ≤ 3 * gsq g := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun i => ‖g i‖)
    simpa [gsq] using this
  calc _ ≤ (B * ∑ i, ‖g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = B ^ 2 * (∑ i, ‖g i‖) ^ 2 := by ring
    _ ≤ B ^ 2 * (3 * gsq g) := by gcongr
    _ = _ := by ring

end

/-! ### Weighted identities -/

/-- The gradient of `χ u`. -/
theorem mulW_weakGrad {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) {χ : E3 → ℝ} (h : Wt D χ) :
    D.IsWeakGrad (mulB D E3 h.bd u) fun i => mulB D E3 h.bd (g i) + mulB D E3 (h.bd' (ej i)) u :=
  weakGrad_of_tder fun i => (tder_of_weakGrad hu i).mulW h

/-- `∇χ·u` as a scalar function. -/
noncomputable def dotG {χ : E3 → ℝ} (h : Wt D χ) (u : D.L2) : S2 D := ∑ i, mulB D ℝ (h.bd' (ej i)) (cmp D i u)

theorem cmp_mulB (i : Fin 3) {χ : E3 → ℝ} (h : Bd χ) (u : D.L2) :
    cmp D i (mulB D E3 h u) = mulB D ℝ h (cmp D i u) := by
  apply Lp.ext
  filter_upwards [cmp_ae i (mulB D E3 h u), mulB_ae h u, mulB_ae h (cmp D i u), cmp_ae i u] with x a b c d
  rw [a, b, c, d]; rfl

theorem dotG_ae {χ : E3 → ℝ} (h : Wt D χ) (u : D.L2) : dotG h u =ᵐ[D.vol] fun x => fderiv ℝ χ x (u x) := by
  have h1 : ∀ᵐ x ∂D.vol, ∀ i : Fin 3, mulB D ℝ (h.bd' (ej i)) (cmp D i u) x = fderiv ℝ χ x (ej i) * u x i := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [mulB_ae (h.bd' (ej i)) (cmp D i u), cmp_ae i u] with x a b
    rw [a, b]; rfl
  have h2 := Lp.coeFn_finsetSum Finset.univ fun i => mulB D ℝ (h.bd' (ej i)) (cmp D i u)
  filter_upwards [h1, h2] with x a b
  rw [dotG, b, Finset.sum_apply, clm_eq_sum (fderiv ℝ χ x) (u x)]
  exact Finset.sum_congr rfl fun i _ => by rw [a, smul_eq_mul, mul_comm]

/-- The divergence of `χ u` for `u` in `H`. -/
theorem dv_mulW {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hs : u ∈ D.sol) {χ : E3 → ℝ}
    (h : Wt D χ) : dv (fun i => mulB D E3 h.bd (g i) + mulB D E3 (h.bd' (ej i)) u) = dotG h u := by
  have h1 := dv_eq_zero hs hu
  have h2 : ∑ i, mulB D ℝ h.bd (cmp D i (g i)) = 0 := by
    rw [← map_sum]
    change mulB D ℝ h.bd (dv g) = 0
    rw [h1, map_zero]
  simp only [dv, map_add, cmp_mulB, Finset.sum_add_distrib, h2, zero_add]
  rfl

section

variable {b : Fin 3 → E3 → ℝ} (hb : Adv D b)

/-- `∇χ·b` is bounded and continuous. -/
theorem bd_dot (hb : Adv D b) {χ : E3 → ℝ} (h : Wt D χ) : Bd fun x => ∑ i, b i x * fderiv ℝ χ x (ej i) := by
  have h1 : ∀ i, Bd fun x => b i x * fderiv ℝ χ x (ej i) := fun i => (hb.wt i).bd.mul (h.bd' (ej i))
  have h2 := ((h1 0).add (h1 1)).add (h1 2)
  simpa only [Fin.sum_univ_three] using h2

/-- **The local transport identity.** `-∫ χ u·P(b·∇u) = ∫ (|u|²/2) b·∇χ + ∫ p u·∇χ`. -/
theorem weighted_adv {u : D.L2} {g : Fin 3 → D.L2} (hu : D.IsWeakGrad u g) (hs : u ∈ D.sol) {χ : E3 → ℝ}
    (h : Wt D χ) : -(inner ℝ (D.sol.starProjection (adv hb g)) (mulB D E3 h.bd u) : ℝ)
      = inner ℝ u (mulB D E3 (bd_dot hb h) u) / 2 + inner ℝ (prs hb u) (dotG h u) := by
  rw [proj_adv hb hu, inner_add_left, inner_gradF (prs_tder hb hu) (mulW_weakGrad hu h), dv_mulW hu hs h]
  have h1 : ∀ i, 2 * (inner ℝ (mulB D E3 (hb.wt i).bd (g i)) (mulB D E3 h.bd u) : ℝ)
      = -inner ℝ u (mulB D E3 (((hb.wt i).mul h).bd' (ej i)) u) := fun i => by
    rw [← half_parts (tder_of_weakGrad hu i) ((hb.wt i).mul h), mulB_symm, mulB_mulB]
  have h2 : ∑ i, (inner ℝ u (mulB D E3 (((hb.wt i).mul h).bd' (ej i)) u) : ℝ)
      = inner ℝ u (mulB D E3 (bd_dot hb h) u) := by
    have e : ∀ {ψ : E3 → ℝ} (hψ : Bd ψ), (inner ℝ u (mulB D E3 hψ u) : ℝ) = ∫ x, ψ x * inner ℝ (u x) (u x) ∂D.vol :=
      fun hψ => by rw [← mulB_symm, inner_mulB]
    have hi : ∀ {ψ : E3 → ℝ} (hψ : Bd ψ), Integrable (fun x => ψ x * (inner ℝ (u x) (u x) : ℝ)) D.vol := fun hψ => by
      refine (L2.integrable_inner (mulB D E3 hψ u) u).congr ?_
      filter_upwards [mulB_ae hψ u] with x hx
      rw [hx, real_inner_smul_left]
    simp only [e]
    rw [← integral_finsetSum _ fun i _ => hi (((hb.wt i).mul h).bd' (ej i))]
    refine integral_congr_ae ?_
    filter_upwards [hb.div] with x hx
    rw [← Finset.sum_mul]
    congr 1
    have h3 : ∀ i, fderiv ℝ (fun x => b i x * χ x) x (ej i) = b i x * fderiv ℝ χ x (ej i) + χ x * fderiv ℝ (b i) x (ej i) := by
      intro i
      rw [fderiv_fun_mul ((hb.wt i).smooth.differentiable (by simp) x) (h.smooth.differentiable (by simp) x)]
      rfl
    simp only [h3]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, add_zero]
  have h4 : 2 * (inner ℝ (adv hb g) (mulB D E3 h.bd u) : ℝ) = -inner ℝ u (mulB D E3 (bd_dot hb h) u) := by
    rw [adv, sum_inner, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib, h2]
  linarith

end

/-! ### The mollified field as advecting field -/

/-- The advecting field `θ J u`, with `θ = 0` or `θ = 1` in the application. -/
theorem adv_bw (n : ℕ) {u : D.L2} (hu : u ∈ D.sol) (θ : ℝ) : Adv D fun i x => θ * bw D n u i x where
  wt i := by
    have h1 : Wt D fun _ => θ := ⟨contDiff_const, (Bd.const θ).bdd, ⟨0, fun x => by simp⟩, fun _ _ _ => rfl⟩
    exact h1.mul (wt_bw n u i)
  div := by
    obtain ⟨k, hk, hk2⟩ := exists_mollG n u
    have h1 := dv_eq_zero (mollL_mem n hu) hk
    have h2 : ∀ᵐ x ∂D.vol, ∀ i : Fin 3, cmp D i (k i) x = fderiv ℝ (D.mollRep (bump n) u) x (ej i) i := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [cmp_ae i (k i), hk2 i] with x a b
      rw [a, b]
    have h3 := Lp.coeFn_finsetSum Finset.univ fun i => cmp D i (k i)
    have h4 : ∀ᵐ x ∂D.vol, dv k x = 0 := by
      rw [h1]; exact Lp.coeFn_zero ℝ 2 D.vol
    filter_upwards [h2, h3, h4] with x a b c
    have e : ∀ i, fderiv ℝ (fun x => θ * bw D n u i x) x (ej i) = θ * cmp D i (k i) x := by
      intro i
      rw [a i, fderiv_const_mul ((wt_bw n u i).smooth.differentiable (by simp) x), ← fderiv_bw]
      rfl
    simp only [e]
    rw [← Finset.mul_sum]
    have h5 : ∑ i, cmp D i (k i) x = dv k x := by rw [dv, b, Finset.sum_apply]
    rw [h5, c, mul_zero]

end NoFeller.Sch
