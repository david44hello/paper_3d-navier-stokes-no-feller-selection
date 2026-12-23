-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.WeightFn
import Mathlib

@[expose] public section

/-!
# The weighted energy inequality at a fixed time
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

/-! ### Algebra of multiplications -/

theorem inner_mulB {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) (f g : L2Scalar) : inner ℝ (mulB b f) g = inner ℝ f (mulB b g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulB_ae hb f, mulB_ae hb g] with x h1 h2
  rw [h1, h2, inner_real_mul, inner_real_mul]; ring

theorem bdd_mul {b b' : Space3 → ℝ} {C C' : ℝ} (hb : IsBddMeas b C) (hb' : IsBddMeas b' C') : IsBddMeas (fun x => b x * b' x) (C * C') :=
  ⟨hb.measurable.mul hb'.measurable, fun x => by
    rw [abs_mul]; exact mul_le_mul (hb.bound x) (hb'.bound x) (abs_nonneg _) ((abs_nonneg _).trans (hb.bound x))⟩

theorem mulB_mulB {b b' : Space3 → ℝ} {C C' : ℝ} (hb : IsBddMeas b C) (hb' : IsBddMeas b' C') (f : L2Scalar) :
    mulB b (mulB b' f) = mulB (fun x => b x * b' x) f := by
  refine Lp.ext ?_
  filter_upwards [mulB_ae hb (mulB b' f), mulB_ae hb' f, mulB_ae (bdd_mul hb hb') f] with x h1 h2 h3
  rw [h1, h2, h3]; ring

theorem abs_inner_mulB_le {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) (f g : L2Scalar) : |inner ℝ (mulB b f) g| ≤ C * ‖f‖ * ‖g‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((mulB b).le_of_opNorm_le (norm_mulB_le hb) f) (norm_nonneg _))

/-- Integration by parts in `L²`. -/
theorem IsDS.inner_eq {l : Fin 3} {f f' g g' : L2Scalar} (hf : IsDS l f f') (hg : IsDS l g g') : inner ℝ f' g = -inner ℝ f g' := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← inner_hatL2, ← inner_hatL2, L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  have h3 : conj (derivSym l ξ) = -derivSym l ξ := by
    unfold derivSym; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]; ring
  rw [h3]; ring

/-- Data of the weighted energy inequality at a fixed time. -/
structure StatData (M : Space3 → ℝ) (u : Fin 3 → Space3 → ℝ) (z : Fin 3 → L2Scalar) (z₁ z₂ : Fin 3 → Fin 3 → L2Scalar) (B₀ B₁ B₂ Cu Cd : ℝ) : Prop where
  M_smooth : ContDiff ℝ ∞ M
  M_nonneg : ∀ x, 0 ≤ M x
  M_bdd : IsBddMeas M B₀
  M₁_bdd : ∀ k, IsBddMeas (partialDerivScalar k M) B₁
  M₂_bdd : ∀ k, IsBddMeas (partialDerivScalar k (partialDerivScalar k M)) B₂
  u_smooth : ∀ i, ContDiff ℝ ∞ (u i)
  u_bdd : ∀ i, IsBddMeas (u i) Cu
  u₁_bdd : ∀ i k, IsBddMeas (partialDerivScalar k (u i)) Cd
  u_div : ∀ x, ∑ k, partialDerivScalar k (u k) x = 0
  d₁ : ∀ i l, IsDS l (z i) (z₁ i l)
  d₂ : ∀ i l, IsDS l (z₁ i l) (z₂ i l)
  z_div : ∑ k, z₁ k k = 0

variable {M : Space3 → ℝ} {u : Fin 3 → Space3 → ℝ} {z : Fin 3 → L2Scalar} {z₁ z₂ : Fin 3 → Fin 3 → L2Scalar} {B₀ B₁ B₂ Cu Cd : ℝ}

theorem norm_mulB_apply {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) (f : L2Scalar) : ‖mulB b f‖ ≤ C * ‖f‖ :=
  (mulB b).le_of_opNorm_le (norm_mulB_le hb) f

theorem inner_mulB_nonneg {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) (h0 : ∀ x, 0 ≤ b x) (f : L2Scalar) : 0 ≤ inner ℝ (mulB b f) f := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mulB_ae hb f] with x hx
  rw [hx, inner_real_mul, Pi.zero_apply, mul_assoc]
  exact mul_nonneg (h0 x) (mul_self_nonneg _)

/-- The viscous term. -/
theorem StatData.viscous (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) (i l : Fin 3) : 2 * inner ℝ (mulB M (z i)) (z₂ i l) ≤ B₂ * ‖z i‖ ^ 2 := by
  have hMz := (h.d₁ i l).mulB h.M_smooth h.M_bdd (h.M₁_bdd l)
  have hM₁s : ContDiff ℝ ∞ (partialDerivScalar l M) := contDiff_pdS h.M_smooth l
  have hMlz := (h.d₁ i l).mulB hM₁s (h.M₁_bdd l) (h.M₂_bdd l)
  have e1 := hMz.inner_eq (h.d₂ i l)
  rw [inner_add_left] at e1
  have e2 := hMlz.inner_eq (h.d₁ i l)
  rw [inner_add_left] at e2
  have e3 : inner ℝ (mulB (partialDerivScalar l M) (z₁ i l)) (z i) = inner ℝ (mulB (partialDerivScalar l M) (z i)) (z₁ i l) := by
    rw [inner_mulB (h.M₁_bdd l), real_inner_comm]
  rw [e3] at e2
  have h3 := (abs_le.1 (abs_inner_mulB_le (h.M₂_bdd l) (z i) (z i))).2
  have h4 := inner_mulB_nonneg h.M_bdd h.M_nonneg (z₁ i l)
  rw [mul_assoc, ← sq] at h3
  linarith

theorem sum_mulB_zero {b : Fin 3 → Space3 → ℝ} {C : ℝ} (hb : ∀ k, IsBddMeas (b k) C) (h0 : ∀ x, ∑ k, b k x = 0) (f : L2Scalar) : ∑ k, mulB (b k) f = 0 := by
  refine Lp.ext ?_
  filter_upwards [ForcedHeat.coeFn_sum_scalar fun k => mulB (b k) f, eventually_all.2 fun k => mulB_ae (hb k) f, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x a b c
  rw [a, c, Pi.zero_apply]
  simp_rw [b]
  rw [← Finset.sum_mul, h0, zero_mul]

/-- The flux and its derivatives. -/
noncomputable def gS (u : Fin 3 → Space3 → ℝ) (z : Fin 3 → L2Scalar) (j k : Fin 3) : L2Scalar := mulB (u j) (z k) + mulB (u k) (z j)

/-- The derivative `∂_k g_{jk}`. -/
noncomputable def gkS (u : Fin 3 → Space3 → ℝ) (z : Fin 3 → L2Scalar) (z₁ : Fin 3 → Fin 3 → L2Scalar) (j k : Fin 3) : L2Scalar :=
  (mulB (u j) (z₁ k k) + mulB (partialDerivScalar k (u j)) (z k)) + (mulB (u k) (z₁ j k) + mulB (partialDerivScalar k (u k)) (z j))

theorem StatData.isDS_gS (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) (j k : Fin 3) : IsDS k (gS u z j k) (gkS u z z₁ j k) :=
  ((h.d₁ k k).mulB (h.u_smooth j) (h.u_bdd j) (h.u₁_bdd j k)).add ((h.d₁ j k).mulB (h.u_smooth k) (h.u_bdd k) (h.u₁_bdd k k))

/-- The pressure. -/
noncomputable def pS (u : Fin 3 → Space3 → ℝ) (z : Fin 3 → L2Scalar) : L2Scalar := ∑ j, ∑ k, mult (rieszSym j k) (gS u z j k)

theorem hatL2_sum_sum (F : Fin 3 → Fin 3 → L2Scalar) : hatL2 (∑ j, ∑ k, F j k) =ᵐ[volume] fun ξ => ∑ j, ∑ k, hatL2 (F j k) ξ := by
  filter_upwards [ForcedHeat.hatL2_sum_three fun j => ∑ k, F j k, eventually_all.2 fun j => ForcedHeat.hatL2_sum_three fun k => F j k] with ξ a b
  rw [a]; exact Finset.sum_congr rfl fun j _ => b j

theorem StatData.isDS_pS (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) (i : Fin 3) :
    IsDS i (pS u z) (∑ j, ∑ k, mult (rieszSym i j) (gkS u z z₁ j k)) := by
  unfold IsDS pS
  filter_upwards [hatL2_sum_sum fun j k => mult (rieszSym i j) (gkS u z z₁ j k), hatL2_sum_sum fun j k => mult (rieszSym j k) (gS u z j k),
    eventually_all.2 fun j => eventually_all.2 fun k => hatL2_mult (isSymbol_rieszSym i j) (gkS u z z₁ j k),
    eventually_all.2 fun j => eventually_all.2 fun k => hatL2_mult (isSymbol_rieszSym j k) (gS u z j k),
    eventually_all.2 fun j => eventually_all.2 fun k => h.isDS_gS j k] with ξ a b c d e
  rw [a, b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [c, d, e]
  unfold rieszSym derivSym
  push_cast; ring

theorem StatData.norm_pS_le (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) : ‖pS u z‖ ≤ 12 * Cu * ∑ i, ‖z i‖ := by
  have hCu : 0 ≤ Cu := (abs_nonneg _).trans ((h.u_bdd 0).bound 0)
  have h1 : ∀ j k, ‖mult (rieszSym j k) (gS u z j k)‖ ≤ 2 * (Cu * ‖z k‖ + Cu * ‖z j‖) := fun j k => by
    refine ((mult (rieszSym j k)).le_of_opNorm_le (norm_mult_le (isSymbol_rieszSym j k)) _).trans ?_
    have h2 : ‖gS u z j k‖ ≤ Cu * ‖z k‖ + Cu * ‖z j‖ := (norm_add_le _ _).trans (add_le_add (norm_mulB_apply (h.u_bdd j) _) (norm_mulB_apply (h.u_bdd k) _))
    have h3 := norm_nonneg (gS u z j k)
    nlinarith
  calc ‖pS u z‖ ≤ ∑ j, ∑ k, ‖mult (rieszSym j k) (gS u z j k)‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, 2 * (Cu * ‖z k‖ + Cu * ‖z j‖) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
    _ = _ := by simp only [Fin.sum_univ_three]; ring

/-- The pressure term. -/
theorem StatData.pressure (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) :
    |∑ i, inner ℝ (mulB M (z i)) (∑ j, ∑ k, mult (rieszSym i j) (gkS u z z₁ j k))| ≤ 36 * B₁ * Cu * ∑ i, ‖z i‖ ^ 2 := by
  have hCu : 0 ≤ Cu := (abs_nonneg _).trans ((h.u_bdd 0).bound 0)
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans ((h.M₁_bdd 0).bound 0)
  have h1 : ∀ i, inner ℝ (mulB M (z i)) (∑ j, ∑ k, mult (rieszSym i j) (gkS u z z₁ j k)) =
      -inner ℝ (mulB M (z₁ i i)) (pS u z) - inner ℝ (mulB (partialDerivScalar i M) (z i)) (pS u z) := fun i => by
    have h2 := ((h.d₁ i i).mulB h.M_smooth h.M_bdd (h.M₁_bdd i)).inner_eq (h.isDS_pS i)
    rw [inner_add_left] at h2; linarith
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sum_inner, ← map_sum, h.z_div, map_zero, inner_zero_left, neg_zero, zero_sub, abs_neg]
  have h3 : ∀ i, |inner ℝ (mulB (partialDerivScalar i M) (z i)) (pS u z)| ≤ B₁ * ‖z i‖ * ‖pS u z‖ := fun i => abs_inner_mulB_le (h.M₁_bdd i) _ _
  have h4 := h.norm_pS_le
  rw [Fin.sum_univ_three] at h4
  calc _ ≤ ∑ i, B₁ * ‖z i‖ * ‖pS u z‖ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h3 i)
    _ = B₁ * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) * ‖pS u z‖ := by rw [Fin.sum_univ_three]; ring
    _ ≤ B₁ * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) * (12 * Cu * (‖z 0‖ + ‖z 1‖ + ‖z 2‖)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 12 * B₁ * Cu * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) ^ 2 := by ring
    _ ≤ 12 * B₁ * Cu * (3 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 0‖ - ‖z 2‖), sq_nonneg (‖z 1‖ - ‖z 2‖)]
    _ = _ := by rw [Fin.sum_univ_three]; ring

/-- The transport term. -/
theorem StatData.transport (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) (i : Fin 3) :
    |2 * ∑ k, inner ℝ (mulB M (z i)) (mulB (u k) (z₁ i k))| ≤ 3 * B₁ * Cu * ‖z i‖ ^ 2 := by
  have hMu := fun k => bdd_mul h.M_bdd (h.u_bdd k)
  have hd : ∀ k, partialDerivScalar k (fun x => M x * u k x) = fun x => partialDerivScalar k M x * u k x + M x * partialDerivScalar k (u k) x := fun k => pdS_mul h.M_smooth (h.u_smooth k) k
  have h1b := fun k => bdd_mul (h.M₁_bdd k) (h.u_bdd k)
  have h2b := fun k => bdd_mul h.M_bdd (h.u₁_bdd k k)
  have hdb : ∀ k, IsBddMeas (partialDerivScalar k fun x => M x * u k x) (B₁ * Cu + B₀ * Cd) := fun k => by
    rw [hd]; exact ⟨(h1b k).measurable.add (h2b k).measurable, fun x => (abs_add_le _ _).trans (add_le_add ((h1b k).bound x) ((h2b k).bound x))⟩
  have h1 : ∀ k, 2 * inner ℝ (mulB M (z i)) (mulB (u k) (z₁ i k)) =
      -inner ℝ (mulB (fun x => partialDerivScalar k M x * u k x) (z i)) (z i) - inner ℝ (mulB M (mulB (partialDerivScalar k (u k)) (z i))) (z i) := fun k => by
    have h2 := ((h.d₁ i k).mulB (h.M_smooth.mul (h.u_smooth k)) (hMu k) (hdb k)).inner_eq (h.d₁ i k)
    rw [inner_add_left] at h2
    have h3 : mulB (partialDerivScalar k fun x => M x * u k x) (z i) = mulB (fun x => partialDerivScalar k M x * u k x) (z i) + mulB M (mulB (partialDerivScalar k (u k)) (z i)) := by
      rw [mulB_mulB h.M_bdd (h.u₁_bdd k k)]
      refine Lp.ext ?_
      filter_upwards [mulB_ae (hdb k) (z i), mulB_ae (h1b k) (z i), mulB_ae (h2b k) (z i),
        Lp.coeFn_add (mulB (fun x => partialDerivScalar k M x * u k x) (z i)) (mulB (fun x => M x * partialDerivScalar k (u k) x) (z i))] with x a b c d
      rw [a, d, Pi.add_apply, b, c, hd]; ring
    rw [h3, inner_add_left] at h2
    have h4 : inner ℝ (mulB (fun x => M x * u k x) (z₁ i k)) (z i) = inner ℝ (mulB M (z i)) (mulB (u k) (z₁ i k)) := by
      rw [← mulB_mulB h.M_bdd (h.u_bdd k), inner_mulB h.M_bdd, real_inner_comm]
    have h5 : inner ℝ (mulB (fun x => M x * u k x) (z i)) (z₁ i k) = inner ℝ (mulB M (z i)) (mulB (u k) (z₁ i k)) := by
      rw [inner_mulB (hMu k), ← mulB_mulB h.M_bdd (h.u_bdd k), ← inner_mulB h.M_bdd]
    rw [h4, h5] at h2; linarith
  rw [Finset.mul_sum]
  simp_rw [h1]
  have h6 : ∑ k, inner ℝ (mulB M (mulB (partialDerivScalar k (u k)) (z i))) (z i) = 0 := by
    rw [← sum_inner, ← map_sum, sum_mulB_zero (fun k => h.u₁_bdd k k) h.u_div, map_zero, inner_zero_left]
  rw [Finset.sum_sub_distrib, h6, sub_zero]
  have h7 : ∀ k, |-inner ℝ (mulB (fun x => partialDerivScalar k M x * u k x) (z i)) (z i)| ≤ B₁ * Cu * ‖z i‖ ^ 2 := fun k => by
    rw [abs_neg]; exact (abs_inner_mulB_le (h1b k) _ _).trans (le_of_eq (by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h7 k).trans (le_of_eq ?_))
  simp; ring

/-- The weighted energy inequality at a fixed time. -/
theorem StatData.energy (h : StatData M u z z₁ z₂ B₀ B₁ B₂ Cu Cd) :
    2 * ∑ i, inner ℝ (mulB M (z i)) (∑ l, z₂ i l - ∑ j, ∑ k, mult (leraySym i j) (gkS u z z₁ j k)) ≤
      -(2 * ∑ i, ∑ k, inner ℝ (mulB M (z i)) (mulB (partialDerivScalar k (u i)) (z k))) + (3 * B₂ + 75 * B₁ * Cu) * ∑ i, ‖z i‖ ^ 2 := by
  -- the projection is the identity minus the pressure gradient
  have hler : ∀ i, ∑ j, ∑ k, mult (leraySym i j) (gkS u z z₁ j k) = ∑ k, gkS u z z₁ i k + ∑ j, ∑ k, mult (rieszSym i j) (gkS u z z₁ j k) := fun i => by
    refine hatL2_injective (Lp.ext ?_)
    filter_upwards [hatL2_sum_sum fun j k => mult (leraySym i j) (gkS u z z₁ j k), hatL2_sum_sum fun j k => mult (rieszSym i j) (gkS u z z₁ j k),
      hatL2_add_ae (∑ k, gkS u z z₁ i k) (∑ j, ∑ k, mult (rieszSym i j) (gkS u z z₁ j k)), ForcedHeat.hatL2_sum_three fun k => gkS u z z₁ i k,
      eventually_all.2 fun j => eventually_all.2 fun k => hatL2_mult (isSymbol_leraySym i j) (gkS u z z₁ j k),
      eventually_all.2 fun j => eventually_all.2 fun k => hatL2_mult (isSymbol_rieszSym i j) (gkS u z z₁ j k)] with ξ a b c d e f
    rw [a, c, d, b]
    simp_rw [e, f, ForcedHeat.leraySym_eq, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp
  have hgk : ∀ i, inner ℝ (mulB M (z i)) (∑ k, gkS u z z₁ i k) =
      ∑ k, inner ℝ (mulB M (z i)) (mulB (partialDerivScalar k (u i)) (z k)) + ∑ k, inner ℝ (mulB M (z i)) (mulB (u k) (z₁ i k)) := fun i => by
    have h1 : ∑ k, gkS u z z₁ i k = ∑ k, mulB (partialDerivScalar k (u i)) (z k) + ∑ k, mulB (u k) (z₁ i k) := by
      have a1 : ∑ k, mulB (u i) (z₁ k k) = 0 := by rw [← map_sum, h.z_div, map_zero]
      have a2 := sum_mulB_zero (fun k => h.u₁_bdd k k) h.u_div (z i)
      calc ∑ k, gkS u z z₁ i k = (∑ k, mulB (u i) (z₁ k k) + ∑ k, mulB (partialDerivScalar k (u i)) (z k)) + (∑ k, mulB (u k) (z₁ i k) + ∑ k, mulB (partialDerivScalar k (u k)) (z i)) := by
            unfold gkS; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = _ := by rw [a1, a2, zero_add, add_zero]
    rw [h1, inner_add_right, inner_sum, inner_sum]
  have hexp : ∀ i, inner ℝ (mulB M (z i)) (∑ l, z₂ i l - ∑ j, ∑ k, mult (leraySym i j) (gkS u z z₁ j k)) =
      ∑ l, inner ℝ (mulB M (z i)) (z₂ i l) - (∑ k, inner ℝ (mulB M (z i)) (mulB (partialDerivScalar k (u i)) (z k)) + ∑ k, inner ℝ (mulB M (z i)) (mulB (u k) (z₁ i k)))
        - inner ℝ (mulB M (z i)) (∑ j, ∑ k, mult (rieszSym i j) (gkS u z z₁ j k)) := fun i => by
    rw [inner_sub_right, hler, inner_add_right, hgk, inner_sum]; ring
  simp_rw [hexp]
  have t1 : ∀ i, 2 * ∑ l, inner ℝ (mulB M (z i)) (z₂ i l) ≤ 3 * B₂ * ‖z i‖ ^ 2 := fun i => by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ => h.viscous i l).trans (le_of_eq ?_); simp; ring
  have t2 := fun i => (abs_le.1 (h.transport i)).1
  have t3 := (abs_le.1 h.pressure).1
  have s1 := Finset.sum_le_sum fun (i : Fin 3) (_ : i ∈ Finset.univ) => t1 i
  have s2 := Finset.sum_le_sum fun (i : Fin 3) (_ : i ∈ Finset.univ) => t2 i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at s1 s2 ⊢
  linarith

end NoFeller.Spectral
