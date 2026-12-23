-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Kick
public import NoFeller.Laws.Approx
import Mathlib

@[expose] public section

/-!
# One step of the scheme

The state is a field `z` in `H`. The velocity is `u = (1 - τΔ)⁻¹ z`, the advecting velocity is the mollified
`u`, set to zero when `|u| > m`, and the next state is `u - τ P(b·∇u) + ∑ y_j J G_j(u)`.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {ι : Type}

/-- The parameters of the scheme: level of the mollifier, cut-off, noise directions, time step. -/
structure Par (ι : Type) where
  /-- level of the mollifier -/
  n : ℕ
  /-- cut-off for the norm of the velocity -/
  m : ℝ
  hm : 0 ≤ m
  /-- noise directions -/
  F : Finset ι
  /-- time step -/
  τ : ℝ≥0
  hτ : 0 < τ

theorem Par.pos (q : Par ι) : 0 < (q.τ : ℝ) := NNReal.coe_pos.2 q.hτ

/-- The mollifier on `H`. -/
noncomputable def mollH (D : Dom) (n : ℕ) : D.H →L[ℝ] D.H :=
  ((mollL D n) ∘L D.sol.subtypeL).codRestrict D.sol fun u => mollL_mem n u.2

theorem mollH_val (n : ℕ) (u : D.H) : (mollH D n u).1 = mollL D n u.1 := rfl

theorem norm_mollH_le (n : ℕ) (u : D.H) : ‖mollH D n u‖ ≤ ‖u‖ := norm_mollL_le n u.1

/-- The constant of the sup bound for the mollified field. -/
noncomputable def cR (D : Dom) (n : ℕ) : ℝ := (exists_rep_sup D n).choose

theorem cR_nonneg (D : Dom) (n : ℕ) : 0 ≤ cR D n := (exists_rep_sup D n).choose_spec.1

theorem cR_spec (n : ℕ) (u : D.L2) (x : E3) : ‖D.mollRep (bump n) u x‖ ≤ cR D n * ‖u‖ ∧
    ‖fderiv ℝ (D.mollRep (bump n) u) x‖ ≤ cR D n * ‖u‖ := (exists_rep_sup D n).choose_spec.2 u x

open Classical in
/-- The cut-off factor. -/
noncomputable def cut (m : ℝ) (u : D.H) : ℝ := if ‖u‖ ≤ m then 1 else 0

theorem cut_cases (m : ℝ) (u : D.H) : (‖u‖ ≤ m ∧ cut m u = 1) ∨ (m < ‖u‖ ∧ cut m u = 0) := by
  by_cases h : ‖u‖ ≤ m
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨not_le.1 h, if_neg h⟩

/-- The components of the advecting velocity. -/
noncomputable def adB (q : Par ι) (u : D.H) (i : Fin 3) (x : E3) : ℝ := cut q.m u * bw D q.n u.1 i x

theorem adB_adv (q : Par ι) (u : D.H) : Adv D (adB q u) := adv_bw q.n u.2 _

theorem adB_le (q : Par ι) (u : D.H) (i : Fin 3) (x : E3) : ‖adB q u i x‖ ≤ cR D q.n * q.m := by
  have h0 := mul_nonneg (cR_nonneg D q.n) q.hm
  rcases cut_cases q.m u with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [adB, h2, one_mul]
    exact ((bw_bounds (cR_spec q.n) u.1 i x).1).trans (mul_le_mul_of_nonneg_left h1 (cR_nonneg D q.n))
  · rw [adB, h2, zero_mul, norm_zero]; exact h0

/-- The advecting velocity in `H`. -/
noncomputable def adH (q : Par ι) (u : D.H) : D.H := cut q.m u • mollH D q.n u

theorem adH_ae (q : Par ι) (u : D.H) : ∀ᵐ x ∂D.vol, ∀ i, (adH q u).1 x i = adB q u i x := by
  have h1 : (adH q u).1 = cut q.m u • mollL D q.n u.1 := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul (cut q.m u) (mollL D q.n u.1), mollL_ae q.n u.1] with x a b i
  rw [a, Pi.smul_apply, b, PiLp.smul_apply, smul_eq_mul]; rfl

theorem norm_adH_le (q : Par ι) (u : D.H) : ‖adH q u‖ ≤ ‖u‖ := by
  rcases cut_cases q.m u with ⟨-, h2⟩ | ⟨-, h2⟩
  · rw [adH, h2, one_smul]; exact norm_mollH_le _ _
  · rw [adH, h2, zero_smul, norm_zero]; exact norm_nonneg _

/-- The pressure of the flux `u ⊗ b`. -/
noncomputable def pr (q : Par ι) (u : D.H) : S2 D := prs (adB_adv q u) u.1

/-- The velocity of the state `z`. -/
noncomputable def vel (q : Par ι) : D.H →L[ℝ] D.H := ResH D q.pos

/-- The gradient of the velocity of the state `z`. -/
noncomputable def gr (q : Par ι) (z : D.H) (i : Fin 3) : D.L2 := ResG D q.τ i z.1

theorem gr_weakGrad (q : Par ι) (z : D.H) : D.IsWeakGrad (vel q z).1 (gr q z) := res_weakGrad _ _

/-- The dissipation of the velocity of the state `z`. -/
noncomputable def ds (q : Par ι) (z : D.H) : ℝ := gsq (gr q z)

theorem ds_nonneg (q : Par ι) (z : D.H) : 0 ≤ ds q z := gsq_nonneg _

/-- The projected transport term at the state `z`. -/
noncomputable def kick (q : Par ι) (z : D.H) : D.H :=
  ⟨D.sol.starProjection (adv (adB_adv q (vel q z)) (gr q z)), Submodule.starProjection_apply_mem _ _⟩

/-- The noise at the state `z` for the increments `y`. -/
noncomputable def jmp (Φ : Diffusion D ι) (q : Par ι) (z : D.H) (y : ι → ℝ) : D.H :=
  ∑ j ∈ q.F, y j • mollH D q.n (Φ.G (vel q z) j)

/-- The next state. -/
noncomputable def nxt (Φ : Diffusion D ι) (q : Par ι) (z : D.H) (y : ι → ℝ) : D.H :=
  vel q z + jmp Φ q z y - (q.τ : ℝ) • kick q z

/-- The constant in the bound for the transport term. -/
noncomputable def cK (D : Dom) (q : Par ι) : ℝ := 3 * (cR D q.n * q.m) ^ 2

theorem cK_nonneg (D : Dom) (q : Par ι) : 0 ≤ cK D q := by unfold cK; positivity

theorem norm_kick_le (q : Par ι) (z : D.H) : ‖kick q z‖ ^ 2 ≤ cK D q * ds q z :=
  norm_proj_adv_le (adB_adv q (vel q z)) (adB_le q (vel q z)) (gr q z)

theorem inner_kick_vel (q : Par ι) (z : D.H) : (inner ℝ (kick q z) (vel q z) : ℝ) = 0 :=
  inner_proj_adv_self (adB_adv q (vel q z)) (gr_weakGrad q z) (vel q z).2

/-! ### The functionals of the interface -/

theorem pair_eq (u : D.H) {φ : E3 → E3} (h : D.IsTest φ) :
    D.pair u φ = inner ℝ u.1 ((h.memLp 2).toLp φ) := (inner_test u.1 h).symm

theorem inner_mulB_eq {χ : E3 → ℝ} (h : Bd χ) (u v : D.L2) :
    ∫ x, χ x * inner ℝ (u x) (v x) ∂D.vol = inner ℝ (mulB D E3 h u) v := (inner_mulB h u v).symm

theorem energyOn_eq {χ : E3 → ℝ} (h : Bd χ) (u : D.H) :
    D.energyOn χ u = (inner ℝ (mulB D E3 h u.1) u.1 : ℝ) / 2 := by
  rw [inner_mulB, Dom.energyOn, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_self_eq_norm_sq]; ring)

theorem dissipOn_eq {χ : E3 → ℝ} (h : Bd χ) {u : D.H} {g : Fin 3 → D.L2} (hg : D.IsWeakGrad u.1 g) :
    D.dissipOn χ u = ∑ i, inner ℝ (mulB D E3 h (g i)) (g i) := by
  have hi : ∀ i, Integrable (fun x => χ x * (inner ℝ (g i x) (g i x) : ℝ)) D.vol := fun i => by
    refine (L2.integrable_inner (mulB D E3 h (g i)) (g i)).congr ?_
    filter_upwards [mulB_ae h (g i)] with x hx
    rw [hx, real_inner_smul_left]
  simp only [inner_mulB]
  rw [← integral_finsetSum _ fun i _ => hi i, Dom.dissipOn, Dom.wgrad_eq hg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.mul_sum, real_inner_self_eq_norm_sq]

theorem dissip_gsq {u : D.H} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u.1 g) :
    D.dissip u = ENNReal.ofReal (gsq g) := by
  rw [dissip_eq h, gsq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### Bounded weights of the interface -/

theorem fderiv_norm_of_bdd {χ : E3 → ℝ} (h : D.IsBddWeight χ) : ∃ C, ∀ x, ‖fderiv ℝ χ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded 1
  exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_one]; exact hC x⟩

theorem wt_of_bdd {χ : E3 → ℝ} (h : D.IsBddWeight χ) : Wt D χ where
  smooth := h.smooth.of_le (by simp)
  bdd := by
    obtain ⟨C, hC⟩ := h.bounded 0
    exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hC x⟩
  bdd' := fderiv_norm_of_bdd h
  per := h.periodic

theorem wt_fderiv_of_bdd {χ : E3 → ℝ} (h : D.IsBddWeight χ) (v : E3) : Wt D fun x => fderiv ℝ χ x v where
  smooth := ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp)
  bdd := ((wt_of_bdd h).bd' v).bdd
  bdd' := by
    obtain ⟨C, hC⟩ := h.bounded 2
    refine ⟨C * ‖v‖, fun x => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg ((norm_nonneg _).trans (hC 0)) (norm_nonneg _)) fun w => ?_⟩
    have h1 : DifferentiableAt ℝ (fderiv ℝ χ) x :=
      (h.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
    have h2 : fderiv ℝ (fun x => fderiv ℝ χ x v) x w = fderiv ℝ (fderiv ℝ χ) x w v := by
      rw [fderiv_clm_apply h1 (differentiableAt_const v)]
      simp
    rw [h2]
    have h3 : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C := by
      have := hC x
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ χ) x w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ χ) x‖ * ‖w‖) * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖w‖) * ‖v‖ := by gcongr
      _ = _ := by ring
  per := fun hD k x => by
    have := (Dom.Per.fderiv (D := D) h.periodic) hD k x
    simp only [this]

theorem bd_lapS {χ : E3 → ℝ} (h : D.IsBddWeight χ) : Bd (lapS χ) := by
  have h1 : ∀ i, Bd fun x => fderiv ℝ (fun z => fderiv ℝ χ z (ej i)) x (ej i) := fun i =>
    (wt_fderiv_of_bdd h (ej i)).bd' (ej i)
  have h2 := ((h1 0).add (h1 1)).add (h1 2)
  have e : lapS χ = fun x => fderiv ℝ (fun z => fderiv ℝ χ z (ej 0)) x (ej 0)
      + fderiv ℝ (fun z => fderiv ℝ χ z (ej 1)) x (ej 1) + fderiv ℝ (fun z => fderiv ℝ χ z (ej 2)) x (ej 2) := by
    funext x; rw [lapS, Fin.sum_univ_three]
  rw [e]; exact h2

/-- The heat part of the flux, `∫ |u|²/2 Δχ`. -/
noncomputable def heatF {χ : E3 → ℝ} (h : D.IsBddWeight χ) (u : D.H) : ℝ :=
  (inner ℝ (mulB D E3 (bd_lapS h) u.1) u.1 : ℝ) / 2

/-- The transport part of the flux at the state `z`. -/
noncomputable def tranF {χ : E3 → ℝ} (h : D.IsBddWeight χ) (q : Par ι) (z : D.H) : ℝ :=
  -(inner ℝ (kick q z).1 (mulB D E3 (wt_of_bdd h).bd (vel q z).1) : ℝ)

theorem inner_S2D (f g : S2 D) : (inner ℝ f g : ℝ) = ∫ x, f x * g x ∂D.vol := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

theorem integrable_S2D (f g : S2 D) : Integrable (fun x => f x * g x) D.vol :=
  (L2.integrable_inner (𝕜 := ℝ) f g).congr (Eventually.of_forall fun x => by simp [mul_comm])

/-- The flux of the interface is the sum of the two parts. -/
theorem flux_eq {χ : E3 → ℝ} (h : D.IsBddWeight χ) (q : Par ι) (z : D.H) :
    D.fluxOn₂ χ (vel q z) (adH q (vel q z)) (pr q (vel q z)) = heatF h (vel q z) + tranF h q z := by
  set u := vel q z with hu
  have hw := wt_of_bdd h
  have hb := adB_adv q u
  have e1 : tranF h q z = inner ℝ u.1 (mulB D E3 (bd_dot hb hw) u.1) / 2 + inner ℝ (pr q u) (dotG hw u.1) :=
    weighted_adv hb (gr_weakGrad q z) u.2 hw
  have a1 : heatF h u = ∫ x, ‖u.1 x‖ ^ 2 / 2 * lapS χ x ∂D.vol := by
    rw [heatF, inner_mulB, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_self_eq_norm_sq]; ring)
  have i1 : Integrable (fun x => ‖u.1 x‖ ^ 2 / 2 * lapS χ x) D.vol := by
    refine ((L2.integrable_inner (mulB D E3 (bd_lapS h) u.1) u.1).div_const 2).congr ?_
    filter_upwards [mulB_ae (bd_lapS h) u.1] with x hx
    rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have a2 : (inner ℝ u.1 (mulB D E3 (bd_dot hb hw) u.1) : ℝ) / 2
      = ∫ x, ‖u.1 x‖ ^ 2 / 2 * ∑ i, adB q u i x * fderiv ℝ χ x (ej i) ∂D.vol := by
    rw [← mulB_symm, inner_mulB, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_self_eq_norm_sq]; ring)
  have i2 : Integrable (fun x => ‖u.1 x‖ ^ 2 / 2 * ∑ i, adB q u i x * fderiv ℝ χ x (ej i)) D.vol := by
    refine ((L2.integrable_inner (mulB D E3 (bd_dot hb hw) u.1) u.1).div_const 2).congr ?_
    filter_upwards [mulB_ae (bd_dot hb hw) u.1] with x hx
    rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have a3 : (inner ℝ (pr q u) (dotG hw u.1) : ℝ) = ∫ x, pr q u x * fderiv ℝ χ x (u.1 x) ∂D.vol := by
    rw [inner_S2D]
    refine integral_congr_ae ?_
    filter_upwards [dotG_ae hw u.1] with x hx
    rw [hx]
  have i3 : Integrable (fun x => pr q u x * fderiv ℝ χ x (u.1 x)) D.vol := by
    refine (integrable_S2D (pr q u) (dotG hw u.1)).congr ?_
    filter_upwards [dotG_ae hw u.1] with x hx
    rw [hx]
  have i4 : Integrable (fun x => ‖u.1 x‖ ^ 2 / 2 * ∑ i, adB q u i x * fderiv ℝ χ x (ej i)
      + pr q u x * fderiv ℝ χ x (u.1 x)) D.vol := i2.add i3
  rw [e1, a1, a2, a3, ← integral_add i2 i3, ← integral_add i1 i4, Dom.fluxOn₂]
  refine integral_congr_ae ?_
  filter_upwards [adH_ae q u] with x hx
  rw [map_add, map_smul, map_smul, clm_eq_sum (fderiv ℝ χ x) ((adH q u).1 x)]
  simp only [hx, smul_eq_mul]

/-- The pressure of the scheme is the pressure of the interface. -/
theorem isPressure_pr (q : Par ι) (u : D.H) {p : E3 → ℝ} (hp : p =ᵐ[D.vol] pr q u) :
    D.IsPressure₂ u (adH q u) p where
  mem := (memLp_congr_ae hp).2 (Lp.memLp _)
  equation φ hφ := by
    have e1 : ∫ x, p x * lapS φ x ∂D.vol = ∫ x, pressD D (tens (adB_adv q u) u.1) x * lapS φ x ∂D.vol := by
      refine integral_congr_ae ?_
      filter_upwards [hp] with x hx
      rw [hx]; rfl
    have hT : ∀ i k, tens (adB_adv q u) u.1 (i, k) =ᵐ[D.vol] fun x => u.1 x i * (adH q u).1 x k := by
      intro i k
      change mulB D ℝ ((adB_adv q u).wt k).bd (cmp D i u.1) =ᵐ[D.vol] _
      filter_upwards [mulB_ae ((adB_adv q u).wt k).bd (cmp D i u.1), cmp_ae i u.1, adH_ae q u] with x a b c
      rw [a, b, c, smul_eq_mul, mul_comm]
    have hi : ∀ i k, Integrable (fun x => tens (adB_adv q u) u.1 (i, k) x * pd2 φ i k x) D.vol := fun i k =>
      MemLp.integrable_mul (p := 2) (q := 2) (Lp.memLp _) ((isTest_pd2 hφ i k).memLp 2)
    have hall : ∀ᵐ x ∂D.vol, ∀ i k, tens (adB_adv q u) u.1 (i, k) x = u.1 x i * (adH q u).1 x k :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun k => hT i k
    rw [e1, pressD_eq _ hφ]
    congr 1
    have h1 : ∑ i, ∑ k, ∫ x, tens (adB_adv q u) u.1 (i, k) x * pd2 φ i k x ∂D.vol
        = ∫ x, ∑ i, ∑ k, tens (adB_adv q u) u.1 (i, k) x * pd2 φ i k x ∂D.vol := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => hi i k).symm
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hx i k, pd2_comm hφ.smooth i k]
    rfl
  mean hD := by
    rw [integral_congr_ae hp]
    exact pressD_mean hD _

end NoFeller.Sch
