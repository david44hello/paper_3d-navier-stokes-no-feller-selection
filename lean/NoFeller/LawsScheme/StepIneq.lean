-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.StepDef
import Mathlib

@[expose] public section

/-!
# One step of the scheme: energy, gradient, weak equation, local energy
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {ι : Type}

/-- The equation of the next velocity, tested with every field that has a weak gradient. -/
theorem nxt_weak (Φ : Diffusion D ι) (q : Par ι) (z : D.H) (y : ι → ℝ) {v : D.L2} {k : Fin 3 → D.L2}
    (hv : D.IsWeakGrad v k) :
    (inner ℝ (vel q (nxt Φ q z y)).1 v : ℝ) + q.τ * ∑ i, inner ℝ (gr q (nxt Φ q z y) i) (k i)
      = inner ℝ (vel q z + jmp Φ q z y).1 v - q.τ * inner ℝ (kick q z).1 v := by
  have h1 := res_weak q.pos (nxt Φ q z y).1 hv
  have e : (nxt Φ q z y).1 = (vel q z + jmp Φ q z y).1 - (q.τ : ℝ) • (kick q z).1 := rfl
  rw [e, inner_sub_left, real_inner_smul_left] at h1
  exact h1

/-- **The energy of one step.** -/
theorem step_energy (Φ : Diffusion D ι) (q : Par ι) (hs : 2 * q.τ * cK D q ≤ 1) (z : D.H) (y : ι → ℝ) :
    ‖vel q (nxt Φ q z y)‖ ^ 2 + 2 * q.τ * ds q (nxt Φ q z y)
      ≤ ‖vel q z + jmp Φ q z y‖ ^ 2 + ‖jmp Φ q z y‖ ^ 2 + q.τ * ds q z := by
  set z' := nxt Φ q z y with hz'
  set u := vel q z with hu
  set u' := vel q z' with hu'
  set J := jmp Φ q z y with hJ
  set K := kick q z with hK
  have hτ := q.pos
  have h1 := nxt_weak Φ q z y (gr_weakGrad q z')
  have e1 : (inner ℝ u'.1 u'.1 : ℝ) = ‖u'‖ ^ 2 := real_inner_self_eq_norm_sq _
  have e2 : ∑ i, (inner ℝ (gr q z' i) (gr q z' i) : ℝ) = ds q z' :=
    Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
  have h2 : ‖u'‖ ^ 2 + q.τ * ds q z' = inner ℝ (u + J) u' - q.τ * inner ℝ K u' := by
    rw [← e1, ← e2]; exact h1
  have h3 : ‖u' - (u + J)‖ ^ 2 = ‖u'‖ ^ 2 - 2 * inner ℝ (u + J) u' + ‖u + J‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h4 : (inner ℝ K u' : ℝ) = inner ℝ K (u' - (u + J)) + inner ℝ K J := by
    have : (inner ℝ K u : ℝ) = 0 := inner_kick_vel q z
    rw [inner_sub_right, inner_add_right, this]; ring
  have h5 := abs_real_inner_le_norm K (u' - (u + J))
  have h6 := abs_real_inner_le_norm K J
  have h7 : ‖K‖ ^ 2 ≤ cK D q * ds q z := norm_kick_le q z
  have h8 : -(2 * q.τ * inner ℝ K (u' - (u + J))) ≤ ‖u' - (u + J)‖ ^ 2 + (q.τ * ‖K‖) ^ 2 := by
    have := neg_abs_le (inner ℝ K (u' - (u + J)) : ℝ)
    nlinarith [sq_nonneg (‖u' - (u + J)‖ - q.τ * ‖K‖)]
  have h9 : -(2 * q.τ * inner ℝ K J) ≤ ‖J‖ ^ 2 + (q.τ * ‖K‖) ^ 2 := by
    have := neg_abs_le (inner ℝ K J : ℝ)
    nlinarith [sq_nonneg (‖J‖ - q.τ * ‖K‖)]
  have h10 : 2 * (q.τ * ‖K‖) ^ 2 ≤ q.τ * ds q z := by
    calc _ = 2 * (q.τ : ℝ) ^ 2 * ‖K‖ ^ 2 := by ring
      _ ≤ 2 * (q.τ : ℝ) ^ 2 * (cK D q * ds q z) := by gcongr
      _ = (2 * q.τ * cK D q) * (q.τ * ds q z) := by ring
      _ ≤ 1 * (q.τ * ds q z) := by
        exact mul_le_mul_of_nonneg_right hs (mul_nonneg hτ.le (ds_nonneg _ _))
      _ = _ := one_mul _
  rw [h4] at h2
  nlinarith

/-- The constant of the gain of one derivative. -/
noncomputable def cM (D : Dom) (n : ℕ) : ℝ := (exists_mollG_le D n).choose

theorem cM_nonneg (D : Dom) (n : ℕ) : 0 ≤ cM D n := (exists_mollG_le D n).choose_spec.1

/-- **The gradient after one step.** The fields `kk j` are the gradients of the mollified noise. -/
theorem step_grad (Φ : Diffusion D ι) (q : Par ι) (z : D.H) : ∃ kk : ι → Fin 3 → D.L2,
    (∀ j, D.IsWeakGrad (mollH D q.n (Φ.G (vel q z) j)).1 (kk j)) ∧
    (∀ j, gsq (kk j) ≤ cM D q.n * ‖Φ.G (vel q z) j‖ ^ 2) ∧
    ∀ y : ι → ℝ, ds q (nxt Φ q z y) ≤ gsq (gr q z + ∑ j ∈ q.F, y j • kk j) + q.τ * (cK D q * ds q z) ∧
      ‖vel q (nxt Φ q z y) - (vel q z + jmp Φ q z y)‖ ^ 2
        ≤ q.τ * gsq (gr q z + ∑ j ∈ q.F, y j • kk j) + q.τ ^ 2 * (cK D q * ds q z) := by
  choose kk hkk hkk2 using fun j => (exists_mollG_le D q.n).choose_spec.2 (Φ.G (vel q z) j).1
  refine ⟨kk, hkk, hkk2, fun y => ?_⟩
  have hτ := q.pos
  set z' := nxt Φ q z y with hz'
  set u := vel q z with hu
  set u' := vel q z' with hu'
  set J := jmp Φ q z y with hJ
  set K := kick q z with hK
  set k := gr q z + ∑ j ∈ q.F, y j • kk j with hk
  have hJg : D.IsWeakGrad J.1 (∑ j ∈ q.F, y j • kk j) := by
    have e : J.1 = ∑ j ∈ q.F, y j • (mollH D q.n (Φ.G (vel q z) j)).1 := by
      rw [hJ, jmp, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e]
    exact weakGrad_sum q.F fun j _ => weakGrad_smul (y j) (hkk j)
  have hyg : D.IsWeakGrad (u + J).1 k := weakGrad_add (gr_weakGrad q z) hJg
  have h1 := nxt_weak Φ q z y (weakGrad_sub hyg (gr_weakGrad q z'))
  have e1 : ∑ i, (inner ℝ (gr q z' i) ((k - gr q z') i) : ℝ) = ∑ i, inner ℝ (gr q z' i) (k i) - ds q z' := by
    rw [ds, gsq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.sub_apply, inner_sub_right, real_inner_self_eq_norm_sq]
  have e2 : (inner ℝ (u + J).1 ((u + J).1 - u'.1) : ℝ) - inner ℝ u'.1 ((u + J).1 - u'.1) = ‖u' - (u + J)‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev]; rfl
  have h2 : ‖u' - (u + J)‖ ^ 2 + q.τ * ds q z' = q.τ * ∑ i, inner ℝ (gr q z' i) (k i)
      + q.τ * inner ℝ K.1 ((u + J).1 - u'.1) := by
    rw [← e2]
    rw [e1] at h1
    linarith
  have h3 : ∑ i, (inner ℝ (gr q z' i) (k i) : ℝ) ≤ (ds q z' + gsq k) / 2 := by
    rw [ds, gsq, gsq, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have := real_inner_le_norm (gr q z' i) (k i)
    nlinarith [sq_nonneg (‖gr q z' i‖ - ‖k i‖)]
  have h4 : (q.τ : ℝ) * inner ℝ K.1 ((u + J).1 - u'.1) ≤ ((q.τ * ‖K‖) ^ 2 + ‖u' - (u + J)‖ ^ 2) / 2 := by
    have h5 : (inner ℝ K.1 ((u + J).1 - u'.1) : ℝ) ≤ ‖K‖ * ‖u' - (u + J)‖ := by
      rw [norm_sub_rev]; exact real_inner_le_norm _ _
    nlinarith [sq_nonneg (q.τ * ‖K‖ - ‖u' - (u + J)‖)]
  have h6 : (q.τ * ‖K‖) ^ 2 ≤ q.τ ^ 2 * (cK D q * ds q z) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (norm_kick_le q z) (sq_nonneg _)
  have h7 : q.τ * ∑ i, (inner ℝ (gr q z' i) (k i) : ℝ) ≤ q.τ * ((ds q z' + gsq k) / 2) := by gcongr
  have h8 : ‖u' - (u + J)‖ ^ 2 + q.τ * ds q z' ≤ q.τ * gsq k + q.τ ^ 2 * (cK D q * ds q z) := by linarith
  have h9 := ds_nonneg q z'
  refine ⟨?_, by nlinarith⟩
  have h10 : q.τ * ds q z' ≤ q.τ * (gsq k + q.τ * (cK D q * ds q z)) := by
    nlinarith [sq_nonneg ‖u' - (u + J)‖]
  exact le_of_mul_le_mul_left h10 hτ

/-! ### The weak equation -/

/-- The heat part of the drift. -/
noncomputable def heatD {φ : E3 → E3} (h : D.IsTest φ) (u : D.H) : ℝ :=
  ∑ i, inner ℝ u.1 ((((h.fderiv_apply (ej i)).fderiv_apply (ej i)).memLp 2).toLp _)

theorem drift_eq {φ : E3 → E3} (h : D.IsTest φ) (q : Par ι) (u : D.H) :
    D.drift₂ u (adH q u) φ = heatD h u
      + ∑ i, inner ℝ (mulB D E3 ((adB_adv q u).wt i).bd u.1) (((h.fderiv_apply (ej i)).memLp 2).toLp _) := by
  have e1 : ∀ i, (inner ℝ u.1 ((((h.fderiv_apply (ej i)).fderiv_apply (ej i)).memLp 2).toLp _) : ℝ)
      = ∫ x, inner ℝ (u.1 x) (fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) x (ej i)) ∂D.vol := fun i =>
    inner_test _ ((h.fderiv_apply (ej i)).fderiv_apply (ej i))
  have i1 : ∀ i, Integrable (fun x => (inner ℝ (u.1 x) (fderiv ℝ (fun z => fderiv ℝ φ z (ej i)) x (ej i)) : ℝ)) D.vol :=
    fun i => test_inner_integrable _ ((h.fderiv_apply (ej i)).fderiv_apply (ej i))
  have e2 : ∀ i, (inner ℝ (mulB D E3 ((adB_adv q u).wt i).bd u.1) (((h.fderiv_apply (ej i)).memLp 2).toLp _) : ℝ)
      = ∫ x, adB q u i x * inner ℝ (u.1 x) (fderiv ℝ φ x (ej i)) ∂D.vol := fun i => by
    rw [inner_mulB]
    refine integral_congr_ae ?_
    filter_upwards [((h.fderiv_apply (ej i)).memLp 2).coeFn_toLp] with x hx
    rw [hx]
  have i2 : ∀ i, Integrable (fun x => adB q u i x * (inner ℝ (u.1 x) (fderiv ℝ φ x (ej i)) : ℝ)) D.vol := fun i => by
    refine (test_inner_integrable (mulB D E3 ((adB_adv q u).wt i).bd u.1) (h.fderiv_apply (ej i))).congr ?_
    filter_upwards [mulB_ae ((adB_adv q u).wt i).bd u.1] with x hx
    rw [hx, real_inner_smul_left]
  rw [heatD]
  simp only [e1, e2]
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i2 i,
    ← integral_add (integrable_finsetSum _ fun i _ => i1 i) (integrable_finsetSum _ fun i _ => i2 i), Dom.drift₂]
  refine integral_congr_ae ?_
  filter_upwards [adH_ae q u] with x hx
  rw [lap3, inner_sum, clm_eq_sum (fderiv ℝ φ x) ((adH q u).1 x), inner_sum]
  simp only [hx, inner_smul_right]

/-- **The weak equation of one step.** -/
theorem step_weak (Φ : Diffusion D ι) (q : Par ι) (z : D.H) (y : ι → ℝ) {φ : E3 → E3} (h : D.IsSolTest φ) :
    D.pair (vel q (nxt Φ q z y)) φ = D.pair (vel q z) φ + D.pair (jmp Φ q z y) φ
      + q.τ * (D.drift₂ (vel q z) (adH q (vel q z)) φ
        + (heatD h.1 (vel q (nxt Φ q z y)) - heatD h.1 (vel q z))) := by
  have h1 := nxt_weak Φ q z y (test_weakGrad h.1)
  have e1 : ∑ i, (inner ℝ (gr q (nxt Φ q z y) i) (((h.1.fderiv_apply (ej i)).memLp 2).toLp _) : ℝ)
      = -heatD h.1 (vel q (nxt Φ q z y)) := by
    rw [heatD, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      weakGrad_parts (gr_weakGrad q (nxt Φ q z y)) (test_weakGrad (h.1.fderiv_apply (ej i))) i
  have e2 : dv (fun i => ((h.1.fderiv_apply (ej i)).memLp 2).toLp _) = (0 : S2 D) := by
    apply Lp.ext
    have h2 : ∀ᵐ x ∂D.vol, ∀ i : Fin 3, cmp D i (((h.1.fderiv_apply (ej i)).memLp 2).toLp _) x
        = fderiv ℝ φ x (ej i) i := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [cmp_ae i (((h.1.fderiv_apply (ej i)).memLp 2).toLp _),
        ((h.1.fderiv_apply (ej i)).memLp 2).coeFn_toLp] with x a b
      rw [a, b]
    have h3 := Lp.coeFn_finsetSum Finset.univ fun i => cmp D i (((h.1.fderiv_apply (ej i)).memLp 2).toLp _)
    filter_upwards [h2, h3, Lp.coeFn_zero ℝ 2 D.vol] with x a b c
    rw [dv, b, c, Finset.sum_apply]
    simp only [a]
    exact h.2 x
  have e3 := inner_proj_adv (adB_adv q (vel q z)) (gr_weakGrad q z) (test_weakGrad h.1)
  rw [e2, inner_zero_right, sub_zero] at e3
  have e4 : (inner ℝ (kick q z).1 ((h.1.memLp 2).toLp φ) : ℝ) = -(D.drift₂ (vel q z) (adH q (vel q z)) φ
      - heatD h.1 (vel q z)) := by
    rw [drift_eq h.1, add_sub_cancel_left]; exact e3
  rw [e1, e4] at h1
  rw [pair_eq _ h.1, pair_eq _ h.1, pair_eq _ h.1]
  have e5 : (inner ℝ (vel q z + jmp Φ q z y).1 ((h.1.memLp 2).toLp φ) : ℝ)
      = inner ℝ (vel q z).1 ((h.1.memLp 2).toLp φ) + inner ℝ (jmp Φ q z y).1 ((h.1.memLp 2).toLp φ) :=
    inner_add_left _ _ _
  rw [e5] at h1
  linarith

/-! ### The local energy -/

/-- `∫ χ a·b`. -/
noncomputable def wq {χ : E3 → ℝ} (h : D.IsBddWeight χ) (a b : D.H) : ℝ := inner ℝ (mulB D E3 (wt_of_bdd h).bd a.1) b.1

/-- **The local energy inequality of one step.** -/
theorem step_local (Φ : Diffusion D ι) (q : Par ι) (z : D.H) (y : ι → ℝ) {χ : E3 → ℝ} (h : D.IsBddWeight χ) :
    D.energyOn χ (vel q (nxt Φ q z y)) + q.τ * D.dissipOn χ (vel q (nxt Φ q z y))
      ≤ D.energyOn χ (vel q z) + q.τ * (heatF h (vel q (nxt Φ q z y)) + tranF h q z)
        + wq h (vel q z) (jmp Φ q z y) + wq h (jmp Φ q z y) (jmp Φ q z y) / 2
        - q.τ * wq h (vel q (nxt Φ q z y) - vel q z) (kick q z) := by
  set z' := nxt Φ q z y with hz'
  set u := vel q z with hu
  set u' := vel q z' with hu'
  set J := jmp Φ q z y with hJ
  set K := kick q z with hK
  have hw := wt_of_bdd h
  set M := mulB D E3 hw.bd with hM
  have h1 := nxt_weak Φ q z y (mulW_weakGrad (gr_weakGrad q z') hw)
  have e1 : ∑ i, (inner ℝ (gr q z' i) (M (gr q z' i) + mulB D E3 (hw.bd' (ej i)) u'.1) : ℝ)
      = D.dissipOn χ u' - heatF h u' := by
    simp only [inner_add_right]
    rw [Finset.sum_add_distrib, dissipOn_eq hw.bd (gr_weakGrad q z')]
    have a1 : ∑ i, (inner ℝ (gr q z' i) (M (gr q z' i)) : ℝ) = ∑ i, inner ℝ (M (gr q z' i)) (gr q z' i) :=
      Finset.sum_congr rfl fun i _ => (mulB_symm hw.bd _ _).symm
    have a2 : ∀ i, 2 * (inner ℝ (gr q z' i) (mulB D E3 (hw.bd' (ej i)) u'.1) : ℝ)
        = -∫ x, fderiv ℝ (fun x => fderiv ℝ χ x (ej i)) x (ej i) * inner ℝ (u'.1 x) (u'.1 x) ∂D.vol := fun i => by
      rw [← inner_mulB ((wt_fderiv_of_bdd h (ej i)).bd' (ej i)), mulB_symm]
      exact half_parts (tder_of_weakGrad (gr_weakGrad q z') i) (wt_fderiv_of_bdd h (ej i))
    have a3 : ∑ i, 2 * (inner ℝ (gr q z' i) (mulB D E3 (hw.bd' (ej i)) u'.1) : ℝ) = -(2 * heatF h u') := by
      simp only [a2]
      have hi : ∀ i, Integrable (fun x => fderiv ℝ (fun x => fderiv ℝ χ x (ej i)) x (ej i)
          * (inner ℝ (u'.1 x) (u'.1 x) : ℝ)) D.vol := fun i => by
        refine (L2.integrable_inner (mulB D E3 ((wt_fderiv_of_bdd h (ej i)).bd' (ej i)) u'.1) u'.1).congr ?_
        filter_upwards [mulB_ae ((wt_fderiv_of_bdd h (ej i)).bd' (ej i)) u'.1] with x hx
        rw [hx, real_inner_smul_left]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hi i, heatF, inner_mulB]
      rw [mul_div_cancel₀ _ (two_ne_zero)]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [lapS, Finset.sum_mul])
    rw [← Finset.mul_sum] at a3
    rw [a1]; linarith
  have h2 : (inner ℝ u'.1 (M u'.1) : ℝ) + q.τ * (D.dissipOn χ u' - heatF h u')
      = inner ℝ (u + J).1 (M u'.1) - q.τ * inner ℝ K.1 (M u'.1) := by rw [← e1]; exact h1
  have s1 : ∀ a b : D.L2, (inner ℝ a (M b) : ℝ) = inner ℝ (M a) b := fun a b => (mulB_symm hw.bd a b).symm
  have s2 : ∀ a b : D.L2, (inner ℝ (M a) b : ℝ) = inner ℝ (M b) a := fun a b => by rw [← s1, real_inner_comm]
  have h3 := inner_mulB_le_half hw.bd h.nonneg J.1 (u'.1 - u.1)
  have x1 : (inner ℝ (M (u'.1 - u.1)) (u'.1 - u.1) : ℝ)
      = inner ℝ (M u'.1) u'.1 - 2 * inner ℝ (M u.1) u'.1 + inner ℝ (M u.1) u.1 := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, s2 u'.1 u.1]; ring
  have x2 : (inner ℝ (u + J).1 (M u'.1) : ℝ) = inner ℝ (M u.1) u'.1 + inner ℝ (M J.1) u'.1 := by
    rw [s1]
    change (inner ℝ (M (u.1 + J.1)) u'.1 : ℝ) = _
    rw [map_add, inner_add_left]
  have x3 : (inner ℝ (M J.1) (u'.1 - u.1) : ℝ) = inner ℝ (M J.1) u'.1 - inner ℝ (M u.1) J.1 := by
    rw [inner_sub_right, s2 J.1 u.1]
  have x4 : wq h (u' - u) K = inner ℝ K.1 (M u'.1) - inner ℝ K.1 (M u.1) := by
    change (inner ℝ (M (u'.1 - u.1)) K.1 : ℝ) = _
    rw [map_sub, inner_sub_left, real_inner_comm, real_inner_comm K.1 (M u.1)]
  have x5 : tranF h q z = -inner ℝ K.1 (M u.1) := rfl
  have x6 : wq h u J = inner ℝ (M u.1) J.1 := rfl
  have x7 : wq h J J = inner ℝ (M J.1) J.1 := rfl
  rw [energyOn_eq hw.bd, energyOn_eq hw.bd, x4, x5, x6, x7]
  rw [s1, x2] at h2
  change (inner ℝ (M J.1) (u'.1 - u.1) : ℝ) ≤ (inner ℝ (M J.1) J.1 + inner ℝ (M (u'.1 - u.1)) (u'.1 - u.1)) / 2 at h3
  rw [x1, x3] at h3
  change (inner ℝ (M u'.1) u'.1 : ℝ) / 2 + _ ≤ (inner ℝ (M u.1) u.1 : ℝ) / 2 + _ + _ + _ - _
  nlinarith

end NoFeller.Sch
