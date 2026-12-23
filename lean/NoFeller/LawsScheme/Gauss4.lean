-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Stochastic
import Mathlib

@[expose] public section

/-!
# Fourth moments of the energy after a Gaussian kick

`E (c + |x + ∑ X_j g_j|²)⁴ ≤ (c + |x|² + C τ ∑ |g_j|²)⁴` for independent `X_j` with law `N(0, τ)`, in every
real inner product space. One Gaussian is integrated at a time, so no basis is needed.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The even moments of the standard Gaussian law. -/
noncomputable def gmom (k : ℕ) : ℝ := ∫ x : ℝ, x ^ (2 * k) ∂gaussianReal 0 1

theorem gmom_nonneg (k : ℕ) : 0 ≤ gmom k :=
  integral_nonneg fun x => by rw [pow_mul]; positivity

theorem integrable_pow_gauss (k : ℕ) (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have h1 := memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0∞) (by simp)
  have h2 := h1.integrable_norm_pow'
  refine h2.mono (by fun_prop) (Eventually.of_forall fun x => ?_)
  simp

/-- The constant of the moment bound. -/
noncomputable def cG : ℝ := 1 + 7 * gmom 1 + 12 * gmom 2 + 7 * gmom 3 + gmom 4

theorem one_le_cG : 1 ≤ cG := by
  unfold cG; linarith [gmom_nonneg 1, gmom_nonneg 2, gmom_nonneg 3, gmom_nonneg 4]

/-- The even part of the fourth power. -/
theorem even_part {A p q s : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hp : p ^ 2 ≤ A * q) :
    ((A + 2 * s * p + s ^ 2 * q) ^ 4 + (A + 2 * (-s) * p + (-s) ^ 2 * q) ^ 4) / 2
      ≤ A ^ 4 + 28 * A ^ 3 * q * s ^ 2 + 70 * A ^ 2 * q ^ 2 * s ^ 4 + 28 * A * q ^ 3 * s ^ 6 + q ^ 4 * s ^ 8 := by
  set B := A + s ^ 2 * q with hB
  have hB0 : 0 ≤ B := by positivity
  have e : ((A + 2 * s * p + s ^ 2 * q) ^ 4 + (A + 2 * (-s) * p + (-s) ^ 2 * q) ^ 4) / 2
      = B ^ 4 + 24 * B ^ 2 * s ^ 2 * p ^ 2 + 16 * s ^ 4 * (p ^ 2) ^ 2 := by rw [hB]; ring
  have h1 : (p ^ 2) ^ 2 ≤ (A * q) ^ 2 := pow_le_pow_left₀ (sq_nonneg p) hp 2
  have h2 : 24 * B ^ 2 * s ^ 2 * p ^ 2 ≤ 24 * B ^ 2 * s ^ 2 * (A * q) := by gcongr
  have h3 : 16 * s ^ 4 * (p ^ 2) ^ 2 ≤ 16 * s ^ 4 * (A * q) ^ 2 := by gcongr
  rw [e]
  calc _ ≤ B ^ 4 + 24 * B ^ 2 * s ^ 2 * (A * q) + 16 * s ^ 4 * (A * q) ^ 2 := by linarith
    _ = _ := by rw [hB]; ring

theorem poly_le {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    A ^ 4 + 28 * A ^ 3 * q * gmom 1 + 70 * A ^ 2 * q ^ 2 * gmom 2 + 28 * A * q ^ 3 * gmom 3 + q ^ 4 * gmom 4
      ≤ (A + cG * q) ^ 4 := by
  have h0 := one_le_cG
  have m1 := gmom_nonneg 1
  have m2 := gmom_nonneg 2
  have m3 := gmom_nonneg 3
  have m4 := gmom_nonneg 4
  have c1 : 7 * gmom 1 ≤ cG := by unfold cG; linarith
  have c2 : 12 * gmom 2 ≤ cG := by unfold cG; linarith
  have c3 : 7 * gmom 3 ≤ cG := by unfold cG; linarith
  have c4 : gmom 4 ≤ cG := by unfold cG; linarith
  have p2 : cG ≤ cG ^ 2 := le_self_pow₀ h0 (by norm_num)
  have p3 : cG ≤ cG ^ 3 := le_self_pow₀ h0 (by norm_num)
  have p4 : cG ≤ cG ^ 4 := le_self_pow₀ h0 (by norm_num)
  have e : (A + cG * q) ^ 4 = A ^ 4 + 4 * A ^ 3 * q * cG + 6 * A ^ 2 * q ^ 2 * cG ^ 2 + 4 * A * q ^ 3 * cG ^ 3
      + q ^ 4 * cG ^ 4 := by ring
  rw [e]
  have t1 : 28 * A ^ 3 * q * gmom 1 ≤ 4 * A ^ 3 * q * cG := by
    calc _ = 4 * A ^ 3 * q * (7 * gmom 1) := by ring
      _ ≤ _ := by gcongr
  have t2 : 70 * A ^ 2 * q ^ 2 * gmom 2 ≤ 6 * A ^ 2 * q ^ 2 * cG ^ 2 := by
    calc _ ≤ 6 * A ^ 2 * q ^ 2 * (12 * gmom 2) := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) (sq_nonneg q)) m2]
      _ ≤ _ := by gcongr; linarith
  have t3 : 28 * A * q ^ 3 * gmom 3 ≤ 4 * A * q ^ 3 * cG ^ 3 := by
    calc _ = 4 * A * q ^ 3 * (7 * gmom 3) := by ring
      _ ≤ _ := by gcongr; linarith
  have t4 : q ^ 4 * gmom 4 ≤ q ^ 4 * cG ^ 4 := by gcongr; linarith
  linarith

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauss_std {c : ℝ} (hc : 0 ≤ c) (x g : E) :
    Integrable (fun s : ℝ => (c + ‖x + s • g‖ ^ 2) ^ 4) (gaussianReal 0 1) ∧
    ∫ s : ℝ, (c + ‖x + s • g‖ ^ 2) ^ 4 ∂gaussianReal 0 1 ≤ (c + ‖x‖ ^ 2 + cG * ‖g‖ ^ 2) ^ 4 := by
  set A := c + ‖x‖ ^ 2 with hA
  set q := ‖g‖ ^ 2 with hq
  set p : ℝ := inner ℝ x g with hp
  have hA0 : 0 ≤ A := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpq : p ^ 2 ≤ A * q := by
    have h1 := abs_real_inner_le_norm x g
    have h2 : p ^ 2 ≤ (‖x‖ * ‖g‖) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc _ ≤ _ := h2
      _ = ‖x‖ ^ 2 * q := by rw [hq]; ring
      _ ≤ A * q := by gcongr; linarith
  set f : ℝ → ℝ := fun s => (A + 2 * s * p + s ^ 2 * q) ^ 4 with hf
  have e : (fun s : ℝ => (c + ‖x + s • g‖ ^ 2) ^ 4) = f := by
    funext s
    simp only [hf]
    congr 1
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hint : ∀ a : ℝ, ∀ k : ℕ, Integrable (fun s : ℝ => a * s ^ k) (gaussianReal 0 1) :=
    fun a k => (integrable_pow_gauss k 1).const_mul a
  have hfi : Integrable f (gaussianReal 0 1) := by
    have e2 : f = fun s => (A ^ 4 * s ^ 0 + 8 * A ^ 3 * p * s ^ 1 + (4 * A ^ 3 * q + 24 * A ^ 2 * p ^ 2) * s ^ 2
        + (24 * A ^ 2 * p * q + 32 * A * p ^ 3) * s ^ 3 + (6 * A ^ 2 * q ^ 2 + 48 * A * p ^ 2 * q + 16 * p ^ 4) * s ^ 4
        + (24 * A * p * q ^ 2 + 32 * p ^ 3 * q) * s ^ 5 + (4 * A * q ^ 3 + 24 * p ^ 2 * q ^ 2) * s ^ 6
        + (8 * p * q ^ 3) * s ^ 7 + q ^ 4 * s ^ 8) := by funext s; simp only [hf]; ring
    rw [e2]
    exact (((((((hint _ 0).add (hint _ 1)).add (hint _ 2)).add (hint _ 3)).add (hint _ 4)).add (hint _ 5)).add
      (hint _ 6)).add (hint _ 7) |>.add (hint _ 8)
  rw [e]
  refine ⟨hfi, ?_⟩
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hneg : ∫ s, f (-s) ∂gaussianReal 0 1 = ∫ s, f s ∂gaussianReal 0 1 := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by simp only [hf]; fun_prop)]
  have hfni : Integrable (fun s => f (-s)) (gaussianReal 0 1) := by
    have h1 : Integrable f ((gaussianReal 0 1).map fun x : ℝ => -x) := by rwa [hmap]
    exact h1.comp_measurable (by fun_prop)
  have h2 : ∫ s, f s ∂gaussianReal 0 1 = ∫ s, (f s + f (-s)) / 2 ∂gaussianReal 0 1 := by
    rw [integral_div, integral_add hfi hfni, hneg]; ring
  rw [h2]
  have i1 : Integrable (fun s : ℝ => A ^ 4 + 28 * A ^ 3 * q * s ^ 2) (gaussianReal 0 1) :=
    (integrable_const _).add (hint _ 2)
  have i2 : Integrable (fun s : ℝ => A ^ 4 + 28 * A ^ 3 * q * s ^ 2 + 70 * A ^ 2 * q ^ 2 * s ^ 4)
      (gaussianReal 0 1) := i1.add (hint _ 4)
  have i3 : Integrable (fun s : ℝ => A ^ 4 + 28 * A ^ 3 * q * s ^ 2 + 70 * A ^ 2 * q ^ 2 * s ^ 4
      + 28 * A * q ^ 3 * s ^ 6) (gaussianReal 0 1) := i2.add (hint _ 6)
  have hR : Integrable (fun s : ℝ => A ^ 4 + 28 * A ^ 3 * q * s ^ 2 + 70 * A ^ 2 * q ^ 2 * s ^ 4
      + 28 * A * q ^ 3 * s ^ 6 + q ^ 4 * s ^ 8) (gaussianReal 0 1) := i3.add (hint _ 8)
  refine (integral_mono ((hfi.add hfni).div_const 2) hR fun s => even_part hA0 hq0 hpq).trans ?_
  rw [integral_add i3 (hint _ 8), integral_add i2 (hint _ 6), integral_add i1 (hint _ 4),
    integral_add (integrable_const _) (hint _ 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simpa [gmom] using poly_le hA0 hq0

/-- One Gaussian of variance `v`. -/
theorem gauss_one {c : ℝ} (hc : 0 ≤ c) (x g : E) (v : ℝ≥0) :
    ∫⁻ s : ℝ, ENNReal.ofReal ((c + ‖x + s • g‖ ^ 2) ^ 4) ∂gaussianReal 0 v
      ≤ ENNReal.ofReal ((c + cG * v * ‖g‖ ^ 2 + ‖x‖ ^ 2) ^ 4) := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map fun s : ℝ => √v * s := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt]
  have hcm : Measurable fun s : ℝ => ENNReal.ofReal ((c + ‖x + s • g‖ ^ 2) ^ 4) :=
    (by fun_prop : Continuous fun s : ℝ => (c + ‖x + s • g‖ ^ 2) ^ 4).measurable.ennreal_ofReal
  rw [hmap, lintegral_map hcm (by fun_prop)]
  obtain ⟨h1, h2⟩ := gauss_std hc x (√v • g)
  have e : ∀ s : ℝ, x + (√(v : ℝ) * s) • g = x + s • (√(v : ℝ) • g) := fun s => by
    rw [smul_smul, mul_comm]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun s => by positivity)]
  refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (NNReal.coe_nonneg v)]
  ring

end one

section many

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fourth moments of the energy after a Gaussian kick.** -/
theorem gauss4 [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : iIndepFun X P) (hm : ∀ j, Measurable (X j))
    {v : ℝ≥0} (hlaw : ∀ j, P.map (X j) = gaussianReal 0 v) (g : ι → E) (S : Finset ι) :
    ∀ {c : ℝ}, 0 ≤ c → ∀ x : E, ∫⁻ ω, ENNReal.ofReal ((c + ‖x + ∑ j ∈ S, X j ω • g j‖ ^ 2) ^ 4) ∂P
      ≤ ENNReal.ofReal ((c + ‖x‖ ^ 2 + cG * v * ∑ j ∈ S, ‖g j‖ ^ 2) ^ 4) := by
  classical
  have hG : 0 ≤ cG := zero_le_one.trans one_le_cG
  induction S using Finset.induction_on with
  | empty => intro c hc x; simp
  | insert a S ha ih =>
    intro c hc x
    have hind : IndepFun (fun ω (j : S) => X j ω) (X a) P := by
      have h1 := hX.indepFun_finset S {a} (by simpa using ha) hm
      exact h1.comp (φ := id) (ψ := fun f : ({a} : Finset ι) → ℝ => f ⟨a, by simp⟩) measurable_id
        (measurable_pi_apply _)
    have hmS : Measurable fun ω (j : S) => X j ω := measurable_pi_iff.2 fun j => hm j
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hmS.aemeasurable (hm a).aemeasurable).1 hind
    set F : (S → ℝ) × ℝ → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ((c + ‖(x + ∑ j : S, p.1 j • g j) + p.2 • g a‖ ^ 2) ^ 4) with hF
    have hFm : Measurable F := by
      have : Continuous fun p : (S → ℝ) × ℝ => (c + ‖(x + ∑ j : S, p.1 j • g j) + p.2 • g a‖ ^ 2) ^ 4 := by
        fun_prop
      exact this.measurable.ennreal_ofReal
    have e : ∀ ω, ENNReal.ofReal ((c + ‖x + ∑ j ∈ insert a S, X j ω • g j‖ ^ 2) ^ 4)
        = F ((fun ω (j : S) => X j ω) ω, X a ω) := by
      intro ω
      simp only [hF]
      rw [Finset.sum_insert ha, Finset.sum_coe_sort S fun j => X j ω • g j]
      congr 4
      abel
    have e1 : ∫⁻ ω, ENNReal.ofReal ((c + ‖x + ∑ j ∈ insert a S, X j ω • g j‖ ^ 2) ^ 4) ∂P
        = ∫⁻ y, ∫⁻ s, F (y, s) ∂gaussianReal 0 v ∂(P.map fun ω (j : S) => X j ω) := by
      rw [lintegral_congr e, ← hlaw a, ← lintegral_prod _ hFm.aemeasurable, ← hprod]
      exact (lintegral_map hFm (hmS.prodMk (hm a))).symm
    rw [e1]
    have step : ∀ y : S → ℝ, ∫⁻ s, F (y, s) ∂gaussianReal 0 v
        ≤ ENNReal.ofReal ((c + cG * v * ‖g a‖ ^ 2 + ‖x + ∑ j : S, y j • g j‖ ^ 2) ^ 4) :=
      fun y => by
        simp only [hF]
        exact gauss_one hc (x + ∑ j : S, y j • g j) (g a) v
    refine (lintegral_mono step).trans ?_
    have hm2 : Measurable fun y : S → ℝ =>
        ENNReal.ofReal ((c + cG * v * ‖g a‖ ^ 2 + ‖x + ∑ j : S, y j • g j‖ ^ 2) ^ 4) := by
      have : Continuous fun y : S → ℝ => (c + cG * v * ‖g a‖ ^ 2 + ‖x + ∑ j : S, y j • g j‖ ^ 2) ^ 4 := by
        fun_prop
      exact this.measurable.ennreal_ofReal
    rw [lintegral_map hm2 hmS]
    have h3 := ih (c := c + cG * v * ‖g a‖ ^ 2) (by positivity) x
    have e2 : ∀ ω, ∑ j : S, X j ω • g j = ∑ j ∈ S, X j ω • g j := fun ω =>
      Finset.sum_coe_sort S fun j => X j ω • g j
    simp only [e2]
    refine h3.trans (le_of_eq ?_)
    rw [Finset.sum_insert ha]
    congr 2
    ring

end many

end NoFeller.Sch
