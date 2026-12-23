-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.EnBound
import Mathlib

@[expose] public section

/-!
# Means of the error terms that are sums over the steps
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-! ### Scaling -/

theorem pow_le_one_add_four (x : ℝ≥0∞) {p : ℕ} (hp : p ≤ 4) : x ^ p ≤ 1 + x ^ 4 := by
  rcases le_total x 1 with h | h
  · exact (pow_le_one₀ zero_le h).trans le_self_add
  · exact (pow_le_pow_right₀ h hp).trans le_add_self

/-- A moment of low order from the fourth moment, with the right power of the scale. -/
theorem mean_scale [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {t : ℝ≥0} (ht : 0 < t) {A : ℝ≥0∞} {p : ℕ} (hp : p ≤ 4)
    (h : ∫⁻ ω, X ω ^ 4 ∂P ≤ A * (t : ℝ≥0∞) ^ 4) : ∫⁻ ω, X ω ^ p ∂P ≤ (t : ℝ≥0∞) ^ p * (1 + A) := by
  have t0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
  have t1 : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h1 : ∀ ω, X ω ^ p ≤ (t : ℝ≥0∞) ^ p * (1 + X ω ^ 4 * ((t : ℝ≥0∞) ^ 4)⁻¹) := fun ω => by
    have e : X ω = t * (X ω * (t : ℝ≥0∞)⁻¹) := by
      rw [mul_comm (X ω), ← mul_assoc, ENNReal.mul_inv_cancel t0 t1, one_mul]
    calc X ω ^ p = (t : ℝ≥0∞) ^ p * (X ω * (t : ℝ≥0∞)⁻¹) ^ p := by rw [← mul_pow, ← e]
      _ ≤ (t : ℝ≥0∞) ^ p * (1 + (X ω * (t : ℝ≥0∞)⁻¹) ^ 4) := by gcongr; exact pow_le_one_add_four _ hp
      _ = _ := by rw [mul_pow, ENNReal.inv_pow]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (pow_ne_zero 4 t0))]
  gcongr
  calc _ ≤ A * (t : ℝ≥0∞) ^ 4 * ((t : ℝ≥0∞) ^ 4)⁻¹ := by gcongr
    _ = A := by rw [mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero 4 t0) (ENNReal.pow_ne_top t1), mul_one]

theorem mean_one [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {A : ℝ≥0∞} {p : ℕ} (hp : p ≤ 4) (h : ∫⁻ ω, X ω ^ 4 ∂P ≤ A) :
    ∫⁻ ω, X ω ^ p ∂P ≤ 1 + A := by
  have := mean_scale (P := P) (X := X) (t := 1) one_pos (A := A) hp (by simpa using h)
  simpa using this

/-! ### The constants -/

/-- The constant of the parameters `n`, `m`. It does not depend on the time step. -/
noncomputable def kq (Φ : Diffusion D ι) (q : Par ι) : ℝ := bq D q + cK D q + cG * cM D q.n * cA Φ

theorem one_le_kq (Φ : Diffusion D ι) (q : Par ι) : 1 ≤ kq Φ q := by
  have h1 := one_le_bq D q
  have h2 := cK_nonneg D q
  have h3 := cM_nonneg D q.n
  have h4 := cA_nonneg Φ
  have h5 : 0 ≤ cG := zero_le_one.trans one_le_cG
  have h6 : 0 ≤ cG * cM D q.n * cA Φ := by positivity
  unfold kq; linarith

/-- The bound for the moments that depend on the parameters `n`, `m`. -/
noncomputable def KK (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (T : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (kq Φ q) ^ 4 * (1 + C2 Φ q h T)

theorem KK_lt (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (T : ℝ≥0) : KK Φ q h T < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

theorem KK_mono (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {S T : ℝ≥0} (hST : S ≤ T) : KK Φ q h S ≤ KK Φ q h T := by
  have h1 := c2_nonneg Φ q
  have h2 := cM_nonneg D q.n
  have h3 : (S : ℝ) ≤ T := by exact_mod_cast hST
  unfold KK C2
  gcongr

/-- The uniform constant of a kick. -/
noncomputable def CJ (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : ℝ≥0∞ := 1 + ENNReal.ofReal (cG * cA Φ) ^ 4 * C1 Φ h T

theorem CJ_lt (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : CJ Φ h T < ⊤ :=
  ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (lt_top_C1 Φ h T)⟩

theorem one_le_kq' (Φ : Diffusion D ι) (q : Par ι) : 1 ≤ ENNReal.ofReal (kq Φ q) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_kq Φ q)

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H)

include hq in
omit [Countable ι] [IsProbabilityMeasure P] in
theorem mean_sum {x : ℕ → Ω → ℝ≥0∞} (hx : ∀ k, AEMeasurable (x k) P) (T : ℝ≥0) {B : ℝ≥0∞}
    (hB : ∀ k < nst q T, ∫⁻ ω, x k ω ∂P ≤ q.τ * B) :
    ∫⁻ ω, ∑ k ∈ Finset.range (nst q T), x k ω ∂P ≤ (T + 1 : ℝ≥0) * B := by
  rw [lintegral_finsetSum' _ fun k _ => hx k]
  refine (Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.1 hk)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  gcongr
  exact nst_tau hq.le_one T

include hW in
theorem en2_meas (k : ℕ) : Measurable fun ω => ENNReal.ofReal (en2 q (zz Φ q h W k ω)) :=
  ((cont_en2 q).measurable.comp (zz_meas' hW Φ q h k)).ennreal_ofReal

theorem tau_le_one (hq : Good D q) : (q.τ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hq.le_one

include hW hq

theorem ZZ_mean (T : ℝ≥0) : AEMeasurable (ZZ Φ q h W T) P ∧ ∫⁻ ω, ZZ Φ q h W T ω ∂P ≤ (T + 1 : ℝ≥0) * (q.τ * KK Φ q h T) := by
  have hb : 0 ≤ bq D q := zero_le_one.trans (one_le_bq D q)
  have e : ∀ k ω, ENNReal.ofReal (bq D q * (q.τ * en2 q (zz Φ q h W k ω))) ^ 4
      = (ENNReal.ofReal (bq D q) ^ 4 * (q.τ : ℝ≥0∞) ^ 4) * ENNReal.ofReal (en2 q (zz Φ q h W k ω)) ^ 4 := fun k ω => by
    rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_mul q.pos.le, ENNReal.ofReal_coe_nnreal, mul_pow, mul_pow, mul_assoc]
  have hm : ∀ k, Measurable fun ω => ENNReal.ofReal (bq D q * (q.τ * en2 q (zz Φ q h W k ω))) ^ 4 := fun k => by
    simp only [e]; exact ((en2_meas hW Φ h k).pow_const 4).const_mul _
  refine ⟨(Finset.measurable_fun_sum _ fun k _ => hm k).aemeasurable, mean_sum hq (fun k => (hm k).aemeasurable) T fun k hk => ?_⟩
  simp only [e]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  have h1 := en2_moment hW Φ hq h T hk.le
  have h2 : ENNReal.ofReal (bq D q) ≤ ENNReal.ofReal (kq Φ q) := ENNReal.ofReal_le_ofReal (by
    have h2 := cK_nonneg D q
    have h3 := cM_nonneg D q.n
    have h4 := cA_nonneg Φ
    have h5 : 0 ≤ cG := zero_le_one.trans one_le_cG
    have h6 : 0 ≤ cG * cM D q.n * cA Φ := by positivity
    unfold kq; linarith)
  have h3 : (q.τ : ℝ≥0∞) ^ 4 ≤ (q.τ : ℝ≥0∞) * q.τ := by
    calc (q.τ : ℝ≥0∞) ^ 4 = ((q.τ : ℝ≥0∞) * q.τ) * (q.τ : ℝ≥0∞) ^ 2 := by ring
      _ ≤ ((q.τ : ℝ≥0∞) * q.τ) * 1 := by gcongr; exact pow_le_one₀ zero_le (tau_le_one hq)
      _ = _ := mul_one _
  calc _ ≤ (ENNReal.ofReal (kq Φ q) ^ 4 * ((q.τ : ℝ≥0∞) * q.τ)) * (1 + C2 Φ q h T) := by
        gcongr
        exact h1.trans le_add_self
    _ = _ := by unfold KK; ring

theorem VV_mean (T : ℝ≥0) : AEMeasurable (VV Φ q h W T) P ∧ ∫⁻ ω, VV Φ q h W T ω ∂P ≤ (T + 1 : ℝ≥0) * (1 + C1 Φ h T) := by
  have e : ∀ k ω, ENNReal.ofReal (q.τ * en1 q (zz Φ q h W k ω)) = q.τ * ENNReal.ofReal (en1 q (zz Φ q h W k ω)) := fun k ω => by
    rw [ENNReal.ofReal_mul q.pos.le, ENNReal.ofReal_coe_nnreal]
  have hm : ∀ k, Measurable fun ω => ENNReal.ofReal (q.τ * en1 q (zz Φ q h W k ω)) := fun k => by
    simp only [e]; exact (en1_aemeas hW Φ hq h k).const_mul _
  refine ⟨(Finset.measurable_fun_sum _ fun k _ => hm k).aemeasurable, mean_sum hq (fun k => (hm k).aemeasurable) T fun k hk => ?_⟩
  simp only [e]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  gcongr
  have := mean_one (p := 1) (by norm_num) (en1_moment hW Φ hq h T hk.le)
  simpa using this

/-- The jump of the velocity in one step from a given state. -/
theorem jump_state (k : ℕ) (z : D.H) :
    ∫⁻ ω', ENNReal.ofReal (‖vel q (nxt Φ q z (dW W q.τ k ω')) - vel q z‖ ^ 2) ∂P
      ≤ q.τ * (2 * (1 + ENNReal.ofReal (kq Φ q) ^ 4 * ENNReal.ofReal (en2 q z) ^ 4)
        + (2 * (ENNReal.ofReal (kq Φ q) * ENNReal.ofReal (en2 q z))
          + 2 * (1 + ENNReal.ofReal (cG * cA Φ) ^ 4 * ENNReal.ofReal (en1 q z) ^ 4))) := by
  obtain ⟨kk, -, hkk, hstep⟩ := step_grad Φ q z
  have hτ := q.pos
  have hG : 0 ≤ cG := zero_le_one.trans one_le_cG
  have hd := ds_nonneg q z
  have hK := cK_nonneg D q
  have hM := cM_nonneg D q.n
  have hA := cA_nonneg Φ
  have hb := one_le_bq D q
  have h6 : 0 ≤ cG * cM D q.n * cA Φ := by positivity
  have n3 : ∀ w : Fin 3 → D.L2, ‖(WithLp.toLp 2 w : PiLp 2 fun _ : Fin 3 => D.L2)‖ ^ 2 = gsq w := fun w =>
    PiLp.norm_sq_eq_of_L2 _ _
  set y := fun ω' => dW W q.τ k ω' with hy
  -- the gradient
  have g1 := gauss_dW hW q.τ k (fun j => (WithLp.toLp 2 (kk j) : PiLp 2 fun _ : Fin 3 => D.L2)) q.F le_rfl (WithLp.toLp 2 (gr q z))
  have g2 : ∀ ω', (WithLp.toLp 2 (gr q z) : PiLp 2 fun _ : Fin 3 => D.L2) + ∑ j ∈ q.F, dW W q.τ k ω' j • WithLp.toLp 2 (kk j)
      = WithLp.toLp 2 (gr q z + ∑ j ∈ q.F, dW W q.τ k ω' j • kk j) := fun ω' => by
    have e3 : ∀ j, dW W q.τ k ω' j • (WithLp.toLp 2 (kk j) : PiLp 2 fun _ : Fin 3 => D.L2) = WithLp.toLp 2 (dW W q.τ k ω' j • kk j) :=
      fun j => rfl
    simp only [e3]
    rw [← WithLp.toLp_sum, ← WithLp.toLp_add]
  have g3 : ds q z + cG * q.τ * ∑ j ∈ q.F, gsq (kk j) ≤ kq Φ q * en2 q z := by
    have h1 : ∑ j ∈ q.F, gsq (kk j) ≤ cM D q.n * (cA Φ * en2 q z) := by
      refine (Finset.sum_le_sum fun j _ => hkk j).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((sum_G_le Φ q.F (vel q z)).trans (mul_le_mul_of_nonneg_left ?_ hA)) hM
      exact (one_le_en1 q z).trans (le_add_of_nonneg_right hd)
    have h2 : (q.τ : ℝ) ≤ 1 := by exact_mod_cast hq.le_one
    have h3 := en2_nonneg q z
    have h4 : ds q z ≤ en2 q z := le_add_of_nonneg_left (en1_nonneg q z)
    have h5 : 0 ≤ ∑ j ∈ q.F, gsq (kk j) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ en2 q z + cG * 1 * (cM D q.n * (cA Φ * en2 q z)) :=
          add_le_add h4 (mul_le_mul (mul_le_mul_of_nonneg_left h2 hG) h1 h5 (by linarith))
      _ = (1 + cG * cM D q.n * cA Φ) * en2 q z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold kq; linarith) h3
  set X1 := fun ω' => ENNReal.ofReal (gsq (gr q z + ∑ j ∈ q.F, dW W q.τ k ω' j • kk j)) with hX1
  set X2 := fun ω' => ENNReal.ofReal (‖jmp Φ q z (dW W q.τ k ω')‖ ^ 2) with hX2
  have gs : ∀ w : Fin 3 → D.L2, 0 ≤ gsq w := fun w => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m1 : ∫⁻ ω', X1 ω' ^ 4 ∂P ≤ ENNReal.ofReal (kq Φ q) ^ 4 * ENNReal.ofReal (en2 q z) ^ 4 := by
    simp only [g2, n3, zero_add] at g1
    calc _ = ∫⁻ ω', ENNReal.ofReal (gsq (gr q z + ∑ j ∈ q.F, dW W q.τ k ω' j • kk j) ^ 4) ∂P :=
          lintegral_congr fun ω' => (ENNReal.ofReal_pow (gs _) 4).symm
      _ ≤ _ := g1
      _ ≤ ENNReal.ofReal ((kq Φ q * en2 q z) ^ 4) := by
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ g3 4)
          have : 0 ≤ ∑ j ∈ q.F, gsq (kk j) := Finset.sum_nonneg fun _ _ => gs _
          exact add_nonneg hd (by positivity)
      _ = _ := by
          have hk := zero_le_one.trans (one_le_kq Φ q)
          rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hk, ENNReal.ofReal_pow (en2_nonneg q z)]
  have m1' : ∫⁻ ω', X1 ω' ∂P ≤ 1 + ENNReal.ofReal (kq Φ q) ^ 4 * ENNReal.ofReal (en2 q z) ^ 4 := by
    simpa using mean_one (p := 1) (by norm_num) m1
  have m2' : ∫⁻ ω', X2 ω' ∂P ≤ q.τ * (1 + ENNReal.ofReal (cG * cA Φ) ^ 4 * ENNReal.ofReal (en1 q z) ^ 4) := by
    have h1 := jmp_moment_state hW Φ (q := q) k z
    have := mean_scale (P := P) (X := X2) (t := q.τ) q.hτ (p := 1) (by norm_num)
      (A := ENNReal.ofReal (cG * cA Φ) ^ 4 * ENNReal.ofReal (en1 q z) ^ 4) (h1.trans (le_of_eq (by ring)))
    simpa using this
  have hX2m : Measurable X2 := by
    have h1 : Measurable fun ω' => jmp Φ q z (dW W q.τ k ω') := by
      have h2 : Measurable fun y : ι → ℝ => jmp Φ q z y :=
        ((cont_jmp Φ q).comp (continuous_const.prodMk continuous_id)).measurable
      intro S hS; exact dW_meas' hW q.τ k (h2 hS)
    exact (h1.norm.pow_const 2).ennreal_ofReal
  have p1 : ∀ ω', ENNReal.ofReal (‖vel q (nxt Φ q z (dW W q.τ k ω')) - vel q z‖ ^ 2)
      ≤ 2 * (q.τ : ℝ≥0∞) * X1 ω' + (q.τ * (2 * (ENNReal.ofReal (kq Φ q) * ENNReal.ofReal (en2 q z))) + 2 * X2 ω') := fun ω' => by
    set J := jmp Φ q z (dW W q.τ k ω') with hJ
    set u' := vel q (nxt Φ q z (dW W q.τ k ω')) with hu'
    have h1 := (hstep (dW W q.τ k ω')).2
    have h2 : ‖u' - vel q z‖ ^ 2 ≤ 2 * ‖u' - (vel q z + J)‖ ^ 2 + 2 * ‖J‖ ^ 2 := by
      have e : u' - vel q z = (u' - (vel q z + J)) + J := by abel
      have h3 := norm_add_le (u' - (vel q z + J)) J
      rw [e]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖u' - (vel q z + J)‖ - ‖J‖)]
    have h3 : (q.τ : ℝ) ^ 2 * (cK D q * ds q z) ≤ q.τ * (kq Φ q * en2 q z) := by
      have a1 : (q.τ : ℝ) ≤ 1 := by exact_mod_cast hq.le_one
      have a2 : cK D q * ds q z ≤ kq Φ q * en2 q z :=
        mul_le_mul (by unfold kq; linarith) (le_add_of_nonneg_left (en1_nonneg q z)) hd (zero_le_one.trans (one_le_kq Φ q))
      have a3 : 0 ≤ cK D q * ds q z := mul_nonneg hK hd
      calc _ = q.τ * (q.τ * (cK D q * ds q z)) := by ring
        _ ≤ q.τ * (1 * (kq Φ q * en2 q z)) := by gcongr
        _ = _ := by ring
    have h4 : ‖u' - vel q z‖ ^ 2 ≤ 2 * q.τ * gsq (gr q z + ∑ j ∈ q.F, dW W q.τ k ω' j • kk j)
        + (q.τ * (2 * (kq Φ q * en2 q z)) + 2 * ‖J‖ ^ 2) := by linarith
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    have hk := zero_le_one.trans (one_le_kq Φ q)
    have he := en2_nonneg q z
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (gs _)) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (p := q.τ) hτ.le,
      ENNReal.ofReal_mul (q := kq Φ q * en2 q z) (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (q := en2 q z) hk,
      ENNReal.ofReal_mul (q := ‖J‖ ^ 2) (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_coe_nnreal]
    have e2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [e2]
  refine (lintegral_mono p1).trans ?_
  have hmm : Measurable fun ω' => (q.τ : ℝ≥0∞) * (2 * (ENNReal.ofReal (kq Φ q) * ENNReal.ofReal (en2 q z))) + 2 * X2 ω' :=
    measurable_const.add (hX2m.const_mul 2)
  rw [lintegral_add_right _ hmm, lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ (by finiteness)]
  calc _ ≤ 2 * (q.τ : ℝ≥0∞) * (1 + ENNReal.ofReal (kq Φ q) ^ 4 * ENNReal.ofReal (en2 q z) ^ 4)
        + (q.τ * (2 * (ENNReal.ofReal (kq Φ q) * ENNReal.ofReal (en2 q z)))
          + 2 * (q.τ * (1 + ENNReal.ofReal (cG * cA Φ) ^ 4 * ENNReal.ofReal (en1 q z) ^ 4))) := by gcongr
    _ = _ := by ring

theorem jump_mean (T : ℝ≥0) {k : ℕ} (hk : k ≤ nst q T) :
    ∫⁻ ω, ENNReal.ofReal (‖uu Φ q h W (k + 1) ω - uu Φ q h W k ω‖ ^ 2) ∂P ≤ q.τ * (4 * KK Φ q h T + 2 * CJ Φ h T) := by
  have hf : Measurable fun p : D.H × (ι → ℝ) => ENNReal.ofReal (‖vel q (nxt Φ q p.1 p.2) - vel q p.1‖ ^ 2) := by
    have h1 : Measurable fun p : D.H × (ι → ℝ) => vel q (nxt Φ q p.1 p.2) := by
      intro S hS; exact measurable_nxt Φ q ((cont_vel q).measurable hS)
    have h2 : Measurable fun p : D.H × (ι → ℝ) => vel q p.1 := (cont_vel q).measurable.comp measurable_fst
    exact ((h1.sub h2).norm.pow_const 2).ennreal_ofReal
  refine (le_of_eq (law_step hW Φ q h k hf)).trans ((lintegral_mono fun ω => jump_state hW Φ hq k (zz Φ q h W k ω)).trans ?_)
  rw [lintegral_const_mul' _ _ (by finiteness)]
  gcongr
  have m1 := en1_aemeas hW Φ (q := q) hq h k
  have m2 := en2_meas hW Φ (q := q) h k
  have e2 := en2_moment hW Φ hq h T hk
  have e1 := en1_moment hW Φ hq h T hk
  have e3 : ∫⁻ ω, ENNReal.ofReal (en2 q (zz Φ q h W k ω)) ∂P ≤ 1 + C2 Φ q h T := by
    simpa using mean_one (p := 1) (by norm_num) e2
  have k1 := one_le_kq' Φ q
  set κ := ENNReal.ofReal (kq Φ q) with hκ
  have k4 : 1 ≤ κ ^ 4 := one_le_pow₀ k1
  have r1 : 1 + κ ^ 4 * C2 Φ q h T ≤ KK Φ q h T := by
    calc _ ≤ κ ^ 4 * 1 + κ ^ 4 * C2 Φ q h T := by rw [mul_one]; gcongr
      _ = _ := by unfold KK; ring
  have r2 : κ * (1 + C2 Φ q h T) ≤ KK Φ q h T := by
    unfold KK; gcongr; exact le_self_pow₀ k1 (by norm_num)
  have mm1 : Measurable fun ω => 2 * (1 + κ ^ 4 * ENNReal.ofReal (en2 q (zz Φ q h W k ω)) ^ 4) :=
    (measurable_const.add ((m2.pow_const 4).const_mul _)).const_mul 2
  have mm2 : Measurable fun ω => 2 * (κ * ENNReal.ofReal (en2 q (zz Φ q h W k ω))) := (m2.const_mul _).const_mul 2
  rw [lintegral_add_left mm1, lintegral_add_left mm2, lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left measurable_const, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
  calc _ ≤ 2 * (1 + κ ^ 4 * C2 Φ q h T) + (2 * (κ * (1 + C2 Φ q h T)) + 2 * (1 + ENNReal.ofReal (cG * cA Φ) ^ 4 * C1 Φ h T)) := by
        gcongr
    _ ≤ 2 * KK Φ q h T + (2 * KK Φ q h T + 2 * CJ Φ h T) := by unfold CJ; gcongr
    _ = _ := by ring

theorem XX_mean (T : ℝ≥0) : AEMeasurable (XX Φ q h W T) P ∧
    ∫⁻ ω, XX Φ q h W T ω ∂P ≤ (T + 1 : ℝ≥0) * (ENNReal.ofReal √q.τ * (5 * KK Φ q h T + 2 * CJ Φ h T)) := by
  have hs := Real.sqrt_nonneg (q.τ : ℝ)
  have hK := cK_nonneg D q
  have e : ∀ k ω, ENNReal.ofReal (√q.τ * (‖uu Φ q h W (k + 1) ω - uu Φ q h W k ω‖ ^ 2 + q.τ * (cK D q * ds q (zz Φ q h W k ω))))
      = ENNReal.ofReal √q.τ * (ENNReal.ofReal (‖uu Φ q h W (k + 1) ω - uu Φ q h W k ω‖ ^ 2)
        + q.τ * ENNReal.ofReal (cK D q * ds q (zz Φ q h W k ω))) := fun k ω => by
    rw [ENNReal.ofReal_mul hs, ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg q.pos.le (mul_nonneg hK (ds_nonneg q _))),
      ENNReal.ofReal_mul q.pos.le, ENNReal.ofReal_coe_nnreal]
  have mu : ∀ k, Measurable (uu Φ q h W k) := fun k => (cont_vel q).measurable.comp (zz_meas' hW Φ q h k)
  have ma : ∀ k, Measurable fun ω => ENNReal.ofReal (‖uu Φ q h W (k + 1) ω - uu Φ q h W k ω‖ ^ 2) := fun k =>
    (((mu (k + 1)).sub (mu k)).norm.pow_const 2).ennreal_ofReal
  have mb : ∀ k, Measurable fun ω => ENNReal.ofReal (cK D q * ds q (zz Φ q h W k ω)) := fun k =>
    (((cont_ds q).measurable.comp (zz_meas' hW Φ q h k)).const_mul _).ennreal_ofReal
  have hm : ∀ k, Measurable fun ω => ENNReal.ofReal (√q.τ * (‖uu Φ q h W (k + 1) ω - uu Φ q h W k ω‖ ^ 2
      + q.τ * (cK D q * ds q (zz Φ q h W k ω)))) := fun k => by
    simp only [e]; exact ((ma k).add ((mb k).const_mul _)).const_mul _
  refine ⟨(Finset.measurable_fun_sum _ fun k _ => hm k).aemeasurable, mean_sum hq (fun k => (hm k).aemeasurable) T fun k hk => ?_⟩
  simp only [e]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left (ma k), lintegral_const_mul' _ _ (by finiteness)]
  have h1 := jump_mean hW Φ hq h T hk.le
  have h2 : ∫⁻ ω, ENNReal.ofReal (cK D q * ds q (zz Φ q h W k ω)) ∂P ≤ KK Φ q h T := by
    have k1 := one_le_kq' Φ q
    have e3 : ∫⁻ ω, ENNReal.ofReal (en2 q (zz Φ q h W k ω)) ∂P ≤ 1 + C2 Φ q h T := by
      simpa using mean_one (p := 1) (by norm_num) (en2_moment hW Φ hq h T hk.le)
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (kq Φ q) * ENNReal.ofReal (en2 q (zz Φ q h W k ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (zero_le_one.trans (one_le_kq Φ q))]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (le_add_of_nonneg_left (en1_nonneg q _)) (ds_nonneg q _)
            (zero_le_one.trans (one_le_kq Φ q)))
          have h2 := one_le_bq D q
          have h3 := cM_nonneg D q.n
          have h4 := cA_nonneg Φ
          have h5 : 0 ≤ cG := zero_le_one.trans one_le_cG
          have h6 : 0 ≤ cG * cM D q.n * cA Φ := by positivity
          unfold kq; linarith
      _ = _ := lintegral_const_mul' _ _ (by finiteness)
      _ ≤ ENNReal.ofReal (kq Φ q) ^ 4 * (1 + C2 Φ q h T) := by gcongr; exact le_self_pow₀ k1 (by norm_num)
  calc _ ≤ ENNReal.ofReal √q.τ * (q.τ * (4 * KK Φ q h T + 2 * CJ Φ h T) + q.τ * KK Φ q h T) := by gcongr
    _ = _ := by ring

end

end NoFeller.Sch
