-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Field
public import NoFeller.LawsLimit.TimeInt
public import NoFeller.LocalPath.PressUniq
public import NoFeller.Stopped.BlowHilb

@[expose] public section

/-!
# The tensor `u ⊗ b` in `L²` and its pressure
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

theorem enorm_comp_le (y : E3) (i : Fin 3) : ‖y i‖ₑ ≤ ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have := EuclideanSpace.norm_eq y
  rw [this]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i))

theorem aesm (u : D.L2) : AEStronglyMeasurable (fun x => u x) D.vol := Lp.aestronglyMeasurable u

theorem aesm_comp (u : D.L2) (i : Fin 3) : AEStronglyMeasurable (fun x => u x i) D.vol :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (aesm u))

/-- `∫ |u|² |b|² ≤ h4 u · h4 b`. -/
theorem int_sq_sq_le (u b : D.L2) : ∫⁻ x, ‖u x‖ₑ ^ 2 * ‖b x‖ₑ ^ 2 ∂D.vol ≤ h4 D u * h4 D b := by
  have h := cs_sq D.vol ((aesm u).enorm.pow_const 2) ((aesm b).enorm.pow_const 2)
  have e : ∀ u : D.L2, ∫⁻ x, (‖u x‖ₑ ^ 2) ^ 2 ∂D.vol = h4 D u ^ 2 := fun u => by
    rw [h4_sq]; exact lintegral_congr fun x => by rw [← pow_mul]
  rw [e, e, ← mul_pow] at h
  by_contra hlt
  exact absurd h (not_le.2 (ENNReal.pow_lt_pow_left (by norm_num) (not_le.1 hlt)))

theorem prod_sq_le (u b : D.L2) (i k : Fin 3) :
    ∫⁻ x, ‖u x i * b x k‖ₑ ^ 2 ∂D.vol ≤ h4 D u * h4 D b := by
  refine (lintegral_mono fun x => ?_).trans (int_sq_sq_le u b)
  rw [enorm_mul, mul_pow]
  gcongr
  · exact enorm_comp_le _ i
  · exact enorm_comp_le _ k

theorem prod_memLp {u b : D.L2} (hu : h4 D u < ⊤) (hb : h4 D b < ⊤) (i k : Fin 3) :
    MemLp (fun x => u x i * b x k) 2 D.vol :=
  memLp_of_sq ((aesm_comp u i).mul (aesm_comp b k)) ((prod_sq_le u b i k).trans_lt (ENNReal.mul_lt_top hu hb))

open Classical in
/-- The tensor `u ⊗ b`, zero when it is not square integrable. -/
noncomputable def tens (u b : D.L2) : T2 D :=
  WithLp.toLp 2 fun p => if h : MemLp (fun x => u x p.1 * b x p.2) 2 D.vol then h.toLp else 0

theorem tens_ae {u b : D.L2} (hu : h4 D u < ⊤) (hb : h4 D b < ⊤) (i k : Fin 3) :
    tens u b (i, k) =ᵐ[D.vol] fun x => u x i * b x k := by
  have h := prod_memLp hu hb i k
  have h1 : tens u b (i, k) = h.toLp := by
    classical
    exact dite_eq_left h
  rw [h1]
  exact h.coeFn_toLp

theorem enorm_sq_T2 (T : T2 D) : ‖T‖ₑ ^ 2 = ∑ p, ‖T p‖ₑ ^ 2 := by
  have h1 : ∀ {E : Type} [NormedAddCommGroup E] (x : E), ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) :=
    fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h1, PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => (h1 _).symm

theorem enorm_sq_S2 (f : S2 D) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂D.vol := Stp.enorm_sq_Lp f

theorem tens_sq_le {u b : D.L2} (hu : h4 D u < ⊤) (hb : h4 D b < ⊤) :
    ‖tens u b‖ₑ ^ 2 ≤ 9 * (h4 D u * h4 D b) := by
  rw [enorm_sq_T2]
  have h1 : ∀ p : Fin 3 × Fin 3, ‖tens u b p‖ₑ ^ 2 ≤ h4 D u * h4 D b := fun p => by
    rw [enorm_sq_S2]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) (prod_sq_le u b p.1 p.2)
    filter_upwards [tens_ae hu hb p.1 p.2] with x hx
    rw [hx]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  simp

/-- The arithmetic-geometric inequality for the tensor. -/
theorem tens_le {u b : D.L2} (hu : h4 D u < ⊤) (hb : h4 D b < ⊤) {t : ℝ≥0} (ht : 0 < t) :
    ‖tens u b‖ₑ ≤ 3 * (t * h4 D u + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D b) := by
  have h1 := tens_sq_le hu hb
  by_contra hlt
  refine absurd h1 (not_le.2 (lt_of_le_of_lt ?_ (ENNReal.pow_lt_pow_left (by norm_num) (not_le.1 hlt))))
  have h2 : (t : ℝ≥0∞) * ((t⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, mul_inv_cancel₀ ht.ne', ENNReal.coe_one]
  calc 9 * (h4 D u * h4 D b) = 9 * ((t * ((t⁻¹ : ℝ≥0) : ℝ≥0∞)) * (h4 D u * h4 D b)) := by rw [h2, one_mul]
    _ = 9 * ((t * h4 D u) * (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D b)) := by ring
    _ ≤ 9 * ((t * h4 D u) * (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D b))
        + 9 * ((t * h4 D u) ^ 2 + (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D b) ^ 2
          + (t * h4 D u) * (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D b)) := le_self_add
    _ = _ := by ring

/-- The fourth powers of a difference. -/
theorem h4_sub_lt {u v : D.H} (hu : D.dissip u < ⊤) (hv : D.dissip v < ⊤) : h4 D (u - v).1 < ⊤ :=
  h4_lt ((dissip_sub_le u v).trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) hu, ENNReal.mul_lt_top (by simp) hv⟩))

theorem tens_sub {u b w : D.H} (hu : D.dissip u < ⊤) (hb : D.dissip b < ⊤) (hw : D.dissip w < ⊤) :
    tens u.1 b.1 - tens w.1 w.1 = tens (u - w).1 b.1 + tens w.1 (b - w).1 := by
  refine PiLp.ext fun p => ?_
  refine Lp.ext ?_
  have h1 := tens_ae (h4_lt hu) (h4_lt hb) p.1 p.2
  have h2 := tens_ae (h4_lt hw) (h4_lt hw) p.1 p.2
  have h3 := tens_ae (h4_sub_lt hu hw) (h4_lt hb) p.1 p.2
  have h4 := tens_ae (h4_lt hw) (h4_sub_lt hb hw) p.1 p.2
  have h5 : (tens u.1 b.1 - tens w.1 w.1) p = tens u.1 b.1 p - tens w.1 w.1 p := rfl
  have h6 : (tens (u - w).1 b.1 + tens w.1 (b - w).1) p = tens (u - w).1 b.1 p + tens w.1 (b - w).1 p := rfl
  rw [h5, h6]
  filter_upwards [Lp.coeFn_sub (tens u.1 b.1 p) (tens w.1 w.1 p),
    Lp.coeFn_add (tens (u - w).1 b.1 p) (tens w.1 (b - w).1 p), h1, h2, h3, h4,
    Lp.coeFn_sub u.1 w.1, Lp.coeFn_sub b.1 w.1] with x e1 e2 e3 e4 e5 e6 e7 e8
  have e9 : (u - w).1 x = u.1 x - w.1 x := e7
  have e10 : (b - w).1 x = b.1 x - w.1 x := e8
  rw [e1, e2, Pi.sub_apply, Pi.add_apply, e3, e4, e5, e6, e9, e10]
  simp only [PiLp.sub_apply]
  ring

/-! ### The pressure -/

theorem press_test {u b : D.L2} (hu : h4 D u < ⊤) (hb : h4 D b < ⊤) {φ : E3 → ℝ} (hφ : D.IsTest φ) :
    ∫ x, pressD D (tens u b) x * lapS φ x ∂D.vol
      = -∫ x, ∑ i, ∑ j, u x i * b x j * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) ∂D.vol := by
  rw [pressD_eq _ hφ]
  congr 1
  have hi : ∀ i k, Integrable (fun x => u x i * b x k * pd2 φ k i x) D.vol := fun i k =>
    (prod_memLp hu hb i k).integrable_mul ((isTest_pd2 hφ k i).memLp 2)
  have he : ∫ x, ∑ i, ∑ j, u x i * b x j * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
      x (EuclideanSpace.single i 1) ∂D.vol = ∑ i, ∑ k, ∫ x, u x i * b x k * pd2 φ k i x ∂D.vol := by
    refine (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k).trans ?_
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hi i k
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine integral_congr_ae ?_
  filter_upwards [tens_ae hu hb i k] with x hx
  rw [hx, pd2_comm hφ.smooth i k]

/-- The pressure is the image of the tensor. -/
theorem press_eq {u b : D.H} (hu : D.dissip u < ⊤) (hb : D.dissip b < ⊤) {p : E3 → ℝ}
    (hp : D.IsPressure₂ u b p) : p =ᵐ[D.vol] pressD D (tens u.1 b.1) := by
  refine press_unique hp.mem (Lp.memLp _) (fun φ hφ => ?_) fun hD => ?_
  · rw [hp.equation φ hφ, press_test (h4_lt hu) (h4_lt hb) hφ]
  · rw [hp.mean hD, pressD_mean hD]

theorem isPressure_iff {u : D.H} {p : E3 → ℝ} : D.IsPressure u p ↔ D.IsPressure₂ u u p :=
  ⟨fun h => ⟨h.mem, h.equation, h.mean⟩, fun h => ⟨h.mem, h.equation, h.mean⟩⟩

/-- A function that agrees with the image of the tensor is the pressure. -/
theorem isPressure_of_ae {u : D.H} (hu : D.dissip u < ⊤) {p : E3 → ℝ}
    (hp : p =ᵐ[D.vol] pressD D (tens u.1 u.1)) : D.IsPressure u p := by
  refine ⟨(memLp_congr_ae hp).2 (Lp.memLp _), fun φ hφ => ?_, fun hD => ?_⟩
  · rw [← press_test (h4_lt hu) (h4_lt hu) hφ]
    refine integral_congr_ae ?_
    filter_upwards [hp] with x hx
    rw [hx]
  · rw [integral_congr_ae hp, pressD_mean hD]

theorem enorm_pressD_le (T : T2 D) : ‖pressD D T‖ₑ ≤ 3 * ‖T‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_pressD_le T)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- The difference of two pressures. -/
theorem press_sub_le {u b w : D.H} (hu : D.dissip u < ⊤) (hb : D.dissip b < ⊤) (hw : D.dissip w < ⊤) {t : ℝ≥0}
    (ht : 0 < t) : ‖pressD D (tens u.1 b.1) - pressD D (tens w.1 w.1)‖ₑ
      ≤ 9 * (t * (h4 D b.1 + h4 D w.1) + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (h4 D (u - w).1 + h4 D (b - w).1)) := by
  rw [← map_sub, tens_sub hu hb hw]
  refine (enorm_pressD_le _).trans ?_
  have h1 := tens_le (h4_sub_lt hu hw) (h4_lt hb) (inv_pos.2 ht)
  have h2 := tens_le (h4_lt hw) (h4_sub_lt hb hw) ht
  rw [inv_inv] at h1
  calc 3 * ‖tens (u - w).1 b.1 + tens w.1 (b - w).1‖ₑ
      ≤ 3 * (‖tens (u - w).1 b.1‖ₑ + ‖tens w.1 (b - w).1‖ₑ) := by gcongr; exact enorm_add_le _ _
    _ ≤ 3 * (3 * (((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D (u - w).1 + t * h4 D b.1)
        + 3 * (t * h4 D w.1 + ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D (b - w).1)) := by gcongr
    _ = _ := by ring

theorem press_le {u b : D.H} (hu : D.dissip u < ⊤) (hb : D.dissip b < ⊤) :
    ‖pressD D (tens u.1 b.1)‖ₑ ≤ 9 * (h4 D u.1 + h4 D b.1) := by
  refine (enorm_pressD_le _).trans ?_
  have h1 := tens_le (h4_lt hu) (h4_lt hb) one_pos
  calc _ ≤ 3 * (3 * ((1 : ℝ≥0) * h4 D u.1 + (((1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * h4 D b.1)) := by gcongr
    _ = _ := by simp; ring

end NoFeller.Lim
