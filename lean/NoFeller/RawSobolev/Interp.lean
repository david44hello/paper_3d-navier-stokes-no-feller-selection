-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.Phys

@[expose] public section

/-!
# Interpolation: decay of a function and bounds for its derivatives give decay of the derivatives

The decay is measured by the powers of `(1 + ρ) / (1 + |y₃|)`.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

/-- `(1 + ρ) / (1 + |y₃|)`. -/
noncomputable def rat (x : TY) : ℝ := (1 + cylRad x.2) / (1 + |x.2 2|)

theorem rat_pos (x : TY) : 0 < rat x := by
  have := cylRad_nonneg x.2
  have := abs_nonneg (x.2 2)
  exact div_pos (by linarith) (by linarith)

theorem abs_coord_le_cylRad (y : E3) : |y 0| ≤ cylRad y ∧ |y 1| ≤ cylRad y :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (y 1)]), Real.abs_le_sqrt (by nlinarith [sq_nonneg (y 0)])⟩

theorem cylRad_shift (y : E3) (j : Fin 3) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    cylRad (y + h • EuclideanSpace.single j 1) ≤ cylRad y + 1 := by
  have hn := cylRad_nonneg y
  have hs := cylRad_sq y
  obtain ⟨a0, a1⟩ := abs_coord_le_cylRad y
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  fin_cases j
  · simp
    nlinarith [abs_le.1 a0, mul_nonneg h0 (sub_nonneg.2 (abs_le.1 a0).2), mul_nonneg hn (sub_nonneg.2 h1)]
  · simp
    nlinarith [abs_le.1 a1, mul_nonneg h0 (sub_nonneg.2 (abs_le.1 a1).2), mul_nonneg hn (sub_nonneg.2 h1)]
  · simp
    nlinarith

theorem rat_shift (x : TY) (j : Fin 3) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    rat (x + h • ey j) ≤ 4 * rat x := by
  have e : (x + h • ey j).2 = x.2 + h • EuclideanSpace.single j 1 := rfl
  have a := cylRad_shift x.2 j h0 h1
  have hn := cylRad_nonneg x.2
  have b : |x.2 2| ≤ |(x + h • ey j).2 2| + 1 := by
    have : (x + h • ey j).2 2 = x.2 2 + h * (if j = 2 then 1 else 0) := by
      rw [e]; simp [PiLp.single_apply, eq_comm]
    have h3 : x.2 2 = (x + h • ey j).2 2 + -(h * (if j = 2 then 1 else 0)) := by rw [this]; ring
    have h4 : |-(h * (if j = 2 then (1 : ℝ) else 0))| ≤ 1 := by
      split_ifs <;> simp [abs_of_nonneg h0, h1]
    calc _ = |(x + h • ey j).2 2 + -(h * (if j = 2 then 1 else 0))| := by rw [← h3]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have c := abs_nonneg ((x + h • ey j).2 2)
  have d := abs_nonneg (x.2 2)
  rw [← e] at a
  have k1 : 1 + cylRad (x + h • ey j).2 ≤ 2 * (1 + cylRad x.2) := by linarith
  have k2 : 1 + |x.2 2| ≤ 2 * (1 + |(x + h • ey j).2 2|) := by linarith
  rw [rat, rat, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  calc _ ≤ 2 * (1 + cylRad x.2) * (2 * (1 + |(x + h • ey j).2 2|)) :=
        mul_le_mul k1 k2 (by linarith) (by linarith)
    _ = _ := by ring

/-- A first derivative in terms of the size of the function and a bound of the second derivative. -/
theorem interp_line {f f' f'' : ℝ → ℝ} {M h : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t) (hM : ∀ t, |f'' t| ≤ M) (hh : 0 < h) :
    |f' 0| ≤ (|f h| + |f 0|) / h + M * h := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have s1 : ∀ t ∈ Icc (0 : ℝ) h, ‖f' t - f' 0‖ ≤ M * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => (hf' t).hasDerivWithinAt)
      fun t _ => hM t
  have s2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => f t - t * f' 0)
    (f' := fun t => f' t - 1 * f' 0) (a := 0) (b := h) (C := M * h)
    (fun t _ => ((hf t).sub ((hasDerivAt_id t).mul_const (f' 0))).hasDerivWithinAt)
    (fun t ht => by
      rw [one_mul]
      refine (s1 t (Ico_subset_Icc_self ht)).trans ?_
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2.le hM0) h (right_mem_Icc.2 hh.le)
  simp only [zero_mul, sub_zero, Real.norm_eq_abs] at s2
  have s3 : h * |f' 0| ≤ |f h| + |f 0| + M * h * h := by
    calc h * |f' 0| = |h * f' 0| := by rw [abs_mul, abs_of_pos hh]
      _ = |f h - f 0 - (f h - h * f' 0 - f 0)| := by ring_nf
      _ ≤ |f h - f 0| + |f h - h * f' 0 - f 0| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_sub _ _) s2
  rw [← sub_nonneg]
  have : (|f h| + |f 0|) / h + M * h - |f' 0| = (|f h| + |f 0| + M * h * h - h * |f' 0|) / h := by
    field_simp
  rw [this]; exact div_nonneg (by linarith) hh.le

theorem line_hasDerivAt {F : TY → ℝ} (hF : ContDiff ℝ ∞ F) (x v : TY) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (dd v F (x + t • v)) t := by
  have h1 := ((hF.differentiable (by simp)) (x + t • v)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact h1.comp_hasDerivAt t h2

theorem smooth_dds_univ {F : TY → ℝ} (hF : ContDiff ℝ ∞ F) (w : List (Fin 3)) :
    ContDiff ℝ ∞ (dds ey w F) :=
  contDiffOn_univ.1 (smooth_dds isOpen_univ hF.contDiffOn w)

theorem interp_decay {F : TY → ℝ} (hF : ContDiff ℝ ∞ F)
    (hb : ∀ w : List (Fin 3), ∃ M : ℝ, ∀ x, |dds ey w F x| ≤ M)
    (h0 : ∀ N : ℕ, ∃ C : ℝ, ∀ x, |F x| ≤ C * rat x ^ N) :
    ∀ (w : List (Fin 3)) (N : ℕ), ∃ C : ℝ, ∀ x, |dds ey w F x| ≤ C * rat x ^ N
  | [], N => h0 N
  | j :: w, N => by
    obtain ⟨C, hC⟩ := interp_decay hF hb h0 w (N + N)
    obtain ⟨M, hM⟩ := hb (j :: j :: w)
    obtain ⟨M₁, hM₁⟩ := hb (j :: w)
    have x₀ : TY := 0
    have hC0 : 0 ≤ C := by
      have h1 := (abs_nonneg _).trans (hC x₀)
      exact nonneg_of_mul_nonneg_left h1 (pow_pos (rat_pos _) _)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
    have hM10 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ x₀)
    refine ⟨M₁ + (C * 4 ^ (N + N) + C + M), fun x => ?_⟩
    have hr := rat_pos x
    have hrN : 0 < rat x ^ N := pow_pos hr N
    have hK : 0 ≤ C * 4 ^ (N + N) + C + M := by positivity
    by_cases h1 : 1 ≤ rat x
    · have : (1 : ℝ) ≤ rat x ^ N := one_le_pow₀ h1
      calc _ ≤ M₁ := hM₁ x
        _ ≤ M₁ + (C * 4 ^ (N + N) + C + M) := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by linarith) this
    · have h2 : rat x ^ N ≤ 1 := pow_le_one₀ hr.le (not_le.1 h1).le
      have s := smooth_dds_univ hF w
      have s' := smooth_dds_univ hF (j :: w)
      have hi := interp_line (f := fun t => dds ey w F (x + t • ey j))
        (f' := fun t => dds ey (j :: w) F (x + t • ey j))
        (f'' := fun t => dds ey (j :: j :: w) F (x + t • ey j)) (M := M) (h := rat x ^ N)
        (fun t => line_hasDerivAt s x (ey j) t) (fun t => line_hasDerivAt s' x (ey j) t)
        (fun t => hM _) hrN
      simp only [zero_smul, add_zero] at hi
      have b1 : |dds ey w F (x + rat x ^ N • ey j)| ≤ C * 4 ^ (N + N) * (rat x ^ N * rat x ^ N) := by
        calc _ ≤ C * rat (x + rat x ^ N • ey j) ^ (N + N) := hC _
          _ ≤ C * (4 * rat x) ^ (N + N) := by
            gcongr
            · exact (rat_pos _).le
            · exact rat_shift x j hrN.le h2
          _ = _ := by rw [mul_pow, ← pow_add]; ring
      have b2 : |dds ey w F x| ≤ C * (rat x ^ N * rat x ^ N) := by
        rw [← pow_add]; exact hC x
      calc _ ≤ _ := hi
        _ ≤ (C * 4 ^ (N + N) * (rat x ^ N * rat x ^ N) + C * (rat x ^ N * rat x ^ N)) / rat x ^ N
            + M * rat x ^ N := by gcongr
        _ = (C * 4 ^ (N + N) + C + M) * rat x ^ N := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hrN.le

/-! ### Words of derivatives and iterated derivatives -/

theorem dds_eq_iterated {U : ℝ → E3 → E3} (hU : ContDiff ℝ ∞ (Function.uncurry U)) (i : Fin 3) :
    ∀ w : List (Fin 3), ∃ m : Fin w.length → E3, (∀ l, ‖m l‖ ≤ 1) ∧ ∀ τ y,
      dds ey w (fun x => U x.1 x.2 i) (τ, y) = iteratedFDeriv ℝ w.length (U τ) y m i
  | [] => ⟨fun _ => 0, fun _ => by simp, fun τ y => by simp [dds]⟩
  | j :: w => by
    obtain ⟨m, hm, h⟩ := dds_eq_iterated hU i w
    refine ⟨Fin.cons (EuclideanSpace.single j 1) m, fun l => ?_, fun τ y => ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · simpa using hm l
    · have hs : ContDiff ℝ ∞ fun x : TY => U x.1 x.2 i :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp hU
      have h1 := line_hasDerivAt (smooth_dds_univ hs w) (τ, y) (ey j) 0
      have hUτ : ContDiff ℝ ∞ (U τ) := hU.comp (contDiff_const.prodMk contDiff_id)
      have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length (U τ)) y :=
        (hUτ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)) y
      have h3 := h2.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
      have h4 : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ w.length (U τ)
          (y + t • EuclideanSpace.single j 1) m i)
          (fderiv ℝ (iteratedFDeriv ℝ w.length (U τ)) y (EuclideanSpace.single j 1) m i) 0 := by
        have L := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => E3) E3 m))
        exact (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => E3) E3 m)).hasFDerivAt.comp_hasDerivAt
            0 h3)
      have e : (fun t : ℝ => dds ey w (fun x => U x.1 x.2 i) ((τ, y) + t • ey j))
          = fun t => iteratedFDeriv ℝ w.length (U τ) (y + t • EuclideanSpace.single j 1) m i := by
        funext t
        have : ((τ, y) + t • ey j : TY) = (τ, y + t • EuclideanSpace.single j 1) := by
          ext <;> simp [ey]
        rw [this, h]
      rw [e] at h1
      have := h1.unique h4
      simp only [zero_smul, add_zero] at this
      rw [dds, this]
      simp only [List.length_cons]
      rw [iteratedFDeriv_succ_apply_left]
      simp

theorem dds_bounded {U : ℝ → E3 → E3} (hU : ContDiff ℝ ∞ (Function.uncurry U))
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ τ y, ‖iteratedFDeriv ℝ k (U τ) y‖ ≤ C) (i : Fin 3)
    (w : List (Fin 3)) : ∃ M : ℝ, ∀ x, |dds ey w (fun x => U x.1 x.2 i) x| ≤ M := by
  obtain ⟨m, hm, h⟩ := dds_eq_iterated hU i w
  obtain ⟨C, hC⟩ := hb w.length
  refine ⟨C, fun x => ?_⟩
  rw [← Prod.mk.eta (p := x), h]
  calc _ ≤ ‖iteratedFDeriv ℝ w.length (U x.1) x.2 m‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖iteratedFDeriv ℝ w.length (U x.1) x.2‖ * ∏ l, ‖m l‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ w.length (U x.1) x.2‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => hm l
    _ ≤ C := by rw [mul_one]; exact hC _ _

end NoFeller.RawSob
