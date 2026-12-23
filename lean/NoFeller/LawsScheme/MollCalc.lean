-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Prod
public import NoFeller.LawsScheme.Resolv
public import NoFeller.Center.Prevalent
public import NoFeller.LocalPath.PressUniq
import Mathlib

@[expose] public section

/-!
# The mollifier as a bounded operator

`J = mollL n` is a contraction, symmetric, commutes with translations, gains one derivative (with a
constant that depends on `n`), moves a field with a gradient by at most `|∇u|/(n+3)`, and does not raise
weighted energies by more than a small amount.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal ContDiff Topology Convolution

variable {D : Dom}

theorem le_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

/-! ### Translations of a field with a gradient -/

theorem tder_at {v : E3} {u w : D.L2} (h : TDer v u w) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => D.tr (s • v) u) (D.tr (s₀ • v) w) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ => D.tr ((s - s₀) • v) u) w s₀ := by
    have h2 : HasDerivAt (fun s : ℝ => D.tr (s • v) u) w (s₀ - s₀) := by rw [sub_self]; exact h
    have h3 := HasDerivAt.scomp (h := fun s : ℝ => s - s₀) s₀ h2 ((hasDerivAt_id' s₀).sub_const s₀)
    rw [one_smul] at h3
    exact h3
  have h4 := ((D.tr (s₀ • v)).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt s₀ h1
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change D.tr (s • v) u = D.tr (s₀ • v) (D.tr ((s - s₀) • v) u)
  rw [D.tr_tr, ← add_smul, add_sub_cancel]

theorem norm_tr_dir {v : E3} {u w : D.L2} (h : TDer v u w) (s : ℝ) : ‖D.tr (s • v) u - u‖ ≤ ‖w‖ * |s| := by
  have h1 := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖w‖)
    (fun r _ => (tder_at h r).hasDerivWithinAt) (fun r _ => ((D.tr (r • v)).norm_map w).le)
    left_mem_uIcc right_mem_uIcc
  simpa [D.tr_zero] using h1

/-- `|u(· + y) - u| ≤ |y| |∇u|`. -/
theorem norm_tr_sub_le {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) (y : E3) :
    ‖D.tr y u - u‖ ≤ ‖y‖ * √(gsq g) := by
  have h1 : ∀ i, ‖D.tr (y i • ej i) u - u‖ ≤ ‖g i‖ * |y i| := fun i => norm_tr_dir (tder_of_weakGrad h i) (y i)
  have e : y = y 0 • ej 0 + (y 1 • ej 1 + y 2 • ej 2) := by
    have := sum_single y
    rw [Fin.sum_univ_three] at this
    rw [← add_assoc]; exact this.symm
  have h2 : D.tr y u - u = D.tr (y 0 • ej 0) (D.tr (y 1 • ej 1) (D.tr (y 2 • ej 2) u - u))
      + D.tr (y 0 • ej 0) (D.tr (y 1 • ej 1) u - u) + (D.tr (y 0 • ej 0) u - u) := by
    conv_lhs => rw [e]
    simp only [map_sub, ← D.tr_tr]
    abel
  have h3 : ‖D.tr y u - u‖ ≤ ∑ i, |y i| * ‖g i‖ := by
    rw [h2, Fin.sum_univ_three]
    refine (norm_add₃_le).trans ?_
    rw [(D.tr _).norm_map, (D.tr _).norm_map, (D.tr _).norm_map]
    linarith [h1 0, h1 1, h1 2]
  refine h3.trans ?_
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |y i|) fun i => ‖g i‖
  have h5 : ∑ i, |y i| ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs]
  rw [h5] at h4
  refine le_of_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (gsq_nonneg g)]
  exact h4

/-! ### The operator -/

theorem norm_moll_le (φ : ContDiffBump (0 : E3)) (u : D.L2) : ‖D.moll φ u‖ ≤ ‖u‖ := by
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const ‖u‖)
    (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_smul, (D.tr (-y)).norm_map, Real.norm_of_nonneg (φ.nonneg_normed y)]
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Mollification at the level `n`. -/
noncomputable def mollL (D : Dom) (n : ℕ) : D.L2 →L[ℝ] D.L2 :=
  LinearMap.mkContinuous
    { toFun := D.moll (bump n)
      map_add' := fun u v => by
        simp only [Dom.moll, map_add, smul_add]
        exact integral_add (D.integrable_moll _ u) (D.integrable_moll _ v)
      map_smul' := fun c u => by
        simp only [Dom.moll, map_smul, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun y => smul_comm _ _ _) }
    1 fun u => by rw [one_mul]; exact norm_moll_le _ u

theorem mollL_eq (n : ℕ) (u : D.L2) : mollL D n u = D.moll (bump n) u := rfl

theorem norm_mollL_le (n : ℕ) (u : D.L2) : ‖mollL D n u‖ ≤ ‖u‖ := norm_moll_le _ u

theorem mollL_tr (n : ℕ) (y : E3) (u : D.L2) : mollL D n (D.tr y u) = D.tr y (mollL D n u) :=
  (D.tr_moll (bump n) y u).symm

theorem mollL_weakGrad (n : ℕ) {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) :
    D.IsWeakGrad (mollL D n u) fun i => mollL D n (g i) := weakGrad_clm h _ fun y => mollL_tr n y u

theorem mollL_mem (n : ℕ) {u : D.L2} (h : u ∈ D.sol) : mollL D n u ∈ D.sol := D.moll_mem_sol _ h

theorem mollL_symm (n : ℕ) (u v : D.L2) : (inner ℝ (mollL D n u) v : ℝ) = inner ℝ u (mollL D n v) := by
  rw [mollL_eq, mollL_eq, Dom.moll, Dom.moll, real_inner_comm, ← integral_inner (D.integrable_moll _ u),
    ← integral_inner (D.integrable_moll _ v), ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_smul_right, neg_neg, (bump n).normed_neg]
  congr 1
  rw [real_inner_comm, ← (D.tr (-y)).inner_map_map, D.tr_tr, neg_add_cancel, D.tr_zero]

/-- `|J u - u| ≤ |∇u|/(n+3)`. -/
theorem norm_mollL_sub_le (n : ℕ) {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) :
    ‖mollL D n u - u‖ ≤ (bump n).rOut * √(gsq g) := by
  refine D.norm_moll_sub_le (bump n) u fun y hy => ?_
  refine (norm_tr_sub_le h (-y)).trans ?_
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_right hy.le (Real.sqrt_nonneg _)

theorem norm_mollL_sub_le_two (n : ℕ) (u : D.L2) : ‖mollL D n u - u‖ ≤ 2 * ‖u‖ := D.norm_moll_sub_le_two _ u

theorem tendsto_mollL (u : D.L2) : Tendsto (fun n => mollL D n u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (D.tendsto_moll u)
  rw [ENNReal.toReal_zero] at h3
  exact h3.congr fun n => by simp [mollL_eq]

/-! ### Weighted energies -/

/-- The weighted energy of a translate. -/
theorem weighted_tr {χ : E3 → ℝ} (h : Wt D χ) (y : E3) (g : D.L2) :
    (inner ℝ (mulB D E3 h.bd (D.tr (-y) g)) (D.tr (-y) g) : ℝ) = inner ℝ (mulB D E3 (h.bd.shift y) g) g := by
  have hp : D.Per fun x => χ (x + y) := fun hD k x => by
    change χ (x + latt k + y) = χ (x + y)
    rw [show x + latt k + y = x + y + latt k by abel]; exact h.per hD k _
  have h1 := trG_mulB (D := D) (h.bd.shift y) hp (-y) g
  have h2 : mulB D E3 ((h.bd.shift y).shift (-y)) (D.tr (-y) g) = mulB D E3 h.bd (D.tr (-y) g) :=
    mulB_congr _ _ (fun x => by simp) _
  rw [← h2]
  change (inner ℝ (mulB D E3 ((h.bd.shift y).shift (-y)) (trG D E3 (-y) g)) (D.tr (-y) g) : ℝ) = _
  rw [← h1]
  exact (D.tr (-y)).inner_map_map _ _

theorem inner_mulB_nonneg {χ : E3 → ℝ} (h : Bd χ) (h0 : ∀ x, 0 ≤ χ x) (u : D.L2) :
    0 ≤ (inner ℝ (mulB D E3 h u) u : ℝ) := by
  rw [inner_mulB]
  exact integral_nonneg fun x => mul_nonneg (h0 x) real_inner_self_nonneg

theorem inner_mulB_le_half {χ : E3 → ℝ} (h : Bd χ) (h0 : ∀ x, 0 ≤ χ x) (u v : D.L2) :
    (inner ℝ (mulB D E3 h u) v : ℝ) ≤ (inner ℝ (mulB D E3 h u) u + inner ℝ (mulB D E3 h v) v) / 2 := by
  have h1 := inner_mulB_nonneg h h0 (u - v)
  have h2 : (inner ℝ (mulB D E3 h v) u : ℝ) = inner ℝ (mulB D E3 h u) v := by
    rw [mulB_symm, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, h2] at h1
  linarith

/-- Mollification raises a weighted energy by at most a small amount (Jensen). -/
theorem weighted_moll_le {χ : E3 → ℝ} (h : Wt D χ) (h0 : ∀ x, 0 ≤ χ x) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) (n : ℕ) (g : D.L2) :
    (inner ℝ (mulB D E3 h.bd (mollL D n g)) (mollL D n g) : ℝ)
      ≤ inner ℝ (mulB D E3 h.bd g) g + C * (bump n).rOut * ‖g‖ ^ 2 := by
  set φ := bump n
  set a := mollL D n g with ha
  set q : ℝ := inner ℝ (mulB D E3 h.bd a) a with hq
  set r : ℝ := inner ℝ (mulB D E3 h.bd g) g + C * φ.rOut * ‖g‖ ^ 2 with hr
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : q = ∫ y, φ.normed volume y * inner ℝ (mulB D E3 h.bd a) (D.tr (-y) g) := by
    conv_lhs => rw [hq, ha, mollL_eq, Dom.moll]
    rw [← integral_inner (D.integrable_moll φ g)]
    exact integral_congr_ae (Eventually.of_forall fun y => inner_smul_right _ _ _)
  have h2 : ∀ y, ‖y‖ < φ.rOut → (inner ℝ (mulB D E3 h.bd a) (D.tr (-y) g) : ℝ) ≤ (q + r) / 2 := by
    intro y hy
    refine (inner_mulB_le_half h.bd h0 a (D.tr (-y) g)).trans ?_
    rw [weighted_tr h y g]
    have h3 : (inner ℝ (mulB D E3 (h.bd.shift y) g) g : ℝ) - inner ℝ (mulB D E3 h.bd g) g
        ≤ C * φ.rOut * ‖g‖ ^ 2 := by
      have hd : Bd fun x => χ (x + y) - χ x :=
        ⟨by have := h.smooth.continuous; fun_prop, C * ‖y‖, fun x => h.lip hC x y⟩
      rw [← inner_sub_left, mulB_sub_apply (h.bd.shift y) h.bd hd fun x => rfl]
      refine (real_inner_le_norm _ _).trans ?_
      have h4 := norm_mulB_le (D := D) hd (fun x => h.lip hC x y) g
      calc _ ≤ C * ‖y‖ * ‖g‖ * ‖g‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ = C * ‖y‖ * ‖g‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have h5 : q ≤ (q + r) / 2 := by
    have hcont : Continuous fun y : E3 => (inner ℝ (mulB D E3 h.bd a) (D.tr (-y) g) : ℝ) :=
      continuous_const.inner ((D.continuous_tr g).comp continuous_neg)
    have i1 : Integrable fun y => φ.normed volume y * (inner ℝ (mulB D E3 h.bd a) (D.tr (-y) g) : ℝ) :=
      Continuous.integrable_of_hasCompactSupport (φ.continuous_normed.mul hcont)
        φ.hasCompactSupport_normed.mul_right
    calc q = _ := h1
      _ ≤ ∫ y, φ.normed volume y * ((q + r) / 2) := by
        refine integral_mono i1 (φ.integrable_normed.mul_const _) fun y => ?_
        by_cases hy : ‖y‖ < φ.rOut
        · exact mul_le_mul_of_nonneg_left (h2 y hy) (φ.nonneg_normed y)
        · have : φ.normed (volume : Measure E3) y = 0 := by
            by_contra hne
            have : y ∈ Function.support (φ.normed (volume : Measure E3)) := hne
            rw [φ.support_normed_eq, mem_ball_zero_iff] at this
            exact hy this
          simp [this]
      _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  linarith

/-! ### Bounds with one derivative -/

section conv

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem conv_sup (L : G →L[ℝ] E3 →L[ℝ] F) {k : E3 → G} {M : ℝ} (hM : ∀ t, ‖k t‖ ≤ M)
    (hk : Function.support k ⊆ Metric.ball 0 (1 / 2)) (u : D.L2) (x : E3) :
    ‖(k ⋆[L, volume] D.ext u) x‖
      ≤ √((‖L‖ₑ * ENNReal.ofReal M) ^ 2 * volume (Metric.ball (0 : E3) (1 / 2))).toReal * ‖u‖ := by
  set A := (‖L‖ₑ * ENNReal.ofReal M) ^ 2 * volume (Metric.ball (0 : E3) (1 / 2)) with hA
  have fin : A < ⊤ := Dom.conv_const_lt_top L M
  have h : ‖(k ⋆[L, volume] D.ext u) x‖ₑ ^ 2 ≤ A * ‖u‖ₑ ^ 2 :=
    (D.conv_bound u L hM hk x).trans (by rw [hA]; gcongr; exact D.loc_le u x)
  have h2 : ‖(k ⋆[L, volume] D.ext u) x‖ ^ 2 ≤ A.toReal * ‖u‖ ^ 2 := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top fin.ne (by finiteness)) h
    simpa using this
  refine le_of_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; exact h2

theorem conv_l2 (L : G →L[ℝ] E3 →L[ℝ] F) {k : E3 → G} {M : ℝ} (hM : ∀ t, ‖k t‖ ≤ M)
    (hk : Function.support k ⊆ Metric.ball 0 (1 / 2)) : ∃ A : ℝ≥0, ∀ u : D.L2,
    ∫⁻ x, ‖(k ⋆[L, volume] D.ext u) x‖ₑ ^ 2 ∂D.vol ≤ A * ‖u‖ₑ ^ 2 := by
  refine ⟨((‖L‖ₑ * ENNReal.ofReal M) ^ 2 * volume (Metric.ball (0 : E3) (1 / 2))
    * volume (Metric.ball (0 : E3) (1 / 2))).toNNReal, fun u => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_lt_top (Dom.conv_const_lt_top L M)
    Metric.isBounded_ball.measure_lt_top).ne]
  refine (lintegral_mono fun x => D.conv_bound u L hM hk x).trans ?_
  have m : Measurable (D.loc u) := (D.measurable_loc u).lintegral_prod_right'
  rw [lintegral_const_mul _ m, D.lintegral_loc, mul_assoc, mul_assoc, mul_assoc]

end conv

theorem bump_sub (n : ℕ) : Function.support ((bump n).normed (volume : Measure E3)) ⊆ Metric.ball 0 (1 / 2) :=
  (subset_tsupport _).trans (bump_support (bump_lt n))

theorem bump_sub' (n : ℕ) :
    Function.support (fderiv ℝ ((bump n).normed (volume : Measure E3))) ⊆ Metric.ball 0 (1 / 2) :=
  (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans (bump_support (bump_lt n)))

/-- Uniform bounds for the smooth representative and its derivative. -/
theorem exists_rep_sup (D : Dom) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : D.L2) (x : E3),
    ‖D.mollRep (bump n) u x‖ ≤ C * ‖u‖ ∧ ‖fderiv ℝ (D.mollRep (bump n) u) x‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM⟩ := bump_bounded (bump n)
  obtain ⟨M', hM'⟩ := bump_fderiv_bounded (bump n)
  obtain ⟨A, hA0, h1⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : D.L2) (x : E3), ‖D.mollRep (bump n) u x‖ ≤ A * ‖u‖ :=
    ⟨_, Real.sqrt_nonneg _, conv_sup (D := D) (ContinuousLinearMap.lsmul ℝ ℝ) hM (bump_sub n)⟩
  obtain ⟨B, h2⟩ : ∃ B : ℝ, ∀ (u : D.L2) (x : E3), ‖fderiv ℝ (D.mollRep (bump n) u) x‖ ≤ B * ‖u‖ :=
    ⟨_, fun u x => by
      rw [D.fderiv_mollRep]
      exact conv_sup (D := D) ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3) hM' (bump_sub' n) u x⟩
  exact ⟨max A B, le_max_of_le_left hA0, fun u x => ⟨(h1 u x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    (h2 u x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩

theorem perRep (n : ℕ) (u : D.L2) : Stp.Per D (D.mollRep (bump n) u) :=
  ⟨D.mollRep_contDiff _ u, fun hD => D.mollRep_periodic hD _ u⟩

theorem mollL_ae (n : ℕ) (u : D.L2) : mollL D n u =ᵐ[D.vol] D.mollRep (bump n) u := D.moll_ae (bump_lt n) u

/-- The gradient of the mollified field. -/
theorem exists_mollG (n : ℕ) (u : D.L2) : ∃ k : Fin 3 → D.L2, D.IsWeakGrad (mollL D n u) k ∧
    ∀ i, k i =ᵐ[D.vol] fun x => fderiv ℝ (D.mollRep (bump n) u) x (ej i) := by
  have hm : ∀ i, MemLp (fun x => fderiv ℝ (D.mollRep (bump n) u) x (ej i)) 2 D.vol := fun i =>
    (ContinuousLinearMap.apply ℝ E3 (ej i)).comp_memLp' (D.fderiv_mollRep_memLp (bump_lt n) u)
  refine ⟨fun i => (hm i).toLp _, fun φ hφ i => ?_, fun i => (hm i).coeFn_toLp⟩
  have h1 := integral_parts hφ (perRep n u) (ej i)
  have e1 : ∫ x, inner ℝ ((hm i).toLp _ x) (φ x) ∂D.vol
      = ∫ x, inner ℝ (φ x) (fderiv ℝ (D.mollRep (bump n) u) x (ej i)) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [(hm i).coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  have e2 : ∫ x, inner ℝ (mollL D n u x) (fderiv ℝ φ x (ej i)) ∂D.vol
      = ∫ x, inner ℝ (fderiv ℝ φ x (ej i)) (D.mollRep (bump n) u x) ∂D.vol := by
    refine integral_congr_ae ?_
    filter_upwards [mollL_ae n u] with x hx
    rw [hx, real_inner_comm]
  rw [e1, e2, h1]

/-- Mollification gains a derivative. -/
theorem exists_mollG_le (D : Dom) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : D.L2, ∃ k : Fin 3 → D.L2,
    D.IsWeakGrad (mollL D n u) k ∧ gsq k ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨M', hM'⟩ := bump_fderiv_bounded (bump n)
  obtain ⟨A, hA⟩ := conv_l2 (D := D) ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3) hM' (bump_sub' n)
  refine ⟨3 * A, by positivity, fun u => ?_⟩
  obtain ⟨k, hk, hk2⟩ := exists_mollG n u
  refine ⟨k, hk, ?_⟩
  have h1 : ∀ i, ‖k i‖ ^ 2 ≤ A * ‖u‖ ^ 2 := by
    intro i
    have h2 : ‖k i‖ₑ ^ 2 ≤ A * ‖u‖ₑ ^ 2 := by
      rw [D.enorm_sq]
      refine le_trans (lintegral_mono_ae ?_) (hA u)
      filter_upwards [hk2 i] with x hx
      rw [hx, ← D.fderiv_mollRep]
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      simp
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (by finiteness)) h2
    simpa using this
  rw [gsq, Fin.sum_univ_three]
  linarith [h1 0, h1 1, h1 2]

/-! ### The components of the smooth representative as weights -/

/-- The component `i` of the mollified field. -/
noncomputable def bw (D : Dom) (n : ℕ) (u : D.L2) (i : Fin 3) (x : E3) : ℝ := D.mollRep (bump n) u x i

theorem fderiv_bw (n : ℕ) (u : D.L2) (i : Fin 3) (x v : E3) :
    fderiv ℝ (bw D n u i) x v = fderiv ℝ (D.mollRep (bump n) u) x v i := by
  have h1 : DifferentiableAt ℝ (D.mollRep (bump n) u) x :=
    (D.mollRep_contDiff (bump n) u).differentiable (by simp) x
  have h2 := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x h1.hasFDerivAt).fderiv
  have h3 : bw D n u i = (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) ∘ D.mollRep (bump n) u := rfl
  rw [h3, h2]; rfl

theorem bw_bounds {n : ℕ} {C : ℝ} (hC : ∀ (u : D.L2) (x : E3), ‖D.mollRep (bump n) u x‖ ≤ C * ‖u‖
    ∧ ‖fderiv ℝ (D.mollRep (bump n) u) x‖ ≤ C * ‖u‖) (u : D.L2) (i : Fin 3) (x : E3) :
    ‖bw D n u i x‖ ≤ C * ‖u‖ ∧ ‖fderiv ℝ (bw D n u i) x‖ ≤ C * ‖u‖ := by
  refine ⟨(PiLp.norm_apply_le _ i).trans (hC u x).1, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC u x).2) fun v => ?_
  rw [fderiv_bw]
  exact ((PiLp.norm_apply_le _ i).trans (ContinuousLinearMap.le_opNorm _ _)).trans
    (mul_le_mul_of_nonneg_right (hC u x).2 (norm_nonneg _))

theorem wt_bw (n : ℕ) (u : D.L2) (i : Fin 3) : Wt D (bw D n u i) := by
  obtain ⟨C, hC0, hC⟩ := exists_rep_sup D n
  refine ⟨?_, ⟨C * ‖u‖, fun x => (bw_bounds hC u i x).1⟩, ⟨C * ‖u‖, fun x => (bw_bounds hC u i x).2⟩, ?_⟩
  · exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp (D.mollRep_contDiff (bump n) u)).of_le (by simp)
  · intro hD k x
    simp only [bw, D.mollRep_periodic hD]

theorem bw_sub (n : ℕ) (u v : D.L2) (i : Fin 3) (x : E3) : bw D n (u - v) i x = bw D n u i x - bw D n v i x := by
  have h1 : D.mollRep (bump n) (u - v) x = D.mollRep (bump n) u x - D.mollRep (bump n) v x := by
    have ex : ∀ w : D.L2, Integrable fun y => (bump n).normed volume y • D.ext w (x - y) := fun w =>
      (bump n).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (bump n).continuous_normed (D.locallyIntegrable_ext w) x
    have e : ∀ w : D.L2, D.mollRep (bump n) w x = ∫ y, (bump n).normed volume y • D.ext w (x - y) := fun w => rfl
    rw [e, e, e, ← integral_sub (ex u) (ex v)]
    refine integral_congr_ae ?_
    have h2 := (Measure.measurePreserving_sub_left (volume : Measure E3) x).quasiMeasurePreserving.ae
      (D.ext_sub_ae u v)
    filter_upwards [h2] with y hy
    rw [hy, smul_sub]
  simp [bw, h1]

end NoFeller.Sch
