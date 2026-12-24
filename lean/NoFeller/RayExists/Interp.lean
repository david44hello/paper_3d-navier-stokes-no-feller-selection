-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RespCont
public import NoFeller.Flat.CurvedInverse

@[expose] public section

/-!
# Families that are polynomials in `ε`

The coefficients of the row and the sources are polynomials in `ε` of degree at most three. By
interpolation at four values of `ε` they are continuous in the norms of the source space.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A polynomial in `ε` of degree at most `n` with smooth coefficients. -/
def PF (n : ℕ) (ff : ℝ → Pt → ℝ) : Prop :=
  ∃ cc : ℕ → Pt → ℝ, (∀ k, Sm (cc k)) ∧ ∀ e, ∀ x ∈ ages, ff e x = ∑ k ∈ Finset.range (n + 1), e ^ k * cc k x

theorem PF.congr {n : ℕ} {f1 f2 : ℝ → Pt → ℝ} (h : PF n f1) (he : ∀ e, ∀ x ∈ ages, f2 e x = f1 e x) : PF n f2 := by
  obtain ⟨cc, h1, h2⟩ := h
  exact ⟨cc, h1, fun e x hx => (he e x hx).trans (h2 e x hx)⟩

theorem PF.mono {n m : ℕ} {f1 : ℝ → Pt → ℝ} (h : PF n f1) (hm : n ≤ m) : PF m f1 := by
  obtain ⟨cc, h1, h2⟩ := h
  refine ⟨fun k => if k < n + 1 then cc k else fun _ => 0, fun k => ?_, fun e x hx => ?_⟩
  · by_cases hk : k < n + 1
    · simpa only [if_pos hk] using h1 k
    · simpa only [if_neg hk] using (contDiffOn_const : Sm fun _ => 0)
  · rw [h2 e x hx, ← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ m + 1))]
    · exact Finset.sum_congr rfl fun k hk => by beta_reduce; rw [if_pos (Finset.mem_range.1 hk)]
    · intro k _ hk
      beta_reduce
      rw [if_neg (fun h => hk (Finset.mem_range.2 h)), mul_zero]

theorem PF.const {g : Pt → ℝ} (hg : Sm g) : PF 0 fun _ => g :=
  ⟨fun _ => g, fun _ => hg, fun e x _ => by simp⟩

theorem PF.add {n : ℕ} {f1 f2 : ℝ → Pt → ℝ} (h1 : PF n f1) (h2 : PF n f2) : PF n fun e x => f1 e x + f2 e x := by
  obtain ⟨c1, a1, b1⟩ := h1
  obtain ⟨c2, a2, b2⟩ := h2
  refine ⟨fun k x => c1 k x + c2 k x, fun k => (a1 k).add (a2 k), fun e x hx => ?_⟩
  beta_reduce
  rw [b1 e x hx, b2 e x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem PF.smul {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) {g : Pt → ℝ} (hg : Sm g) : PF n fun e x => g x * f1 e x := by
  obtain ⟨c1, a1, b1⟩ := h1
  refine ⟨fun k x => g x * c1 k x, fun k => hg.mul (a1 k), fun e x hx => ?_⟩
  beta_reduce
  rw [b1 e x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem PF.eps {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) : PF (n + 1) fun e x => e * f1 e x := by
  obtain ⟨c1, a1, b1⟩ := h1
  refine ⟨fun k => if k = 0 then fun _ => 0 else c1 (k - 1), fun k => ?_, fun e x hx => ?_⟩
  · by_cases hk : k = 0
    · simpa only [if_pos hk] using (contDiffOn_const : Sm fun _ => 0)
    · simpa only [if_neg hk] using a1 _
  · beta_reduce
    rw [b1 e x hx, Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
    simp only [if_pos, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ => by simp [pow_succ]; ring

theorem PF.cmul {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) (c : ℝ) : PF n fun e x => c * f1 e x :=
  h1.smul (contDiffOn_const (c := c))

theorem PF.sub {n : ℕ} {f1 f2 : ℝ → Pt → ℝ} (h1 : PF n f1) (h2 : PF n f2) : PF n fun e x => f1 e x - f2 e x :=
  (h1.add (h2.cmul (-1))).congr fun e x _ => by ring

theorem pd_sum {I : Type} (s : Finset I) {f1 : I → Pt → ℝ} (h : ∀ i, Sm (f1 i)) (j : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd j (fun y => ∑ i ∈ s, f1 i y) x = ∑ i ∈ s, pd j (f1 i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pd]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [pd_add (h a) (ContDiffOn.sum fun i _ => h i) j hx, ih]

theorem PF.pd {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) (j : Fin 3) : PF n fun e => pd j (f1 e) := by
  obtain ⟨c1, a1, b1⟩ := h1
  refine ⟨fun k => NoFeller.pd j (c1 k), fun k => (a1 k).pd j, fun e x hx => ?_⟩
  beta_reduce
  rw [pd_congr (b1 e) j x hx, pd_sum _ (fun k => (contDiffOn_const (c := e ^ k)).mul (a1 k)) j hx]
  exact Finset.sum_congr rfl fun k _ => pd_const_mul (a1 k) _ j hx

theorem PF.dil {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) : PF n fun e => dil (f1 e) :=
  (((h1.pd 1).smul sm_eta).add ((h1.pd 2).smul (contDiffOn_const.mul sm_age)))

theorem PF.radial {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) : PF (n + 1) fun e => radial e (f1 e) :=
  ((h1.pd 0).mono (Nat.le_succ n)).sub ((h1.dil.add h1).eps)

theorem PF.sm {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) (e : ℝ) : Sm (f1 e) := by
  obtain ⟨c1, a1, b1⟩ := h1
  exact ((ContDiffOn.sum fun k _ => (contDiffOn_const (c := e ^ k)).mul (a1 k)) : Sm fun x => ∑ k ∈ Finset.range (n + 1),
    e ^ k * c1 k x).congr (b1 e)

theorem pf_vel {ph : Pt → ℝ} (h : Sm ph) (i : Fin 2) : PF 1 fun e => vel e ph i := by
  fin_cases i
  · exact ((PF.const ((h.pd 1).neg)).mono (Nat.zero_le 1)).congr fun e x _ => rfl
  · exact (((PF.const (h.pd 0)).mono (Nat.zero_le 1)).add ((PF.const (h.sub h.dil)).eps)).congr fun e x _ => rfl

/-! ### Interpolation -/

/-- The nodes `1/8, 1/4, 3/8, 1/2`. -/
noncomputable def nd (j : Fin 4) : ℝ := ((j : ℕ) + 1) / 8

/-- The Lagrange polynomials of the nodes. -/
noncomputable def Lag (j : Fin 4) (e : ℝ) : ℝ :=
  ![-((8 * e - 2) * (8 * e - 3) * (8 * e - 4)) / 6, ((8 * e - 1) * (8 * e - 3) * (8 * e - 4)) / 2,
    -((8 * e - 1) * (8 * e - 2) * (8 * e - 4)) / 2, ((8 * e - 1) * (8 * e - 2) * (8 * e - 3)) / 6] j

theorem continuous_Lag (j : Fin 4) : Continuous (Lag j) := by
  have : Lag j = fun e => ![-((8 * e - 2) * (8 * e - 3) * (8 * e - 4)) / 6, ((8 * e - 1) * (8 * e - 3) * (8 * e - 4)) / 2,
    -((8 * e - 1) * (8 * e - 2) * (8 * e - 4)) / 2, ((8 * e - 1) * (8 * e - 2) * (8 * e - 3)) / 6] j := rfl
  rw [this]
  fin_cases j <;> simp <;> fun_prop

theorem nd_mem (j : Fin 4) : 0 < nd j ∧ nd j ≤ 1 / 2 := by
  fin_cases j <;> simp [nd] <;> norm_num

theorem PF.interp {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) (hn : n ≤ 3) (e : ℝ) {x : Pt} (hx : x ∈ ages) :
    f1 e x = ∑ j, Lag j e * f1 (nd j) x := by
  obtain ⟨c1, _, b1⟩ := h1.mono hn
  simp only [b1 _ x hx, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_four, Lag, nd]
  simp
  ring

section
variable {nu : ℝ}

/-- The pair with given components. -/
theorem srcOf_coe {ff : Fin 2 → Pt → ℝ} (h : MemLp (pr ff) pX (chartMeasure nu)) :
    ∀ᵐ x ∂chartMeasure nu, ∀ i, srcOf nu ff x i = ff i x := by
  have e : srcOf nu ff = h.toLp _ := by
    unfold srcOf
    exact dif_pos h
  rw [e]
  filter_upwards [h.coeFn_toLp] with x hx i
  rw [hx]; rfl

/-- A polynomial family of sources is continuous. -/
theorem src_interp {n : ℕ} (hn : n ≤ 3) {ff : ℝ → Fin 2 → Pt → ℝ} (hP : ∀ i, PF n fun e => ff e i)
    (hm : ∀ j, MemLp (pr (ff (nd j))) pX (chartMeasure nu)) :
    (∀ e, MemLp (pr (ff e)) pX (chartMeasure nu)) ∧ Continuous fun e => srcOf nu (ff e) := by
  have e1 : ∀ e, ∀ x ∈ ages, pr (ff e) x = ∑ j, Lag j e • pr (ff (nd j)) x := by
    intro e x hx
    ext i
    have := (hP i).interp hn e hx
    simp only [pr] at this ⊢
    rw [this]
    simp [Fin.sum_univ_four]
  have m1 : ∀ e, MemLp (fun x => ∑ j, Lag j e • pr (ff (nd j)) x) pX (chartMeasure nu) := fun e =>
    memLp_finsetSum _ fun j _ => (hm j).const_smul (Lag j e)
  have m2 : ∀ e, MemLp (pr (ff e)) pX (chartMeasure nu) := fun e =>
    (m1 e).ae_eq (by filter_upwards [ae_ages nu] with x hx using (e1 e x hx).symm)
  refine ⟨m2, ?_⟩
  have e2 : ∀ e, srcOf nu (ff e) = ∑ j, Lag j e • srcOf nu (ff (nd j)) := by
    intro e
    refine Lp.ext ?_
    have a1 := srcOf_coe (m2 e)
    have a2 : ∀ j, ∀ᵐ x ∂chartMeasure nu, ∀ i, srcOf nu (ff (nd j)) x i = ff (nd j) i x := fun j => srcOf_coe (hm j)
    have a3 := Lp.coeFn_finsetSum Finset.univ fun j => Lag j e • srcOf nu (ff (nd j))
    have a4 : ∀ᵐ x ∂chartMeasure nu, ∀ j, (Lag j e • srcOf nu (ff (nd j)) : Src nu) x = Lag j e • srcOf nu (ff (nd j)) x :=
      ae_all_iff.2 fun j => Lp.coeFn_smul _ _
    filter_upwards [a1, ae_all_iff.2 a2, a3, a4, ae_ages nu] with x b1 b2 b3 b4 hx
    ext i
    rw [b1 i, b3]
    have := (hP i).interp hn e hx
    rw [this]
    simp only [Finset.sum_apply, b4, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b2]
  rw [show (fun e => srcOf nu (ff e)) = fun e => ∑ j, Lag j e • srcOf nu (ff (nd j)) from funext e2]
  exact continuous_finsetSum _ fun j _ => (continuous_Lag j).smul continuous_const

/-- A polynomial family of bounded matrix functions is continuous in the operator norm. -/
theorem mulOp_interp {n : ℕ} (hn : n ≤ 3) {MM : ℝ → Fin 2 → Fin 2 → Pt → ℝ} (hP : ∀ i i', PF n fun e => MM e i i')
    (hm : ∀ j, ∃ A, Coef (MM (nd j)) A) :
    (∀ e, ∃ A, Coef (MM e) A) ∧ Continuous fun e => mulOp nu (matOf (MM e)) := by
  choose A hA using hm
  have A0 : ∀ j, 0 ≤ A j := fun j => (hA j).nonneg
  have c1 : ∀ e, Coef (MM e) (∑ j, |Lag j e| * A j) := by
    intro e
    refine ⟨fun i i' => ((hP i i').sm e).continuousOn, fun i i' x hx => ?_⟩
    have := (hP i i').interp hn e hx
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hA j).le i i' x hx) (abs_nonneg _)
  refine ⟨fun e => ⟨_, c1 e⟩, ?_⟩
  have e2 : ∀ e, mulOp nu (matOf (MM e)) = ∑ j, Lag j e • mulOp nu (matOf (MM (nd j))) := by
    intro e
    refine ContinuousLinearMap.ext fun FF => Lp.ext ?_
    have a1 := mulOp_coeFn ((c1 e).memLp nu) FF
    have a2 : ∀ᵐ x ∂chartMeasure nu, ∀ j, mulOp nu (matOf (MM (nd j))) FF x = matOf (MM (nd j)) x (FF x) :=
      ae_all_iff.2 fun j => mulOp_coeFn ((hA j).memLp nu) FF
    have a3 := Lp.coeFn_finsetSum Finset.univ fun j => Lag j e • mulOp nu (matOf (MM (nd j))) FF
    have a4 : ∀ᵐ x ∂chartMeasure nu, ∀ j, (Lag j e • mulOp nu (matOf (MM (nd j))) FF : Src nu) x
        = Lag j e • mulOp nu (matOf (MM (nd j))) FF x := ae_all_iff.2 fun j => Lp.coeFn_smul _ _
    have e3 : (∑ j, Lag j e • mulOp nu (matOf (MM (nd j)))) FF = ∑ j, Lag j e • mulOp nu (matOf (MM (nd j))) FF := by
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    rw [e3]
    filter_upwards [a1, a2, a3, a4, ae_ages nu] with x b1 b2 b3 b4 hx
    ext i
    rw [b1, b3, matOf_apply]
    have q0 := (hP i 0).interp hn e hx
    have q1 := (hP i 1).interp hn e hx
    rw [q0, q1]
    simp only [Finset.sum_apply, b4, b2, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matOf_apply]
    ring
  rw [show (fun e => mulOp nu (matOf (MM e))) = fun e => ∑ j, Lag j e • mulOp nu (matOf (MM (nd j))) from funext e2]
  exact continuous_finsetSum _ fun j _ => (continuous_Lag j).smul continuous_const

end

end NoFeller.Ray
