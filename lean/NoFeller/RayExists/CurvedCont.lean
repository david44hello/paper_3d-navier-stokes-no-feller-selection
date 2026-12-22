-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Interp

@[expose] public section

/-!
# The curved right inverse is strongly continuous in `ε`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The profile of the sources. -/
noncomputable def prof (x : Pt) : ℝ := x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹

theorem pf_chartHeat {n : ℕ} {ee : ℝ → Fin 2 → Pt → ℝ} (h : ∀ i, PF n fun e => ee e i) (nu : ℝ) (i : Fin 2) :
    PF (n + 2) fun e => chartHeat nu e (ee e) i := by
  have h0 := h i
  have s1 : PF n fun e => pd 2 (ee e i) := h0.pd 2
  have s2 : PF n fun e x => pd 0 (pd 0 (ee e i)) x + pd 1 (pd 1 (ee e i)) x := ((h0.pd 0).pd 0).add ((h0.pd 1).pd 1)
  have s3 : PF (n + 1) fun e x => e * (dil (pd 0 (ee e i)) x + pd 0 (ee e i) x) := ((h0.pd 0).dil.add (h0.pd 0)).eps
  have s4 : PF (n + 2) fun e x => e * (e * (dil (fun y => dil (ee e i) y + ee e i y) x + (dil (ee e i) x + ee e i x)
      - if i = 0 then ee e i x else 0)) := by
    refine PF.eps (PF.eps ?_)
    refine ((h0.dil.add h0).dil.add (h0.dil.add h0)).sub ?_
    by_cases hi : i = 0
    · simpa only [if_pos hi] using h0
    · simpa only [if_neg hi] using (PF.const (contDiffOn_const (c := (0 : ℝ)))).mono (Nat.zero_le n)
  have := ((s1.mono (by omega : n ≤ n + 2)).sub ((((s2.mono (by omega : n ≤ n + 2)).sub
    ((s3.mono (by omega : n + 1 ≤ n + 2)).cmul 2)).add s4).cmul nu))
  refine this.congr fun e x _ => ?_
  simp only [chartHeat]; ring

/-- The axial velocity times a family. -/
theorem PF.vel1_mul {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) {ph : Pt → ℝ} (h : Sm ph) :
    PF (n + 1) fun e x => vel e ph 1 x * f1 e x := by
  have a1 := (h1.smul (h.pd 0)).mono (Nat.le_succ n)
  have a2 := (h1.smul (h.sub h.dil)).eps
  refine (a1.add a2).congr fun e x _ => ?_
  simp only [vel, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply]; ring

theorem PF.vel0_mul {n : ℕ} {f1 : ℝ → Pt → ℝ} (h1 : PF n f1) {ph : Pt → ℝ} (h : Sm ph) :
    PF n fun e x => vel e ph 0 x * f1 e x :=
  (h1.smul ((h.pd 1).neg)).congr fun e x _ => rfl

theorem pf_inletSource {ps ph : Pt → ℝ} (hs : Sm ps) (hp : Sm ph) (nu : ℝ) (i : Fin 2) :
    PF 3 fun e => inletSource nu e ps ph i := by
  have h1 := pf_chartHeat (fun i => pf_vel hp i) nu i
  have a1 := ((pf_vel hp i).radial.vel0_mul hs).mono (by omega : 2 ≤ 3)
  have a2 := (((pf_vel hp i).pd 1).vel1_mul hs).mono (by omega : 2 ≤ 3)
  have a3 := ((pf_vel hs i).radial.vel0_mul hp).mono (by omega : 2 ≤ 3)
  have a4 := (((pf_vel hs i).pd 1).vel1_mul hp).mono (by omega : 2 ≤ 3)
  refine ((h1.add ((a1.add a2).add (a3.add a4))).smul sm_age).congr fun e x _ => ?_
  simp only [inletSource, NoFeller.chartHeat]; ring

section
variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E)

theorem inlet_profile {m : ℝ} (hm : 0 < m) : ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧ n1 ≤ D.νT ∧
    ∀ nu, 0 < nu → nu < n1 → (∀ l, Sm (Z.inlet m nu l)) ∧ ∀ e, 0 ≤ e → e ≤ 1 → ∀ l i, ∀ x ∈ ages,
      |inletSource nu e (D.ψ nu) (Z.inlet m nu l) i x| ≤ C * nu⁻¹ ^ N * prof x := by
  have one : ∀ l i : Fin 2, ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧ ∀ nu, 0 < nu → nu < n1 →
      ∀ e, 0 ≤ e → e ≤ 1 → ∀ x ∈ ages, |x.2.2 * (src₀ nu (D.ψ nu) (Z.inlet m nu l) i x
        + e * src₁ nu e (D.ψ nu) (Z.inlet m nu l) (vel₁ (Z.inlet m nu l) i) i x)| ≤ C * nu⁻¹ ^ N * prof x := by
    intro l i
    obtain ⟨d0, d1⟩ := src_bounds (D := D) (inlet_sp Z hm l) i
    exact (d0.add (PB.dec_mul PB.eps d1)).profile
  choose C N n1 h1 h2 h3 h4 using one
  have sm1 : ∀ l : Fin 2, ∃ n2 > 0, ∀ nu, 0 < nu → nu < n2 → Sm (Z.inlet m nu l) := fun l => by
    obtain ⟨n2, a, b⟩ := (inlet_sp Z hm l).smooth
    exact ⟨n2, a, fun nu p q => b nu p q 0 le_rfl zero_le_one⟩
  choose n2 g1 g2 using sm1
  set n0 := min (min (min (n1 0 0) (n1 0 1)) (min (n1 1 0) (n1 1 1))) (min (min (n2 0) (n2 1)) D.νT)
  have le1 : ∀ l i, n0 ≤ n1 l i := by
    intro l i
    fin_cases l <;> fin_cases i
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have le2 : ∀ l, n0 ≤ n2 l := by
    intro l
    fin_cases l
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have le3 : n0 ≤ D.νT := (min_le_right _ _).trans (min_le_right _ _)
  have n00 : n0 ≤ 1 := (le1 0 0).trans (h3 0 0)
  refine ⟨∑ l, ∑ i, C l i, ∑ l, ∑ i, N l i, n0, Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => h1 l i,
    lt_min (lt_min (lt_min (h2 _ _) (h2 _ _)) (lt_min (h2 _ _) (h2 _ _))) (lt_min (lt_min (g1 _) (g1 _)) D.νT_pos),
    n00, le3, fun nu p q => ⟨fun l => g2 l nu p (q.trans_le (le2 l)), fun e e0 e1 l i x hx => ?_⟩⟩
  have hx' : 0 < x.2.2 := hx
  rw [inletSource_split (D.ψ_smooth nu p (q.trans_le le3)) (g2 l nu p (q.trans_le (le2 l))) nu e i hx]
  have b := h4 l i nu p (q.trans_le (le1 l i)) e e0 e1 x hx
  have e' : x.2.2 * src₀ nu (D.ψ nu) (Z.inlet m nu l) i x + e * (x.2.2 * src₁ nu e (D.ψ nu) (Z.inlet m nu l)
      (vel₁ (Z.inlet m nu l) i) i x) = x.2.2 * (src₀ nu (D.ψ nu) (Z.inlet m nu l) i x
        + e * src₁ nu e (D.ψ nu) (Z.inlet m nu l) (vel₁ (Z.inlet m nu l) i) i x) := by ring
  rw [e']
  refine b.trans (mul_le_mul_of_nonneg_right ?_ (by unfold prof; positivity))
  have c1 : C l i ≤ ∑ l, ∑ i, C l i := (Finset.single_le_sum (f := fun i => C l i) (fun i _ => h1 l i) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun l => ∑ i, C l i) (fun l _ => Finset.sum_nonneg fun i _ => h1 l i) (Finset.mem_univ l))
  have c2 : N l i ≤ ∑ l, ∑ i, N l i := (Finset.single_le_sum (f := fun i => N l i) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun l => ∑ i, N l i) (fun l _ => Nat.zero_le _) (Finset.mem_univ l))
  have c3 : (1 : ℝ) ≤ nu⁻¹ := (one_le_inv₀ p).2 (q.le.trans n00)
  exact mul_le_mul c1 (pow_le_pow_right₀ c3 c2) (by positivity) ((h1 l i).trans c1)

/-- The coefficients of the advection operator are bounded for `0 ≤ ε ≤ 1`. -/
theorem advect_coefs (D : Train) : ∃ n1 : ℝ, 0 < n1 ∧ n1 ≤ 1 ∧ n1 ≤ D.νT ∧ ∀ nu, 0 < nu → nu < n1 → ∃ A : ℝ, ∀ e, 0 ≤ e → e ≤ 1 →
    (∀ j, Coef (diag fun x => √x.2.2 * vel e (D.ψ nu) j x) A) ∧
    Coef (fun i j x => x.2.2 * ![radial e (vel e (D.ψ nu) i) x, pd 1 (vel e (D.ψ nu) i) x] j) A := by
  obtain ⟨C, N, n1, hC, h1, h1', H⟩ := rowBounds (D := D)
  refine ⟨min n1 D.νT, lt_min h1 D.νT_pos, (min_le_left _ _).trans h1', min_le_right _ _, fun nu p q => ?_⟩
  set A := C * nu⁻¹ ^ N
  have hA : 0 ≤ A := by positivity
  have sm : Sm (D.ψ nu) := D.ψ_smooth nu p (q.trans_le (min_le_right _ _))
  refine ⟨2 * A, fun e e0 e1 => ?_⟩
  have R := H nu p (q.trans_le (min_le_left _ _)) e e0 e1 1 le_rfl
  constructor
  · intro j
    refine coef_diag (by positivity) (cont_sqrt.mul (sm.vel e j).continuousOn) fun x hx => ?_
    have a1 := R.vel_le j x hx
    have a2 := R.axial_le x hx
    have e3 : vel e (D.ψ nu) j x = vel 0 (D.ψ nu) j x + e * (if j = 0 then 0 else axial (D.ψ nu) x) := by
      fin_cases j
      · simp [vel]
      · simp [vel, axial]
    rw [e3, mul_add]
    refine (abs_add_le _ _).trans ?_
    have a3 : |√x.2.2 * (e * if j = 0 then 0 else axial (D.ψ nu) x)| ≤ A := by
      by_cases hj : j = 0
      · simp [hj, hA]
      · rw [if_neg hj, ← mul_assoc, mul_comm (√x.2.2) e, mul_assoc, abs_mul, abs_of_nonneg e0]
        calc e * |√x.2.2 * axial (D.ψ nu) x| ≤ 1 * A := mul_le_mul e1 a2 (abs_nonneg _) zero_le_one
          _ = A := one_mul _
    linarith
  · refine ⟨fun i j => ?_, fun i j x hx => ?_⟩
    · refine (sm_age.continuousOn).mul ?_
      fin_cases j
      · exact ((sm.vel e i).radial e).continuousOn
      · exact ((sm.vel e i).pd 1).continuousOn
    · rw [grad_split sm e i j hx, mul_add]
      refine (abs_add_le _ _).trans ?_
      have a1 := R.grad_le i j x hx
      have a2 := R.grad₁_le i j x hx
      have a3 : |x.2.2 * (e * grad₁ e (D.ψ nu) i j x)| ≤ A := by
        rw [← mul_assoc, mul_comm x.2.2 e, mul_assoc, abs_mul, abs_of_nonneg e0]
        calc e * |x.2.2 * grad₁ e (D.ψ nu) i j x| ≤ 1 * A := mul_le_mul e1 a2 (abs_nonneg _) zero_le_one
          _ = A := one_mul _
      linarith

/-- The three coefficient operators are continuous in `ε`. -/
theorem advect_ops (D : Train) : ∃ n1 : ℝ, 0 < n1 ∧ n1 ≤ 1 ∧ n1 ≤ D.νT ∧ ∀ nu, 0 < nu → nu < n1 →
    (∀ j, Continuous fun e => mulOp nu (matOf (diag fun x => √x.2.2 * vel e (D.ψ nu) j x))) ∧
    Continuous fun e => mulOp nu (matOf fun i j x => x.2.2 * ![radial e (vel e (D.ψ nu) i) x, pd 1 (vel e (D.ψ nu) i) x] j) := by
  obtain ⟨n1, h1, h2, h3, H⟩ := advect_coefs D
  refine ⟨n1, h1, h2, h3, fun nu p q => ?_⟩
  obtain ⟨A, hA⟩ := H nu p q
  have sm : Sm (D.ψ nu) := D.ψ_smooth nu p (q.trans_le h3)
  have ndm : ∀ j, 0 ≤ nd j ∧ nd j ≤ 1 := fun j => ⟨(nd_mem j).1.le, by linarith [(nd_mem j).2]⟩
  constructor
  · intro j
    refine (mulOp_interp (nu := nu) (n := 1) (by norm_num) (MM := fun e => diag fun x => √x.2.2 * vel e (D.ψ nu) j x)
      (fun i i' => ?_) fun k => ⟨A, (hA _ (ndm k).1 (ndm k).2).1 j⟩).2
    by_cases hi : i = i'
    · exact ((pf_vel sm j).smul sm_sqrt).congr fun e x _ => if_pos hi
    · exact ((PF.const (contDiffOn_const (c := (0 : ℝ)))).mono (Nat.zero_le 1)).congr fun e x _ => if_neg hi
  · refine (mulOp_interp (nu := nu) (n := 2) (by norm_num) (MM := fun e i j x => x.2.2
      * ![radial e (vel e (D.ψ nu) i) x, pd 1 (vel e (D.ψ nu) i) x] j) (fun i i' => ?_)
      fun k => ⟨A, (hA _ (ndm k).1 (ndm k).2).2⟩).2
    refine PF.smul ?_ sm_age
    fin_cases i'
    · exact (pf_vel sm i).radial
    · exact ((pf_vel sm i).pd 1).mono (by norm_num)

end

end NoFeller.Ray
