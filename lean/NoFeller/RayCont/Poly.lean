-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.CurvedInverse
public import NoFeller.Defs.Background

@[expose] public section

/-!
# Coefficients that are polynomials in `ε`

A family of elements of the source space (or of multiplication operators) whose pointwise values are polynomials in `ε` of
degree at most three is a combination of its values at four radii, so it is continuous in `ε`.
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Polynomial
open scoped ENNReal Topology ContDiff

/-- A polynomial function of degree at most `n`. -/
def Pn (n : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ ε, f ε = p.eval ε

variable {f g : ℝ → ℝ} {n m : ℕ}

theorem Pn.const (a : ℝ) : Pn n fun _ => a := ⟨C a, by simp, by simp⟩

theorem Pn.mono (h : Pn n f) (hm : n ≤ m) : Pn m f := by
  obtain ⟨p, h1, h2⟩ := h; exact ⟨p, h1.trans hm, h2⟩

theorem Pn.add (h : Pn n f) (h' : Pn n g) : Pn n fun ε => f ε + g ε := by
  obtain ⟨p, h1, h2⟩ := h; obtain ⟨q, h1', h2'⟩ := h'
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le h1 h1'), fun ε => by simp only [h2, h2', eval_add]⟩

theorem Pn.mul (h : Pn n f) (h' : Pn m g) : Pn (n + m) fun ε => f ε * g ε := by
  obtain ⟨p, h1, h2⟩ := h; obtain ⟨q, h1', h2'⟩ := h'
  exact ⟨p * q, natDegree_mul_le.trans (add_le_add h1 h1'), fun ε => by simp only [h2, h2', eval_mul]⟩

theorem Pn.cmul (h : Pn n f) (a : ℝ) : Pn n fun ε => a * f ε := by
  have := (Pn.const (n := 0) a).mul h; rwa [zero_add] at this

theorem Pn.eps : Pn 1 fun ε => ε := ⟨X, natDegree_X_le, by simp⟩

theorem Pn.eps_mul (h : Pn n f) : Pn (n + 1) fun ε => ε * f ε := by
  have := Pn.eps.mul h; rwa [add_comm] at this

theorem Pn.neg (h : Pn n f) : Pn n fun ε => -f ε := by
  have := h.cmul (-1); simpa using this

theorem Pn.sub (h : Pn n f) (h' : Pn n g) : Pn n fun ε => f ε - g ε := by
  have := h.add h'.neg; simpa [sub_eq_add_neg] using this

/-- Four nodes in `(0, ε₁]` and the weights of Lagrange interpolation. -/
theorem exists_nodes {ε₁ : ℝ} (h : 0 < ε₁) : ∃ (e : Fin 4 → ℝ) (L : Fin 4 → ℝ → ℝ), (∀ j, e j ∈ Ioc 0 ε₁) ∧
    (∀ j, Continuous (L j)) ∧ ∀ f, Pn 3 f → ∀ ε, f ε = ∑ j, L j ε * f (e j) := by
  set e : Fin 4 → ℝ := fun j => ε₁ / (j + 1) with he
  have inj : Function.Injective e := fun i j hij => by
    have h1 : ((i : ℕ) : ℝ) + 1 = (j : ℕ) + 1 := by
      have a : (0 : ℝ) < (i : ℕ) + 1 := by positivity
      have b : (0 : ℝ) < (j : ℕ) + 1 := by positivity
      simp only [he] at hij
      field_simp at hij
      linarith
    have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  refine ⟨e, fun j ε => (Lagrange.basis Finset.univ e j).eval ε, fun j => ?_, fun j => Polynomial.continuous _, ?_⟩
  · have a : (1 : ℝ) ≤ (j : ℕ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    exact ⟨by positivity, div_le_self h.le a⟩
  · rintro f ⟨p, hp, hf⟩ ε
    have key := Lagrange.eq_interpolate (s := Finset.univ) (v := e) (f := p) inj.injOn (by
      refine (degree_le_natDegree).trans_lt ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hp)
    rw [hf ε]
    conv_lhs => rw [key]
    rw [Lagrange.interpolate_apply, eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, hf, mul_comm]

/-! ### Elements of the source space -/

/-- The pair of functions as a map to the plane. -/
def vec (f : Fin 2 → Pt → ℝ) (x : Pt) : V2 := WithLp.toLp 2 fun i => f i x

theorem srcOf_coe {ν : ℝ} {f : Fin 2 → Pt → ℝ} (h : MemLp (vec f) pX (chartMeasure ν)) :
    ∀ᵐ x ∂chartMeasure ν, ∀ i, srcOf ν f x i = f i x := by
  have e : srcOf ν f = h.toLp (vec f) := dif_pos h
  rw [e]
  filter_upwards [MemLp.coeFn_toLp h] with x hx i
  rw [hx]; rfl

theorem coe_comb {ν : ℝ} (c : Fin 4 → ℝ) (u : Fin 4 → Src ν) :
    ∀ᵐ x ∂chartMeasure ν, (∑ j, c j • u j : Src ν) x = ∑ j, c j • u j x := by
  rw [Fin.sum_univ_four]
  filter_upwards [Lp.coeFn_add (c 0 • u 0 + c 1 • u 1 + c 2 • u 2) (c 3 • u 3), Lp.coeFn_add (c 0 • u 0 + c 1 • u 1) (c 2 • u 2),
    Lp.coeFn_add (c 0 • u 0) (c 1 • u 1), Lp.coeFn_smul (c 0) (u 0), Lp.coeFn_smul (c 1) (u 1), Lp.coeFn_smul (c 2) (u 2),
    Lp.coeFn_smul (c 3) (u 3)] with x a1 a2 a3 b0 b1 b2 b3
  rw [a1, Pi.add_apply, a2, Pi.add_apply, a3, Pi.add_apply, b0, b1, b2, b3, Fin.sum_univ_four]
  rfl

theorem srcOf_poly {ν ε₁ : ℝ} (h₁ : 0 < ε₁) {f : ℝ → Fin 2 → Pt → ℝ} (hp : ∀ i, ∀ x ∈ ages, Pn 3 fun ε => f ε i x)
    (hm : ∀ ε ∈ Ioc 0 ε₁, MemLp (vec (f ε)) pX (chartMeasure ν)) :
    (∀ ε, MemLp (vec (f ε)) pX (chartMeasure ν)) ∧ Continuous fun ε => srcOf ν (f ε) := by
  obtain ⟨e, L, he, hL, H⟩ := exists_nodes h₁
  have ev : ∀ ε, vec (f ε) =ᵐ[chartMeasure ν] ∑ j, L j ε • vec (f (e j)) := fun ε => by
    filter_upwards [ae_ages ν] with x hx
    ext i
    have h1 := H _ (hp i x hx) ε
    simp only [Finset.sum_apply, Pi.smul_apply, vec]
    rw [h1]
    simp
  have mem : ∀ ε, MemLp (vec (f ε)) pX (chartMeasure ν) := fun ε =>
    (memLp_congr_ae (ev ε)).2 (memLp_finset_sum' _ fun j _ => (hm _ (he j)).const_smul (L j ε))
  refine ⟨mem, ?_⟩
  have e2 : (fun ε => srcOf ν (f ε)) = fun ε => ∑ j, L j ε • srcOf ν (f (e j)) := by
    funext ε
    have h2 : ∀ᵐ x ∂chartMeasure ν, ∀ j, srcOf ν (f (e j)) x = vec (f (e j)) x := by
      refine ae_all_iff.2 fun j => ?_
      filter_upwards [srcOf_coe (mem (e j))] with x hx
      ext i; exact hx i
    refine Lp.ext ?_
    filter_upwards [srcOf_coe (mem ε), coe_comb (fun j => L j ε) (fun j => srcOf ν (f (e j))), h2, ev ε] with x a1 a2 a3 a4
    rw [a2]
    simp only [a3]
    have a5 : srcOf ν (f ε) x = vec (f ε) x := by ext i; exact a1 i
    rw [a5, a4, Finset.sum_apply]; rfl
  rw [e2]
  exact continuous_finset_sum _ fun j _ => (hL j).smul continuous_const

/-! ### Multiplication operators -/

theorem mulOp_comb {ν : ℝ} {a : Pt → V2 →L[ℝ] V2} {u : Fin 4 → Pt → V2 →L[ℝ] V2} (c : Fin 4 → ℝ)
    (ha : MemLp a ∞ (chartMeasure ν)) (hu : ∀ j, MemLp (u j) ∞ (chartMeasure ν))
    (h : ∀ᵐ x ∂chartMeasure ν, a x = ∑ j, c j • u j x) : mulOp ν a = ∑ j, c j • mulOp ν (u j) := by
  refine ContinuousLinearMap.ext fun F => Lp.ext ?_
  have h2 : ∀ᵐ x ∂chartMeasure ν, ∀ j, mulOp ν (u j) F x = u j x (F x) := ae_all_iff.2 fun j => mulOp_coeFn (hu j) F
  have e : (∑ j, c j • mulOp ν (u j)) F = ∑ j, c j • mulOp ν (u j) F := by
    rw [ContinuousLinearMap.sum_apply]; rfl
  rw [e]
  filter_upwards [mulOp_coeFn ha F, coe_comb c fun j => mulOp ν (u j) F, h2, h] with x a1 a2 a3 a4
  rw [a1, a2, a4, ContinuousLinearMap.sum_apply]
  simp only [a3]
  rfl

theorem matOf_comb (c : Fin 4 → ℝ) (m : Fin 2 → Fin 2 → Pt → ℝ) (u : Fin 4 → Fin 2 → Fin 2 → Pt → ℝ) (x : Pt)
    (h : ∀ i i', m i i' x = ∑ j, c j * u j i i' x) : matOf m x = ∑ j, c j • matOf (u j) x := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Fin.sum_univ_four]
  simp only [add_apply, smul_apply]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, matOf_apply, Fin.sum_univ_two, h, Fin.sum_univ_four, smul_eq_mul]
  ring

theorem memLp_comb {ν : ℝ} {u : Fin 4 → Pt → V2 →L[ℝ] V2} (c : Fin 4 → ℝ)
    (hu : ∀ j, MemLp (u j) ∞ (chartMeasure ν)) : MemLp (fun x => ∑ j, c j • u j x) ∞ (chartMeasure ν) := by
  have h := ((((hu 0).const_smul (c 0)).add ((hu 1).const_smul (c 1))).add ((hu 2).const_smul (c 2))).add
    ((hu 3).const_smul (c 3))
  refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).1 h
  simp only [Fin.sum_univ_four]
  rfl

theorem mulOp_poly {ν ε₁ : ℝ} (h₁ : 0 < ε₁) {M : ℝ → Fin 2 → Fin 2 → Pt → ℝ}
    (hp : ∀ i i', ∀ x ∈ ages, Pn 3 fun ε => M ε i i' x)
    (hm : ∀ ε ∈ Ioc 0 ε₁, MemLp (matOf (M ε)) ∞ (chartMeasure ν)) :
    Continuous fun ε => mulOp ν (matOf (M ε)) := by
  obtain ⟨e, L, he, hL, H⟩ := exists_nodes h₁
  have pt : ∀ ε, ∀ᵐ x ∂chartMeasure ν, matOf (M ε) x = ∑ j, L j ε • matOf (M (e j)) x := fun ε => by
    filter_upwards [ae_ages ν] with x hx
    exact matOf_comb (fun j => L j ε) (M ε) (fun j => M (e j)) x fun i i' => H _ (hp i i' x hx) ε
  have mem : ∀ ε, MemLp (matOf (M ε)) ∞ (chartMeasure ν) := fun ε =>
    (memLp_congr_ae (pt ε)).2 (memLp_comb (fun j => L j ε) fun j => hm _ (he j))
  have e2 : (fun ε => mulOp ν (matOf (M ε))) = fun ε => ∑ j, L j ε • mulOp ν (matOf (M (e j))) :=
    funext fun ε => mulOp_comb _ (mem ε) (fun j => mem (e j)) (pt ε)
  rw [e2]
  exact continuous_finset_sum _ fun j _ => (hL j).smul continuous_const

/-! ### Families that are affine in `ε` -/

/-- `F ε = A + ε B` at positive ages, with smooth `A` and `B`. -/
def Li (F : ℝ → Pt → ℝ) : Prop := ∃ A B : Pt → ℝ, Sm A ∧ Sm B ∧ ∀ ε, ∀ x ∈ ages, F ε x = A x + ε * B x

variable {F G : ℝ → Pt → ℝ}

theorem Li.pn (h : Li F) {x : Pt} (hx : x ∈ ages) : Pn 1 fun ε => F ε x := by
  obtain ⟨A, B, -, -, h⟩ := h
  have : (fun ε => F ε x) = fun ε => A x + ε * B x := funext fun ε => h ε x hx
  rw [this]
  exact (Pn.const _).add (Pn.const (n := 0) (B x)).eps_mul

theorem Li.sm (h : Li F) (ε : ℝ) : Sm (F ε) := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  exact (hA.add (contDiffOn_const.mul hB)).congr fun x hx => h ε x hx

theorem Li.pd (h : Li F) (i : Fin 3) : Li fun ε => pd i (F ε) := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  refine ⟨NoFeller.pd i A, NoFeller.pd i B, hA.pd i, hB.pd i, fun ε x hx => ?_⟩
  show NoFeller.pd i (F ε) x = _
  rw [pd_congr (h ε) i x hx, pd_add hA (contDiffOn_const.mul hB) i hx, pd_const_mul hB _ i hx]

theorem Li.dil (h : Li F) : Li fun ε => dil (F ε) := by
  have h1 := h.pd 1
  have h2 := h.pd 2
  obtain ⟨A, B, hA, hB, e⟩ := h1
  obtain ⟨A', B', hA', hB', e'⟩ := h2
  refine ⟨fun x => x.2.1 * A x + 2 * x.2.2 * A' x, fun x => x.2.1 * B x + 2 * x.2.2 * B' x,
    (sm_eta.mul hA).add ((contDiffOn_const.mul sm_age).mul hA'),
    (sm_eta.mul hB).add ((contDiffOn_const.mul sm_age).mul hB'), fun ε x hx => ?_⟩
  show x.2.1 * NoFeller.pd 1 (F ε) x + 2 * x.2.2 * NoFeller.pd 2 (F ε) x = _
  have q1 : NoFeller.pd 1 (F ε) x = _ := e ε x hx
  have q2 : NoFeller.pd 2 (F ε) x = _ := e' ε x hx
  rw [q1, q2]; ring

theorem Li.add (h : Li F) (h' : Li G) : Li fun ε x => F ε x + G ε x := by
  obtain ⟨A, B, hA, hB, e⟩ := h
  obtain ⟨A', B', hA', hB', e'⟩ := h'
  exact ⟨fun x => A x + A' x, fun x => B x + B' x, hA.add hA', hB.add hB', fun ε x hx => by
    show F ε x + G ε x = _
    rw [e ε x hx, e' ε x hx]; ring⟩

theorem li_vel {φ : Pt → ℝ} (h : Sm φ) (i : Fin 2) : Li fun ε => vel ε φ i := by
  fin_cases i
  · exact ⟨fun x => -NoFeller.pd 1 φ x, fun _ => 0, (h.pd 1).neg, contDiffOn_const, fun ε x _ => by
      show -NoFeller.pd 1 φ x = _; ring⟩
  · exact ⟨NoFeller.pd 0 φ, axial φ, h.pd 0, h.axial, fun ε x _ => rfl⟩

theorem Li.radial (h : Li F) {x : Pt} (hx : x ∈ ages) : Pn 2 fun ε => radial ε (F ε) x :=
  (((h.pd 0).pn hx).mono (by norm_num)).sub ((h.dil.pn hx).add (h.pn hx)).eps_mul

/-- `L_ε` of an affine family. -/
theorem Li.lap (h : Li F) (ν : ℝ) (i : Fin 2) {x : Pt} (hx : x ∈ ages) : Pn 3 fun ε =>
    ν * (NoFeller.pd 0 (NoFeller.pd 0 (F ε)) x + NoFeller.pd 1 (NoFeller.pd 1 (F ε)) x
      - 2 * ε * (NoFeller.dil (NoFeller.pd 0 (F ε)) x + NoFeller.pd 0 (F ε) x)
      + ε ^ 2 * (NoFeller.dil (fun y => NoFeller.dil (F ε) y + F ε y) x + (NoFeller.dil (F ε) x + F ε x)
        - if i = 0 then F ε x else 0)) := by
  have a1 := (((h.pd 0).pd 0).pn hx).mono (show 1 ≤ 3 by norm_num)
  have a2 := (((h.pd 1).pd 1).pn hx).mono (show 1 ≤ 3 by norm_num)
  have a3 := ((((h.pd 0).dil.pn hx).add ((h.pd 0).pn hx)).eps_mul.cmul 2).mono (show 2 ≤ 3 by norm_num)
  have c : Pn 1 fun ε => if i = 0 then F ε x else 0 := by
    by_cases hi : i = 0
    · simpa only [hi, if_true] using h.pn hx
    · simpa only [hi, if_false] using Pn.const 0
  have a4 := ((((h.dil.add h).dil.pn hx).add ((h.dil.pn hx).add (h.pn hx))).sub c).eps_mul.eps_mul
  have := (((a1.add a2).sub a3).add a4).cmul ν
  refine cast (congrArg (Pn 3) (funext fun ε => ?_)) this
  ring

theorem raw_pn {ψ p : Pt → ℝ} (hψ : Sm ψ) (ν : ℝ) (i : Fin 2) {x : Pt} (hx : x ∈ ages) :
    Pn 3 fun ε => rawSource ν ε ψ p i x := by
  have h := li_vel hψ i
  have b1 := ((h.pd 2).pn hx).mono (show 1 ≤ 3 by norm_num)
  have b2 := ((li_vel hψ 0).pn hx).mul (h.radial hx)
  have b3 := (((li_vel hψ 1).pn hx).mul ((h.pd 1).pn hx)).mono (show 1 + 1 ≤ 3 by norm_num)
  have b4 : Pn 3 fun ε => (![NoFeller.pd 0 p x - ε * (dil p x + 2 * p x), NoFeller.pd 1 p x] : Fin 2 → ℝ) i := by
    fin_cases i
    · exact ((Pn.const (n := 1) (NoFeller.pd 0 p x)).sub (Pn.const (n := 0) (dil p x + 2 * p x)).eps_mul).mono (by norm_num)
    · exact Pn.const _
  exact ((((b1.sub (h.lap ν i hx)).add b2).add b3).add b4).cmul x.2.2

theorem inlet_pn {ψ φ : Pt → ℝ} (hψ : Sm ψ) (hφ : Sm φ) (ν : ℝ) (i : Fin 2) {x : Pt} (hx : x ∈ ages) :
    Pn 3 fun ε => inletSource ν ε ψ φ i x := by
  have h := li_vel hφ i
  have k := li_vel hψ i
  have b1 := ((h.pd 2).pn hx).mono (show 1 ≤ 3 by norm_num)
  have b2 := ((li_vel hψ 0).pn hx).mul (h.radial hx)
  have b3 := (((li_vel hψ 1).pn hx).mul ((h.pd 1).pn hx)).mono (show 1 + 1 ≤ 3 by norm_num)
  have b4 := ((li_vel hφ 0).pn hx).mul (k.radial hx)
  have b5 := (((li_vel hφ 1).pn hx).mul ((k.pd 1).pn hx)).mono (show 1 + 1 ≤ 3 by norm_num)
  exact ((b1.sub (h.lap ν i hx)).add (((b2.add b3).add b4).add b5)).cmul x.2.2

end NoFeller.RayC
