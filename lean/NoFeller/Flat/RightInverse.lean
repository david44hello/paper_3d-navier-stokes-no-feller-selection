-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.InletColumn
public import NoFeller.Flat.RowDifference

@[expose] public section

/-!
# One right inverse for every `0 < ε ≤ ε₀` at a fixed viscosity

Section 2.1 of the paper, the display with `P_ν e^{m/ν} (ε₀^{a₀/2} + ...)` and
`‖(A_ε - A₀) J‖ ≤ 1/2`, `J_ε = J [1 + (A_ε - A₀) J]⁻¹`. BCL has this for `ε = e^{-d/ν}` with `d`
in a compact interval. Here `ε` runs over the whole ray `0 < ε ≤ e^{-d/ν}`. The observation box is
fixed by `d` and `ν` and does not move with `ε`.
-/

namespace NoFeller

open Set Filter
open scoped ContDiff Topology

/-! ### Exponentially small functions of the viscosity -/

/-- `f ν ≤ C ν^{-N} e^{-κ/ν}` for small `ν`. -/
def ExpLe (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧
    ∀ ν, 0 < ν → ν < ν₁ → 0 ≤ f ν ∧ f ν ≤ C * ν⁻¹ ^ N * Real.exp (-κ / ν)

theorem ExpLe.weaken {κ κ' : ℝ} {f : ℝ → ℝ} (h : ExpLe κ f) (hk : κ' ≤ κ) : ExpLe κ' f := by
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := h
  refine ⟨C, N, ν₁, hC, h1, h1', fun ν a b => ⟨(H ν a b).1, (H ν a b).2.trans ?_⟩⟩
  gcongr

theorem ExpLe.add {κ : ℝ} {f g : ℝ → ℝ} (hf : ExpLe κ f) (hg : ExpLe κ g) :
    ExpLe κ fun ν => f ν + g ν := by
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := hf
  obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := hg
  refine ⟨C + C', N + N', min ν₁ ν₂, by positivity, lt_min h1 h2, (min_le_left _ _).trans h1',
    fun ν a b => ?_⟩
  have b1 := b.trans_le (min_le_left ν₁ ν₂)
  have u := one_le_inv_pow a (b1.le.trans h1') N
  have v := one_le_inv_pow a (b1.le.trans h1') N'
  have k1 := H ν a b1
  have k2 := H' ν a (b.trans_le (min_le_right ν₁ ν₂))
  refine ⟨add_nonneg k1.1 k2.1, (add_le_add k1.2 k2.2).trans ?_⟩
  have r1 : C * ν⁻¹ ^ N ≤ C * ν⁻¹ ^ (N + N') := by
    rw [pow_add]; gcongr; exact le_mul_of_one_le_right (by positivity) v
  have r2 : C' * ν⁻¹ ^ N' ≤ C' * ν⁻¹ ^ (N + N') := by
    rw [pow_add]; gcongr; exact le_mul_of_one_le_left (by positivity) u
  rw [← add_mul, add_mul C C']
  gcongr

theorem ExpLe.mul {κ κ' : ℝ} {f g : ℝ → ℝ} (hf : ExpLe κ f) (hg : ExpLe κ' g) :
    ExpLe (κ + κ') fun ν => f ν * g ν := by
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := hf
  obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := hg
  refine ⟨C * C', N + N', min ν₁ ν₂, by positivity, lt_min h1 h2, (min_le_left _ _).trans h1',
    fun ν a b => ?_⟩
  have k1 := H ν a (b.trans_le (min_le_left ν₁ ν₂))
  have k2 := H' ν a (b.trans_le (min_le_right ν₁ ν₂))
  refine ⟨mul_nonneg k1.1 k2.1, (mul_le_mul k1.2 k2.2 k2.1 (k1.1.trans k1.2)).trans (le_of_eq ?_)⟩
  rw [neg_add, add_div, Real.exp_add, pow_add]; ring

theorem ExpLe.poly {C : ℝ} (hC : 0 ≤ C) (N : ℕ) : ExpLe 0 fun ν => C * ν⁻¹ ^ N :=
  ⟨C, N, 1, hC, one_pos, le_rfl, fun ν a _ => ⟨by positivity, by simp⟩⟩

theorem ExpLe.exp (κ : ℝ) : ExpLe κ fun ν => Real.exp (-κ / ν) :=
  ⟨1, 0, 1, zero_le_one, one_pos, le_rfl, fun ν _ _ => ⟨(Real.exp_pos _).le, by simp⟩⟩

theorem ExpLe.small {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ} (h : ExpLe κ f) {η : ℝ} (hη : 0 < η) :
    ∃ ν₁ > 0, ν₁ ≤ 1 ∧ ∀ ν, 0 < ν → ν < ν₁ → f ν ≤ η := by
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := h
  have t : Tendsto (fun ν : ℝ => C * ν⁻¹ ^ N * Real.exp (-κ / ν)) (𝓝[>] 0) (𝓝 0) := by
    have e := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      ((tendsto_id.const_mul_atTop hκ).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
    have := e.const_mul (C * (κ⁻¹) ^ N)
    rw [mul_zero] at this
    refine this.congr fun ν => ?_
    have : (κ⁻¹) ^ N * (κ * ν⁻¹) ^ N = ν⁻¹ ^ N := by
      rw [← mul_pow, inv_mul_cancel_left₀ hκ.ne']
    simp only [Function.comp, id]
    rw [← this, neg_div, div_eq_mul_inv]; ring
  have ev : ∀ᶠ ν in 𝓝[>] (0 : ℝ), C * ν⁻¹ ^ N * Real.exp (-κ / ν) < η := t.eventually_lt_const hη
  obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 ev
  refine ⟨min ν₁ u, lt_min h1 hu, (min_le_left _ _).trans h1', fun ν a b => ?_⟩
  exact (H ν a (b.trans_le (min_le_left _ _))).2.trans
    (hu' ⟨a, b.trans_le (min_le_right _ _)⟩ : _ < η).le

/-! ### The bounds of the row -/

theorem PB.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → Pt → ℝ} (h : ∀ i ∈ s, PB (f i)) :
    PB fun ν ε x => ∑ i ∈ s, f i ν ε x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PB.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- One polynomial bound for a finite family. -/
theorem PB.family {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ → Pt → ℝ} (h : ∀ i, PB (f i)) :
    ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧ ∀ ν, 0 < ν → ν < ν₁ →
      ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages, ∀ i, |f i ν ε x| ≤ C * ν⁻¹ ^ N := by
  classical
  haveI := Fintype.ofFinite ι
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := PB.sum Finset.univ fun i _ => (h i).abs
  refine ⟨C, N, ν₁, hC, h1, h1', fun ν a b ε c d x hx i => ?_⟩
  exact (Finset.single_le_sum (f := fun i => |f i ν ε x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans ((le_abs_self _).trans (H ν a b ε c d x hx))

theorem vel0_zero (ψ : Pt → ℝ) (x : Pt) : vel 0 ψ 0 x = -pds [1] ψ x := rfl
theorem vel0_one (ψ : Pt → ℝ) (x : Pt) : vel 0 ψ 1 x = pds [0] ψ x := by
  rw [vel_one]; simp [pds]

variable (D : Train)

theorem psi_vel (i : Fin 2) (n k : ℕ) (h : n + k ≤ 2) :
    PB fun ν _ x => √(1 + x.2.2) ^ n * (x.2.1 ^ k * vel 0 (D.ψ ν) i x) := by
  fin_cases i
  · refine (psi_bound D [1] n k (by simp; omega)).neg.congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
    change _ * (_ * vel 0 _ 0 x) = _
    rw [vel0_zero]; ring
  · refine (psi_bound D [0] n k (by simp)).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
    change _ * (_ * vel 0 _ 1 x) = _
    rw [vel0_one]

/-- Outside the box a coefficient is small. -/
theorem out_le {Λ P s η f : ℝ} (n : ℕ) (hn : n = 1 ∨ n = 2) (hΛ : 1 ≤ Λ) (hs : 0 < s)
    (h1 : |√(1 + s) ^ (n + 1) * f| ≤ P) (h2 : |√(1 + s) ^ n * (η * f)| ≤ P)
    (hbox : ¬(2 ≤ Λ * s ∧ s ≤ Λ ∧ |η| ≤ Λ)) : |√s ^ n * f| ≤ 2 * P / √Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have q : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ
  have q0 : 0 < √Λ := by positivity
  have qq : √Λ * √Λ = Λ := Real.mul_self_sqrt hΛ0.le
  have r1 : 1 ≤ √(1 + s) := Real.one_le_sqrt.2 (by linarith)
  have rs : √s ≤ √(1 + s) := Real.sqrt_le_sqrt (by linarith)
  have hP : 0 ≤ P := (abs_nonneg _).trans h1
  rw [abs_mul, abs_of_nonneg (by positivity)] at h1 h2 ⊢
  rw [le_div_iff₀ q0]
  have f0 := abs_nonneg f
  have ssn : √s ^ n ≤ √(1 + s) ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) rs n
  by_cases c1 : 2 ≤ Λ * s
  · by_cases c2 : s ≤ Λ
    · have c3 : Λ < |η| := by
        by_contra c; exact hbox ⟨c1, c2, not_lt.1 c⟩
      rw [abs_mul] at h2
      calc √s ^ n * |f| * √Λ ≤ √(1 + s) ^ n * |f| * |η| := by
            gcongr
            exact (Real.sqrt_le_self_iff.2 (Or.inr hΛ)).trans c3.le
        _ = √(1 + s) ^ n * (|η| * |f|) := by ring
        _ ≤ _ := by linarith
    · have : √Λ ≤ √(1 + s) := Real.sqrt_le_sqrt (by linarith)
      calc √s ^ n * |f| * √Λ ≤ √(1 + s) ^ n * |f| * √(1 + s) := by gcongr
        _ = √(1 + s) ^ (n + 1) * |f| := by ring
        _ ≤ _ := by linarith
  · have f1 : |f| ≤ P := by
      refine le_trans ?_ h1
      exact le_mul_of_one_le_left f0 (one_le_pow₀ r1)
    have hs2 : Λ * s ≤ 2 := (not_le.1 c1).le
    have e1 : √s * √Λ ≤ 2 := by
      rw [← Real.sqrt_mul hs.le]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    have e2 : √s ^ n * √Λ ≤ 2 := by
      rcases hn with rfl | rfl
      · simpa using e1
      · rw [Real.sq_sqrt hs.le]
        calc s * √Λ ≤ s * Λ := by
              gcongr; exact Real.sqrt_le_self_iff.2 (Or.inr hΛ)
          _ ≤ 2 := by linarith
    calc √s ^ n * |f| * √Λ = (√s ^ n * √Λ) * |f| := by ring
      _ ≤ 2 * P := by gcongr

/-- The bounds of the planar row and of its complement, with polynomial cost. -/
theorem rowBounds : ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧ ∀ ν, 0 < ν → ν < ν₁ →
    ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ Λ, 1 ≤ Λ →
      RowBounds ε (C * ν⁻¹ ^ N) (2 * (C * ν⁻¹ ^ N) / √Λ) (boxCut Λ) (D.ψ ν) := by
  let ι := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2 × Fin 2) ⊕ Unit ⊕ (Fin 2 × Fin 2)
  let f : ι → ℝ → ℝ → Pt → ℝ := fun i => match i with
    | .inl (i, k) => fun ν _ x => √(1 + x.2.2) ^ (2 - (k : ℕ)) *
        (x.2.1 ^ (k : ℕ) * vel 0 (D.ψ ν) i x)
    | .inr (.inl (i, j, k)) => fun ν _ x => √(1 + x.2.2) ^ (3 - (k : ℕ)) *
        (x.2.1 ^ (k : ℕ) * grad₀ (D.ψ ν) i j x)
    | .inr (.inr (.inl _)) => fun ν _ x => √(1 + x.2.2) * axial (D.ψ ν) x
    | .inr (.inr (.inr (i, j))) => fun ν ε x => √(1 + x.2.2) ^ 2 * grad₁ ε (D.ψ ν) i j x
  have hf : ∀ i, PB (f i) := by
    rintro (⟨i, k⟩ | ⟨i, j, k⟩ | _ | ⟨i, j⟩)
    · exact psi_vel D i _ _ (by have := k.2; omega)
    · exact psi_grad₀ D i j _ _ (by have := k.2; omega)
    · exact psi_axial D
    · exact psi_grad₁ D i j
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := PB.family hf
  refine ⟨C, N, min ν₁ D.νT, hC, lt_min h1 D.νT_pos, (min_le_left _ _).trans h1',
    fun ν a b ε c d Λ hΛ => ?_⟩
  have K := H ν a (b.trans_le (min_le_left _ _)) ε c d
  set P := C * ν⁻¹ ^ N with hP
  have hP0 : 0 ≤ P := by positivity
  have hΛ0 : 0 < Λ := by linarith
  have k1 : ∀ i, ∀ x ∈ ages, |√(1 + x.2.2) ^ 2 * vel 0 (D.ψ ν) i x| ≤ P := fun i x hx => by
    simpa [f] using K x hx (.inl (i, 0))
  have k2 : ∀ i, ∀ x ∈ ages, |√(1 + x.2.2) ^ 1 * (x.2.1 * vel 0 (D.ψ ν) i x)| ≤ P :=
    fun i x hx => by simpa [f] using K x hx (.inl (i, 1))
  have k3 : ∀ i j, ∀ x ∈ ages, |√(1 + x.2.2) ^ 3 * grad₀ (D.ψ ν) i j x| ≤ P := fun i j x hx => by
    simpa [f] using K x hx (.inr (.inl (i, j, 0)))
  have k4 : ∀ i j, ∀ x ∈ ages, |√(1 + x.2.2) ^ 2 * (x.2.1 * grad₀ (D.ψ ν) i j x)| ≤ P :=
    fun i j x hx => by simpa [f] using K x hx (.inr (.inl (i, j, 1)))
  have k5 : ∀ x ∈ ages, |√(1 + x.2.2) ^ 1 * axial (D.ψ ν) x| ≤ P := fun x hx => by
    simpa [f] using K x hx (.inr (.inr (.inl ())))
  have k6 : ∀ i j, ∀ x ∈ ages, |√(1 + x.2.2) ^ 2 * grad₁ ε (D.ψ ν) i j x| ≤ P :=
    fun i j x hx => by simpa [f] using K x hx (.inr (.inr (.inr (i, j))))
  -- a weight `√s ^ n` is below `√(1+s) ^ n'`
  have wt : ∀ (n n' : ℕ) (u : ℝ), n ≤ n' → ∀ x ∈ ages, |√(1 + x.2.2) ^ n' * u| ≤ P →
      |√x.2.2 ^ n * u| ≤ P := by
    intro n n' u hn x hx h
    have hs : 0 < x.2.2 := hx
    refine le_trans ?_ h
    rw [abs_mul, abs_mul (√(1 + x.2.2) ^ n')]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc √x.2.2 ^ n ≤ √(1 + x.2.2) ^ n :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) n
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.2 (by linarith)) hn
  have sq : ∀ x ∈ ages, √x.2.2 ^ 2 = x.2.2 := fun x hx => Real.sq_sqrt (le_of_lt hx)
  have cut : ∀ (x : Pt) (u δ : ℝ), 0 ≤ δ → (¬(2 ≤ Λ * x.2.2 ∧ x.2.2 ≤ Λ ∧ |x.2.1| ≤ Λ) → |u| ≤ δ) →
      |(1 - boxCut Λ x) * u| ≤ δ := by
    intro x u δ hδ h
    by_cases hb : 2 ≤ Λ * x.2.2 ∧ x.2.2 ≤ Λ ∧ |x.2.1| ≤ Λ
    · rw [boxCut_eq_one hΛ0 hb.1 hb.2.1 hb.2.2]; simpa using hδ
    · obtain ⟨m0, m1⟩ := boxCut_mem Λ x
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h hb)
  have hδ : 0 ≤ 2 * P / √Λ := by positivity
  exact
    { smooth := D.ψ_smooth ν a (b.trans_le (min_le_right _ _))
      cont := (contDiff_boxCut Λ).continuous.continuousOn
      mem := boxCut_mem Λ
      vel_le := fun i x hx => by simpa using wt 1 2 _ (by norm_num) x hx (k1 i x hx)
      grad_le := fun i j x hx => by
        rw [← sq x hx]; exact wt 2 3 _ (by norm_num) x hx (k3 i j x hx)
      axial_le := fun x hx => by simpa using wt 1 1 _ le_rfl x hx (k5 x hx)
      grad₁_le := fun i j x hx => by rw [← sq x hx]; exact wt 2 2 _ le_rfl x hx (k6 i j x hx)
      age_vel_le := fun x hx => by rw [← sq x hx]; exact wt 2 2 _ le_rfl x hx (k1 0 x hx)
      eta_vel_le := fun x hx => by simpa using wt 1 1 _ le_rfl x hx (k2 0 x hx)
      vel_out := fun i x hx => cut x _ _ hδ fun hb => by
        simpa using out_le 1 (Or.inl rfl) hΛ hx (k1 i x hx) (k2 i x hx) hb
      grad_out := fun i j x hx => cut x _ _ hδ fun hb => by
        rw [← sq x hx]; exact out_le 2 (Or.inr rfl) hΛ hx (k3 i j x hx) (k4 i j x hx) hb }

/-- The seminorms of the matrices of the box cost a polynomial and the seminorm of the cutoff. -/
theorem boxM_ck (j : ℕ) : ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧ ∀ ν, 0 < ν →
    ν < ν₁ → ∀ (χ : Pt → ℝ) (A : ℝ), Sm χ → CkLe j χ A → ∀ l i i',
      CkLe j (boxM χ (D.ψ ν) l i i') (2 ^ j * A * (2 ^ j * (C * ν⁻¹ ^ N))) := by
  let W := {w : List (Fin 3) // w.length ≤ j}
  haveI : Finite W := (List.finite_length_le (Fin 3) j).to_subtype
  let U : Fin 6 → List (Fin 3) := ![[1], [0], [0, 1], [1, 1], [0, 0], [1, 0]]
  have hf : ∀ i : W × Fin 6, PB fun ν _ x => (1 + x.2.2) * pds i.1.1 (pds (U i.2) (D.ψ ν)) x := by
    rintro ⟨w, u⟩
    have h : 0 ∈ w.1 ++ U u ∨ 2 + 0 ≤ cnt 1 (w.1 ++ U u) + 2 * cnt 2 (w.1 ++ U u) + 1 := by
      fin_cases u <;> simp [U, List.count_append] <;> omega
    refine (psi_bound D (w.1 ++ U u) 2 0 h).congr 1 one_pos fun ν _ _ ε _ _ x hx => ?_
    have hs : 0 < x.2.2 := hx
    rw [Real.sq_sqrt (by positivity), pds_append]; simp
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := PB.family hf
  refine ⟨C, N, min ν₁ D.νT, hC, lt_min h1 D.νT_pos, (min_le_left _ _).trans h1',
    fun ν a b χ A sχ hχ => ?_⟩
  have sψ : Sm (D.ψ ν) := D.ψ_smooth ν a (b.trans_le (min_le_right _ _))
  have K := H ν a (b.trans_le (min_le_left _ _)) 0 le_rfl zero_le_one
  set P := C * ν⁻¹ ^ N with hP
  have hP0 : 0 ≤ P := by positivity
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hχ [] (by simp) (0, 0, 1) (by simp [ages]))
  have one : ∀ u : Fin 6, ∀ σ : ℝ, |σ| ≤ 1 → ∀ g : Pt → ℝ, (∀ x ∈ ages, g x = σ * pds (U u) (D.ψ ν) x) →
      CkLe j (fun x => χ x * (x.2.2 * g x)) (2 ^ j * A * (2 ^ j * P)) := by
    intro u σ hσ g hg
    have sg : Sm fun x => σ * pds (U u) (D.ψ ν) x := contDiffOn_const.mul (sψ.pds _)
    have := CkLe.age_mul (k := j) (A := P) sg fun w hw x hx => by
      have hs : 0 < x.2.2 := hx
      have k := K x hx (⟨w, hw⟩, u)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + x.2.2)] at k
      rw [pds_const_mul (sψ.pds _) σ w x hx, abs_mul]
      refine le_trans ?_ k
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) hσ
    refine (hχ.mul this sχ (sm_age.mul sg)).congr fun x hx => by rw [hg x hx]
  have zero : CkLe j (fun _ => 0) (2 ^ j * A * (2 ^ j * P)) := by
    refine (one 0 0 (by simp) (fun _ => 0) fun x _ => by simp).congr fun x _ => by simp
  have dg : ∀ g : Pt → ℝ, CkLe j (fun x => χ x * (x.2.2 * g x)) (2 ^ j * A * (2 ^ j * P)) →
      ∀ i i', CkLe j (diag (fun x => χ x * (x.2.2 * g x)) i i') (2 ^ j * A * (2 ^ j * P)) := by
    intro g h i i'
    by_cases hi : i = i'
    · exact h.congr fun x _ => by simp [diag, hi]
    · exact zero.congr fun x _ => by simp [diag, hi]
  intro l i i'
  fin_cases l
  · change CkLe j (fun x => χ x * (x.2.2 * grad₀ (D.ψ ν) i i' x)) _
    fin_cases i <;> fin_cases i'
    · exact one 2 (-1) (by simp) _ fun x _ => (neg_one_mul _).symm
    · exact one 3 (-1) (by simp) _ fun x _ => (neg_one_mul _).symm
    · exact one 4 1 (by simp) _ fun x _ => (one_mul _).symm
    · exact one 5 1 (by simp) _ fun x _ => (one_mul _).symm
  · exact dg _ (one 0 (-1) (by simp) _ fun x _ => (neg_one_mul _).symm) i i'
  · exact dg _ (one 1 1 (by simp) _ fun x _ => (vel0_one _ x).trans (one_mul _).symm) i i'

end NoFeller
