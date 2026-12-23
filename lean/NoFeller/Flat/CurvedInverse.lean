-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.RightInverse

@[expose] public section

/-!
# The right inverse of the curved row on the whole ray `0 < ε ≤ e^{-d/ν}`
-/

namespace NoFeller

open Set Filter
open scoped ContDiff

variable (D : Train) (E : FreeResponse)

theorem sm_boxM {χ ψ : Pt → ℝ} (hχ : Sm χ) (h : Sm ψ) (l : Fin 3) (i i' : Fin 2) :
    Sm (boxM χ ψ l i i') := by
  have dg : ∀ g : Pt → ℝ, Sm g → Sm (diag (fun x => χ x * (x.2.2 * g x)) i i') := by
    intro g hg
    by_cases hi : i = i'
    · have : diag (fun x => χ x * (x.2.2 * g x)) i i' = fun x => χ x * (x.2.2 * g x) := by
        funext x; simp [diag, hi]
      rw [this]; exact hχ.mul (sm_age.mul hg)
    · have : diag (fun x => χ x * (x.2.2 * g x)) i i' = fun _ => 0 := by
        funext x; simp [diag, hi]
      rw [this]; exact contDiffOn_const
  fin_cases l
  · exact hχ.mul (sm_age.mul (sm_grad₀ h i i'))
  · exact dg _ (h.vel 0 0)
  · exact dg _ (h.vel 0 1)

theorem boxM_shift {χ ψ : Pt → ℝ} {c : ℝ} (hχ : ∀ x : Pt, χ (x.1 + c, x.2) = χ x)
    (h : ∀ x ∈ ages, ψ (x.1 + c, x.2) = ψ x) (l : Fin 3) (i i' : Fin 2) {x : Pt} (hx : x ∈ ages) :
    boxM χ ψ l i i' (x.1 + c, x.2) = boxM χ ψ l i i' x := by
  have p := fun w => pds_shift_ages h w x hx
  have g : grad₀ ψ i i' (x.1 + c, x.2) = grad₀ ψ i i' x := by
    fin_cases i <;> fin_cases i'
    · exact congrArg Neg.neg (p [0, 1])
    · exact congrArg Neg.neg (p [1, 1])
    · exact p [0, 0]
    · exact p [1, 0]
  fin_cases l
  · change χ _ * (x.2.2 * grad₀ ψ i i' _) = χ x * (x.2.2 * grad₀ ψ i i' x)
    rw [hχ, g]
  · change (if i = i' then χ _ * (x.2.2 * vel 0 ψ 0 _) else 0)
      = if i = i' then χ x * (x.2.2 * vel 0 ψ 0 x) else 0
    rw [hχ, vel0_zero, vel0_zero, p]
  · change (if i = i' then χ _ * (x.2.2 * vel 0 ψ 1 _) else 0)
      = if i = i' then χ x * (x.2.2 * vel 0 ψ 1 x) else 0
    rw [hχ, vel0_one, vel0_one, p]

theorem boxM_ne_zero {χ ψ : Pt → ℝ} {l : Fin 3} {i i' : Fin 2} {x : Pt}
    (h : boxM χ ψ l i i' x ≠ 0) : χ x ≠ 0 := by
  intro h0
  refine h ?_
  fin_cases l
  · change χ x * _ = 0; rw [h0, zero_mul]
  · change (if i = i' then χ x * _ else 0) = 0; rw [h0, zero_mul, ite_self]
  · change (if i = i' then χ x * _ else 0) = 0; rw [h0, zero_mul, ite_self]

/-- The comparison (6.14) on a box fixed by `d` and `ν`, for every `0 < ε ≤ e^{-d/ν}`. -/
theorem box_compare {d : ℝ} (hd : 0 < d) : ∃ a > 0, a ≤ 1 / 539 ∧ ∃ F : ℝ → ℝ,
    ExpLe (d / 539) F ∧ ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 < ε → ε ≤ Real.exp (-d / ν) →
      2 * ε * cell ν ≤ 1 → ∀ M, M = boxM (boxCut (Real.exp (a * d / ν))) (D.ψ ν) →
      ‖firstOrder ν ε (M 0) (M 1) (M 2) (E.T ν ε) - firstOrder ν 0 (M 0) (M 1) (M 2) (E.T ν 0)‖
        ≤ F ν := by
  obtain ⟨k, j, C₁, hC⟩ := E.comparison
  obtain ⟨B₈, hB₈, h8⟩ := ckLe_boxCut 8
  obtain ⟨B, hB, hj⟩ := ckLe_boxCut j
  obtain ⟨C, N, ν₁, hC0, h1, h1', hM⟩ := boxM_ck D j
  set K : ℕ := 9 + j with hK
  set G : ℝ := 27 + B₈ * 16 ^ 8 + 2 ^ j * B * (2 ^ j * C) with hG
  have hG0 : 0 ≤ G := by positivity
  set a : ℝ := (539 * (K * k + 1))⁻¹ with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a, ha0, ?_, fun ν => |C₁| * G ^ k * ν⁻¹ ^ ((N + 2) * k) * Real.exp (-(d / 539) / ν),
    ⟨|C₁| * G ^ k, (N + 2) * k, 1, by positivity, one_pos, le_rfl, fun ν n _ => ⟨by positivity, le_rfl⟩⟩,
    min ν₁ D.νT, lt_min h1 D.νT_pos, fun ν n hν ε hε hε' hP M hMdef => ?_⟩
  · rw [ha, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have : (0 : ℝ) ≤ K * k := by positivity
    linarith
  have hν1 := hν.trans_le (min_le_left ν₁ D.νT)
  have hνT := hν.trans_le (min_le_right ν₁ D.νT)
  have ν1 : ν ≤ 1 := hν1.le.trans h1'
  subst hMdef
  set Λ := Real.exp (a * d / ν) with hΛ
  have L1 : 1 ≤ Λ := Real.one_le_exp (by positivity)
  have L0 : 0 < Λ := by positivity
  have sψ : Sm (D.ψ ν) := D.ψ_smooth ν n hνT
  have sχ : Sm (boxCut Λ) := (contDiff_boxCut Λ).contDiffOn
  set Γ := G * ν⁻¹ ^ (N + 2) * Λ ^ K with hΓ
  have i1 : 1 ≤ ν⁻¹ := (one_le_inv₀ n).2 ν1
  have Lp : ∀ {m : ℕ}, m ≤ K → Λ ^ m ≤ Λ ^ K := fun h => pow_le_pow_right₀ L1 h
  have np : ∀ {m : ℕ}, m ≤ N + 2 → ν⁻¹ ^ m ≤ ν⁻¹ ^ (N + 2) := fun h => pow_le_pow_right₀ i1 h
  -- every part of `Γ`
  have part : ∀ {c : ℝ} {m m' : ℕ} {g : ℝ}, 0 ≤ c → c ≤ G → m ≤ N + 2 → m' ≤ K →
      g ≤ c * ν⁻¹ ^ m * Λ ^ m' → g ≤ Γ := by
    intro c m m' g hc hcG hm hm' hg
    refine hg.trans ?_
    rw [hΓ]
    have := np hm
    have := Lp hm'
    gcongr
  have gpos : 0 ≤ B₈ * 16 ^ 8 ∧ 0 ≤ 2 ^ j * B * (2 ^ j * C) := ⟨by positivity, by positivity⟩
  have big : 2 + ν + ν⁻¹ + cell ν + (cell ν)⁻¹ + ((4 * Λ)⁻¹)⁻¹ + 8 * Λ + 8 * Λ ≤ Γ := by
    refine part (c := 27) (m := 2) (m' := 1) (by norm_num) (by rw [hG]; linarith) (by omega)
      (by omega) ?_
    have e2 : ν⁻¹ ≤ ν⁻¹ ^ 2 := by nlinarith
    have e3 : 1 ≤ ν⁻¹ ^ 2 := one_le_pow₀ i1
    have e4 : ν⁻¹ ^ 2 ≤ ν⁻¹ ^ 2 * Λ := le_mul_of_one_le_right (by positivity) L1
    have e5 : Λ ≤ ν⁻¹ ^ 2 * Λ := le_mul_of_one_le_left L0.le e3
    have e6 : (cell ν)⁻¹ ≤ 1 := by rw [cell, inv_inv]; exact pow_le_one₀ n.le ν1
    have e7 : cell ν = ν⁻¹ ^ 2 := by rw [cell, inv_pow]
    rw [e7, ← e7, e7, inv_inv, pow_one]
    rw [e7] at e6
    linarith
  have ck8 : ∀ c : ℝ, 1 ≤ c → c ≤ 16 → CkLe 8 (boxCut (c * Λ)) Γ := by
    intro c hc hc'
    refine (h8 (c * Λ) (one_le_mul_of_one_le_of_one_le hc L1)).mono le_rfl ?_
    refine part (c := B₈ * 16 ^ 8) (m := 0) (m' := 8) (by positivity) (by rw [hG]; linarith)
      (by omega) (by omega) ?_
    rw [pow_zero, mul_one, mul_pow, ← mul_assoc]
    gcongr
  have ckM : ∀ l i i', CkLe j (boxM (boxCut Λ) (D.ψ ν) l i i') Γ := by
    intro l i i'
    refine (hM ν n hν1 (boxCut Λ) _ sχ (hj Λ L1) l i i').mono le_rfl ?_
    refine part (c := 2 ^ j * B * (2 ^ j * C)) (m := N) (m' := j) (by positivity)
      (by rw [hG]; linarith) (by omega) (by omega) (le_of_eq (by ring))
  have main := hC ν ε n ν1 hε hP (4 * Λ)⁻¹ (8 * Λ) (8 * Λ) Γ (by positivity)
    ((inv_le_one_of_one_le₀ (by linarith)).trans_lt (by linarith)) (by positivity) big
    (boxCut (4 * Λ)) (boxCut (16 * Λ)) (contDiff_boxCut _) (contDiff_boxCut _)
    (ck8 4 (by norm_num) (by norm_num)) (ck8 16 (by norm_num) (by norm_num))
    (fun _ => rfl) (fun _ => rfl)
    (fun x hx => by
      obtain ⟨u, v, w⟩ := boxCut_ne_zero (by positivity) hx
      exact ⟨(inv_le_iff_one_le_mul₀' (by positivity)).2 u, by linarith, by linarith⟩)
    ⟨{x | (8 * Λ)⁻¹ < x.2.2 ∧ x.2.2 < 16 * Λ ∧ |x.2.1| < 16 * Λ},
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).inter
          (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)),
      fun x hx => ⟨lt_of_lt_of_le (inv_strictAnti₀ (by positivity) (by linarith)) hx.1,
        by linarith [hx.2.1], by linarith [hx.2.2]⟩,
      fun x hx => boxCut_eq_one (by positivity) (by
        have := (inv_lt_iff_one_lt_mul₀' (by positivity : 0 < 8 * Λ)).1 hx.1
        linarith) hx.2.1.le hx.2.2.le⟩
    (boxM (boxCut Λ) (D.ψ ν)) (sm_boxM sχ sψ) ckM
    (fun l i i' x hx => boxM_shift (fun _ => rfl) (D.ψ_periodic ν n hνT) l i i' hx)
    (fun l i i' x _ hx => by
      obtain ⟨u, v, w⟩ := boxCut_ne_zero L0 (boxM_ne_zero hx)
      exact boxCut_eq_one (by positivity) (by linarith) (by linarith) (by linarith))
  refine main.trans ?_
  have g1 : Γ ^ k = G ^ k * ν⁻¹ ^ ((N + 2) * k) * Real.exp (K * k * (a * d / ν)) := by
    rw [hΓ, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hΛ, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have g2 : ε ^ (2 / 539 : ℝ) ≤ Real.exp (-d / ν * (2 / 539)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hε.le hε' (by norm_num)
  have g3 : K * k * (a * d / ν) + -d / ν * (2 / 539) ≤ -(d / 539) / ν := by
    have : (K * k : ℝ) * a ≤ 1 / 539 := by
      rw [ha, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have e : K * k * (a * d / ν) + -d / ν * (2 / 539) = (K * k * a - 2 / 539) * (d / ν) := by ring
    have e' : -(d / 539) / ν = (-(1 / 539)) * (d / ν) := by ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc C₁ * Γ ^ k * ε ^ (2 / 539 : ℝ) ≤ |C₁| * Γ ^ k * Real.exp (-d / ν * (2 / 539)) := by
        have : 0 ≤ Γ := by positivity
        gcongr
        exact le_abs_self _
    _ = |C₁| * G ^ k * ν⁻¹ ^ ((N + 2) * k)
          * Real.exp (K * k * (a * d / ν) + -d / ν * (2 / 539)) := by
        rw [g1, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 g3) (by positivity)

/-- `‖K_ε - K₀‖` is exponentially small, uniformly for `0 < ε ≤ e^{-d/ν}`. -/
theorem advect_sub_small {d : ℝ} (hd : 0 < d) : ∃ κ > 0, κ ≤ d ∧ ∃ F : ℝ → ℝ, ExpLe κ F ∧
    ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 < ε → ε ≤ Real.exp (-d / ν) →
      ‖advect ν ε (vel ε (D.ψ ν)) (E.T ν ε) - advect ν 0 (vel 0 (D.ψ ν)) (E.T ν 0)‖ ≤ F ν := by
  obtain ⟨a, ha0, ha1, F, hF, ν₁, h1, H⟩ := box_compare D E hd
  obtain ⟨C, N, ν₂, hC, h2, h2', R⟩ := rowBounds D
  obtain ⟨Ct, hCt⟩ := E.bound
  obtain ⟨ν₃, h3, h3', S⟩ := ((ExpLe.exp d).mul (ExpLe.poly (C := 2) (by norm_num) 2)).small
    (by simpa using hd) one_pos
  have κ1 : a * d / 2 ≤ d / 539 := by nlinarith
  refine ⟨a * d / 2, by positivity, by linarith, fun ν => 24 * (Real.exp (-d / ν) * (C * ν⁻¹ ^ N)
      + 2 * (C * ν⁻¹ ^ N) * Real.exp (-(a * d / 2) / ν)) * (|Ct| * ν⁻¹) + F ν, ?_,
    min (min ν₁ ν₂) ν₃, lt_min (lt_min h1 h2) h3, fun ν n hν ε hε hε' => ?_⟩
  · have t1 := ((ExpLe.exp d).weaken (κ' := a * d / 2) (by linarith)).mul (ExpLe.poly hC N)
    have t2 := (ExpLe.poly (C := 2 * C) (by positivity) N).mul (ExpLe.exp (a * d / 2))
    rw [add_zero] at t1
    rw [zero_add] at t2
    have t3 := (((ExpLe.poly (C := 24) (by norm_num) 0).mul (t1.add t2)).mul
      (ExpLe.poly (abs_nonneg Ct) 1))
    rw [zero_add, add_zero] at t3
    obtain ⟨c, m, u, hc, hu, hu', K⟩ := t3.add (hF.weaken κ1)
    refine ⟨c, m, u, hc, hu, hu', fun ν p q => ?_⟩
    have := K ν p q
    simp only [pow_zero, mul_one, pow_one] at this
    simpa only [mul_assoc] using this
  have n1 := hν.trans_le ((min_le_left _ _).trans (min_le_left ν₁ ν₂))
  have n2 := hν.trans_le ((min_le_left _ _).trans (min_le_right ν₁ ν₂))
  have n3 := hν.trans_le (min_le_right _ ν₃)
  have ν1 : ν ≤ 1 := n2.le.trans h2'
  have e1 : Real.exp (-d / ν) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith) n.le)
  have cp : 0 < cell ν := by rw [cell]; positivity
  have hP : 2 * ε * cell ν ≤ 1 := by
    refine le_trans ?_ (S ν n n3)
    rw [cell, ← inv_pow]
    calc 2 * ε * ν⁻¹ ^ 2 ≤ 2 * Real.exp (-d / ν) * ν⁻¹ ^ 2 := by gcongr
      _ = _ := by ring
  set Λ := Real.exp (a * d / ν) with hΛ
  have L1 : 1 ≤ Λ := Real.one_le_exp (by positivity)
  have T : ∀ ε', 0 ≤ ε' → 2 * ε' * cell ν ≤ 1 → (E.T ν ε').Le (|Ct| * ν⁻¹) := by
    intro ε' h0 hp
    have i1 : 1 ≤ ν⁻¹ := (one_le_inv₀ n).2 ν1
    have sq : ν ≤ √ν := by
      nlinarith [Real.sq_sqrt n.le, Real.sqrt_nonneg ν, Real.sqrt_le_one.2 ν1]
    have s0 : 0 < √ν := Real.sqrt_pos.2 n
    have K := fun G => (hCt ν ε' n ν1 h0 hp G).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Ct) (norm_nonneg G))
    have c1 : |Ct| ≤ |Ct| * ν⁻¹ := le_mul_of_one_le_right (abs_nonneg _) i1
    have up : ∀ G : Src ν, |Ct| * ‖G‖ ≤ |Ct| * ν⁻¹ * ‖G‖ := fun G =>
      mul_le_mul_of_nonneg_right c1 (norm_nonneg G)
    have dn : ∀ (u : ℝ) (G : Src ν), √ν * u ≤ |Ct| * ‖G‖ → 0 ≤ u → u ≤ |Ct| * ν⁻¹ * ‖G‖ := by
      intro u G h hu
      have : ν * u ≤ |Ct| * ‖G‖ := (mul_le_mul_of_nonneg_right sq hu).trans h
      calc u = ν⁻¹ * (ν * u) := by field_simp
        _ ≤ ν⁻¹ * (|Ct| * ‖G‖) := by gcongr
        _ = _ := by ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun G => ?_
    all_goals
      have k := K G
      have p1 := norm_nonneg ((E.T ν ε').val G)
      have p2 := norm_nonneg ((E.T ν ε').age G)
      have p3 := mul_nonneg s0.le (norm_nonneg ((E.T ν ε').rad G))
      have p4 := mul_nonneg s0.le (norm_nonneg ((E.T ν ε').ax G))
      rw [mul_add] at k
    · exact le_trans (by linarith) (up G)
    · exact le_trans (by linarith) (up G)
    · exact dn _ G (by linarith) (norm_nonneg _)
    · exact dn _ G (by linarith) (norm_nonneg _)
  have b := advect_sub_le hε.le (R ν n n2 ε hε.le (hε'.trans e1) Λ L1)
    (R ν n n2 0 le_rfl zero_le_one Λ L1) (T ε hε.le hP) (T 0 le_rfl (by simp))
  refine b.trans (add_le_add ?_ (H ν n n1 ε hε hε' hP _ rfl))
  have e2 : 2 * (C * ν⁻¹ ^ N) / √Λ = 2 * (C * ν⁻¹ ^ N) * Real.exp (-(a * d / 2) / ν) := by
    rw [hΛ, ← Real.exp_half, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [e2]
  gcongr

/-- A right inverse of `A₀` is corrected to one of `A` when `‖(A - A₀) J‖ ≤ 1/2`. -/
theorem neumann_right_inverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A A₀ : Y →L[ℝ] X} {J : X →L[ℝ] Y}
    (h₀ : A₀ ∘L J = ContinuousLinearMap.id ℝ X) (h : ‖(A - A₀) ∘L J‖ ≤ 1 / 2) :
    A ∘L (J ∘L Ring.inverse (ContinuousLinearMap.id ℝ X + (A - A₀) ∘L J))
        = ContinuousLinearMap.id ℝ X ∧
      ‖J ∘L Ring.inverse (ContinuousLinearMap.id ℝ X + (A - A₀) ∘L J)‖ ≤ 2 * ‖J‖ := by
  set S := (A - A₀) ∘L J with hS
  have hu : IsUnit (ContinuousLinearMap.id ℝ X + S) := by
    have : ‖-S‖ < 1 := by rw [norm_neg]; linarith
    have := isUnit_one_sub_of_norm_lt_one this
    rwa [sub_neg_eq_add] at this
  set I₁ := Ring.inverse (ContinuousLinearMap.id ℝ X + S) with hI₁
  have inv : (ContinuousLinearMap.id ℝ X + S) ∘L I₁ = ContinuousLinearMap.id ℝ X :=
    Ring.mul_inverse_cancel _ hu
  constructor
  · rw [← ContinuousLinearMap.comp_assoc]
    have : A ∘L J = ContinuousLinearMap.id ℝ X + S := by
      rw [← h₀, hS, ← ContinuousLinearMap.add_comp]
      congr 1; abel
    rw [this, inv]
  · have nI : ‖I₁‖ ≤ 2 := by
      have e : I₁ = ContinuousLinearMap.id ℝ X - S ∘L I₁ := by
        rw [← inv, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp, add_sub_cancel_right]
      have b : ‖I₁‖ ≤ 1 + 1 / 2 * ‖I₁‖ := by
        conv_lhs => rw [e]
        refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      linarith
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]; gcongr

variable {D E} (Z : FlatInverse D E)

/-- **The uniform right inverse.** For every `d > 0` there is a threshold for the loss exponent
`m`, and for each such `m` and all small `ν` one flat right inverse `J` serves every
`0 < ε ≤ e^{-d/ν}`: `‖(A_ε - A₀) J‖ ≤ 1/2`, `J_ε = J [1 + (A_ε - A₀) J]⁻¹` is a right inverse of
`A_ε`, and `‖J_ε‖ ≤ 2 ‖J‖`. -/
theorem FlatInverse.curved_right_inverse {d : ℝ} (hd : 0 < d) : ∃ m₁ > 0, ∀ m, 0 < m → m ≤ m₁ →
    ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 < ε → ε ≤ Real.exp (-d / ν) →
      ‖(row ν ε (D.ψ ν) (Z.inlet m ν) (E.T ν ε) - row ν 0 (D.ψ ν) (Z.inlet m ν) (E.T ν 0))
          ∘L Z.J m ν‖ ≤ 1 / 2 ∧
      row ν ε (D.ψ ν) (Z.inlet m ν) (E.T ν ε) ∘L Z.curved m ν ε
        = ContinuousLinearMap.id ℝ (Src ν) ∧
      ‖Z.curved m ν ε‖ ≤ 2 * ‖Z.J m ν‖ := by
  obtain ⟨κ, hκ, hκd, F, hF, ν₁, h1, H⟩ := advect_sub_small D E hd
  refine ⟨κ / 2, by positivity, fun m hm hm' => ?_⟩
  obtain ⟨C, N, ν₂, hC, h2, h2', I⟩ := inletCol_sub_le Z hm
  obtain ⟨C', N', ν₃, h3, hJ⟩ := Z.bound m hm
  obtain ⟨ν₄, h4, hR⟩ := Z.right_inverse m hm
  have hJ' : ExpLe (-m) fun ν => |C'| * ν⁻¹ ^ N' * Real.exp (m / ν) :=
    ⟨|C'|, N', 1, abs_nonneg _, one_pos, le_rfl, fun ν n _ => ⟨by positivity, by rw [neg_neg]⟩⟩
  have t := (hF.add (((ExpLe.exp d).weaken hκd).mul (ExpLe.poly hC N) |>.weaken
    (by rw [add_zero]))).mul hJ'
  obtain ⟨ν₅, h5, h5', S⟩ := t.small (by linarith) (one_half_pos (α := ℝ))
  refine ⟨min (min (min ν₁ ν₂) (min ν₃ ν₄)) ν₅, lt_min (lt_min (lt_min h1 h2) (lt_min h3 h4)) h5,
    fun ν n hν ε hε hε' => ?_⟩
  have n' := hν.trans_le (min_le_left (min (min ν₁ ν₂) (min ν₃ ν₄)) ν₅)
  have n1 := n'.trans_le ((min_le_left _ _).trans (min_le_left ν₁ ν₂))
  have n2 := n'.trans_le ((min_le_left _ _).trans (min_le_right ν₁ ν₂))
  have n3 := n'.trans_le ((min_le_right _ _).trans (min_le_left ν₃ ν₄))
  have n4 := n'.trans_le ((min_le_right _ _).trans (min_le_right ν₃ ν₄))
  have n5 := hν.trans_le (min_le_right (min (min ν₁ ν₂) (min ν₃ ν₄)) ν₅)
  have e1 : Real.exp (-d / ν) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith) n.le)
  set A := row ν ε (D.ψ ν) (Z.inlet m ν) (E.T ν ε) with hA
  set A₀ := row ν 0 (D.ψ ν) (Z.inlet m ν) (E.T ν 0) with hA₀
  have dA : ‖A - A₀‖ ≤ F ν + Real.exp (-d / ν) * (C * ν⁻¹ ^ N) := by
    have b1 := H ν n n1 ε hε hε'
    have b2 : ‖inletCol ν ε (D.ψ ν) (Z.inlet m ν) - inletCol ν 0 (D.ψ ν) (Z.inlet m ν)‖
        ≤ Real.exp (-d / ν) * (C * ν⁻¹ ^ N) :=
      (I ν n n2 ε hε.le (hε'.trans e1)).trans (by gcongr)
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg ((norm_nonneg _).trans b1) (by positivity)) fun p => ?_
    have e : (A - A₀) p = (advect ν ε (vel ε (D.ψ ν)) (E.T ν ε)
          - advect ν 0 (vel 0 (D.ψ ν)) (E.T ν 0)) p.1
        + (inletCol ν ε (D.ψ ν) (Z.inlet m ν) - inletCol ν 0 (D.ψ ν) (Z.inlet m ν)) p.2 := by
      simp only [hA, hA₀, row, sub_apply, add_apply, ContinuousLinearMap.coprod_apply]
      abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul b1 (norm_fst_le p) (norm_nonneg _) ((norm_nonneg _).trans b1))
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul b2 (norm_snd_le p) (norm_nonneg _) (by positivity))
  have half : ‖(A - A₀) ∘L Z.J m ν‖ ≤ 1 / 2 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul dA ((hJ ν n n3).trans ?_) (norm_nonneg _)
      ((norm_nonneg _).trans dA)).trans (S ν n n5)
    gcongr; exact le_abs_self _
  exact ⟨half, neumann_right_inverse (hR ν n n4) half⟩

end NoFeller
