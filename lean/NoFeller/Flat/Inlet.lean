-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.Coefficients
public import NoFeller.Flat.Operators

@[expose] public section

/-!
# The inlet column: `C_ε - C₀ = O(ε)` with polynomial cost, for every `0 < ε ≤ 1`

This is the first estimate of BCL (7.20). BCL prints it for `ε = e^{-d/ν}`; here it is proved for
all `ε`.
-/

namespace NoFeller

open Set MeasureTheory
open scoped ContDiff ENNReal

/-- Smooth, with every derivative decaying in age and in `η` faster than any power, at
polynomial cost. -/
structure SP (f : ℝ → ℝ → Pt → ℝ) : Prop where
  smooth : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 → Sm (f ν ε)
  bound : ∀ (w : List (Fin 3)) (j k : ℕ),
    PB fun ν ε x => (1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (f ν ε) x)

variable {f g : ℝ → ℝ → Pt → ℝ}

theorem SP.pd (h : SP f) (i : Fin 3) : SP fun ν ε => pd i (f ν ε) := by
  obtain ⟨ν₁, h1, hs⟩ := h.smooth
  refine ⟨⟨ν₁, h1, fun ν a b ε c d => (hs ν a b ε c d).pd i⟩, fun w j k => ?_⟩
  simpa only [pds_concat] using h.bound (w ++ [i]) j k

theorem SP.add (hf : SP f) (hg : SP g) : SP fun ν ε x => f ν ε x + g ν ε x := by
  obtain ⟨ν₁, h1, hs⟩ := hf.smooth
  obtain ⟨ν₂, h2, ht⟩ := hg.smooth
  refine ⟨⟨min ν₁ ν₂, lt_min h1 h2, fun ν a b ε c d =>
    (hs ν a (b.trans_le (min_le_left _ _)) ε c d).add
      (ht ν a (b.trans_le (min_le_right _ _)) ε c d)⟩, fun w j k => ?_⟩
  refine ((hf.bound w j k).add (hg.bound w j k)).congr (min ν₁ ν₂) (lt_min h1 h2)
    fun ν a b ε c d x hx => ?_
  rw [pds_add (hs ν a (b.trans_le (min_le_left _ _)) ε c d)
    (ht ν a (b.trans_le (min_le_right _ _)) ε c d) w x hx]
  ring

theorem SP.smul (hf : SP f) {a : ℝ → ℝ → ℝ} (ha : PB fun ν ε _ => a ν ε) :
    SP fun ν ε x => a ν ε * f ν ε x := by
  obtain ⟨ν₁, h1, hs⟩ := hf.smooth
  refine ⟨⟨ν₁, h1, fun ν b c ε d e => contDiffOn_const.mul (hs ν b c ε d e)⟩, fun w j k => ?_⟩
  refine (ha.mul (hf.bound w j k)).congr ν₁ h1 fun ν b c ε d e x hx => ?_
  rw [pds_const_mul (hs ν b c ε d e) _ w x hx]
  ring

theorem SP.neg (hf : SP f) : SP fun ν ε x => -f ν ε x := by
  simpa using hf.smul (PB.const (-1))

theorem SP.coord_mul {t : Pt → ℝ} (l : Fin 3) (st : Sm t)
    (hpd : ∀ i x, NoFeller.pd i t x = if i = l then 1 else 0)
    (ht : ∀ (f : ℝ → ℝ → Pt → ℝ) (j k : ℕ),
      (∀ j k, PB fun ν ε x => (1 + x.2.2) ^ j * (x.2.1 ^ k * f ν ε x)) →
        PB fun ν ε x => (1 + x.2.2) ^ j * (x.2.1 ^ k * (t x * f ν ε x))) :
    SP f → SP fun ν ε x => t x * f ν ε x := by
  intro hf
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨ν₁, h1, hs⟩ := hf.smooth
    exact ⟨ν₁, h1, fun ν a b ε c d => st.mul (hs ν a b ε c d)⟩
  · suffices H : ∀ (n : ℕ) (f : ℝ → ℝ → Pt → ℝ), SP f → ∀ w : List (Fin 3), w.length = n →
        ∀ j k, PB fun ν ε x => (1 + x.2.2) ^ j * (x.2.1 ^ k * pds w (fun y => t y * f ν ε y) x) from
      H _ f hf w rfl
    intro n
    induction n with
    | zero =>
      intro f hf w hw j k
      obtain rfl := List.length_eq_zero_iff.1 hw
      exact ht f j k fun j k => hf.bound [] j k
    | succ n ih =>
      intro f hf w hw j k
      obtain ⟨ν₁, h1, hs⟩ := hf.smooth
      rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
      · simp at hw
      rw [List.concat_eq_append] at hw ⊢
      have hw' : w'.length = n := by simpa using hw
      have b1 := ih _ (hf.pd i) w' hw' j k
      have b2 := (hf.bound w' j k).const_mul (if i = l then 1 else 0)
      refine (b1.add b2).congr ν₁ h1 fun ν a b ε c d x hx => ?_
      have sf := hs ν a b ε c d
      rw [pds_concat, pds_congr (fun y hy => (pd_mul st sf i hy).trans
        (by rw [hpd, add_comm])) w' x hx, pds_add (st.mul (sf.pd i)) (contDiffOn_const.mul sf) w' x hx,
        pds_const_mul sf _ w' x hx]
      ring

theorem SP.eta_mul (hf : SP f) : SP fun ν ε x => x.2.1 * f ν ε x :=
  SP.coord_mul 1 sm_eta pd_eta (fun f j k h => (h j (k + 1)).congr 1 one_pos
    fun _ _ _ _ _ _ _ _ => by ring) hf

theorem SP.age_mul (hf : SP f) : SP fun ν ε x => x.2.2 * f ν ε x :=
  SP.coord_mul 2 sm_age pd_age (fun f j k h => ((h (j + 1) k).sub (h j k)).congr 1 one_pos
    fun _ _ _ _ _ _ _ _ => by ring) hf

theorem SP.dil (hf : SP f) : SP fun ν ε => dil (f ν ε) := by
  have := (hf.pd 1).eta_mul.add ((hf.pd 2).age_mul.smul (PB.const 2))
  refine cast (congrArg SP ?_) this
  funext ν ε x; simp only [NoFeller.dil]; ring

theorem SP.axial (hf : SP f) : SP fun ν ε => axial (f ν ε) := by
  have := hf.add hf.dil.neg
  refine cast (congrArg SP ?_) this
  funext ν ε x; simp only [NoFeller.axial]; ring

theorem SP.vel (hf : SP f) (i : Fin 2) : SP fun ν ε => vel ε (f ν ε) i := by
  fin_cases i
  · exact (hf.pd 1).neg
  · exact (hf.pd 0).add (hf.axial.smul PB.eps)

theorem SP.vel_zero (hf : SP f) (i : Fin 2) : SP fun ν ε => NoFeller.vel 0 (f ν ε) i := by
  fin_cases i
  · exact (hf.pd 1).neg
  · exact (hf.pd 0).add (hf.axial.smul (PB.const 0))

/-- Decay in age and in `η` faster than any power, at polynomial cost, without derivatives. -/
def Dec (f : ℝ → ℝ → Pt → ℝ) : Prop :=
  ∀ j k : ℕ, PB fun ν ε x => (1 + x.2.2) ^ j * (x.2.1 ^ k * f ν ε x)

theorem SP.dec (hf : SP f) : Dec f := fun j k => hf.bound [] j k

theorem Dec.add (hf : Dec f) (hg : Dec g) : Dec fun ν ε x => f ν ε x + g ν ε x := fun j k =>
  ((hf j k).add (hg j k)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by ring

theorem Dec.sub (hf : Dec f) (hg : Dec g) : Dec fun ν ε x => f ν ε x - g ν ε x := fun j k =>
  ((hf j k).sub (hg j k)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by ring

/-- A decaying function times a bounded one decays. -/
theorem PB.dec_mul (hg : PB g) (hf : Dec f) : Dec fun ν ε x => g ν ε x * f ν ε x := fun j k =>
  (hg.mul (hf j k)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by ring

/-! ### The difference of the sources -/

variable (D : Train)

theorem psi_grad₀ (i j : Fin 2) (n k : ℕ) (h : n + k ≤ 3) :
    PB fun ν _ x => √(1 + x.2.2) ^ n * (x.2.1 ^ k * grad₀ (D.ψ ν) i j x) := by
  fin_cases i <;> fin_cases j
  · refine (psi_bound D [0, 1] n k (by simp)).neg.congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
    change _ * (_ * -pds [0, 1] _ x) = _; ring
  · refine (psi_bound D [1, 1] n k (by simp; omega)).neg.congr 1 one_pos
      fun _ _ _ _ _ _ x _ => ?_
    change _ * (_ * -pds [1, 1] _ x) = _; ring
  · exact psi_bound D [0, 0] n k (by simp)
  · exact psi_bound D [1, 0] n k (by simp)

theorem psi_grad₁ (i j : Fin 2) :
    PB fun ν ε x => √(1 + x.2.2) ^ 2 * grad₁ ε (D.ψ ν) i j x := by
  have T := psi_term D
  fin_cases i <;> fin_cases j
  · refine (((T [1, 1] 2 0 1 (by simp)).add ((T [2, 1] 2 1 0 (by simp)).const_mul 2)).add
      (T [1] 2 0 0 (by simp))).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
    change _ * (x.2.1 * pds [1, 1] _ x + 2 * (x.2.2 * pds [2, 1] _ x) + pds [1] _ x) = _
    ring
  · refine (PB.const 0).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
    change _ * (0 : ℝ) = 0; ring
  · refine ((((T [0] 2 0 0 (by simp)).sub ((T [0, 1] 2 0 1 (by simp)).add
      ((T [0, 2] 2 1 0 (by simp)).const_mul 2))).sub (((T [1, 0] 2 0 1 (by simp)).add
      ((T [2, 0] 2 1 0 (by simp)).const_mul 2)).add (T [0] 2 0 0 (by simp)))).sub
      (PB.eps.mul (cancel_bound D))).congr 1 one_pos fun ν _ _ ε _ _ x hx => ?_
    have hs : 0 < x.2.2 := hx
    have r : √(1 + x.2.2) ^ 2 = 1 + x.2.2 := Real.sq_sqrt (by positivity)
    change √(1 + x.2.2) ^ 2 * (pds [0] _ x - (x.2.1 * pds [0, 1] _ x + 2 * (x.2.2 * pds [0, 2] _ x))
        - (x.2.1 * pds [1, 0] _ x + 2 * (x.2.2 * pds [2, 0] _ x) + pds [0] _ x) - ε * cancel _ x) = _
    rw [r]; ring
  · refine ((T [1, 1] 2 0 1 (by simp)).neg.sub ((T [1, 2] 2 1 0 (by simp)).const_mul 2)).congr
      1 one_pos fun _ _ _ _ _ _ x _ => ?_
    change _ * (-(x.2.1 * pds [1, 1] _ x) - 2 * (x.2.2 * pds [1, 2] _ x)) = _
    ring

theorem psi_axial : PB fun ν _ x => √(1 + x.2.2) * axial (D.ψ ν) x := by
  have T := psi_term D
  refine (((T [] 1 0 0 (by simp)).sub (T [1] 1 0 1 (by simp))).sub
    ((T [2] 1 1 0 (by simp)).const_mul 2)).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
  rw [axial_eq]; ring

/-- Removing the weights that are at least one. -/
theorem PB.of_sqrt {f : ℝ → ℝ → Pt → ℝ} (n : ℕ) (h : PB fun ν ε x => √(1 + x.2.2) ^ n * f ν ε x) :
    PB f :=
  h.mono' fun _ _ _ _ _ _ x hx => by
    have hs : 0 < x.2.2 := hx
    rw [abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]
    exact one_le_pow₀ (Real.one_le_sqrt.2 (by linarith))

/-- The bracket of the inlet source at `ε = 0`. -/
noncomputable def src₀ (ν : ℝ) (ψ φ : Pt → ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  pd 2 (vel 0 φ i) x - ν * (pd 0 (pd 0 (vel 0 φ i)) x + pd 1 (pd 1 (vel 0 φ i)) x)
    + (-pd 1 ψ x * pd 0 (vel 0 φ i) x + pd 0 ψ x * pd 1 (vel 0 φ i) x
      + (grad₀ ψ i 0 x * -pd 1 φ x + grad₀ ψ i 1 x * pd 0 φ x))

/-- The factor of `ε` in the bracket of the inlet source. Here `e₁` is the part of the inlet
velocity with the factor `ε`. -/
noncomputable def src₁ (ν ε : ℝ) (ψ φ e₁ : Pt → ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  pd 2 e₁ x - ν * (pd 0 (pd 0 e₁) x + pd 1 (pd 1 e₁) x)
    + ν * (2 * (dil (pd 0 (vel ε φ i)) x + pd 0 (vel ε φ i) x)
      - ε * (dil (dil (vel ε φ i)) x + dil (vel ε φ i) x
        + (dil (vel ε φ i) x + vel ε φ i x) - if i = 0 then vel ε φ i x else 0))
    + (-pd 1 ψ x * (pd 0 e₁ x - (dil (vel ε φ i) x + vel ε φ i x))
      + axial ψ x * pd 1 (vel ε φ i) x + pd 0 ψ x * pd 1 e₁ x
      + grad₁ ε ψ i 0 x * -pd 1 φ x
      + (grad₀ ψ i 1 x + ε * grad₁ ε ψ i 1 x) * axial φ x + grad₁ ε ψ i 1 x * pd 0 φ x)

/-- The part of the velocity of `φ` that carries the factor `ε`. -/
noncomputable def vel₁ (φ : Pt → ℝ) : Fin 2 → Pt → ℝ := ![fun _ => 0, axial φ]

theorem vel_split (ε : ℝ) (φ : Pt → ℝ) (i : Fin 2) (x : Pt) :
    vel ε φ i x = vel 0 φ i x + ε * vel₁ φ i x := by
  fin_cases i
  · change -pd 1 φ x = -pd 1 φ x + ε * 0; ring
  · change pd 0 φ x + ε * (φ x - dil φ x) = pd 0 φ x + 0 * (φ x - dil φ x) + ε * axial φ x
    rw [axial]; ring

theorem inletSource_split {ψ φ : Pt → ℝ} (hψ : Sm ψ) (hφ : Sm φ) (ν ε : ℝ) (i : Fin 2) {x : Pt}
    (hx : x ∈ ages) : inletSource ν ε ψ φ i x
      = x.2.2 * src₀ ν ψ φ i x + ε * (x.2.2 * src₁ ν ε ψ φ (vel₁ φ i) i x) := by
  have se := hφ.vel ε i
  have s0 := hφ.vel 0 i
  have s1 : Sm (vel₁ φ i) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hφ.axial
  have e : ∀ y ∈ ages, vel ε φ i y = vel 0 φ i y + ε * vel₁ φ i y := fun y _ => vel_split ε φ i y
  have d1 : ∀ l, ∀ y ∈ ages, pd l (vel ε φ i) y = pd l (vel 0 φ i) y + ε * pd l (vel₁ φ i) y :=
    fun l y hy => by
      rw [pd_congr e l y hy, pd_add s0 (contDiffOn_const.mul s1) l hy, pd_const_mul s1 _ l hy]
  have d2 : ∀ l l', pd l (pd l' (vel ε φ i)) x
      = pd l (pd l' (vel 0 φ i)) x + ε * pd l (pd l' (vel₁ φ i)) x := fun l l' => by
    rw [pd_congr (d1 l') l x hx, pd_add (s0.pd l') (contDiffOn_const.mul (s1.pd l')) l hx,
      pd_const_mul (s1.pd l') _ l hx]
  have dd : dil (fun y => dil (vel ε φ i) y + vel ε φ i y) x
      = dil (dil (vel ε φ i)) x + dil (vel ε φ i) x := by
    rw [dil, pd_add se.dil se 1 hx, pd_add se.dil se 2 hx, dil, dil]
    ring
  have g0 := grad_split hψ ε i 0 hx
  have g1 := grad_split hψ ε i 1 hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at g0 g1
  rw [inletSource, g0, g1, dd, src₀, src₁]
  simp only [vel_zero ε, vel_one ε]
  rw [radial, d1 0 x hx, d2 0 0, d2 1 1, d1 2 x hx, d1 1 x hx]
  ring

end NoFeller
