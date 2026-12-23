-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.Calculus

@[expose] public section

/-!
# Cutoffs of the observation box
-/

namespace NoFeller

open Set Filter
open scoped ContDiff Topology

theorem CkLe.mono {k k' : ℕ} {f : Pt → ℝ} {A B : ℝ} (h : CkLe k f A) (hk : k' ≤ k) (hA : A ≤ B) :
    CkLe k' f B := fun w hw x hx => (h w (hw.trans hk) x hx).trans hA

theorem CkLe.pd {k : ℕ} {f : Pt → ℝ} {A : ℝ} (h : CkLe (k + 1) f A) (i : Fin 3) :
    CkLe k (pd i f) A := fun w hw x hx => by
  rw [← pds_concat]; exact h _ (by simpa using hw) x hx

theorem ckLe_succ {k : ℕ} {f : Pt → ℝ} {A : ℝ} (h0 : ∀ x ∈ ages, |f x| ≤ A)
    (h : ∀ i, CkLe k (NoFeller.pd i f) A) : CkLe (k + 1) f A := by
  intro w hw x hx
  rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
  · exact h0 x hx
  · rw [List.concat_eq_append, pds_concat]
    exact h i w' (by simpa using hw) x hx

theorem CkLe.congr {k : ℕ} {f g : Pt → ℝ} {A : ℝ} (hg : CkLe k g A) (h : ∀ x ∈ ages, f x = g x) :
    CkLe k f A := fun w hw x hx => by rw [pds_congr h w x hx]; exact hg w hw x hx

theorem CkLe.add {k : ℕ} {f g : Pt → ℝ} {A B : ℝ} (hf : CkLe k f A) (hg : CkLe k g B) (sf : Sm f)
    (sg : Sm g) : CkLe k (fun x => f x + g x) (A + B) := fun w hw x hx => by
  rw [pds_add sf sg w x hx]
  exact (abs_add_le _ _).trans (add_le_add (hf w hw x hx) (hg w hw x hx))

theorem CkLe.mul {k : ℕ} : ∀ {f g : Pt → ℝ} {A B : ℝ}, CkLe k f A → CkLe k g B → Sm f → Sm g →
    CkLe k (fun x => f x * g x) (2 ^ k * A * B) := by
  induction k with
  | zero =>
    intro f g A B hf hg _ _ w hw x hx
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    have a := hf [] le_rfl x hx
    have b := hg [] le_rfl x hx
    simp only [NoFeller.pds] at a b ⊢
    rw [abs_mul, pow_zero, one_mul]
    exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  | succ k ih =>
    intro f g A B hf hg sf sg
    have hA : 0 ≤ A := (abs_nonneg _).trans (hf [] (by simp) (0, 0, 1) (by simp [ages]))
    have hB : 0 ≤ B := (abs_nonneg _).trans (hg [] (by simp) (0, 0, 1) (by simp [ages]))
    refine ckLe_succ (fun x hx => ?_) fun i => ?_
    · have a := hf [] (by simp) x hx
      have b := hg [] (by simp) x hx
      simp only [NoFeller.pds] at a b
      rw [abs_mul]
      calc |f x| * |g x| ≤ A * B := mul_le_mul a b (abs_nonneg _) hA
        _ ≤ 2 ^ (k + 1) * (A * B) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ = _ := by ring
    · have h1 := ih (hf.pd i) (hg.mono (Nat.le_succ k) le_rfl) (sf.pd i) sg
      have h2 := ih (hf.mono (Nat.le_succ k) le_rfl) (hg.pd i) sf (sg.pd i)
      refine ((h1.add h2 ((sf.pd i).mul sg) (sf.mul (sg.pd i))).mono le_rfl
        (le_of_eq (by ring))).congr fun x hx => pd_mul sf sg i hx

/-- A weight `1 + s` on all derivatives of `f` pays the factor `s`. -/
theorem CkLe.age_mul {k : ℕ} : ∀ {f : Pt → ℝ} {A : ℝ}, Sm f →
    (∀ w : List (Fin 3), w.length ≤ k → ∀ x ∈ ages, (1 + x.2.2) * |NoFeller.pds w f x| ≤ A) →
    CkLe k (fun x => x.2.2 * f x) (2 ^ k * A) := by
  have base : ∀ {f : Pt → ℝ} {A : ℝ}, (∀ x ∈ ages, (1 + x.2.2) * |f x| ≤ A) →
      ∀ x ∈ ages, |x.2.2 * f x| ≤ A ∧ |f x| ≤ A := by
    intro f A h x hx
    have hs : 0 < x.2.2 := hx
    have := h x hx
    have p := abs_nonneg (f x)
    rw [abs_mul, abs_of_pos hs]
    constructor <;> nlinarith
  induction k with
  | zero =>
    intro f A _ h w hw x hx
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    rw [pow_zero, one_mul]
    exact (base (h [] le_rfl) x hx).1
  | succ k ih =>
    intro f A sf h
    have hA : 0 ≤ A :=
      (abs_nonneg _).trans (base (h [] (by simp)) (0, 0, 1) (by simp [ages])).2
    have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    refine ckLe_succ (fun x hx => ?_) fun i => ?_
    · refine (base (h [] (by simp)) x hx).1.trans (le_mul_of_one_le_left hA (one_le_pow₀ ?_))
      norm_num
    · have h1 := ih (sf.pd i) fun w hw x hx => by
        rw [← pds_concat]; exact h _ (by simpa using hw) x hx
      have h2 : CkLe k (fun x => (if i = 2 then 1 else 0) * f x) A := by
        intro w hw x hx
        rw [pds_const_mul sf _ w x hx]
        have := (base (h w (hw.trans (Nat.le_succ k))) x hx).2
        split_ifs <;> simp [this, hA]
      refine ((h2.add h1 (contDiffOn_const.mul sf) (sm_age.mul (sf.pd i))).mono le_rfl ?_).congr
        fun x hx => by rw [pd_mul sm_age sf i hx, pd_age]
      rw [pow_succ]; nlinarith

/-! ### One variable profiles -/

theorem pd_comp {f : Pt → ℝ} {g : ℝ → ℝ} {g' : ℝ} {x : Pt} (hg : HasDerivAt g g' (f x))
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) : pd i (fun y => g (f y)) x = g' * pd i f x := by
  have := (hg.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  simp only [pd]
  change fderiv ℝ (g ∘ f) x (dir i) = _
  rw [this]; simp

/-- The derivatives of a profile `g (a t + b)` in one coordinate `t`. -/
theorem pds_profile {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) {t : Pt → ℝ} (l : Fin 3)
    (ht : Differentiable ℝ t) (hpd : ∀ i x, pd i t x = if i = l then 1 else 0) :
    ∀ w : List (Fin 3), ∃ c : ℝ, |c| ≤ max 1 |a| ^ w.length ∧
      ∀ x, pds w (fun y => g (a * t y + b)) x = c * iteratedDeriv w.length g (a * t x + b)
  | [] => ⟨1, by simp, fun x => by simp [pds]⟩
  | i :: w => by
    obtain ⟨c, hc, h⟩ := pds_profile hg a b l ht hpd w
    refine ⟨c * (if i = l then a else 0), ?_, fun x => ?_⟩
    · rw [abs_mul, List.length_cons, pow_succ]
      refine mul_le_mul hc ?_ (abs_nonneg _) (by positivity)
      split_ifs <;> simp
    · have h1 : DifferentiableAt ℝ (fun y => a * t y + b) x := ((ht x).const_mul a).add_const b
      have h2 : HasDerivAt (fun u => c * iteratedDeriv w.length g u)
          (c * iteratedDeriv (w.length + 1) g (a * t x + b)) (a * t x + b) := by
        rw [iteratedDeriv_succ]
        exact ((hg.differentiable_iteratedDeriv _ (by exact_mod_cast WithTop.coe_lt_top _)
          _).hasDerivAt).const_mul c
      have h3 : pd i (fun y => a * t y + b) x = a * (if i = l then 1 else 0) := by
        rw [← hpd i x]
        simp only [pd]
        rw [fderiv_add_const, fderiv_const_mul (ht x)]; rfl
      simp only [pds]
      rw [funext h, pd_comp h2 h1 i, h3, List.length_cons]
      split_ifs <;> ring

theorem ckLe_profile {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) {B : ℝ}
    (hB : ∀ n ≤ k, ∀ u, |iteratedDeriv n g u| ≤ B) (a b : ℝ) {t : Pt → ℝ} (l : Fin 3)
    (ht : Differentiable ℝ t) (hpd : ∀ i x, pd i t x = if i = l then 1 else 0) :
    CkLe k (fun y => g (a * t y + b)) (max 1 |a| ^ k * B) := by
  intro w hw x _
  obtain ⟨c, hc, h⟩ := pds_profile hg a b l ht hpd w
  rw [h, abs_mul]
  exact mul_le_mul (hc.trans (pow_le_pow_right₀ (le_max_left _ _) hw)) (hB _ hw _) (abs_nonneg _)
    (by positivity)

/-- The smooth step has bounded derivatives of every order. -/
theorem smoothTransition_bounded (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n ≤ k, ∀ u, |iteratedDeriv n Real.smoothTransition u| ≤ B := by
  have one : ∀ n : ℕ, ∃ B : ℝ, ∀ u, |iteratedDeriv n Real.smoothTransition u| ≤ B := by
    intro n
    have hc : Continuous (iteratedDeriv n Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv n
        (by exact_mod_cast le_top)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max B 1, fun u => ?_⟩
    rcases lt_or_ge u 0 with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h] with v hv using Real.smoothTransition.zero_of_nonpos hv.le
      rw [this.iteratedDeriv_eq]
      simp only [iteratedDeriv_const]
      split_ifs <;> simp
    · rcases le_or_gt u 1 with h' | h'
      · exact (by simpa using hB u ⟨h, h'⟩ : _ ≤ B).trans (le_max_left _ _)
      · have : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
          filter_upwards [lt_mem_nhds h'] with v hv using Real.smoothTransition.one_of_one_le hv.le
        rw [this.iteratedDeriv_eq]
        simp only [iteratedDeriv_const]
        split_ifs <;> simp
  choose B hB using one
  refine ⟨1 + ∑ n ∈ Finset.range (k + 1), |B n|, by
    have : 0 ≤ ∑ n ∈ Finset.range (k + 1), |B n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith, fun n hn u => ?_⟩
  have h1 : |B n| ≤ ∑ n ∈ Finset.range (k + 1), |B n| :=
    Finset.single_le_sum (f := fun n => |B n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  linarith [hB n u, le_abs_self (B n)]

/-- The cutoff of the box `Λ⁻¹ ≤ s ≤ 2Λ`, `|η| ≤ 2Λ`. -/
noncomputable def boxCut (Λ : ℝ) (x : Pt) : ℝ :=
  Real.smoothTransition (Λ * x.2.2 + -1) * (1 - Real.smoothTransition (Λ⁻¹ * x.2.2 + -1))
    * ((1 - Real.smoothTransition (Λ⁻¹ * x.2.1 + -1))
      * (1 - Real.smoothTransition (-Λ⁻¹ * x.2.1 + -1)))

theorem contDiff_boxCut (Λ : ℝ) : ContDiff ℝ ∞ (boxCut Λ) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have e : ContDiff ℝ ∞ fun x : Pt => x.2.1 := contDiff_fst.comp contDiff_snd
  have s : ContDiff ℝ ∞ fun x : Pt => x.2.2 := contDiff_snd.comp contDiff_snd
  have p : ∀ (a : ℝ) {t : Pt → ℝ}, ContDiff ℝ ∞ t →
      ContDiff ℝ ∞ fun x => Real.smoothTransition (a * t x + -1) := fun a t ht =>
    h.comp ((contDiff_const.mul ht).add contDiff_const)
  exact ((p _ s).mul (contDiff_const.sub (p _ s))).mul
    ((contDiff_const.sub (p _ e)).mul (contDiff_const.sub (p _ e)))

theorem boxCut_mem (Λ : ℝ) (x : Pt) : 0 ≤ boxCut Λ x ∧ boxCut Λ x ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg
  have h1 := Real.smoothTransition.le_one
  have a : ∀ u, 0 ≤ 1 - Real.smoothTransition u := fun u => sub_nonneg.2 (h1 u)
  have b : ∀ u, 1 - Real.smoothTransition u ≤ 1 := fun u => sub_le_self _ (h0 u)
  rw [boxCut]
  exact ⟨mul_nonneg (mul_nonneg (h0 _) (a _)) (mul_nonneg (a _) (a _)),
    mul_le_one₀ (mul_le_one₀ (h1 _) (a _) (b _)) (mul_nonneg (a _) (a _))
      (mul_le_one₀ (b _) (a _) (b _))⟩

theorem boxCut_eq_one {Λ : ℝ} (h : 0 < Λ) {x : Pt} (h1 : 2 ≤ Λ * x.2.2) (h2 : x.2.2 ≤ Λ)
    (h3 : |x.2.1| ≤ Λ) : boxCut Λ x = 1 := by
  have i : 0 < Λ⁻¹ := inv_pos.2 h
  have e : Λ⁻¹ * Λ = 1 := inv_mul_cancel₀ h.ne'
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have b1 := mul_le_mul_of_nonneg_left h2 i.le
  have b2 := mul_le_mul_of_nonneg_left h5 i.le
  have b3 := mul_le_mul_of_nonneg_left h4 i.le
  rw [boxCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem boxCut_ne_zero {Λ : ℝ} (h : 0 < Λ) {x : Pt} (hx : boxCut Λ x ≠ 0) :
    1 ≤ Λ * x.2.2 ∧ x.2.2 ≤ 2 * Λ ∧ |x.2.1| ≤ 2 * Λ := by
  have e : Λ⁻¹ * (2 * Λ) = 2 := by field_simp
  have i : 0 < Λ⁻¹ := inv_pos.2 h
  refine ⟨?_, ?_, ?_⟩
  · by_contra h1
    exact hx (by rw [boxCut, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring)
  · by_contra h1
    have := mul_lt_mul_of_pos_left (not_le.1 h1) i
    refine hx ?_
    rw [boxCut, Real.smoothTransition.one_of_one_le (x := Λ⁻¹ * x.2.2 + -1) (by linarith)]; ring
  · by_contra h1
    rcases lt_abs.1 (not_le.1 h1) with h2 | h2
    · have := mul_lt_mul_of_pos_left h2 i
      refine hx ?_
      rw [boxCut, Real.smoothTransition.one_of_one_le (x := Λ⁻¹ * x.2.1 + -1) (by linarith)]; ring
    · have := mul_lt_mul_of_pos_left h2 i
      refine hx ?_
      rw [boxCut, Real.smoothTransition.one_of_one_le (x := -Λ⁻¹ * x.2.1 + -1) (by linarith)]
      ring

theorem ckLe_boxCut (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ Λ : ℝ, 1 ≤ Λ → CkLe k (boxCut Λ) (B * Λ ^ k) := by
  obtain ⟨B, hB1, hB⟩ := smoothTransition_bounded k
  have hg : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨2 ^ k * (2 ^ k * B * (1 + B)) * (2 ^ k * (1 + B) * (1 + B)), by positivity,
    fun Λ hΛ => ?_⟩
  have i0 : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  have i1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
  have de : Differentiable ℝ fun x : Pt => x.2.1 := differentiable_snd.fst
  have ds : Differentiable ℝ fun x : Pt => x.2.2 := differentiable_snd.snd
  have small : ∀ a : ℝ, |a| ≤ 1 → max 1 |a| ^ k = 1 := fun a ha => by simp [max_eq_left ha]
  have hΛ' : |Λ⁻¹| ≤ 1 := by rwa [abs_of_pos i0]
  have hΛ'' : |-Λ⁻¹| ≤ 1 := by rwa [abs_neg]
  have one : CkLe k (fun _ => (1 : ℝ)) 1 := by
    intro w _ x _
    cases w with
    | nil => simp [pds]
    | cons i w =>
      have : pds (i :: w) (fun _ => (1 : ℝ)) x = 0 := by
        have c : ∀ w : List (Fin 3), ∃ c : ℝ, pds w (fun _ => (1 : ℝ)) = fun _ => c := by
          intro w
          induction w with
          | nil => exact ⟨1, rfl⟩
          | cons j w ih => obtain ⟨c, hc⟩ := ih; exact ⟨0, by funext y; simp [pds, hc, pd]⟩
        obtain ⟨c, hc⟩ := c w
        simp [pds, hc, pd]
      simp [this]
  have sp : ∀ (a : ℝ) {t : Pt → ℝ}, Sm t → Sm fun x => Real.smoothTransition (a * t x + -1) :=
    fun a t ht => hg.comp_contDiffOn ((contDiffOn_const.mul ht).add contDiffOn_const)
  have neg : ∀ (a : ℝ) {t : Pt → ℝ} (l : Fin 3), Sm t → Differentiable ℝ t →
      (∀ i x, pd i t x = if i = l then 1 else 0) → |a| ≤ 1 →
      CkLe k (fun x => 1 - Real.smoothTransition (a * t x + -1)) (1 + B) := by
    intro a t l st ht hpd ha
    have h1 := ckLe_profile hg k hB a (-1) l ht hpd
    rw [small a ha, one_mul] at h1
    have h2 : CkLe k (fun x => -1 * Real.smoothTransition (a * t x + -1)) B := fun w hw x hx => by
      rw [pds_const_mul (sp a st) _ w x hx]; simpa using h1 w hw x hx
    refine (one.add h2 contDiffOn_const (contDiffOn_const.mul (sp a st))).congr fun x _ => ?_
    ring
  have c1 : CkLe k (fun x => Real.smoothTransition (Λ * x.2.2 + -1)) (B * Λ ^ k) := by
    have := ckLe_profile hg k hB Λ (-1) (t := fun x : Pt => x.2.2) 2 ds pd_age
    rw [abs_of_pos (by linarith), max_eq_right hΛ] at this
    exact this.mono le_rfl (le_of_eq (mul_comm _ _))
  have c2 := neg Λ⁻¹ 2 sm_age ds pd_age hΛ'
  have c3 := neg Λ⁻¹ 1 sm_eta de pd_eta hΛ'
  have c4 := neg (-Λ⁻¹) 1 sm_eta de pd_eta hΛ''
  have s2 := (contDiffOn_const (c := (1 : ℝ))).sub (sp Λ⁻¹ sm_age)
  have s3 := (contDiffOn_const (c := (1 : ℝ))).sub (sp Λ⁻¹ sm_eta)
  have s4 := (contDiffOn_const (c := (1 : ℝ))).sub (sp (-Λ⁻¹) sm_eta)
  have := (c1.mul c2 (sp Λ sm_age) s2).mul (c3.mul c4 s3 s4) ((sp Λ sm_age).mul s2) (s3.mul s4)
  exact this.mono le_rfl (le_of_eq (by ring))

end NoFeller
