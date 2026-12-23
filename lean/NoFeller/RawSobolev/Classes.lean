-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Classes of functions with bounds on all directional derivatives

A function on a normed space is in the class `Cl O e 𝔅 k` if it is smooth on the open set `O` and
all its derivatives of order at most `k` in the directions `e i` have the property `𝔅`. The two
properties in use are decay faster than any power of a weight `θ` on a set `B` (`Dcy`), and growth at
most like a power of `θ` (`Tmp`). Both are closed under sums and products.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative in the direction `v`. -/
noncomputable def dd (v : X) (F : X → ℝ) (x : X) : ℝ := fderiv ℝ F x v

/-- The mixed derivative named by a word in the directions `e i`; the head is applied last. -/
noncomputable def dds (e : ι → X) : List ι → (X → ℝ) → X → ℝ
  | [], F => F
  | i :: w, F => dd (e i) (dds e w F)

/-- Smooth on `O` with the property `𝔅` for all derivatives of order at most `k`. -/
def Cl (O : Set X) (e : ι → X) (𝔅 : (X → ℝ) → Prop) : ℕ → (X → ℝ) → Prop
  | 0, F => ContDiffOn ℝ ∞ F O ∧ 𝔅 F
  | k + 1, F => ContDiffOn ℝ ∞ F O ∧ 𝔅 F ∧ ∀ i, Cl O e 𝔅 k (dd (e i) F)

/-- What a property needs to define a class closed under sums. -/
structure IsBd (O : Set X) (𝔅 : (X → ℝ) → Prop) : Prop where
  isOpen : IsOpen O
  congr : ∀ f g : X → ℝ, EqOn f g O → 𝔅 f → 𝔅 g
  add : ∀ f g : X → ℝ, 𝔅 f → 𝔅 g → 𝔅 fun x => f x + g x

variable {O B : Set X} {e : ι → X} {𝔅 𝔅₁ 𝔅₂ : (X → ℝ) → Prop} {F G : X → ℝ}

theorem dd_congr (hO : IsOpen O) (h : EqOn F G O) (v : X) : EqOn (dd v F) (dd v G) O := by
  intro x hx
  have : F =ᶠ[𝓝 x] G := by
    filter_upwards [hO.mem_nhds hx] with y hy using h hy
  simp only [dd, this.fderiv_eq]

theorem dds_congr (hO : IsOpen O) (h : EqOn F G O) :
    ∀ w : List ι, EqOn (dds e w F) (dds e w G) O
  | [] => h
  | i :: w => dd_congr hO (dds_congr hO h w) (e i)

theorem smooth_diffAt (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {x : X} (hx : x ∈ O) :
    DifferentiableAt ℝ F x :=
  (hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)

theorem smooth_dd (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (v : X) :
    ContDiffOn ℝ ∞ (dd v F) O := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by simp)
  exact h.clm_apply contDiffOn_const

theorem smooth_dds (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) :
    ∀ w : List ι, ContDiffOn ℝ ∞ (dds e w F) O
  | [] => hF
  | i :: w => smooth_dd hO (smooth_dds hO hF w) (e i)

theorem dd_add (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (hG : ContDiffOn ℝ ∞ G O) (v : X) :
    EqOn (dd v fun x => F x + G x) (fun x => dd v F x + dd v G x) O := by
  intro x hx
  simp only [dd]
  rw [fderiv_fun_add (smooth_diffAt hO hF hx) (smooth_diffAt hO hG hx)]; rfl

theorem dd_mul (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (hG : ContDiffOn ℝ ∞ G O) (v : X) :
    EqOn (dd v fun x => F x * G x) (fun x => dd v F x * G x + F x * dd v G x) O := by
  intro x hx
  simp only [dd]
  rw [fderiv_fun_mul (smooth_diffAt hO hF hx) (smooth_diffAt hO hG hx)]
  simp [mul_comm, add_comm]

namespace Cl

theorem smooth : ∀ {k : ℕ}, Cl O e 𝔅 k F → ContDiffOn ℝ ∞ F O
  | 0, h => h.1
  | _ + 1, h => h.1

theorem bd : ∀ {k : ℕ}, Cl O e 𝔅 k F → 𝔅 F
  | 0, h => h.2
  | _ + 1, h => h.2.1

theorem pred : ∀ {k : ℕ} {F : X → ℝ}, Cl O e 𝔅 (k + 1) F → Cl O e 𝔅 k F
  | 0, _, h => ⟨h.1, h.2.1⟩
  | _ + 1, _, h => ⟨h.1, h.2.1, fun i => pred (h.2.2 i)⟩

theorem mono (h : ∀ f, 𝔅 f → 𝔅₁ f) : ∀ {k : ℕ} {F : X → ℝ}, Cl O e 𝔅 k F → Cl O e 𝔅₁ k F
  | 0, _, hF => ⟨hF.1, h _ hF.2⟩
  | _ + 1, _, hF => ⟨hF.1, h _ hF.2.1, fun i => mono h (hF.2.2 i)⟩

theorem congr (hB : IsBd O 𝔅) : ∀ {k : ℕ} {F G : X → ℝ}, EqOn F G O → Cl O e 𝔅 k F → Cl O e 𝔅 k G
  | 0, _, _, h, hF => ⟨hF.1.congr fun _ hx => (h hx).symm, hB.congr _ _ h hF.2⟩
  | _ + 1, _, _, h, hF => ⟨hF.1.congr fun _ hx => (h hx).symm, hB.congr _ _ h hF.2.1,
      fun i => congr hB (dd_congr hB.isOpen h (e i)) (hF.2.2 i)⟩

theorem add (hB : IsBd O 𝔅) : ∀ {k : ℕ} {F G : X → ℝ}, Cl O e 𝔅 k F → Cl O e 𝔅 k G →
    Cl O e 𝔅 k fun x => F x + G x
  | 0, _, _, hF, hG => ⟨hF.1.add hG.1, hB.add _ _ hF.2 hG.2⟩
  | _ + 1, _, _, hF, hG => ⟨hF.1.add hG.1, hB.add _ _ hF.2.1 hG.2.1, fun i =>
      congr hB (dd_add hB.isOpen hF.1 hG.1 (e i)).symm (add hB (hF.2.2 i) (hG.2.2 i))⟩

theorem mul (hB : IsBd O 𝔅) (h : ∀ f g : X → ℝ, 𝔅₁ f → 𝔅₂ g → 𝔅 fun x => f x * g x) :
    ∀ {k : ℕ} {F G : X → ℝ}, Cl O e 𝔅₁ k F → Cl O e 𝔅₂ k G → Cl O e 𝔅 k fun x => F x * G x
  | 0, _, _, hF, hG => ⟨hF.1.mul hG.1, h _ _ hF.2 hG.2⟩
  | _ + 1, _, _, hF, hG => ⟨hF.1.mul hG.1, h _ _ hF.2.1 hG.2.1, fun i =>
      congr hB (dd_mul hB.isOpen hF.1 hG.1 (e i)).symm
        (add hB (mul hB h (hF.2.2 i) hG.pred) (mul hB h hF.pred (hG.2.2 i)))⟩

theorem of_dds (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (h : ∀ w, 𝔅 (dds e w F)) :
    ∀ (k : ℕ) (w : List ι), Cl O e 𝔅 k (dds e w F)
  | 0, w => ⟨smooth_dds hO hF w, h w⟩
  | k + 1, w => ⟨smooth_dds hO hF w, h w, fun i => of_dds hO hF h k (i :: w)⟩

theorem dds (h : ∀ k, Cl O e 𝔅 k F) : ∀ (w : List ι) (k : ℕ), Cl O e 𝔅 k (dds e w F)
  | [], k => h k
  | i :: w, k => (Cl.dds h w (k + 1)).2.2 i

end Cl

/-! ### Decay and moderate growth -/

/-- Decay on `B` faster than every power of the weight `θ`. -/
def Dcy (B : Set X) (θ : X → ℝ) (f : X → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ x ∈ B, θ x ^ N * |f x| ≤ C

/-- Growth on `B` at most like a power of the weight `θ`. -/
def Tmp (B : Set X) (θ : X → ℝ) (f : X → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ B, |f x| ≤ C * θ x ^ N

/-- The setting for the two classes. -/
structure IsWt (O B : Set X) (θ : X → ℝ) : Prop where
  isOpen : IsOpen O
  sub : B ⊆ O
  one_le : ∀ x ∈ B, 1 ≤ θ x

variable {θ : X → ℝ}

omit [NormedSpace ℝ X] in
theorem IsWt.dcy (h : IsWt O B θ) : IsBd O (Dcy B θ) where
  isOpen := h.isOpen
  congr f g hfg hf N := by
    obtain ⟨C, hC⟩ := hf N
    exact ⟨C, fun x hx => by rw [← hfg (h.sub hx)]; exact hC x hx⟩
  add f g hf hg N := by
    obtain ⟨C, hC⟩ := hf N
    obtain ⟨C', hC'⟩ := hg N
    refine ⟨C + C', fun x hx => ?_⟩
    have h1 : 0 ≤ θ x ^ N := pow_nonneg (by linarith [h.one_le x hx]) N
    calc _ ≤ θ x ^ N * (|f x| + |g x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) h1
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hC x hx) (hC' x hx)

omit [NormedSpace ℝ X] in
theorem IsWt.tmp (h : IsWt O B θ) : IsBd O (Tmp B θ) where
  isOpen := h.isOpen
  congr f g hfg hf := by
    obtain ⟨N, C, h0, hC⟩ := hf
    exact ⟨N, C, h0, fun x hx => by rw [← hfg (h.sub hx)]; exact hC x hx⟩
  add f g hf hg := by
    obtain ⟨N, C, h0, hC⟩ := hf
    obtain ⟨N', C', h0', hC'⟩ := hg
    refine ⟨N + N', C + C', by positivity, fun x hx => ?_⟩
    have h1 := h.one_le x hx
    have p1 : θ x ^ N ≤ θ x ^ (N + N') := pow_le_pow_right₀ h1 (by omega)
    have p2 : θ x ^ N' ≤ θ x ^ (N + N') := pow_le_pow_right₀ h1 (by omega)
    calc _ ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ C * θ x ^ N + C' * θ x ^ N' := add_le_add (hC x hx) (hC' x hx)
      _ ≤ C * θ x ^ (N + N') + C' * θ x ^ (N + N') := by gcongr
      _ = _ := by ring

omit [NormedSpace ℝ X] in
theorem IsWt.dcy_tmp (_h : IsWt O B θ) {f : X → ℝ} (hf : Dcy B θ f) : Tmp B θ f := by
  obtain ⟨C, hC⟩ := hf 0
  exact ⟨0, |C|, abs_nonneg _, fun x hx => by
    have := hC x hx
    simp only [pow_zero, one_mul, mul_one] at this ⊢
    exact this.trans (le_abs_self C)⟩

omit [NormedSpace ℝ X] in
theorem IsWt.mul_dcy (h : IsWt O B θ) (f g : X → ℝ) (hf : Tmp B θ f) (hg : Dcy B θ g) :
    Dcy B θ fun x => f x * g x := by
  intro N
  obtain ⟨M, C, h0, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg (N + M)
  refine ⟨C * C', fun x hx => ?_⟩
  have h1 : 0 ≤ θ x := by linarith [h.one_le x hx]
  rw [abs_mul]
  calc _ ≤ θ x ^ N * ((C * θ x ^ M) * |g x|) := by
        gcongr; exact hC x hx
    _ = C * (θ x ^ (N + M) * |g x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC' x hx) h0

omit [NormedSpace ℝ X] in
theorem IsWt.mul_tmp (h : IsWt O B θ) (f g : X → ℝ) (hf : Tmp B θ f) (hg : Tmp B θ g) :
    Tmp B θ fun x => f x * g x := by
  obtain ⟨M, C, h0, hC⟩ := hf
  obtain ⟨M', C', h0', hC'⟩ := hg
  refine ⟨M + M', C * C', by positivity, fun x hx => ?_⟩
  have h1 : 0 ≤ θ x := by linarith [h.one_le x hx]
  rw [abs_mul]
  calc _ ≤ (C * θ x ^ M) * (C' * θ x ^ M') := by
        gcongr
        · exact hC x hx
        · exact hC' x hx
    _ = _ := by ring

/-- All derivatives in the directions `e i` decay faster than every power of `θ` on `B`. -/
def DC (O B : Set X) (e : ι → X) (θ : X → ℝ) (F : X → ℝ) : Prop := ∀ k, Cl O e (Dcy B θ) k F

/-- All derivatives in the directions `e i` grow at most like a power of `θ` on `B`. -/
def TC (O B : Set X) (e : ι → X) (θ : X → ℝ) (F : X → ℝ) : Prop := ∀ k, Cl O e (Tmp B θ) k F

theorem DC.smooth (hF : DC O B e θ F) : ContDiffOn ℝ ∞ F O := (hF 0).1
theorem TC.smooth (hF : TC O B e θ F) : ContDiffOn ℝ ∞ F O := (hF 0).1

theorem DC.congr (h : IsWt O B θ) (hF : DC O B e θ F) (hG : EqOn F G O) : DC O B e θ G :=
  fun k => (hF k).congr h.dcy hG

theorem TC.congr (h : IsWt O B θ) (hF : TC O B e θ F) (hG : EqOn F G O) : TC O B e θ G :=
  fun k => (hF k).congr h.tmp hG

theorem DC.add (h : IsWt O B θ) (hF : DC O B e θ F) (hG : DC O B e θ G) :
    DC O B e θ fun x => F x + G x := fun k => (hF k).add h.dcy (hG k)

theorem DC.tc (h : IsWt O B θ) (hF : DC O B e θ F) : TC O B e θ F :=
  fun k => (hF k).mono fun _ => h.dcy_tmp

theorem TC.mul_dc (h : IsWt O B θ) (hF : TC O B e θ F) (hG : DC O B e θ G) :
    DC O B e θ fun x => F x * G x := fun k => (hF k).mul h.dcy h.mul_dcy (hG k)

theorem DC.mul (h : IsWt O B θ) (hF : DC O B e θ F) (hG : DC O B e θ G) :
    DC O B e θ fun x => F x * G x := (hF.tc h).mul_dc h hG

theorem TC.mul (h : IsWt O B θ) (hF : TC O B e θ F) (hG : TC O B e θ G) :
    TC O B e θ fun x => F x * G x := fun k => (hF k).mul h.tmp h.mul_tmp (hG k)

theorem DC.dd (hF : DC O B e θ F) (i : ι) : DC O B e θ (dd (e i) F) := fun k => (hF (k + 1)).2.2 i

theorem DC.dds (hF : DC O B e θ F) (w : List ι) : DC O B e θ (dds e w F) := Cl.dds hF w

theorem DC.of_dds (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (h : ∀ w, Dcy B θ (RawSob.dds e w F)) :
    DC O B e θ F := fun k => Cl.of_dds hO hF h k []

theorem dd_const (v : X) (a : ℝ) : dd v (fun _ => a) = fun _ => 0 := by
  funext x; simp [dd]

theorem dds_zero (e : ι → X) : ∀ w : List ι, dds e w (fun _ => 0) = fun _ => 0
  | [] => rfl
  | i :: w => by rw [dds, dds_zero e w, dd_const]

theorem tc_const (_h : IsWt O B θ) (a : ℝ) : TC O B e θ fun _ => a := by
  have key : ∀ (k : ℕ) (b : ℝ), Cl O e (Tmp B θ) k fun _ => b := by
    have hb : ∀ b : ℝ, Tmp B θ fun _ => b := fun b => ⟨0, |b|, abs_nonneg _, fun x _ => by simp⟩
    intro k
    induction k with
    | zero => exact fun b => ⟨contDiffOn_const, hb b⟩
    | succ k ih => exact fun b => ⟨contDiffOn_const, hb b, fun i => by rw [dd_const]; exact ih 0⟩
  exact fun k => key k a

theorem DC.const_mul (h : IsWt O B θ) (hF : DC O B e θ F) (a : ℝ) : DC O B e θ fun x => a * F x :=
  (tc_const h a).mul_dc h hF

theorem TC.const_mul (h : IsWt O B θ) (hF : TC O B e θ F) (a : ℝ) : TC O B e θ fun x => a * F x :=
  (tc_const h a).mul h hF

theorem DC.neg (h : IsWt O B θ) (hF : DC O B e θ F) : DC O B e θ fun x => -F x :=
  (hF.const_mul h (-1)).congr h fun x _ => by simp

theorem DC.sub (h : IsWt O B θ) (hF : DC O B e θ F) (hG : DC O B e θ G) :
    DC O B e θ fun x => F x - G x :=
  (hF.add h (hG.neg h)).congr h fun x _ => by simp [sub_eq_add_neg]

theorem TC.add (h : IsWt O B θ) (hF : TC O B e θ F) (hG : TC O B e θ G) :
    TC O B e θ fun x => F x + G x := fun k => (hF k).add h.tmp (hG k)

/-- A smaller set and a smaller weight. -/
theorem DC.mono_set {B' : Set X} {θ' : X → ℝ} (hF : DC O B e θ F) (hB : B' ⊆ B)
    (h0 : ∀ x ∈ B', 0 ≤ θ' x) (hθ : ∀ x ∈ B', θ' x ≤ θ x) : DC O B' e θ' F := by
  refine fun k => (hF k).mono fun f hf N => ?_
  obtain ⟨C, hC⟩ := hf N
  refine ⟨C, fun x hx => le_trans ?_ (hC x (hB hx))⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 x hx) (hθ x hx) N) (abs_nonneg _)

end NoFeller.RawSob
