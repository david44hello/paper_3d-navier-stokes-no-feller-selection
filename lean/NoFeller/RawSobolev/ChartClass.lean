-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.Classes
public import NoFeller.Defs.Background
public import NoFeller.Flat.Calculus

@[expose] public section

/-!
# The classes in the chart, and the raw source

The weight in the chart is `1 + |η| + s`. The raw source of a stream and a pressure with rapidly
decaying derivatives has rapidly decaying derivatives.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

/-- The weight in the chart. -/
def wtC (x : Pt) : ℝ := 1 + |x.2.1| + x.2.2

theorem one_le_wtC {x : Pt} (hx : x ∈ ages) : 1 ≤ wtC x := by
  have : 0 < x.2.2 := hx
  have := abs_nonneg x.2.1
  simp only [wtC]; linarith

theorem isWt_chart {A : Set Pt} (hA : A ⊆ ages) : IsWt ages A wtC :=
  ⟨isOpen_ages, hA, fun _ hx => one_le_wtC (hA hx)⟩

theorem dds_dir (f : Pt → ℝ) : ∀ w : List (Fin 3), dds dir w f = pds w f
  | [] => rfl
  | i :: w => by rw [dds, pds, dds_dir f w]; rfl

/-- Rapid decay on `A` of all chart derivatives. -/
abbrev CC (A : Set Pt) (f : Pt → ℝ) : Prop := DC ages A dir wtC f

variable {A : Set Pt} {f g : Pt → ℝ}

theorem CC.pd (hf : CC A f) (i : Fin 3) : CC A (pd i f) := DC.dd hf i

theorem dd_eta : ∀ i, dd (dir i) (fun x : Pt => x.2.1) = fun _ => if i = 1 then 1 else 0 :=
  fun i => funext fun x => pd_eta i x

theorem dd_age : ∀ i, dd (dir i) (fun x : Pt => x.2.2) = fun _ => if i = 2 then 1 else 0 :=
  fun i => funext fun x => pd_age i x

theorem tc_eta (hA : A ⊆ ages) : TC ages A dir wtC fun x => x.2.1 := by
  have hb : Tmp A wtC fun x : Pt => x.2.1 := ⟨1, 1, zero_le_one, fun x hx => by
    have : 0 < x.2.2 := hA hx
    simp only [wtC]; linarith⟩
  rintro (_ | k)
  · exact ⟨sm_eta, hb⟩
  · exact ⟨sm_eta, hb, fun i => by rw [dd_eta]; exact tc_const (isWt_chart hA) _ k⟩

theorem tc_age (hA : A ⊆ ages) : TC ages A dir wtC fun x => x.2.2 := by
  have hb : Tmp A wtC fun x : Pt => x.2.2 := ⟨1, 1, zero_le_one, fun x hx => by
    have : 0 < x.2.2 := hA hx
    have := abs_nonneg x.2.1
    rw [abs_of_pos (hA hx)]
    simp only [wtC]; linarith⟩
  rintro (_ | k)
  · exact ⟨sm_age, hb⟩
  · exact ⟨sm_age, hb, fun i => by rw [dd_age]; exact tc_const (isWt_chart hA) _ k⟩

theorem CC.dil (hA : A ⊆ ages) (hf : CC A f) : CC A (dil f) := by
  have w := isWt_chart hA
  exact ((tc_eta hA).mul_dc w (hf.pd 1)).add w
    (((tc_age hA).const_mul w 2).mul_dc w (hf.pd 2))

theorem CC.radial (hA : A ⊆ ages) (ε : ℝ) (hf : CC A f) : CC A (radial ε f) := by
  have w := isWt_chart hA
  exact (hf.pd 0).sub w (((hf.dil hA).add w hf).const_mul w ε)

theorem CC.vel (hA : A ⊆ ages) (ε : ℝ) (hf : CC A f) (i : Fin 2) : CC A (vel ε f i) := by
  have w := isWt_chart hA
  fin_cases i
  · exact (hf.pd 1).neg w
  · exact (hf.pd 0).add w ((hf.sub w (hf.dil hA)).const_mul w ε)

theorem CC.zero (hA : A ⊆ ages) (hf : CC A f) : CC A fun _ => 0 :=
  (hf.const_mul (isWt_chart hA) 0).congr (isWt_chart hA) fun x _ => by simp

theorem CC.chartHeat (hA : A ⊆ ages) (ν ε : ℝ) {v : Fin 2 → Pt → ℝ} (hv : ∀ i, CC A (v i))
    (i : Fin 2) : CC A (chartHeat ν ε v i) := by
  have w := isWt_chart hA
  have hd := (hv i).dil hA
  have h1 := (((hv i).pd 0).pd 0).add w (((hv i).pd 1).pd 1)
  have h2 := ((((hv i).pd 0).dil hA).add w ((hv i).pd 0)).const_mul w (2 * ε)
  have h3 : CC A fun x => if i = 0 then v i x else 0 := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact hv 0
    · simp only [hi, ite_false]; exact (hv i).zero hA
  have h5 : CC A fun x => NoFeller.dil (v i) x + v i x := hd.add w (hv i)
  have h4 := (((CC.dil hA h5).add w h5).sub w h3).const_mul w (ε ^ 2)
  refine (((hv i).pd 2).sub w (((h1.sub w h2).add w h4).const_mul w ν)).congr w fun x _ => ?_
  simp only [NoFeller.chartHeat]

/-- The raw source divided by the age. -/
noncomputable def rawCore (ν ε : ℝ) (ψ p : Pt → ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  chartHeat ν ε (vel ε ψ) i x + vel ε ψ 0 x * radial ε (vel ε ψ i) x
    + vel ε ψ 1 x * pd 1 (vel ε ψ i) x
    + ![pd 0 p x - ε * (dil p x + 2 * p x), pd 1 p x] i

theorem rawSource_eq (ν ε : ℝ) (ψ p : Pt → ℝ) (i : Fin 2) (x : Pt) :
    rawSource ν ε ψ p i x = x.2.2 * rawCore ν ε ψ p i x := rfl

theorem CC.rawCore (hA : A ⊆ ages) (ν ε : ℝ) {ψ p : Pt → ℝ} (hψ : CC A ψ) (hp : CC A p)
    (i : Fin 2) : CC A (rawCore ν ε ψ p i) := by
  have w := isWt_chart hA
  have hv := fun j => hψ.vel hA ε j
  have h1 := CC.chartHeat hA ν ε hv i
  have h2 := (hv 0).mul w ((hv i).radial hA ε)
  have h3 := (hv 1).mul w ((hv i).pd 1)
  have h4 : CC A fun x => ![NoFeller.pd 0 p x - ε * (NoFeller.dil p x + 2 * p x),
      NoFeller.pd 1 p x] i := by
    fin_cases i
    · exact (hp.pd 0).sub w (((hp.dil hA).add w (hp.const_mul w 2)).const_mul w ε)
    · exact hp.pd 1
  exact ((h1.add w h2).add w h3).add w h4

/-! ### Periodicity -/

/-- Periodic in `q` at positive ages. -/
def PerA (c : ℝ) (f : Pt → ℝ) : Prop := ∀ x ∈ ages, f (x.1 + c, x.2) = f x

variable {c : ℝ}

theorem PerA.pd (h : PerA c f) (i : Fin 3) : PerA c (pd i f) := pds_shift_ages h [i]

theorem PerA.dil (h : PerA c f) : PerA c (dil f) := fun x hx => by
  simp only [NoFeller.dil, h.pd 1 x hx, h.pd 2 x hx]

theorem PerA.radial (h : PerA c f) (ε : ℝ) : PerA c (radial ε f) := fun x hx => by
  simp only [NoFeller.radial, h.pd 0 x hx, h.dil x hx, h x hx]

theorem PerA.vel (h : PerA c f) (ε : ℝ) (i : Fin 2) : PerA c (vel ε f i) := by
  intro x hx
  fin_cases i <;>
  simp [NoFeller.vel, h.pd 0 x hx, h.pd 1 x hx, h.dil x hx, h x hx]

theorem PerA.add (h : PerA c f) (hg : PerA c g) : PerA c fun x => f x + g x := fun x hx => by
  simp only [h x hx, hg x hx]

theorem PerA.chartHeat (ν ε : ℝ) {v : Fin 2 → Pt → ℝ} (hv : ∀ i, PerA c (v i)) (i : Fin 2) :
    PerA c (chartHeat ν ε v i) := by
  intro x hx
  have h := hv i
  simp only [NoFeller.chartHeat, (h.pd 2) x hx, ((h.pd 0).pd 0) x hx, ((h.pd 1).pd 1) x hx,
    ((h.pd 0).dil) x hx, (h.pd 0) x hx, ((h.dil.add h).dil) x hx, h.dil x hx, h x hx]

theorem PerA.rawSource (ν ε : ℝ) {ψ p : Pt → ℝ} (hψ : PerA c ψ) (hp : PerA c p) (i : Fin 2) :
    PerA c (rawSource ν ε ψ p i) := by
  intro x hx
  have h := fun j => hψ.vel ε j
  have h1 := PerA.chartHeat ν ε h i x hx
  simp only [NoFeller.rawSource, h1, (h 0) x hx, (h 1) x hx, ((h i).radial ε) x hx,
    ((h i).pd 1) x hx, hp.pd 0 x hx, hp.pd 1 x hx, hp.dil x hx, hp x hx]

theorem PerA.int (h : PerA c f) (n : ℤ) : ∀ x ∈ ages, f (x.1 + n * c, x.2) = f x := by
  induction n using Int.induction_on with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have := h (x.1 + n * c, x.2) hx
    push_cast at ih ⊢
    rw [← ih x hx, ← this]
    ring_nf
  | pred n ih =>
    intro x hx
    have := h (x.1 + (-n - 1) * c, x.2) hx
    rw [← ih x hx]
    push_cast at this ⊢
    rw [← this]
    ring_nf

theorem PerA.wrap (h : PerA c f) (hc : c ≠ 0) {x : Pt} (hx : x ∈ ages) :
    f (wrap c x.1, x.2) = f x := by
  have e : NoFeller.wrap c x.1 = x.1 + ((-⌊x.1 / c⌋ : ℤ) : ℝ) * c := by
    rw [NoFeller.wrap, Int.fract]
    push_cast
    field_simp
    ring
  rw [e]; exact h.int _ x hx

end NoFeller.RawSob
