-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.Phys

@[expose] public section

/-!
# The classes in space-time

A function of the chart with rapidly decaying derivatives is, as a function of `(τ, y)` off the axis,
again of this kind. Factors `σ` and `u` are harmless.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

variable {ε : ℝ} {A : Set Pt} {f : Pt → ℝ} {F G : TY → ℝ}

/-- The points off the axis with chart point in `A`. -/
def reg (ε : ℝ) (A : Set Pt) : Set TY := {x | x ∈ off ∧ ch ε x ∈ A}

/-- The weight of the chart in space-time. -/
noncomputable def wtP (ε : ℝ) (x : TY) : ℝ := wtC (ch ε x)

theorem isWt_phys (hε : 0 < ε) (A : Set Pt) : IsWt off (reg ε A) (wtP ε) :=
  ⟨isOpen_off, fun _ hx => hx.1, fun _ hx => one_le_wtC (ch_mem hε hx.1)⟩

/-- Rapid decay in the chart region `A` of all spatial derivatives. -/
abbrev PC (ε : ℝ) (A : Set Pt) (F : TY → ℝ) : Prop := DC off (reg ε A) ey (wtP ε) F

theorem sg_le_wtP {x : TY} : sg ε x ≤ wtP ε x := by
  have h := abs_nonneg (ch ε x).2.1
  rw [wtP, wtC, ch_age]
  nlinarith [sq_nonneg (sg ε x - 1), sq_nonneg (sg ε x)]

theorem cl_sg_un (hε : 0 < ε) (A : Set Pt) : ∀ k : ℕ,
    Cl off ey (Tmp (reg ε A) (wtP ε)) k (sg ε) ∧
      ∀ i, Cl off ey (Tmp (reg ε A) (wtP ε)) k (un i) := by
  have w := isWt_phys hε A
  have b1 : Tmp (reg ε A) (wtP ε) (sg ε) := ⟨1, 1, zero_le_one, fun x hx => by
    rw [abs_of_pos (sg_pos hε hx.1), pow_one, one_mul]; exact sg_le_wtP⟩
  have b2 : ∀ i, Tmp (reg ε A) (wtP ε) (un i) := fun i => ⟨0, 1, zero_le_one, fun x hx => by
    simpa using abs_un_le hx.1 i⟩
  intro k
  induction k with
  | zero => exact ⟨⟨smooth_sg hε, b1⟩, fun i => ⟨smooth_un i, b2 i⟩⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨⟨smooth_sg hε, b1, fun j => ?_⟩, fun i => ⟨smooth_un i, b2 i, fun j => ?_⟩⟩
    · refine ((tc_const w (-ε) k).mul w.tmp w.mul_tmp
        ((h1.mul w.tmp w.mul_tmp h1).mul w.tmp w.mul_tmp (h2 j))).congr w.tmp fun x hx => ?_
      rw [dd_sg hε j hx]; ring
    · refine (((tc_const w (ε * if i = j ∧ i ≠ 2 then 1 else 0) k).mul w.tmp w.mul_tmp h1).add w.tmp
        ((tc_const w (-ε) k).mul w.tmp w.mul_tmp
          (h1.mul w.tmp w.mul_tmp ((h2 i).mul w.tmp w.mul_tmp (h2 j))))).congr w.tmp fun x hx => ?_
      rw [dd_un hε i j hx]; ring

theorem tc_sg (hε : 0 < ε) (A : Set Pt) : TC off (reg ε A) ey (wtP ε) (sg ε) :=
  fun k => (cl_sg_un hε A k).1

theorem tc_un (hε : 0 < ε) (A : Set Pt) (i : Fin 3) : TC off (reg ε A) ey (wtP ε) (un i) :=
  fun k => (cl_sg_un hε A k).2 i

theorem CC.drad (hA : A ⊆ ages) (ε : ℝ) (hf : CC A f) : CC A (drad ε f) := by
  have w := isWt_chart hA
  exact (hf.pd 0).sub w ((hf.dil hA).const_mul w ε)

theorem CC.lift (hε : 0 < ε) (hA : A ⊆ ages) (hf : CC A f) : PC ε A fun y => f (ch ε y) := by
  have w := isWt_phys hε A
  have key : ∀ (k : ℕ) (g : Pt → ℝ), CC A g →
      Cl off ey (Dcy (reg ε A) (wtP ε)) k fun y => g (ch ε y) := by
    have hs : ∀ g : Pt → ℝ, CC A g → ContDiffOn ℝ ∞ (fun y => g (ch ε y)) off := fun g hg =>
      hg.smooth.comp (smooth_ch hε) fun x hx => ch_mem hε hx
    have hb : ∀ g : Pt → ℝ, CC A g → Dcy (reg ε A) (wtP ε) fun y => g (ch ε y) := fun g hg N => by
      obtain ⟨C, hC⟩ := (hg 0).2 N
      exact ⟨C, fun x hx => hC _ hx.2⟩
    intro k
    induction k with
    | zero => exact fun g hg => ⟨hs g hg, hb g hg⟩
    | succ k ih =>
      refine fun g hg => ⟨hs g hg, hb g hg, fun j => ?_⟩
      have h1 := ((tc_sg hε A).mul w (tc_un hε A j) k).mul w.dcy w.mul_dcy
        (ih _ (hg.drad hA ε))
      have h2 := ((tc_sg hε A).const_mul w (if j = 2 then 1 else 0) k).mul w.dcy w.mul_dcy
        (ih _ (hg.pd 1))
      refine (h1.add w.dcy h2).congr w.dcy fun x hx => ?_
      rw [dd_lift hε hg.smooth j hx]
      split_ifs <;> ring
  exact fun k => key k f hf

/-- The derivatives of `σ³ G` are `σ³` times functions of the class. -/
theorem dds_cube (hε : 0 < ε) (hG : PC ε A G) : ∀ w : List (Fin 3), ∃ H : TY → ℝ, PC ε A H ∧
    ∀ x ∈ off, dds ey w (fun x => sg ε x ^ 3 * G x) x = sg ε x ^ 3 * H x := by
  have wt := isWt_phys hε A
  intro w
  induction w with
  | nil => exact ⟨G, hG, fun x _ => rfl⟩
  | cons j w ih =>
    obtain ⟨H, hH, h⟩ := ih
    refine ⟨fun x => dd (ey j) H x + -(3 * ε) * ((sg ε x * un j x) * H x),
      (hH.dd j).add wt ((((tc_sg hε A).mul wt (tc_un hε A j)).mul_dc wt hH).const_mul wt _),
      fun x hx => ?_⟩
    have s1 := smooth_sg hε
    have s2 : ContDiffOn ℝ ∞ (fun x => sg ε x * sg ε x) off := s1.mul s1
    have s3 : ContDiffOn ℝ ∞ (fun x => sg ε x * sg ε x * sg ε x) off := s2.mul s1
    have h' : EqOn (dds ey w fun x => sg ε x ^ 3 * G x)
        (fun x => (sg ε x * sg ε x * sg ε x) * H x) off := fun y hy => by
      rw [h y hy]; ring
    rw [dds, dd_congr isOpen_off h' (ey j) hx, dd_mul isOpen_off s3 hH.smooth (ey j) hx]
    simp only
    rw [dd_mul isOpen_off s2 s1 (ey j) hx]
    simp only
    rw [dd_mul isOpen_off s1 s1 (ey j) hx]
    simp only
    rw [dd_sg hε j hx]
    ring

end NoFeller.RawSob
