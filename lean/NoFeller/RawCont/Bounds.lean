-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawCont.Profile
public import NoFeller.Flat.InletColumn

@[expose] public section

/-!
# The train and the two inlets are tame streams for all small viscosities
-/

namespace NoFeller.RawC

open Set Filter RayC
open scoped ContDiff Topology

/-- `√s (1 + |log s|) ≤ 3 (1 + s)`. -/
theorem sqrt_log_le {s : ℝ} (hs : 0 < s) : √s * (1 + |Real.log s|) ≤ 3 * (1 + s) := by
  set u := √s with hu
  have u0 : 0 < u := Real.sqrt_pos.2 hs
  have us : u ^ 2 = s := Real.sq_sqrt hs.le
  have l : |Real.log s| ≤ 2 * (u + u⁻¹) := by
    rw [← us, Real.log_pow, abs_mul]
    have a1 := Real.log_le_sub_one_of_pos u0
    have a2 := Real.log_le_sub_one_of_pos (inv_pos.2 u0)
    rw [Real.log_inv] at a2
    have a3 : 0 < u⁻¹ := inv_pos.2 u0
    have : |Real.log u| ≤ u + u⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
    norm_num
    linarith
  calc u * (1 + |Real.log s|) ≤ u * (1 + 2 * (u + u⁻¹)) := by gcongr
    _ = u + 2 * u ^ 2 + 2 * (u * u⁻¹) := by ring
    _ = u + 2 * u ^ 2 + 2 := by rw [mul_inv_cancel₀ u0.ne', mul_one]
    _ ≤ _ := by rw [us]; nlinarith [sq_nonneg (u - 1)]

theorem sqrt_le_one_add {s : ℝ} (hs : 0 < s) : √s ≤ 1 + s := by
  nlinarith [Real.sq_sqrt hs.le, sq_nonneg (√s - 1), Real.sqrt_nonneg s]

/-- A property of all small viscosities. -/
theorem exists_of_small {p : ℝ → Prop} (h : ∀ᶠ ν in 𝓝[>] (0 : ℝ), p ν) :
    ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → p ν := by
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun ν a b => h ⟨a, b⟩⟩

theorem small_of {p : ℝ → Prop} {ν₁ : ℝ} (h1 : 0 < ν₁) (h : ∀ ν, 0 < ν → ν < ν₁ → p ν) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), p ν := by
  filter_upwards [Ioo_mem_nhdsGT h1] with ν hν using h ν hν.1 hν.2

/-- A polynomial bound at one small viscosity. -/
theorem fixed_of_pb {f : ℝ → Pt → ℝ} (h : PB fun ν _ x => f ν x) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∀ x ∈ ages, |f ν x| ≤ C := by
  obtain ⟨C, N, ν₁, -, h1, -, h⟩ := h
  exact small_of h1 fun ν a b => ⟨C * ν⁻¹ ^ N, fun x hx => h ν a b 0 le_rfl zero_le_one x hx⟩

/-- What is needed of a family of streams: the weighted bounds of the train. -/
structure Fam (φ : ℝ → Pt → ℝ) : Prop where
  sm : ∀ᶠ ν in 𝓝[>] (0 : ℝ), Sm (φ ν)
  per : ∀ᶠ ν in 𝓝[>] (0 : ℝ), RawSob.PerA (cell ν) (φ ν)
  term : ∀ (w : List (Fin 3)) (j n k : ℕ), 0 ∈ w ∨ j + 2 * n + k ≤ cnt 1 w + 2 * cnt 2 w + 1 →
    PB fun ν _ x => √(1 + x.2.2) ^ j * (x.2.2 ^ n * (x.2.1 ^ k * pds w (φ ν) x))
  canc : PB fun ν _ x => (1 + x.2.2) * cancel (φ ν) x

/-- Bounds with the weight `1 + s` for the first derivatives and `√(1+s)` for the axial part. -/
structure Size (A : ℝ) (φ : Pt → ℝ) : Prop where
  eta : ∀ x ∈ ages, (1 + x.2.2) * |pd 1 φ x| ≤ A
  phase : ∀ x ∈ ages, (1 + x.2.2) * |pd 0 φ x| ≤ A
  axial : ∀ x ∈ ages, √x.2.2 * |axial φ x| ≤ A

theorem sq_wt {x : Pt} (hx : x ∈ ages) : √(1 + x.2.2) ^ 2 = 1 + x.2.2 := by
  have hs : 0 < x.2.2 := hx
  exact Real.sq_sqrt (by positivity)

/-- `(1 + s) |g| ≤ C` gives the first bound. -/
theorem size_of {g : Pt → ℝ} {C : ℝ} {x : Pt} (hx : x ∈ ages) (h : (1 + x.2.2) * |g x| ≤ C) :
    √x.2.2 * |g x| ≤ C := by
  have hs : 0 < x.2.2 := hx
  exact (mul_le_mul_of_nonneg_right (sqrt_le_one_add hs) (abs_nonneg _)).trans h

/-- `(1 + s) |g| ≤ C` gives the bound with the logarithm. -/
theorem log_of {g : Pt → ℝ} {C : ℝ} {x : Pt} (hx : x ∈ ages) (h : (1 + x.2.2) * |g x| ≤ C) :
    √x.2.2 * (1 + |Real.log x.2.2|) * |g x| ≤ 3 * C := by
  have hs : 0 < x.2.2 := hx
  calc _ ≤ 3 * (1 + x.2.2) * |g x| := mul_le_mul_of_nonneg_right (sqrt_log_le hs) (abs_nonneg _)
    _ = 3 * ((1 + x.2.2) * |g x|) := by ring
    _ ≤ _ := by gcongr

/-- A bound with the weight `1 + s` for all small viscosities. -/
theorem wt_of_pb {f : ℝ → Pt → ℝ} (h : PB fun ν _ x => (1 + x.2.2) * f ν x) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∀ x ∈ ages, (1 + x.2.2) * |f ν x| ≤ C := by
  filter_upwards [fixed_of_pb h] with ν ⟨C, hC⟩
  refine ⟨C, fun x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have := hC x hx
  rwa [abs_mul, abs_of_pos (by linarith : 0 < 1 + x.2.2)] at this

variable {φ : ℝ → Pt → ℝ}

/-- One weighted term with the weight `1 + s`. -/
theorem Fam.two (h : Fam φ) (w : List (Fin 3)) (n k : ℕ)
    (hw : 0 ∈ w ∨ 2 + 2 * n + k ≤ cnt 1 w + 2 * cnt 2 w + 1) :
    PB fun ν _ x => (1 + x.2.2) * (x.2.2 ^ n * (x.2.1 ^ k * pds w (φ ν) x)) :=
  (h.term w 2 n k hw).congr 1 one_pos fun _ _ _ _ _ _ x hx => by rw [sq_wt hx]

theorem Fam.eta_size (h : Fam φ) : PB fun ν _ x => (1 + x.2.2) * pd 1 (φ ν) x :=
  (h.two [1] 0 0 (by simp)).congr 1 one_pos fun _ _ _ _ _ _ x _ => by simp [pds]

theorem Fam.phase_size (h : Fam φ) : PB fun ν _ x => (1 + x.2.2) * pd 0 (φ ν) x :=
  (h.two [0] 0 0 (by simp)).congr 1 one_pos fun _ _ _ _ _ _ x _ => by simp [pds]

theorem Fam.eta_scale (h : Fam φ) :
    PB fun ν _ x => (1 + x.2.2) * (pd 1 (φ ν) x + dil (pd 1 (φ ν)) x) := by
  refine (((h.two [1] 0 0 (by simp)).add (h.two [1, 1] 0 1 (by simp))).add
    ((h.two [2, 1] 1 0 (by simp)).const_mul 2)).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
  simp only [pds, dil]; ring

theorem Fam.phase_scale (h : Fam φ) :
    PB fun ν _ x => (1 + x.2.2) * (pd 0 (φ ν) x + dil (pd 0 (φ ν)) x) := by
  refine (((h.two [0] 0 0 (by simp)).add (h.two [1, 0] 0 1 (by simp))).add
    ((h.two [2, 0] 1 0 (by simp)).const_mul 2)).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
  simp only [pds, dil]; ring

theorem Fam.eta_shift (h : Fam φ) : PB fun ν _ x => (1 + x.2.2) * pd 0 (pd 1 (φ ν)) x :=
  (h.two [0, 1] 0 0 (by simp)).congr 1 one_pos fun _ _ _ _ _ _ x _ => by simp [pds]

theorem Fam.phase_shift (h : Fam φ) : PB fun ν _ x => (1 + x.2.2) * pd 0 (pd 0 (φ ν)) x :=
  (h.two [0, 0] 0 0 (by simp)).congr 1 one_pos fun _ _ _ _ _ _ x _ => by simp [pds]

theorem Fam.axial_shift (h : Fam φ) : PB fun ν _ x => (1 + x.2.2)
    * (pd 0 (φ ν) x - (x.2.1 * pd 0 (pd 1 (φ ν)) x + 2 * x.2.2 * pd 0 (pd 2 (φ ν)) x)) := by
  refine ((h.two [0] 0 0 (by simp)).sub ((h.two [0, 1] 0 1 (by simp)).add
    ((h.two [0, 2] 1 0 (by simp)).const_mul 2))).congr 1 one_pos fun _ _ _ _ _ _ x _ => ?_
  simp only [pds]; ring

theorem Fam.axial_size (h : Fam φ) : PB fun ν _ x => √x.2.2 * axial (φ ν) x := by
  have := ((h.term [] 1 0 0 (by simp)).sub (h.term [1] 1 0 1 (by simp))).sub
    ((h.term [2] 1 1 0 (by simp)).const_mul 2)
  refine (this.congr (f := fun ν _ x => √(1 + x.2.2) * axial (φ ν) x) 1 one_pos
    fun _ _ _ _ _ _ x _ => by rw [axial_eq]; ring).mono' fun _ _ _ _ _ _ x hx => ?_
  have hs : 0 < x.2.2 := hx
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  linarith

theorem axial_add_dil {f : Pt → ℝ} (h : Sm f) {x : Pt} (hx : x ∈ ages) :
    axial f x + dil (axial f) x = cancel f x := by
  rw [cancel, dil, pd_axial h 1 hx, pd_axial h 2 hx, axial]
  simp only [dil]; ring

theorem pd_zero_axial {f : Pt → ℝ} (h : Sm f) {x : Pt} (hx : x ∈ ages) : pd 0 (axial f) x
    = pd 0 f x - (x.2.1 * pd 0 (pd 1 f) x + 2 * x.2.2 * pd 0 (pd 2 f) x) := by
  rw [pd_axial h 0 hx, pd_dil h 0 hx]
  norm_num

/-- **A family with the weighted bounds is tame at each small viscosity.** -/
theorem Fam.tame (h : Fam φ) : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∃ A, 0 ≤ A ∧ TameS A (cell ν) (φ ν) ∧ Size A (φ ν) := by
  filter_upwards [h.sm, h.per, wt_of_pb h.eta_size, wt_of_pb h.phase_size, wt_of_pb h.eta_scale,
    wt_of_pb h.phase_scale, wt_of_pb h.eta_shift, wt_of_pb h.phase_shift, wt_of_pb h.axial_shift,
    wt_of_pb h.canc, fixed_of_pb h.axial_size] with ν hs hp ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ⟨C₃, h₃⟩ ⟨C₄, h₄⟩ ⟨C₅, h₅⟩
    ⟨C₆, h₆⟩ ⟨C₇, h₇⟩ ⟨C₈, h₈⟩ ⟨C₉, h₉⟩
  have x₀ : ((0, 0, 1) : Pt) ∈ ages := by simp [ages]
  have pos : ∀ {f : Pt → ℝ} {C : ℝ}, (∀ x ∈ ages, (1 + x.2.2) * |f x| ≤ C) → 0 ≤ C := fun {f C} hf =>
    (by positivity : (0 : ℝ) ≤ (1 + 1) * |f (0, 0, 1)|).trans (hf _ x₀)
  have c₁ := pos h₁
  have c₂ := pos h₂
  have c₃ := pos h₃
  have c₄ := pos h₄
  have c₅ := pos h₅
  have c₆ := pos h₆
  have c₇ := pos h₇
  have c₈ := pos h₈
  have c₉ : 0 ≤ C₉ := (abs_nonneg _).trans (h₉ _ x₀)
  have h₉' : ∀ x ∈ ages, √x.2.2 * |axial (φ ν) x| ≤ C₉ := fun x hx => by
    have := h₉ x hx
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  refine ⟨3 * (C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉), by positivity,
    ⟨hs, hp, ⟨hs.pd 1, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
      ⟨hs.pd 0, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
      ⟨hs.axial, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · linarith [size_of (g := pd 1 (φ ν)) hx (h₁ x hx)]
  · linarith [size_of (g := fun y => pd 1 (φ ν) y + dil (pd 1 (φ ν)) y) hx (h₃ x hx)]
  · linarith [log_of (g := pd 0 (pd 1 (φ ν))) hx (h₅ x hx)]
  · linarith [size_of (g := pd 0 (φ ν)) hx (h₂ x hx)]
  · linarith [size_of (g := fun y => pd 0 (φ ν) y + dil (pd 0 (φ ν)) y) hx (h₄ x hx)]
  · linarith [log_of (g := pd 0 (pd 0 (φ ν))) hx (h₆ x hx)]
  · linarith [h₉' x hx]
  · rw [axial_add_dil hs hx]
    linarith [size_of (g := cancel (φ ν)) hx (h₈ x hx)]
  · rw [pd_zero_axial hs hx]
    linarith [log_of (g := fun x => pd 0 (φ ν) x
      - (x.2.1 * pd 0 (pd 1 (φ ν)) x + 2 * x.2.2 * pd 0 (pd 2 (φ ν)) x)) hx (h₇ x hx)]
  · linarith [h₁ x hx]
  · linarith [h₂ x hx]
  · linarith [h₉' x hx]

/-- The train. -/
theorem train_fam (D : Train) : Fam D.ψ where
  sm := small_of D.νT_pos fun ν a b => D.ψ_smooth ν a b
  per := small_of D.νT_pos fun ν a b => D.ψ_periodic ν a b
  term := psi_term D
  canc := cancel_bound D

/-- The two inlets. -/
theorem inlet_fam {D : Train} {E : FreeResponse} (Z : FlatInverse D E) {m : ℝ} (hm : 0 < m) (l : Fin 2) :
    Fam fun ν => Z.inlet m ν l := by
  have hsp := inlet_sp Z hm l
  refine ⟨?_, ?_, fun w j n k _ => ?_, ?_⟩
  · obtain ⟨ν₁, h1, hs⟩ := hsp.smooth
    exact small_of h1 fun ν a b => hs ν a b 0 le_rfl zero_le_one
  · obtain ⟨ν₁, h1, hp⟩ := Z.stream_periodic
    refine small_of h1 fun ν a b x _ => ?_
    simp only [FlatInverse.inlet, inletOf]
    rw [hp ν a b l (x.1, x.2.1)]
  · refine (hsp.bound w (j + n) k).mono' fun ν _ _ _ _ _ x hx => ?_
    have hs : 0 < x.2.2 := hx
    rw [← mul_assoc, abs_mul, abs_mul ((1 + x.2.2) ^ (j + n))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_add]
    have a1 : √(1 + x.2.2) ≤ 1 + x.2.2 := Real.sqrt_le_self_iff.2 (Or.inr (by linarith))
    have a2 : x.2.2 ≤ 1 + x.2.2 := by linarith
    gcongr
  · refine ((hsp.add hsp.dil.dil.neg).bound [] 1 0).congr 1 one_pos fun ν _ _ _ _ _ x _ => ?_
    simp only [pds, cancel]; ring

end NoFeller.RawC
