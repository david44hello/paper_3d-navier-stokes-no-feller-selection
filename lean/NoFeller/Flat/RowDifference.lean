-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.Coefficients
public import NoFeller.Flat.Operators

@[expose] public section

/-!
# `K_ε - K₀`: the box, its complement, and the part with an explicit factor `ε`
-/

namespace NoFeller

open Set

/-- `F ↦ √s V₁ (√s Q b) + √s V₂ (√s ∂_η b) + s ∇V · b` with the planar coefficients cut by `χ`. -/
noncomputable def cutRow (ν : ℝ) (χ ψ : Pt → ℝ) (T : Response ν) : Src ν →L[ℝ] Src ν :=
  mulOp ν (matOf (diag fun x => χ x * (√x.2.2 * vel 0 ψ 0 x))) ∘L T.rad
    + mulOp ν (matOf (diag fun x => χ x * (√x.2.2 * vel 0 ψ 1 x))) ∘L T.ax
    + mulOp ν (matOf fun i j x => χ x * (x.2.2 * grad₀ ψ i j x)) ∘L T.val

/-- The matrices of the first-order operator that is compared on the box. -/
noncomputable def boxM (χ ψ : Pt → ℝ) : Fin 3 → Fin 2 → Fin 2 → Pt → ℝ :=
  ![fun i j x => χ x * (x.2.2 * grad₀ ψ i j x),
    diag fun x => χ x * (x.2.2 * vel 0 ψ 0 x),
    diag fun x => χ x * (x.2.2 * vel 0 ψ 1 x)]

theorem coef_diag {f : Pt → ℝ} {A : ℝ} (hA : 0 ≤ A) (hc : ContinuousOn f ages)
    (h : ∀ x ∈ ages, |f x| ≤ A) : Coef (diag f) A := by
  refine ⟨fun i j => ?_, fun i j x hx => ?_⟩ <;> by_cases hij : i = j
  · have : diag f i j = f := by funext x; simp [diag, hij]
    rwa [this]
  · have : diag f i j = fun _ => 0 := by funext x; simp [diag, hij]
    rw [this]; exact continuousOn_const
  · simpa [diag, hij] using h x hx
  · simpa [diag, hij] using hA

theorem sm_grad₀ {ψ : Pt → ℝ} (h : Sm ψ) (i j : Fin 2) : Sm (grad₀ ψ i j) := by
  fin_cases i <;> fin_cases j
  · exact (h.pds [0, 1]).neg
  · exact (h.pds [1, 1]).neg
  · exact h.pds [0, 0]
  · exact h.pds [1, 0]

theorem sm_cancel {ψ : Pt → ℝ} (h : Sm ψ) : Sm (cancel ψ) := h.sub h.dil.dil

theorem sm_grad₁ {ψ : Pt → ℝ} (h : Sm ψ) (ε : ℝ) (i j : Fin 2) : Sm (grad₁ ε ψ i j) := by
  have c : ∀ {f : Pt → ℝ} (a : ℝ), Sm f → Sm fun x => a * f x := fun a h => contDiffOn_const.mul h
  have e : ∀ w, Sm fun x => x.2.1 * pds w ψ x := fun w => sm_eta.mul (h.pds w)
  have s : ∀ w, Sm fun x => 2 * (x.2.2 * pds w ψ x) := fun w => c 2 (sm_age.mul (h.pds w))
  fin_cases i <;> fin_cases j
  · exact ((e _).add (s _)).add (h.pds _)
  · exact contDiffOn_const
  · exact (((h.pds _).sub ((e _).add (s _))).sub (((e _).add (s _)).add (h.pds _))).sub
      (c ε (sm_cancel h))
  · exact (e _).neg.sub (s _)

theorem cont_sqrt : ContinuousOn (fun x : Pt => √x.2.2) ages :=
  (Real.continuous_sqrt.comp (continuous_snd.comp continuous_snd)).continuousOn

/-- Bounds of the coefficients for one viscosity and one `ε`. -/
structure RowBounds (ε A δ : ℝ) (χ ψ : Pt → ℝ) : Prop where
  smooth : Sm ψ
  cont : ContinuousOn χ ages
  mem : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  vel_le : ∀ i, ∀ x ∈ ages, |√x.2.2 * vel 0 ψ i x| ≤ A
  grad_le : ∀ i j, ∀ x ∈ ages, |x.2.2 * grad₀ ψ i j x| ≤ A
  axial_le : ∀ x ∈ ages, |√x.2.2 * axial ψ x| ≤ A
  grad₁_le : ∀ i j, ∀ x ∈ ages, |x.2.2 * grad₁ ε ψ i j x| ≤ A
  age_vel_le : ∀ x ∈ ages, |x.2.2 * vel 0 ψ 0 x| ≤ A
  eta_vel_le : ∀ x ∈ ages, |√x.2.2 * (x.2.1 * vel 0 ψ 0 x)| ≤ A
  vel_out : ∀ i, ∀ x ∈ ages, |(1 - χ x) * (√x.2.2 * vel 0 ψ i x)| ≤ δ
  grad_out : ∀ i j, ∀ x ∈ ages, |(1 - χ x) * (x.2.2 * grad₀ ψ i j x)| ≤ δ

/-- Bounds of a response and its derivatives. -/
structure Response.Le {ν : ℝ} (T : Response ν) (B : ℝ) : Prop where
  val : ‖T.val‖ ≤ B
  age : ‖T.age‖ ≤ B
  rad : ‖T.rad‖ ≤ B
  ax : ‖T.ax‖ ≤ B

theorem norm_mulOp_comp_le {ν : ℝ} {M : Fin 2 → Fin 2 → Pt → ℝ} {A B : ℝ} (h : Coef M A)
    {S : Src ν →L[ℝ] Src ν} (hS : ‖S‖ ≤ B) : ‖mulOp ν (matOf M) ∘L S‖ ≤ 4 * A * B :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h.norm_mulOp_le ν) hS (norm_nonneg _) (by have := h.nonneg; positivity))

variable {ν ε A δ B : ℝ} {χ ψ : Pt → ℝ}

theorem RowBounds.nonneg (h : RowBounds ε A δ χ ψ) : 0 ≤ A ∧ 0 ≤ δ :=
  ⟨(abs_nonneg _).trans (h.age_vel_le (0, 0, 1) (by simp [ages])),
    (abs_nonneg _).trans (h.vel_out 0 (0, 0, 1) (by simp [ages]))⟩

theorem RowBounds.cut_le (h : RowBounds ε A δ χ ψ) {u : ℝ} (hu : |u| ≤ A) (x : Pt) :
    |χ x * u| ≤ A := by
  rw [abs_mul, abs_of_nonneg (h.mem x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.mem x).2).trans hu

/-- The exact row is the planar row plus `ε` times a bounded operator. -/
theorem advect_split (h : RowBounds ε A δ χ ψ) (T : Response ν) :
    advect ν ε (vel ε ψ) T = cutRow ν χ ψ T + cutRow ν (fun x => 1 - χ x) ψ T
      + ε • (mulOp ν (matOf (diag fun x => √x.2.2 * axial ψ x)) ∘L T.ax
        + mulOp ν (matOf fun i j x => x.2.2 * grad₁ ε ψ i j x) ∘L T.val) := by
  obtain ⟨hA, hδ⟩ := h.nonneg
  have cv : ∀ i, ContinuousOn (fun x => √x.2.2 * vel 0 ψ i x) ages := fun i =>
    cont_sqrt.mul (h.smooth.vel 0 i).continuousOn
  have cg : ∀ i j, ContinuousOn (fun x => x.2.2 * grad₀ ψ i j x) ages := fun i j =>
    sm_age.continuousOn.mul (sm_grad₀ h.smooth i j).continuousOn
  have c' : ContinuousOn (fun x => 1 - χ x) ages := continuousOn_const.sub h.cont
  have in1 : ∀ i, Coef (diag fun x => χ x * (√x.2.2 * vel 0 ψ i x)) A := fun i =>
    coef_diag hA (h.cont.mul (cv i)) fun x hx => h.cut_le (h.vel_le i x hx) x
  have out1 : ∀ i, Coef (diag fun x => (1 - χ x) * (√x.2.2 * vel 0 ψ i x)) δ := fun i =>
    coef_diag hδ (c'.mul (cv i)) (h.vel_out i)
  have all1 : ∀ i, Coef (diag fun x => √x.2.2 * vel 0 ψ i x) A := fun i =>
    coef_diag hA (cv i) (h.vel_le i)
  have in2 : Coef (fun i j x => χ x * (x.2.2 * grad₀ ψ i j x)) A :=
    ⟨fun i j => h.cont.mul (cg i j), fun i j x hx => h.cut_le (h.grad_le i j x hx) x⟩
  have out2 : Coef (fun i j x => (1 - χ x) * (x.2.2 * grad₀ ψ i j x)) δ :=
    ⟨fun i j => c'.mul (cg i j), h.grad_out⟩
  have all2 : Coef (fun i j x => x.2.2 * grad₀ ψ i j x) A := ⟨cg, h.grad_le⟩
  have ax1 : Coef (diag fun x => √x.2.2 * axial ψ x) A :=
    coef_diag hA (cont_sqrt.mul h.smooth.axial.continuousOn) h.axial_le
  have g1 : Coef (fun i j x => x.2.2 * grad₁ ε ψ i j x) A :=
    ⟨fun i j => sm_age.continuousOn.mul (sm_grad₁ h.smooth ε i j).continuousOn, h.grad₁_le⟩
  have s1 : ∀ i, mulOp ν (matOf (diag fun x => √x.2.2 * vel 0 ψ i x))
      = mulOp ν (matOf (diag fun x => χ x * (√x.2.2 * vel 0 ψ i x)))
        + mulOp ν (matOf (diag fun x => (1 - χ x) * (√x.2.2 * vel 0 ψ i x))) := fun i =>
    mulOp_add_of (all1 i) (in1 i) (out1 i) fun a b x _ => by
      simp only [diag]; split_ifs <;> ring
  have s2 : mulOp ν (matOf fun i j x => x.2.2 * grad₀ ψ i j x)
      = mulOp ν (matOf fun i j x => χ x * (x.2.2 * grad₀ ψ i j x))
        + mulOp ν (matOf fun i j x => (1 - χ x) * (x.2.2 * grad₀ ψ i j x)) :=
    mulOp_add_of all2 in2 out2 fun a b x _ => by ring
  have eA : 0 ≤ |ε| * A := by positivity
  have ax2 : Coef (diag fun x => ε * (√x.2.2 * axial ψ x)) (|ε| * A) :=
    coef_diag eA (continuousOn_const.mul (cont_sqrt.mul h.smooth.axial.continuousOn))
      fun x hx => by rw [abs_mul]; gcongr; exact h.axial_le x hx
  have g2 : Coef (fun i j x => ε * (x.2.2 * grad₁ ε ψ i j x)) (|ε| * A) :=
    ⟨fun i j => continuousOn_const.mul (g1.cont i j), fun i j x hx => by
      rw [abs_mul]; gcongr; exact h.grad₁_le i j x hx⟩
  have ev1 : Coef (diag fun x => √x.2.2 * vel ε ψ 1 x) (A + |ε| * A) := by
    refine coef_diag (by positivity) (cont_sqrt.mul (h.smooth.vel ε 1).continuousOn) fun x hx => ?_
    have : √x.2.2 * vel ε ψ 1 x = √x.2.2 * vel 0 ψ 1 x + ε * (√x.2.2 * axial ψ x) := by
      rw [vel_one, vel_one]; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add (h.vel_le 1 x hx) ?_)
    rw [abs_mul]; gcongr; exact h.axial_le x hx
  have t1 : mulOp ν (matOf (diag fun x => √x.2.2 * vel ε ψ 1 x))
      = mulOp ν (matOf (diag fun x => √x.2.2 * vel 0 ψ 1 x))
        + ε • mulOp ν (matOf (diag fun x => √x.2.2 * axial ψ x)) := by
    rw [← mulOp_smul_of ax2 ax1 ε fun a b x _ => by simp only [diag]; split_ifs <;> ring]
    refine mulOp_add_of ev1 (all1 1) ax2 fun a b x _ => ?_
    simp only [diag, vel_one]; split_ifs <;> ring
  have gs : ∀ i j, ∀ x ∈ ages, x.2.2 * ![radial ε (vel ε ψ i) x, pd 1 (vel ε ψ i) x] j
      = x.2.2 * grad₀ ψ i j x + ε * (x.2.2 * grad₁ ε ψ i j x) := fun i j x hx => by
    rw [grad_split h.smooth ε i j hx]; ring
  have ev2 : Coef (fun i j x => x.2.2 * ![radial ε (vel ε ψ i) x, pd 1 (vel ε ψ i) x] j)
      (A + |ε| * A) := by
    refine ⟨fun i j => ?_, fun i j x hx => ?_⟩
    · exact ((cg i j).add (g2.cont i j)).congr fun x hx => gs i j x hx
    · rw [gs i j x hx]
      exact (abs_add_le _ _).trans (add_le_add (h.grad_le i j x hx) (g2.le i j x hx))
  have t2 : mulOp ν (matOf fun i j x => x.2.2 * ![radial ε (vel ε ψ i) x, pd 1 (vel ε ψ i) x] j)
      = mulOp ν (matOf fun i j x => x.2.2 * grad₀ ψ i j x)
        + ε • mulOp ν (matOf fun i j x => x.2.2 * grad₁ ε ψ i j x) := by
    rw [← mulOp_smul_of g2 g1 ε fun a b x _ => rfl]
    exact mulOp_add_of ev2 all2 g2 gs
  have v0 : (fun x => √x.2.2 * vel ε ψ 0 x) = fun x => √x.2.2 * vel 0 ψ 0 x := rfl
  rw [advect, t2, t1, v0, s1 0, s1 1, s2, cutRow, cutRow]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, smul_add]
  abel

/-- The first-order operator of the box is the cut row plus `ε` times a bounded operator. -/
theorem firstOrder_split (h : RowBounds ε A δ χ ψ) (T : Response ν) (e : ℝ) :
    firstOrder ν e (boxM χ ψ 0) (boxM χ ψ 1) (boxM χ ψ 2) T = cutRow ν χ ψ T
      + e • (mulOp ν (matOf (boxM χ ψ 1)) ∘L ((2 : ℝ) • T.age + T.val)
        + mulOp ν (matOf fun i j x => x.2.1 * boxM χ ψ 1 i j x / √x.2.2) ∘L T.ax) := by
  obtain ⟨hA, hδ⟩ := h.nonneg
  have r : ∀ x ∈ ages, x.2.2 / √x.2.2 = √x.2.2 := fun x _ => Real.div_sqrt
  have p : ∀ (l : Fin 2) (M : Fin 2 → Fin 2 → Pt → ℝ),
      M = diag (fun x => χ x * (x.2.2 * vel 0 ψ l x)) →
      mulOp ν (matOf fun i j x => M i j x / √x.2.2)
        = mulOp ν (matOf (diag fun x => χ x * (√x.2.2 * vel 0 ψ l x))) := by
    intro l M hM
    have c1 : Coef (diag fun x => χ x * (√x.2.2 * vel 0 ψ l x)) A :=
      coef_diag hA (h.cont.mul (cont_sqrt.mul (h.smooth.vel 0 l).continuousOn))
        fun x hx => h.cut_le (h.vel_le l x hx) x
    have q : ∀ i j, ∀ x ∈ ages, M i j x / √x.2.2
        = diag (fun x => χ x * (√x.2.2 * vel 0 ψ l x)) i j x := by
      intro i j x hx
      rw [hM]
      simp only [diag]
      split_ifs
      · calc χ x * (x.2.2 * vel 0 ψ l x) / √x.2.2
            = χ x * (x.2.2 / √x.2.2 * vel 0 ψ l x) := by ring
          _ = _ := by rw [r x hx]
      · simp
    have c2 : Coef (fun i j x => M i j x / √x.2.2) A :=
      ⟨fun i j => (c1.cont i j).congr (q i j), fun i j x hx => by rw [q i j x hx]; exact c1.le i j x hx⟩
    have := mulOp_smul_of (ν := ν) c2 c1 1 fun i j x hx => by rw [q i j x hx, one_mul]
    rwa [one_smul] at this
  rw [firstOrder, p 0 (boxM χ ψ 1) rfl, p 1 (boxM χ ψ 2) rfl, cutRow]
  change mulOp ν (matOf fun i j x => χ x * (x.2.2 * grad₀ ψ i j x)) ∘L T.val + _ + _ = _
  abel

theorem advect_sub_le (hε : 0 ≤ ε) (h : RowBounds ε A δ χ ψ) (h₀ : RowBounds 0 A δ χ ψ)
    {T T₀ : Response ν} (hT : T.Le B) (hT₀ : T₀.Le B) :
    ‖advect ν ε (vel ε ψ) T - advect ν 0 (vel 0 ψ) T₀‖
      ≤ 24 * (ε * A + δ) * B
        + ‖firstOrder ν ε (boxM χ ψ 0) (boxM χ ψ 1) (boxM χ ψ 2) T
          - firstOrder ν 0 (boxM χ ψ 0) (boxM χ ψ 1) (boxM χ ψ 2) T₀‖ := by
  obtain ⟨hA, hδ⟩ := h.nonneg
  have hB : 0 ≤ B := (norm_nonneg _).trans hT.val
  have c' : ContinuousOn (fun x => 1 - χ x) ages := continuousOn_const.sub h.cont
  have out1 : ∀ i, Coef (diag fun x => (1 - χ x) * (√x.2.2 * vel 0 ψ i x)) δ := fun i =>
    coef_diag hδ (c'.mul (cont_sqrt.mul (h.smooth.vel 0 i).continuousOn)) (h.vel_out i)
  have out2 : Coef (fun i j x => (1 - χ x) * (x.2.2 * grad₀ ψ i j x)) δ :=
    ⟨fun i j => c'.mul (sm_age.continuousOn.mul (sm_grad₀ h.smooth i j).continuousOn), h.grad_out⟩
  have outer : ∀ {S : Response ν}, S.Le B → ‖cutRow ν (fun x => 1 - χ x) ψ S‖ ≤ 12 * δ * B := by
    intro S hS
    refine (norm_add₃_le).trans ?_
    have a := norm_mulOp_comp_le (out1 0) hS.rad
    have b := norm_mulOp_comp_le (out1 1) hS.ax
    have c := norm_mulOp_comp_le out2 hS.val
    linarith
  have ax1 : Coef (diag fun x => √x.2.2 * axial ψ x) A :=
    coef_diag hA (cont_sqrt.mul h.smooth.axial.continuousOn) h.axial_le
  have g1 : Coef (fun i j x => x.2.2 * grad₁ ε ψ i j x) A :=
    ⟨fun i j => sm_age.continuousOn.mul (sm_grad₁ h.smooth ε i j).continuousOn, h.grad₁_le⟩
  have m1 : Coef (boxM χ ψ 1) A :=
    coef_diag hA (h.cont.mul (sm_age.continuousOn.mul (h.smooth.vel 0 0).continuousOn))
      fun x hx => h.cut_le (h.age_vel_le x hx) x
  have m2 : Coef (fun i j x => x.2.1 * boxM χ ψ 1 i j x / √x.2.2) A := by
    have c1 : Coef (diag fun x => χ x * (√x.2.2 * (x.2.1 * vel 0 ψ 0 x))) A :=
      coef_diag hA (h.cont.mul (cont_sqrt.mul (sm_eta.continuousOn.mul
        (h.smooth.vel 0 0).continuousOn))) fun x hx => h.cut_le (h.eta_vel_le x hx) x
    have q : ∀ i j, ∀ x ∈ ages, x.2.1 * boxM χ ψ 1 i j x / √x.2.2
        = diag (fun x => χ x * (√x.2.2 * (x.2.1 * vel 0 ψ 0 x))) i j x := by
      intro i j x _
      change x.2.1 * (if i = j then χ x * (x.2.2 * vel 0 ψ 0 x) else 0) / √x.2.2
        = if i = j then _ else 0
      split_ifs
      · calc x.2.1 * (χ x * (x.2.2 * vel 0 ψ 0 x)) / √x.2.2
            = χ x * (x.2.2 / √x.2.2 * (x.2.1 * vel 0 ψ 0 x)) := by ring
          _ = _ := by rw [Real.div_sqrt]
      · simp
    exact ⟨fun i j => (c1.cont i j).congr (q i j), fun i j x hx => by
      rw [q i j x hx]; exact c1.le i j x hx⟩
  set X := mulOp ν (matOf (diag fun x => √x.2.2 * axial ψ x)) ∘L T.ax
    + mulOp ν (matOf fun i j x => x.2.2 * grad₁ ε ψ i j x) ∘L T.val with hX
  set Y := mulOp ν (matOf (boxM χ ψ 1)) ∘L ((2 : ℝ) • T.age + T.val)
    + mulOp ν (matOf fun i j x => x.2.1 * boxM χ ψ 1 i j x / √x.2.2) ∘L T.ax with hY
  have nX : ‖X‖ ≤ 8 * A * B := by
    refine (norm_add_le _ _).trans ?_
    linarith [norm_mulOp_comp_le ax1 hT.ax, norm_mulOp_comp_le g1 hT.val]
  have nY : ‖Y‖ ≤ 16 * A * B := by
    have h3 : ‖(2 : ℝ) • T.age + T.val‖ ≤ 3 * B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]; norm_num; linarith [hT.age, hT.val]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_mulOp_comp_le m1 h3, norm_mulOp_comp_le m2 hT.ax]
  have e : advect ν ε (vel ε ψ) T - advect ν 0 (vel 0 ψ) T₀
      = (firstOrder ν ε (boxM χ ψ 0) (boxM χ ψ 1) (boxM χ ψ 2) T
          - firstOrder ν 0 (boxM χ ψ 0) (boxM χ ψ 1) (boxM χ ψ 2) T₀)
        + (cutRow ν (fun x => 1 - χ x) ψ T - cutRow ν (fun x => 1 - χ x) ψ T₀)
        + ε • X - ε • Y := by
    rw [advect_split h, advect_split h₀, firstOrder_split h T ε, firstOrder_split h T₀ 0, ← hX, ← hY]
    have z : ∀ S : Src ν →L[ℝ] Src ν, (0 : ℝ) • S = 0 := fun S => zero_smul ℝ S
    rw [z, z]
    abel
  have n1 : ‖ε • X‖ ≤ ε * (8 * A * B) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]; gcongr
  have n2 : ‖ε • Y‖ ≤ ε * (16 * A * B) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]; gcongr
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (outer hT) (outer hT₀))))) n1)) n2).trans ?_
  linarith

end NoFeller
