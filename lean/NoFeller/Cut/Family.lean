-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Decay
public import NoFeller.Cut.Field

@[expose] public section

/-!
# The two physical fields and their bounds
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

/-- The components of `u_*`. -/
noncomputable def uS (Q : Profile lam) (i : Fin 3) : ℝ → E3 → ℝ := phys 0 (Uc Q i)

/-- The components of `X`. -/
noncomputable def uX (Q : Profile lam) (i : Fin 3) : ℝ → E3 → ℝ := phys 0 (Bc Q i)

theorem uS_eq (Q : Profile lam) (i : Fin 3) (t : ℝ) (x : E3) : uS Q i t x = Q.uStar t x i := by
  simp [uS, phys, Uc, Profile.uStar, ai]

theorem uX_eq (Q : Profile lam) (i : Fin 3) {t : ℝ} (ht : 0 < t) (x : E3) :
    uX Q i t x = Q.X t x i := by
  have h : t ^ (lam - 1 / 2) = ai t * Real.exp (lam * Real.log t) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, ai_rpow ht, Real.rpow_def_of_pos ht lam, mul_comm lam]
    ring
  simp only [uX, phys, Bc, Profile.X, PiLp.smul_apply, smul_eq_mul, h, ai, zero_add]
  ring

theorem lintegral_comp_smul' (f : E3 → ℝ≥0∞) {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ x, f (a • x) = ENNReal.ofReal |(a ^ Module.finrank ℝ E3)⁻¹| * ∫⁻ x, f x := by
  have h := (Homeomorph.smulOfNeZero a ha : E3 ≃ₜ E3).measurableEmbedding.lintegral_map
    (μ := (volume : Measure E3)) f
  have e : Measure.map (Homeomorph.smulOfNeZero a ha : E3 ≃ₜ E3) (volume : Measure E3)
      = ENNReal.ofReal |(a ^ Module.finrank ℝ E3)⁻¹| • volume := Measure.map_addHaar_smul volume ha
  rw [e, lintegral_smul_measure] at h
  exact h.symm

/-- Scaling of the `L²` norm. -/
theorem eL_scale {F : E3 → ℝ} {N a c : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hc : 0 ≤ c)
    (h : eLpNorm F 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm (fun x => c * F (a • x)) 2 volume ≤ ENNReal.ofReal (c * (a ^ (-(3 / 2) : ℝ) * N)) := by
  have hm := (memLp_of_le h).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun x => F (a • x)) volume :=
    hm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume ha.ne')
  have h1 : eLpNorm (fun x => F (a • x)) 2 volume ≤ ENNReal.ofReal (a ^ (-(3 / 2) : ℝ) * N) := by
    refine eLpNorm_of_lintegral hsm (by positivity) ?_
    have h2 := lintegral_comp_smul' (fun x => ‖F x‖ₑ ^ 2) ha.ne'
    rw [h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
    refine (mul_le_mul_right (lintegral_sq_le hN h) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.rpow_natCast (a ^ (-(3 / 2) : ℝ)) 2, ← Real.rpow_mul ha.le]
    congr 1
    rw [show (-(3 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  have h2 := eLpNorm_const_smul c (fun x => F (a • x)) 2 (volume : Measure E3)
  have h3 : (c • fun x => F (a • x)) = fun x => c * F (a • x) := rfl
  rw [h3] at h2
  rw [h2, ENNReal.ofReal_mul hc, Real.enorm_eq_ofReal hc]
  exact mul_le_mul_right h1 _

theorem ai_pow_a {t : ℝ} (ht : 0 < t) : ai t * ai t ^ (-(3 / 2) : ℝ) = t ^ (1 / 4 : ℝ) := by
  nth_rewrite 1 [← Real.rpow_one (ai t)]
  rw [← Real.rpow_add (ai_pos ht), ai_rpow ht, ← Real.rpow_mul ht.le]; norm_num

theorem ai_pow_b {t : ℝ} (ht : 0 < t) : ai t ^ 2 * ai t ^ (-(3 / 2) : ℝ) = t ^ (-(1 / 4) : ℝ) := by
  rw [← Real.rpow_natCast (ai t) 2, ← Real.rpow_add (ai_pos ht), ai_rpow ht, ← Real.rpow_mul ht.le]
  norm_num

/-- `t^{-1/2} (1 + |x|/√t)^{-1} = (√t + |x|)^{-1}`. -/
theorem ai_weight {t : ℝ} (ht : 0 < t) (x : E3) :
    ai t * (1 + ‖ai t • x‖)⁻¹ = (√t + ‖x‖)⁻¹ := by
  have h : 0 < √t := Real.sqrt_pos.2 ht
  rw [norm_smul, Real.norm_of_nonneg (ai_pos ht).le, ai]
  field_simp

/-- The bounds of a field in the family. -/
structure FieldB (u : Fin 3 → ℝ → E3 → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ i, JS (Ioi 0) (u i)
  div : ∀ t ∈ Ioi (0 : ℝ), ∀ x, ∑ i, dd i (u i t) x = 0
  size : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, |u i t x| ≤ C * (√t + ‖x‖)⁻¹
  diff : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc 0 t,
    eLpNorm (fun x => u i t x - u i s x) 2 volume ≤ ENNReal.ofReal (C * t ^ (1 / 4 : ℝ))
  grad : ∀ i l, ∀ t ∈ Ioc (0 : ℝ) 1,
    eLpNorm (dd l (u i t)) 2 volume ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))

theorem abs_dd_comp_le {f : E3 → E3} (hf : ContDiff ℝ ∞ f) (l i : Fin 3) (x : E3) :
    |dd l (fun y => f y i) x| ≤ ‖fderiv ℝ f x‖ := by
  have h : dd l (fun y => f y i) x = fderiv ℝ f x (ee l) i :=
    (fderiv_apply_coord (diff_of_smooth hf x) _ i).symm
  rw [h]
  refine (abs_coord_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  simp

theorem zoom_phys (Q : Profile lam) {t : ℝ} (ht : 0 < t) (x : E3) (i : Fin 3) :
    ai t * zoom Q.A (Real.log t) (ai t • x) i = Q.A x i := by
  have h : 0 < √t := Real.sqrt_pos.2 ht
  have e : Real.exp (Real.log t / 2) = √t := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]; congr 1; ring
  rw [zoom, e, smul_smul, ai, mul_inv_cancel₀ h.ne', one_smul, PiLp.smul_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

/-- **The bounds of `u_*`.** -/
theorem uS_bounds (Q : Profile lam) : ∃ C, 0 < C ∧ FieldB (uS Q) C ∧
    ∀ i, ∀ t ∈ Ioi (0 : ℝ), ∀ x, |uS Q i t x| ≤ C * (√t + ‖x‖)⁻¹ := by
  obtain ⟨C, hC, hd⟩ := bg_decay Q
  obtain ⟨M, b⟩ := exists_bgBounds Q
  have hM := b.pos
  have fl := (simSol_U Q).flow 0
  have hU : ∀ τ, ContDiff ℝ ∞ (Q.U τ) := fun τ => slice_smooth Q.U_smooth τ
  have size : ∀ i, ∀ t ∈ Ioi (0 : ℝ), ∀ x, |uS Q i t x| ≤ (C + 2 * M) * (√t + ‖x‖)⁻¹ := by
    intro i t ht x
    have ha := ai_pos (show 0 < t from ht)
    rw [uS, phys, abs_mul, abs_of_pos ha, ← ai_weight ht]
    have h1 : |Uc Q i (0 + Real.log t) (ai t • x)| ≤ C * (1 + ‖ai t • x‖)⁻¹ :=
      (abs_coord_le _ i).trans (hd _ _)
    calc ai t * |Uc Q i (0 + Real.log t) (ai t • x)| ≤ ai t * (C * (1 + ‖ai t • x‖)⁻¹) := by gcongr
      _ = C * (ai t * (1 + ‖ai t • x‖)⁻¹) := by ring
      _ ≤ (C + 2 * M) * (ai t * (1 + ‖ai t • x‖)⁻¹) := by gcongr; linarith
  have toA : ∀ i, ∀ t, 0 < t → eLpNorm (fun x => uS Q i t x - Q.A x i) 2 volume
      ≤ ENNReal.ofReal (M * t ^ (1 / 4 : ℝ)) := by
    intro i t ht
    have h1 : eLpNorm (fun y => Q.U (Real.log t) y i - zoom Q.A (Real.log t) y i) 2 volume
        ≤ ENNReal.ofReal M := by
      refine (eLpNorm_mono ?_ fun y => ?_).trans (b.diff_L2 (Real.log t))
      · exact ((smooth_comp (hU _) i).continuous.aestronglyMeasurable).sub
          ((smooth_coord i).continuous.comp_aestronglyMeasurable (b.hom _).meas)
      · exact abs_coord_le (Q.U (Real.log t) y - zoom Q.A (Real.log t) y) i
    refine eL_le (le_trans (le_of_eq ?_) (eL_scale hM.le (ai_pos ht) (ai_pos ht).le h1))
      (le_of_eq (by rw [← mul_assoc, ai_pow_a ht]; ring))
    congr 1; funext x
    rw [mul_sub, zoom_phys Q ht, uS, phys, Uc, zero_add]
  refine ⟨C + 2 * M, by positivity, ⟨by positivity, fl.smooth, fl.div,
    fun i t ht x => size i t ht.1 x, fun i t ht s hs => ?_, fun i l t ht => ?_⟩, size⟩
  · have hst : s ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hs.1.le hs.2 (by norm_num)
    have h1 := eLpNorm_sub_ofReal (μ := (volume : Measure E3))
      (mul_nonneg hM.le (Real.rpow_nonneg ht.1.le _)) (mul_nonneg hM.le (Real.rpow_nonneg hs.1.le _))
      (toA i t ht.1) (toA i s hs.1)
    refine le_trans (le_of_eq ?_) (eL_le h1 ?_)
    · congr 1; funext x; ring
    · have : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
      nlinarith
  · have h1 : eLpNorm (dd l (Uc Q i (0 + Real.log t))) 2 volume ≤ ENNReal.ofReal M :=
      (eLpNorm_mono (smooth_dd (smooth_comp (hU _) i) l).continuous.aestronglyMeasurable
        fun y => abs_dd_comp_le (hU _) l i y).trans (b.grad_L2 _)
    have e : dd l (uS Q i t) = fun x => ai t ^ 2 * dd l (Uc Q i (0 + Real.log t)) (ai t • x) :=
      funext (dd_phys (js_Uc Q i) 0 l)
    rw [e]
    refine eL_le (eL_scale hM.le (ai_pos ht.1) (by positivity) h1) ?_
    rw [← mul_assoc, ai_pow_b ht.1, mul_comm]
    have : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
    nlinarith

/-- **The bounds of `X`.** -/
theorem uX_bounds (Q : Profile lam) (hlam : 0 < lam) : ∃ C, 0 < C ∧
    (∀ i, ∀ t ∈ Ioi (0 : ℝ), ∀ x, |uX Q i t x| ≤ C * t ^ lam * (√t + ‖x‖)⁻¹) ∧
    (∀ i, ∀ t ∈ Ioi (0 : ℝ), eLpNorm (uX Q i t) 2 volume
      ≤ ENNReal.ofReal (C * t ^ lam * t ^ (1 / 4 : ℝ))) ∧
    ∀ i l, ∀ t ∈ Ioi (0 : ℝ), eLpNorm (dd l (uX Q i t)) 2 volume
      ≤ ENNReal.ofReal (C * t ^ lam * t ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨C, hC, hd⟩ := mode_decay Q hlam
  obtain ⟨M, b⟩ := exists_modeBounds Q
  have hM := b.pos
  have hB : ∀ τ, ContDiff ℝ ∞ (Q.B τ) := fun τ => slice_smooth Q.B_smooth τ
  have ex : ∀ t, 0 < t → Real.exp (lam * (0 + Real.log t)) = t ^ lam := fun t ht => by
    rw [zero_add, Real.rpow_def_of_pos ht, mul_comm]
  refine ⟨C + M, by positivity, fun i t ht x => ?_, fun i t ht => ?_, fun i l t ht => ?_⟩
  · have ha := ai_pos (show 0 < t from ht)
    have hp : 0 ≤ t ^ lam := Real.rpow_nonneg (le_of_lt ht) _
    rw [uX, phys, abs_mul, abs_of_pos ha, ← ai_weight ht, Bc, abs_mul, Real.abs_exp, ex t ht]
    have h1 : |Q.B (0 + Real.log t) (ai t • x) i| ≤ C * (1 + ‖ai t • x‖)⁻¹ :=
      (abs_coord_le _ i).trans (hd _ _)
    calc ai t * (t ^ lam * |Q.B (0 + Real.log t) (ai t • x) i|)
        ≤ ai t * (t ^ lam * (C * (1 + ‖ai t • x‖)⁻¹)) := by gcongr
      _ = C * t ^ lam * (ai t * (1 + ‖ai t • x‖)⁻¹) := by ring
      _ ≤ (C + M) * t ^ lam * (ai t * (1 + ‖ai t • x‖)⁻¹) := by gcongr; linarith
  · have ht0 : 0 < t := ht
    have hp : 0 ≤ t ^ lam := Real.rpow_nonneg ht0.le _
    have hq : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
    have h1 : eLpNorm (fun y => Q.B (0 + Real.log t) y i) 2 volume ≤ ENNReal.ofReal M :=
      (eLpNorm_mono (smooth_comp (hB _) i).continuous.aestronglyMeasurable
        fun y => abs_coord_le _ i).trans (b.L2 _)
    have e : uX Q i t = fun x => (ai t * t ^ lam) * (fun y => Q.B (0 + Real.log t) y i) (ai t • x) := by
      funext x; rw [uX, phys, Bc, ex t ht]; ring
    rw [e]
    refine eL_le (eL_scale hM.le (ai_pos ht0) (mul_nonneg (ai_pos ht0).le hp) h1) ?_
    calc ai t * t ^ lam * (ai t ^ (-(3 / 2) : ℝ) * M)
        = M * t ^ lam * (ai t * ai t ^ (-(3 / 2) : ℝ)) := by ring
      _ = M * t ^ lam * t ^ (1 / 4 : ℝ) := by rw [ai_pow_a ht0]
      _ ≤ (C + M) * t ^ lam * t ^ (1 / 4 : ℝ) := by gcongr; linarith
  · have ht0 : 0 < t := ht
    have hp : 0 ≤ t ^ lam := Real.rpow_nonneg ht0.le _
    have hq : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
    have h1 : eLpNorm (dd l fun y => Q.B (0 + Real.log t) y i) 2 volume ≤ ENNReal.ofReal M :=
      (eLpNorm_mono (smooth_dd (smooth_comp (hB _) i) l).continuous.aestronglyMeasurable
        fun y => abs_dd_comp_le (hB _) l i y).trans (b.grad_L2 _)
    have e : dd l (uX Q i t) = fun x => (ai t ^ 2 * t ^ lam)
        * (dd l fun y => Q.B (0 + Real.log t) y i) (ai t • x) := by
      funext x
      have h2 : dd l (Bc Q i (0 + Real.log t)) (ai t • x) = Real.exp (lam * (0 + Real.log t))
          * dd l (fun y => Q.B (0 + Real.log t) y i) (ai t • x) :=
        congrFun (dd_const_mul (smooth_comp (hB _) i) _ l) _
      rw [uX, dd_phys (js_Bc Q i) 0 l, h2, ex t ht]; ring
    rw [e]
    refine eL_le (eL_scale hM.le (ai_pos ht0) (by positivity) h1) ?_
    calc ai t ^ 2 * t ^ lam * (ai t ^ (-(3 / 2) : ℝ) * M)
        = M * t ^ lam * (ai t ^ 2 * ai t ^ (-(3 / 2) : ℝ)) := by ring
      _ = M * t ^ lam * t ^ (-(1 / 4) : ℝ) := by rw [ai_pow_b ht0]
      _ ≤ (C + M) * t ^ lam * t ^ (-(1 / 4) : ℝ) := by gcongr; linarith

end NoFeller.Cut
