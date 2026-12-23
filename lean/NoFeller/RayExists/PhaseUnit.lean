-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.WeakSum

@[expose] public section

/-!
# The free equation on a unit phase

Fields of period `P` are written as functions of `θ = τ / P`, so that fields with different periods
are functions on the same space.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The scaling of time. -/
noncomputable def scT (P : ℝ) (q : ℝ × E3) : ℝ × E3 := (P * q.1, q.2)

section
variable {P : ℝ}

theorem scT_emb (hP : 0 < P) : MeasurableEmbedding (scT P) :=
  ((Homeomorph.mulLeft₀ P hP.ne').prodCongr (Homeomorph.refl E3)).measurableEmbedding

theorem map_scT (hP : 0 < P) : Measure.map (scT P) (perMeas 1) = ENNReal.ofReal P⁻¹ • perMeas P := by
  have h1 : Measure.map (fun t => P * t) (volume.restrict (Ioc (0 : ℝ) 1))
      = ENNReal.ofReal P⁻¹ • volume.restrict (Ioc 0 P) := by
    have e : Ioc (0 : ℝ) 1 = (fun t => P * t) ⁻¹' Ioc 0 P := by
      ext t
      simp only [mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by positivity, by nlinarith⟩
      · rintro ⟨a, b⟩; exact ⟨by by_contra hc; push Not at hc; nlinarith, by by_contra hc; push Not at hc; nlinarith⟩
    rw [e, ← Measure.restrict_map (measurable_const_mul P) measurableSet_Ioc, Real.map_volume_mul_left hP.ne',
      Measure.restrict_smul, abs_of_pos (inv_pos.2 hP)]
  have h2 : scT P = Prod.map (fun t => P * t) (id : E3 → E3) := rfl
  rw [h2, perMeas, ← Measure.map_prod_map _ _ (measurable_const_mul P) measurable_id, h1, Measure.map_id,
    Measure.prod_smul_left]

/-- Integrals over a period on the unit phase. -/
theorem int_scT (hP : 0 < P) (GG : ℝ × E3 → ℝ) : ∫ q, GG q ∂perMeas P = P * ∫ q, GG (scT P q) ∂perMeas 1 := by
  have h := (scT_emb hP).integral_map (μ := perMeas 1) GG
  rw [map_scT hP, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  rw [← h]; field_simp

theorem eLpNorm_scT (hP : 0 < P) {G : Type*} [NormedAddCommGroup G] {GG : ℝ × E3 → G}
    (hm : AEStronglyMeasurable GG (perMeas P)) :
    eLpNorm (fun q => GG (scT P q)) pX (perMeas 1)
      = ENNReal.ofReal (P ^ (-(4 / 11) : ℝ)) * eLpNorm GG pX (perMeas P) := by
  have h := (scT_emb hP).eLpNorm_map_measure (g := GG) (p := pX) (μ := perMeas 1)
  rw [map_scT hP, eLpNorm_smul_measure_of_ne_top pX_ne_top, ENNReal.toReal_div, ENNReal.toReal_one, pX_toReal, smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at h
  rw [show (fun q => GG (scT P q)) = GG ∘ scT P from rfl, ← h]
  · congr 2
    rw [Real.inv_rpow hP.le, Real.rpow_neg hP.le]; norm_num
  · exact hm

theorem ae_scT (hP : 0 < P) {pp : ℝ × E3 → Prop} (h : ∀ᵐ q ∂perMeas P, pp q) : ∀ᵐ q ∂perMeas 1, pp (scT P q) := by
  have h1 : ∀ᵐ q ∂Measure.map (scT P) (perMeas 1), pp q := by
    rw [map_scT hP]
    exact Measure.ae_smul_measure h _
  exact ((scT_emb hP).measurable.quasiMeasurePreserving (perMeas 1)).ae h1

/-- The norm `physNorm` is the norm on the unit phase. -/
theorem physNorm_eq (hP : 0 < P) {G : Type*} [NormedAddCommGroup G] {f : ℝ → E3 → G}
    (hm : AEStronglyMeasurable (Function.uncurry f) (perMeas P)) :
    physNorm P f = eLpNorm (fun q => Function.uncurry f (scT P q)) pX (perMeas 1) := by
  rw [physNorm, eLpNorm_scT hP hm]

/-- A test on one period from a test on the unit phase. -/
theorem PT.unscale (hP : 0 < P) {th : ℝ × E3 → ℝ} (h : PT 1 th) : PT P fun q => th (scT P⁻¹ q) := by
  refine ⟨h.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun q => ?_, ?_⟩
  · have : scT P⁻¹ (q.1 + P, q.2) = ((scT P⁻¹ q).1 + 1, (scT P⁻¹ q).2) := by
      refine Prod.ext ?_ rfl
      simp only [scT]; field_simp
    rw [this, h.periodic]
  · obtain ⟨r, hr⟩ := h.support
    exact ⟨r, fun q hq => hr (scT P⁻¹ q) hq⟩

theorem PT.scale {th : ℝ × E3 → ℝ} (h : PT P th) : PT 1 fun q => th (scT P q) := by
  refine ⟨h.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun q => ?_, ?_⟩
  · have : scT P (q.1 + 1, q.2) = ((scT P q).1 + P, (scT P q).2) := by
      refine Prod.ext ?_ rfl
      simp only [scT]; ring
    rw [this, h.periodic]
  · obtain ⟨r, hr⟩ := h.support
    exact ⟨r, fun q hq => hr (scT P q) hq⟩

theorem dX_scT {th : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ th) (c : ℝ) (k : Fin 3) (q : ℝ × E3) :
    dX k (fun q => th (scT c q)) q = dX k th (scT c q) := by
  have hl : HasFDerivAt (scT c) ((c • ContinuousLinearMap.fst ℝ ℝ E3).prod (ContinuousLinearMap.snd ℝ ℝ E3)) q :=
    ((c • ContinuousLinearMap.fst ℝ ℝ E3).prod (ContinuousLinearMap.snd ℝ ℝ E3)).hasFDerivAt
  have hd := (h.differentiable (by simp) (scT c q)).hasFDerivAt.comp q hl
  have e : fderiv ℝ (fun q => th (scT c q)) q = _ := hd.fderiv
  rw [dX, e]; simp [dX]

theorem dT_scT {th : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ th) (c : ℝ) (q : ℝ × E3) :
    dT (fun q => th (scT c q)) q = c * dT th (scT c q) := by
  have hl : HasFDerivAt (scT c) ((c • ContinuousLinearMap.fst ℝ ℝ E3).prod (ContinuousLinearMap.snd ℝ ℝ E3)) q :=
    ((c • ContinuousLinearMap.fst ℝ ℝ E3).prod (ContinuousLinearMap.snd ℝ ℝ E3)).hasFDerivAt
  have hd := (h.differentiable (by simp) (scT c q)).hasFDerivAt.comp q hl
  have e : fderiv ℝ (fun q => th (scT c q)) q = _ := hd.fderiv
  rw [dT, e]
  have e2 : ((c, 0) : ℝ × E3) = c • ((1, 0) : ℝ × E3) := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
  rw [e2, map_smul, smul_eq_mul]; rfl

end

/-- The operator on tests for period `P`, on the unit phase. -/
noncomputable def LsP (nu P : ℝ) (th : ℝ × E3 → ℝ) (q : ℝ × E3) : ℝ := Lst nu th q + (1 - P⁻¹) * dT th q

theorem LsP_scale {nu P : ℝ} (hP : 0 < P) {th : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ th) (q : ℝ × E3) :
    LsP nu P (fun q => th (scT P q)) q = Lst nu th (scT P q) := by
  have e1 : ∀ k, dX k (fun q => th (scT P q)) = fun q => dX k th (scT P q) := fun k => funext fun q => dX_scT h P k q
  have e2 : ∀ k, dX k (dX k fun q => th (scT P q)) q = dX k (dX k th) (scT P q) := fun k => by
    rw [e1]; exact dX_scT (contDiff_dX h k) P k q
  simp only [LsP, Lst, e2]
  simp only [e1, dT_scT h]
  have : (1 - P⁻¹) * (P * dT th (scT P q)) = P * dT th (scT P q) - dT th (scT P q) := by field_simp
  rw [this]
  have e3 : (scT P q).2 = q.2 := rfl
  rw [e3]; ring

/-- `W` is the free response to `F` for the viscosity `ν` and the period `P`, by components and on the
unit phase. -/
structure RU (nu P : ℝ) (FF WW : Fin 3 → ℝ × E3 → ℝ) : Prop where
  sF : ∀ i, Measurable (FF i)
  sW : ∀ i, Measurable (WW i)
  perF : ∀ i t y, FF i (t + 1, y) = FF i (t, y)
  perW : ∀ i t y, WW i (t + 1, y) = WW i (t, y)
  mF : ∀ i, MemLp (FF i) pX (perMeas 1)
  mW : ∀ i, MemLp (WW i) pX (perMeas 1)
  div : ∀ th, PT 1 th → ∫ q, ∑ i, WW i q * dX i th q ∂perMeas 1 = 0
  eqn : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, PT 1 (et i)) → (∀ p, ∑ i, dX i (et i) p = 0) →
    ∫ q, ∑ i, WW i q * LsP nu P (et i) q ∂perMeas 1 = ∫ q, ∑ i, FF i q * et i q ∂perMeas 1

/-- A vector field with given components, for the period `P`. -/
noncomputable def vcP (P : ℝ) (FF : Fin 3 → ℝ × E3 → ℝ) (t : ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 fun i => FF i (scT P⁻¹ (t, y))

/-- The components of a vector field on the unit phase. -/
noncomputable def cpP (P : ℝ) (ff : ℝ → E3 → E3) (i : Fin 3) (q : ℝ × E3) : ℝ := ff (P * q.1) q.2 i

theorem scT_inv {P : ℝ} (hP : 0 < P) (q : ℝ × E3) : scT P⁻¹ (scT P q) = q := by
  refine Prod.ext ?_ rfl
  simp only [scT]; field_simp

theorem vcP_cpP {P : ℝ} (hP : 0 < P) (ff : ℝ → E3 → E3) : vcP P (cpP P ff) = ff := by
  funext t y
  ext i
  have : P * (P⁻¹ * t) = t := by field_simp
  simp only [vcP, cpP, scT, this]

theorem cpP_vcP {P : ℝ} (hP : 0 < P) (FF : Fin 3 → ℝ × E3 → ℝ) (i : Fin 3) (q : ℝ × E3) : cpP P (vcP P FF) i q = FF i q := by
  have : P⁻¹ * (P * q.1) = q.1 := by field_simp
  simp only [vcP, cpP, scT, this]

theorem PT.toL {P : ℝ} {et : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i, PT P (et i)) :
    IsPhysTest P fun t y => (WithLp.toLp 2 fun i => et i (t, y) : E3) := by
  refine ⟨?_, fun t => funext fun y => ?_, ?_⟩
  · exact (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)).comp (contDiff_pi.2 fun i => (h i).smooth)
  · ext i; exact (h i).periodic (t, y)
  · choose r hr using fun i => (h i).support
    refine ⟨∑ i, |r i|, fun t y hy => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, et i (t, y) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy (by ext i; exact hc i)
    exact ((hr i _ hi).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |r i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- The operator of the weak equation on a vector test, by components. -/
theorem op_comp {nu : ℝ} {ph : ℝ → E3 → E3} (h : ContDiff ℝ ∞ (Function.uncurry ph)) (t : ℝ) (y : E3) (i : Fin 3) :
    (-deriv (fun r => ph r y) t + (2⁻¹ : ℝ) • fderiv ℝ (ph t) y y + ph t y - nu • lap3 (ph t) y) i
      = Lst nu (cmp3 ph i) (t, y) := by
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [bridge_dt h, bridge_dx h, bridge_lap h, Lst]
  have : ph t y i = cmp3 ph i (t, y) := rfl
  rw [this]; ring

end NoFeller.Ray
