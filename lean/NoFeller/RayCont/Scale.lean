-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Resp

@[expose] public section

/-!
# From the free equation at a period `P` to the relation on the phase circle
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {φ : ℝ → E3 → E3} {ν P : ℝ}

/-- The map of similarity time and space to the phase circle and space. -/
noncomputable def cir (P : ℝ) (z : ℝ × E3) : Cir := ((z.1 / P : ℝ), z.2)

/-- The section of `cir` over one period. -/
noncomputable def bck (P : ℝ) (c : Cir) : ℝ × E3 := (rep c.1 * P, c.2)

theorem mp_scale (hP : 0 < P) : MeasurePreserving (fun τ : ℝ => τ / P) (volume.restrict (Ioc 0 P))
    (ENNReal.ofReal P • volume.restrict (Ioc 0 1)) := by
  have h1 : MeasurePreserving (fun τ : ℝ => τ / P) volume (ENNReal.ofReal P • volume) := by
    refine ⟨by fun_prop, ?_⟩
    have := Real.map_volume_mul_right (a := P⁻¹) (inv_pos.2 hP).ne'
    simp only [div_eq_mul_inv]
    rw [this, inv_inv, abs_of_pos hP]
  have h2 := h1.restrict_preimage (s := Ioc 0 1) measurableSet_Ioc
  have e : (fun τ : ℝ => τ / P) ⁻¹' Ioc 0 1 = Ioc 0 P := by
    ext τ
    simp only [mem_preimage, mem_Ioc, div_pos_iff_of_pos_right hP, div_le_one hP]
  rwa [e, Measure.restrict_smul] at h2

theorem mp_cir (hP : 0 < P) : MeasurePreserving (cir P) (phase P) (ENNReal.ofReal P • volume) := by
  have h1 := (mp_scale hP).prod (MeasurePreserving.id (volume : Measure E3))
  have h2 : MeasurePreserving pro (ENNReal.ofReal P • phase 1) (ENNReal.ofReal P • volume) :=
    mp_pro.smul_measure _
  have e : ENNReal.ofReal P • phase 1 = (ENNReal.ofReal P • volume.restrict (Ioc 0 1)).prod (volume : Measure E3) := by
    rw [phase, Measure.prod_smul_left]
  rw [e] at h2
  exact h2.comp h1

theorem cir_bck (hP : 0 < P) (c : Cir) : cir P (bck P c) = c := by
  show (((rep c.1 * P / P : ℝ) : UnitAddCircle), c.2) = c
  rw [mul_div_cancel_right₀ _ hP.ne', coe_rep]

theorem bck_cir (hP : 0 < P) {z : ℝ × E3} (hz : z.1 ∈ Ioc 0 P) : bck P (cir P z) = z := by
  have h : z.1 / P ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hz.1 hP, (div_le_one hP).2 hz.2⟩
  show (rep ((z.1 / P : ℝ) : UnitAddCircle) * P, z.2) = z
  rw [rep_coe h, div_mul_cancel₀ _ hP.ne']

theorem measurable_bck (P : ℝ) : Measurable (bck P) :=
  ((measurable_rep.comp measurable_fst).mul_const P).prodMk measurable_snd

theorem mp_bck (hP : 0 < P) : MeasurePreserving (bck P) (ENNReal.ofReal P • volume) (phase P) := by
  refine ⟨measurable_bck P, ?_⟩
  rw [← (mp_cir hP).map_eq, Measure.map_map (measurable_bck P) (mp_cir hP).measurable]
  have : bck P ∘ cir P =ᵐ[phase P] id := by
    filter_upwards [ae_ioc P] with z hz using bck_cir hP hz
  rw [Measure.map_congr this, Measure.map_id]

theorem ac_smul (hP : 0 < P) : (volume : Measure Cir) ≪ ENNReal.ofReal P • volume :=
  Measure.absolutelyContinuous_smul (by simpa using hP)

/-- A property almost everywhere on one period, seen on the circle. -/
theorem ae_bck (hP : 0 < P) {p : ℝ × E3 → Prop} (h : ∀ᵐ z ∂phase P, p z) : ∀ᵐ c : Cir, p (bck P c) :=
  (ac_smul hP).ae_le ((mp_bck hP).quasiMeasurePreserving.ae h)

theorem ae_cir (hP : 0 < P) {p : Cir → Prop} (h : ∀ᵐ c : Cir, p c) : ∀ᵐ z ∂phase P, p (cir P z) :=
  (mp_cir hP).quasiMeasurePreserving.ae (Measure.smul_absolutelyContinuous.ae_le h)

/-- The physical norm is the norm with normalized phase. -/
theorem physNorm_bck (hP : 0 < P) {w : ℝ → E3 → E3} (hw : AEStronglyMeasurable (Function.uncurry w) (phase P)) :
    physNorm P w = eLpNorm (fun c => w (bck P c).1 (bck P c).2) pX volume := by
  have m : AEStronglyMeasurable (fun c => w (bck P c).1 (bck P c).2) (ENNReal.ofReal P • volume) :=
    hw.comp_measurePreserving (mp_bck hP)
  have m' : AEStronglyMeasurable (fun c => w (bck P c).1 (bck P c).2) volume := m.mono_ac (ac_smul hP)
  have e := eLpNorm_comp_measurePreserving (p := pX) hw (mp_bck hP)
  have e' : eLpNorm (Function.uncurry w ∘ bck P) pX (ENNReal.ofReal P • volume)
      = ENNReal.ofReal P ^ (4 / 11 : ℝ) * eLpNorm (fun c => w (bck P c).1 (bck P c).2) pX volume := by
    rw [eLpNorm_smul_measure_of_ne_top pX_ne_top, ENNReal.toReal_div, pX_toReal, ENNReal.toReal_one, smul_eq_mul]
    · norm_num; rfl
    · exact m'
  unfold phase at e
  rw [physNorm, ← e, e', ← mul_assoc, ENNReal.ofReal_rpow_of_pos hP, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hP]
  norm_num

/-! ### Pairings -/

/-- The iterated integral over one period, as a pairing on the circle. -/
theorem iter_pair (hP : 0 < P) {u : XX} {w : ℝ → E3 → E3} (hw : ∀ᵐ z ∂phase P, w z.1 z.2 = u (cir P z))
    {χ χ' : ℝ → E3 → E3} (hχ : Tame χ) (h : ∀ τ y, χ' τ y = χ (τ / P) y) :
    ∫ τ in Ioc 0 P, ∫ y, inner ℝ (w τ y) (χ' τ y) = P * pair u χ := by
  have i1 := pair_int' hχ u
  have i2 : Integrable (fun c => inner ℝ (u c) (lf χ c)) (ENNReal.ofReal P • volume) :=
    i1.smul_measure ENNReal.ofReal_ne_top
  have i3 : Integrable (fun z => inner ℝ (u (cir P z)) (lf χ (cir P z))) (phase P) :=
    ((mp_cir hP).integrable_comp i2.aestronglyMeasurable).2 i2
  have e : (fun z : ℝ × E3 => inner ℝ (w z.1 z.2) (χ' z.1 z.2)) =ᵐ[phase P]
      fun z => inner ℝ (u (cir P z)) (lf χ (cir P z)) := by
    filter_upwards [hw] with z hz
    rw [hz, h, show cir P z = pro (z.1 / P, z.2) from rfl, lf_pro_per hχ.periodic]
  have e1 : ∫ τ in Ioc 0 P, ∫ y, inner ℝ (w τ y) (χ' τ y) = ∫ z, inner ℝ (w z.1 z.2) (χ' z.1 z.2) ∂phase P :=
    (integral_prod _ (i3.congr e.symm)).symm
  rw [e1, integral_congr_ae e]
  have e2 := integral_map (mp_cir hP).aemeasurable (f := fun c => inner ℝ (u c) (lf χ c))
    (by rw [(mp_cir hP).map_eq]; exact i2.aestronglyMeasurable)
  rw [← e2, (mp_cir hP).map_eq, integral_smul_measure, ENNReal.toReal_ofReal hP.le, smul_eq_mul, pair]

/-! ### Tests of the two periods -/

theorem test_up (hP : 0 < P) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → E3 → F}
    (h : IsPhysTest 1 φ) : IsPhysTest P fun τ => φ (τ / P) := by
  obtain ⟨R, hR⟩ := h.support
  refine ⟨h.smooth.comp ((contDiff_fst.div_const P).prodMk contDiff_snd), fun τ => ?_, R, fun τ y => hR _ y⟩
  rw [add_div, div_self hP.ne', h.periodic]

theorem test_down (hP : 0 < P) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : ℝ → E3 → F}
    (h : IsPhysTest P ψ) : IsPhysTest 1 fun θ => ψ (θ * P) := by
  obtain ⟨R, hR⟩ := h.support
  refine ⟨h.smooth.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd), fun τ => ?_, R, fun τ y => hR _ y⟩
  rw [add_mul, one_mul, h.periodic]

/-- The operator of the equation at period `P`, on a test that comes from the circle. -/
theorem adj_up (h : IsPhysTest 1 φ) (hP : 0 < P) (τ : ℝ) (y : E3) :
    -deriv (fun r => φ (r / P) y) τ + (2⁻¹ : ℝ) • fderiv ℝ (φ (τ / P)) y y + φ (τ / P) y - ν • lap3 (φ (τ / P)) y
      = opA ν φ (τ / P) y + (-P⁻¹) • dph φ (τ / P) y := by
  have a := dph_eq h (τ / P) y
  have a' : HasDerivAt (fun r => φ r y) (dph φ (τ / P) y) (τ / P) := by rw [dph, a.deriv]; exact a
  have d : HasDerivAt (fun r => φ (r / P) y) (P⁻¹ • dph φ (τ / P) y) τ := by
    refine (a'.scomp τ ((hasDerivAt_id τ).div_const P)).congr_deriv ?_
    rw [one_div]
  rw [d.deriv, opA, neg_smul]
  abel

/-- Fields at period `P` that agree with elements of the space on the circle satisfy the relation. -/
theorem rel_of_phys (hP : 0 < P) {f w : ℝ → E3 → E3} {g : Fin 3 → ℝ → E3 → E3} {F W : XX} {G : Fin 3 → XX}
    (hf : ∀ᵐ z ∂phase P, f z.1 z.2 = F (cir P z)) (hw : ∀ᵐ z ∂phase P, w z.1 z.2 = W (cir P z))
    (hg : ∀ i, ∀ᵐ z ∂phase P, g i z.1 z.2 = G i (cir P z)) (h : IsPhysResponse ν P f w)
    (h' : ∀ i, IsPhysDeriv P i w (g i)) : Rel ν P⁻¹ F W G := by
  refine ⟨fun q hq => ?_, fun φ hφ hd => ?_, fun i φ hφ => ?_⟩
  · have e := h.div_free _ (test_up hP hq)
    have e1 := iter_pair hP hw (tame_grd hq) (χ' := fun τ => grd q (τ / P)) fun τ y => rfl
    simp only [inner_grd] at e1
    rw [e] at e1
    exact ((mul_eq_zero.1 e1.symm).resolve_left hP.ne')
  · have e := h.equation _ (test_up hP hφ) fun τ y => hd _ y
    simp only [adj_up hφ hP] at e
    have t := (tame_opA hφ ν).add ((tame_dph hφ).smul (-P⁻¹))
    rw [iter_pair hP hw t fun τ y => rfl, iter_pair hP hf (tame_of_test hφ) fun τ y => rfl] at e
    have e2 := mul_left_cancel₀ hP.ne' e
    rw [← e2]
    simp only [pair]
    rw [← integral_const_mul, ← integral_sub (pair_int' (tame_opA hφ ν) W) ((pair_int' (tame_dph hφ) W).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only [lf, inner_add_right, inner_smul_right]
    ring
  · have e := h' i _ (test_up hP hφ)
    rw [iter_pair hP (hg i) (tame_of_test hφ) fun τ y => rfl,
      iter_pair hP hw (tame_of_test (test_dir hφ (ee i))) fun τ y => rfl, ← mul_neg] at e
    exact mul_left_cancel₀ hP.ne' e

/-- An element of the space on the circle as a field with period `P`. -/
noncomputable def phy (P : ℝ) (u : XX) (τ : ℝ) (y : E3) : E3 := u (cir P (τ, y))

theorem phy_periodic (hP : 0 < P) (u : XX) (τ : ℝ) : phy P u (τ + P) = phy P u τ := by
  funext y
  have : ((((τ + P) / P : ℝ)) : UnitAddCircle) = ((τ / P : ℝ) : UnitAddCircle) := by
    rw [add_div, div_self hP.ne', AddCircle.coe_add_period]
  show u ((((τ + P) / P : ℝ) : UnitAddCircle), y) = u (((τ / P : ℝ) : UnitAddCircle), y)
  rw [this]

theorem phy_aesm (hP : 0 < P) (u : XX) : AEStronglyMeasurable (Function.uncurry (phy P u)) (phase P) :=
  ((Lp.aestronglyMeasurable u).smul_measure _).comp_measurePreserving (mp_cir hP)

theorem physNorm_phy (hP : 0 < P) (u : XX) : physNorm P (phy P u) = ‖u‖ₑ := by
  rw [physNorm_bck hP (phy_aesm hP u), Lp.enorm_def]
  congr 1
  funext c
  exact congrArg u (cir_bck hP c)

theorem memLp_phy (hP : 0 < P) (u : XX) : MemLp (Function.uncurry (phy P u)) pX (phase P) :=
  ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (mp_cir hP)

/-- An element that satisfies the relation is a response at period `P`. -/
theorem phys_of_rel (hP : 0 < P) {F W : XX} {G : Fin 3 → XX} (h : Rel ν P⁻¹ F W G) :
    IsPhysResponse ν P (phy P F) (phy P W) := by
  have hw : ∀ u : XX, ∀ᵐ z ∂phase P, phy P u z.1 z.2 = u (cir P z) := fun u => Eventually.of_forall fun z => rfl
  refine ⟨phy_periodic hP W, fun q hq => ?_, fun ψ hψ hd => ?_⟩
  · have t := test_down hP hq
    have e1 := iter_pair hP (hw W) (tame_grd t) (χ' := fun τ => grd q τ) fun τ y => by
      simp only [grd, div_mul_cancel₀ _ hP.ne']
    simp only [inner_grd] at e1
    rw [e1, h.div _ t, mul_zero]
  · have t := test_down hP hψ
    have e := h.eq _ t fun τ y => hd _ y
    have t' := (tame_opA t ν).add ((tame_dph t).smul (-P⁻¹))
    have e1 := iter_pair hP (hw W) t' (χ' := fun τ y => -deriv (fun r => ψ r y) τ + (2⁻¹ : ℝ) • fderiv ℝ (ψ τ) y y
      + ψ τ y - ν • lap3 (ψ τ) y) fun τ y => by
        have := adj_up (ν := ν) t hP τ y
        simp only [div_mul_cancel₀ _ hP.ne'] at this
        exact this
    have e2 := iter_pair hP (hw F) (tame_of_test t) (χ' := ψ) fun τ y => by
      simp only [div_mul_cancel₀ _ hP.ne']
    rw [e1, e2, ← e]
    congr 1
    simp only [pair]
    rw [← integral_const_mul, ← integral_sub (pair_int' (tame_opA t ν) W) ((pair_int' (tame_dph t) W).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only [lf, inner_add_right, inner_smul_right]
    ring

end NoFeller.RayC
