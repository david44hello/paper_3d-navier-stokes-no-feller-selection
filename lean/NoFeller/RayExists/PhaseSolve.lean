-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhaseUnit

@[expose] public section

/-!
# Existence, uniqueness and bounds for the free equation on the unit phase
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {per : ℝ}

theorem PT.int_lp (hP : 0 < per) {th ff : ℝ × E3 → ℝ} (h : PT per th) (hf : MemLp ff pX (perMeas per)) :
    Integrable (fun q => ff q * th q) (perMeas per) := by
  obtain ⟨C, _, hC⟩ := h.bounded hP
  obtain ⟨r, hr⟩ := h.support
  exact Ray.int_lp hf h.measurable.aestronglyMeasurable hC hr

theorem wd_iff (hP : 0 < per) {k : Fin 3} {ff gg : ℝ × E3 → ℝ} (hf : MemLp ff pX (perMeas per))
    (hg : MemLp gg pX (perMeas per)) :
    WD per k ff gg ↔ ∀ th, PT per th → ∫ q, gg q * th q ∂perMeas per = -∫ q, ff q * dX k th q ∂perMeas per := by
  refine forall₂_congr fun th h => ?_
  rw [integral_prod _ (h.int_lp hP hg), integral_prod _ ((h.dX k).int_lp hP hf)]

/-- Two `L^p` functions with the same integrals against tests agree. -/
theorem ae_eq_of_pt (hP : 0 < per) {f1 f2 : ℝ × E3 → ℝ} (m1 : MemLp f1 pX (perMeas per))
    (m2 : MemLp f2 pX (perMeas per)) (key : ∀ th, PT per th →
      ∫ q, f1 q * th q ∂perMeas per = ∫ q, f2 q * th q ∂perMeas per) : f1 =ᵐ[perMeas per] f2 := by
  refine ae_eq_of_off hP m1 m2 fun th h => ?_
  have := key th h.toPT
  rwa [integral_prod _ (h.toPT.int_lp hP m1), integral_prod _ (h.toPT.int_lp hP m2)] at this

/-- The weak derivative is unique. -/
theorem wd_unique (hP : 0 < per) {k : Fin 3} {ff f2 g1 g2 : ℝ × E3 → ℝ} (hf : MemLp ff pX (perMeas per))
    (hf2 : MemLp f2 pX (perMeas per)) (he : ff =ᵐ[perMeas per] f2)
    (m1 : MemLp g1 pX (perMeas per)) (m2 : MemLp g2 pX (perMeas per)) (h1 : WD per k ff g1) (h2 : WD per k f2 g2) :
    g1 =ᵐ[perMeas per] g2 := by
  refine ae_eq_of_pt hP m1 m2 fun th h => ?_
  rw [(wd_iff hP hf m1).1 h1 th h, (wd_iff hP hf2 m2).1 h2 th h]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he] with q hq
  rw [hq]

end

/-- The sum of the norms of the components. -/
noncomputable def SN (FF : Fin 3 → ℝ × E3 → ℝ) : ℝ≥0∞ := ∑ i, eLpNorm (FF i) pX (perMeas 1)

theorem memLp_ue {per : ℝ} {ff : ℝ × E3 → ℝ} (h : MemLp ff pX (perMeas per)) (i : Fin 3) :
    MemLp (fun q => ff q • (ue i : E3)) pX (perMeas per) :=
  h.of_le (h.aestronglyMeasurable.smul_const _) (Eventually.of_forall fun q => by simp [norm_smul, ue])

theorem memLp_toL {per : ℝ} {FF : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i, MemLp (FF i) pX (perMeas per)) :
    MemLp (fun q => (WithLp.toLp 2 fun i => FF i q : E3)) pX (perMeas per) := by
  have e : (fun q => (WithLp.toLp 2 fun i => FF i q : E3)) = fun q => ∑ i, FF i q • (ue i : E3) := by
    funext q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, ue]
  rw [e]
  exact memLp_finsetSum _ fun i _ => memLp_ue (h i) i

theorem eLpNorm_toL {FF : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i, MemLp (FF i) pX (perMeas 1)) :
    eLpNorm (fun q => (WithLp.toLp 2 fun i => FF i q : E3)) pX (perMeas 1) ≤ SN FF := by
  have e : (fun q => (WithLp.toLp 2 fun i => FF i q : E3)) = ∑ i, fun q => FF i q • (ue i : E3) := by
    funext q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, ue]
  rw [e]
  refine (eLpNorm_sum_le Fact.out).trans ?_
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  refine eLpNorm_congr_norm_ae (memLp_ue (h i) i).aestronglyMeasurable (h i).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  simp [norm_smul, ue]

section
variable {nu P : ℝ}

theorem vcP_memLp (hP : 0 < P) {FF : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i, MemLp (FF i) pX (perMeas 1)) :
    MemLp (Function.uncurry (vcP P FF)) pX (perMeas P) := by
  have h1 := memLp_toL h
  have e : ∀ q, Function.uncurry (vcP P FF) (scT P q) = WithLp.toLp 2 fun i => FF i q := fun q => by
    simp only [Function.uncurry, vcP]
    congr 1; funext i
    rw [show ((scT P q).1, (scT P q).2) = scT P q from rfl, scT_inv hP]
  have h2 : MemLp (fun q => Function.uncurry (vcP P FF) (scT P q)) pX (perMeas 1) := by simpa only [e] using h1
  have h3 : MemLp (Function.uncurry (vcP P FF)) pX (Measure.map (scT P) (perMeas 1)) :=
    ((scT_emb hP).memLp_map_measure_iff).2 h2
  rw [map_scT hP] at h3
  have h4 := h3.smul_measure (c := ENNReal.ofReal P) ENNReal.ofReal_ne_top
  rwa [smul_smul, ← ENNReal.ofReal_mul hP.le, mul_inv_cancel₀ hP.ne', ENNReal.ofReal_one, one_smul] at h4

theorem cpP_memLp (hP : 0 < P) {ff : ℝ → E3 → E3} (h : MemLp (Function.uncurry ff) pX (perMeas P)) (i : Fin 3) :
    MemLp (cpP P ff i) pX (perMeas 1) := by
  have h1 : MemLp (Function.uncurry ff) pX (Measure.map (scT P) (perMeas 1)) := by
    rw [map_scT hP]; exact h.smul_measure ENNReal.ofReal_ne_top
  exact memLp_comp (((scT_emb hP).memLp_map_measure_iff).1 h1) i

theorem vcP_periodic (hP : 0 < P) {FF : Fin 3 → ℝ × E3 → ℝ} (h : ∀ i t y, FF i (t + 1, y) = FF i (t, y)) (t : ℝ) :
    vcP P FF (t + P) = vcP P FF t := by
  funext y
  ext i
  have : scT P⁻¹ (t + P, y) = ((scT P⁻¹ (t, y)).1 + 1, y) := by
    refine Prod.ext ?_ rfl
    simp only [scT]; field_simp
  simp only [vcP, this, h]; rfl

/-- The physical form of a solution on the unit phase. -/
theorem RU.phys (hP : 0 < P) {FF WW : Fin 3 → ℝ × E3 → ℝ} (h : RU nu P FF WW) :
    IsPhysResponse nu P (vcP P FF) (vcP P WW) := by
  refine ⟨vcP_periodic hP h.perW, fun g hg => ?_, fun ph hph hd => ?_⟩
  · have hg' : PT P (Function.uncurry g) := ⟨hg.smooth, fun p => by
      have := congrFun (hg.periodic p.1) p.2
      exact this, by obtain ⟨r, hr⟩ := hg.support; exact ⟨r, fun p hp => hr p.1 p.2 hp⟩⟩
    have e : ∀ t y, fderiv ℝ (g t) y (vcP P WW t y) = ∑ i, vcP P WW t y i * dX i (Function.uncurry g) (t, y) := by
      intro t y
      have h1 := (hg.smooth.differentiable (by simp) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
      have e : fderiv ℝ (g t) y = _ := h1.fderiv
      rw [e]
      have := fderiv_pair (Function.uncurry g) (t, y) 0 (vcP P WW t y)
      rw [zero_mul, zero_add] at this
      exact this
    simp only [e]
    have i1 : Integrable (fun q : ℝ × E3 => ∑ i, vcP P WW q.1 q.2 i * dX i (Function.uncurry g) q) (perMeas P) :=
      integrable_finsetSum _ fun i _ => (hg'.dX i).int_lp hP (memLp_comp (vcP_memLp hP h.mW) i)
    rw [← integral_prod (fun q : ℝ × E3 => ∑ i, vcP P WW q.1 q.2 i * dX i (Function.uncurry g) q) i1, int_scT hP]
    have w := h.div _ hg'.scale
    have e2 : ∀ q, ∑ i, vcP P WW (scT P q).1 (scT P q).2 i * dX i (Function.uncurry g) (scT P q)
        = ∑ i, WW i q * dX i (fun q => Function.uncurry g (scT P q)) q := fun q => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dX_scT hg.smooth]
      congr 1
      exact cpP_vcP hP WW i q
    simp only [e2, w, mul_zero]
  · have hc : ∀ i, PT P (cmp3 ph i) := fun i => ⟨contDiff_cmp3 hph.smooth i, fun p => by
      have := congrFun (hph.periodic p.1) p.2
      simp only [cmp3, this], by
        obtain ⟨r, hr⟩ := hph.support
        exact ⟨r, fun p hp => hr p.1 p.2 fun h0 => hp (by simp [cmp3, h0])⟩⟩
    simp only [inner_eq_sum, op_comp hph.smooth]
    have i1 : Integrable (fun q : ℝ × E3 => ∑ i, vcP P WW q.1 q.2 i * Lst nu (cmp3 ph i) q) (perMeas P) :=
      integrable_finsetSum _ fun i _ => ((hc i).lst nu).int_lp hP (memLp_comp (vcP_memLp hP h.mW) i)
    have i2 : Integrable (fun q : ℝ × E3 => ∑ i, vcP P FF q.1 q.2 i * cmp3 ph i q) (perMeas P) :=
      integrable_finsetSum _ fun i _ => (hc i).int_lp hP (memLp_comp (vcP_memLp hP h.mF) i)
    have j1 := integral_prod _ i1
    have j2 := integral_prod _ i2
    refine Eq.trans j1.symm (Eq.trans ?_ j2)
    rw [int_scT hP, int_scT hP]
    congr 1
    have w := h.eqn (fun i q => cmp3 ph i (scT P q)) (fun i => (hc i).scale) fun p => by
      have := hd (scT P p).1 (scT P p).2
      rw [bridge_div hph.smooth] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => dX_scT (hc i).smooth P i p
    have e1 : ∀ q, ∑ i, vcP P WW (scT P q).1 (scT P q).2 i * Lst nu (cmp3 ph i) (scT P q)
        = ∑ i, WW i q * LsP nu P (fun q => cmp3 ph i (scT P q)) q := fun q => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LsP_scale hP (hc i).smooth]
      congr 1
      exact cpP_vcP hP WW i q
    have e2 : ∀ q, ∑ i, vcP P FF (scT P q).1 (scT P q).2 i * cmp3 ph i (scT P q)
        = ∑ i, FF i q * cmp3 ph i (scT P q) := fun q => by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact cpP_vcP hP FF i q
    simp only [e1, e2]
    exact w

/-- A physical solution on the unit phase. -/
theorem RU.of_phys (hP : 0 < P) {ff ww : ℝ → E3 → E3} (h : IsPhysResponse nu P ff ww) (pf : ∀ t, ff (t + P) = ff t)
    (sf : Measurable (Function.uncurry ff)) (sw : Measurable (Function.uncurry ww))
    (mf : MemLp (Function.uncurry ff) pX (perMeas P)) (mw : MemLp (Function.uncurry ww) pX (perMeas P)) :
    RU nu P (cpP P ff) (cpP P ww) := by
  have sh : ∀ {g : ℝ → E3 → E3}, (∀ t, g (t + P) = g t) → ∀ i t y, cpP P g i (t + 1, y) = cpP P g i (t, y) := by
    intro g hg i t y
    simp only [cpP, mul_add, mul_one, hg]
  have ms : ∀ {g : ℝ → E3 → E3}, Measurable (Function.uncurry g) → ∀ i, Measurable (cpP P g i) := fun hg i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hg.comp (scT_emb hP).measurable)
  refine ⟨ms sf, ms sw, sh pf, sh h.periodic, cpP_memLp hP mf, cpP_memLp hP mw, fun th hth => ?_, fun et he hd => ?_⟩
  · have hu := hth.unscale hP
    have w := h.div_free (fun t y => th (scT P⁻¹ (t, y))) ⟨hu.smooth, fun t => funext fun y => hu.periodic (t, y), by
      obtain ⟨r, hr⟩ := hu.support; exact ⟨r, fun t y hy => hr (t, y) hy⟩⟩
    have e : ∀ t y, fderiv ℝ (fun y => th (scT P⁻¹ (t, y))) y (ww t y)
        = ∑ i, ww t y i * dX i (fun q => th (scT P⁻¹ q)) (t, y) := by
      intro t y
      have h1 := (hu.smooth.differentiable (by simp) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
      have e : fderiv ℝ (fun y => th (scT P⁻¹ (t, y))) y = _ := h1.fderiv
      rw [e]
      have := fderiv_pair (fun q => th (scT P⁻¹ q)) (t, y) 0 (ww t y)
      rw [zero_mul, zero_add] at this
      exact this
    simp only [e] at w
    have i1 : Integrable (fun q : ℝ × E3 => ∑ i, ww q.1 q.2 i * dX i (fun q => th (scT P⁻¹ q)) q) (perMeas P) :=
      integrable_finsetSum _ fun i _ => (hu.dX i).int_lp hP (memLp_comp mw i)
    rw [← integral_prod (fun q : ℝ × E3 => ∑ i, ww q.1 q.2 i * dX i (fun q => th (scT P⁻¹ q)) q) i1, int_scT hP] at w
    have w2 := (mul_eq_zero.1 w).resolve_left hP.ne'
    rw [← w2]
    refine integral_congr_ae (Eventually.of_forall fun q => Finset.sum_congr rfl fun i _ => ?_)
    beta_reduce
    rw [dX_scT hth.smooth, scT_inv hP]; rfl
  · have hu := fun i => (he i).unscale hP
    have hT := PT.toL hu
    have c3 : ∀ i, cmp3 (fun t y => (WithLp.toLp 2 fun i => et i (scT P⁻¹ (t, y)) : E3)) i = fun q => et i (scT P⁻¹ q) :=
      fun i => rfl
    have w := h.equation _ hT fun t y => by
      rw [bridge_div hT.smooth]
      rw [← hd (scT P⁻¹ (t, y))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [c3, dX_scT (he i).smooth]
    simp only [inner_eq_sum, op_comp hT.smooth, c3] at w
    have i1 : Integrable (fun q : ℝ × E3 => ∑ i, ww q.1 q.2 i * Lst nu (fun q => et i (scT P⁻¹ q)) q) (perMeas P) :=
      integrable_finsetSum _ fun i _ => ((hu i).lst nu).int_lp hP (memLp_comp mw i)
    have i2 : Integrable (fun q : ℝ × E3 => ∑ i, ff q.1 q.2 i * et i (scT P⁻¹ q)) (perMeas P) :=
      integrable_finsetSum _ fun i _ => (hu i).int_lp hP (memLp_comp mf i)
    have j1 := integral_prod _ i1
    have j2 := integral_prod _ i2
    have w' := (j1.trans w).trans j2.symm
    rw [int_scT hP, int_scT hP] at w'
    have w2 := mul_left_cancel₀ hP.ne' w'
    refine Eq.trans ?_ (w2.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun q => Finset.sum_congr rfl fun i _ => ?_)
      beta_reduce
      rw [← LsP_scale hP (hu i).smooth]
      simp only [scT_inv hP]; rfl
    · refine integral_congr_ae (Eventually.of_forall fun q => Finset.sum_congr rfl fun i _ => ?_)
      beta_reduce
      rw [scT_inv hP]; rfl

end

end NoFeller.Ray
