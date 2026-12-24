-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.LiftNorm

@[expose] public section

/-!
# The change of variables for real integrals
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The representative of a time in `(0, P]`. -/
noncomputable def wrT (per t : ℝ) : ℝ := per - per * Int.fract (-t / per)

theorem wrT_of_mem {per t : ℝ} (hP : 0 < per) (h : t ∈ Ioc 0 per) : wrT per t = t := by
  rcases eq_or_lt_of_le h.2 with h1 | h1
  · rw [wrT, h1, neg_div, div_self hP.ne', show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.fract_intCast]; ring
  · have h2 : t / per < 1 := (div_lt_one hP).2 h1
    have h3 : 0 < t / per := div_pos h.1 hP
    have : Int.fract (-t / per) = 1 - t / per := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [wrT, this]; field_simp; ring

theorem wrT_shift (per t : ℝ) (hP : 0 < per) : ∃ n : ℤ, wrT per t = t + n * per := by
  refine ⟨⌊-t / per⌋ + 1, ?_⟩
  rw [wrT, Int.fract]
  push_cast
  field_simp
  ring

theorem wrT_mem {per : ℝ} (hP : 0 < per) (t : ℝ) : wrT per t ∈ Ioc 0 per := by
  have h1 := Int.fract_nonneg (-t / per)
  have h2 := Int.fract_lt_one (-t / per)
  constructor
  · unfold wrT; nlinarith
  · unfold wrT; nlinarith

theorem measurable_wrT (per : ℝ) : Measurable (wrT per) :=
  measurable_const.sub ((measurable_fract.comp (measurable_neg.div_const per)).const_mul per)

theorem wrT_add (per t : ℝ) (hP : 0 < per) : wrT per (t + per) = wrT per t := by
  have : -(t + per) / per = -t / per - 1 := by field_simp; ring
  rw [wrT, wrT, this, Int.fract_sub_one]

/-- The measure on the angle and the chart point. -/
noncomputable def muPsi (nu ep : ℝ) : Measure (ℝ × Pt) :=
  (volume.restrict (Ioo (-Real.pi) Real.pi)).prod
    ((volume.restrict (chartDomain nu)).withDensity fun x => ENNReal.ofReal (wPsi ep x))

theorem measurable_wPsi (ep : ℝ) : Measurable fun x : Pt => ENNReal.ofReal (wPsi ep x) := by
  unfold wPsi; fun_prop

instance (nu ep : ℝ) : SFinite ((volume.restrict (chartDomain nu)).withDensity fun x => ENNReal.ofReal (wPsi ep x)) := by
  infer_instance

/-- `Psi` with the time reduced to one period. -/
noncomputable def PsiW (nu ep : ℝ) (q : ℝ × Pt) : ℝ × E3 :=
  (wrT (period nu ep) (Psi ep q.1 q.2).1, (Psi ep q.1 q.2).2)

theorem measurable_PsiW (nu ep : ℝ) : Measurable (PsiW nu ep) :=
  ((measurable_wrT _).comp (measurable_Psi ep).fst).prodMk (measurable_Psi ep).snd

theorem period_pos {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) : 0 < period nu ep := by
  have := cell_pos hn
  unfold period; positivity

theorem map_PsiW {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) :
    Measure.map (PsiW nu ep) (muPsi nu ep) = perMeas (period nu ep) := by
  have hP := period_pos hn he
  refine Measure.ext_of_lintegral _ fun GG mG => ?_
  have m0 : Measurable fun q => GG (PsiW nu ep q) := mG.comp (measurable_PsiW nu ep)
  rw [lintegral_map mG (measurable_PsiW nu ep), muPsi, lintegral_prod _ m0.aemeasurable,
    lintegral_prod _ mG.aemeasurable]
  have m1 : Measurable fun q : ℝ × E3 => GG (wrT (period nu ep) q.1, q.2) :=
    mG.comp (((measurable_wrT _).comp measurable_fst).prodMk measurable_snd)
  have key := lintegral_Psi hn he m1 fun t y => by simp only [wrT_add _ _ hP]
  have e1 : ∫⁻ t in Ioc 0 (period nu ep), ∫⁻ y, GG (t, y)
      = ∫⁻ t in Ioc 0 (period nu ep), ∫⁻ y, GG (wrT (period nu ep) t, y) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [wrT_of_mem hP ht]
  rw [e1, key]
  refine lintegral_congr fun aa => ?_
  have m2 : Measurable fun x => GG (PsiW nu ep (aa, x)) := m0.comp measurable_prodMk_left
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_wPsi ep) m2]
  rfl

section
variable {nu ep : ℝ} {GG : ℝ × E3 → ℝ}

theorem GG_PsiW (hP : 0 < period nu ep) (hG : ∀ t y, GG (t + period nu ep, y) = GG (t, y)) (q : ℝ × Pt) :
    GG (PsiW nu ep q) = GG (Psi ep q.1 q.2) := by
  obtain ⟨n, hn⟩ := wrT_shift (period nu ep) (Psi ep q.1 q.2).1 hP
  have hper : Function.Periodic (fun t => GG (t, (Psi ep q.1 q.2).2)) (period nu ep) := fun t => hG t _
  have := hper.int_mul n (Psi ep q.1 q.2).1
  rw [PsiW, hn]
  exact this

theorem integrable_Psi (hn : 0 < nu) (he : 0 < ep) (hG : ∀ t y, GG (t + period nu ep, y) = GG (t, y))
    (hi : Integrable GG (perMeas (period nu ep))) : Integrable (fun q : ℝ × Pt => GG (Psi ep q.1 q.2)) (muPsi nu ep) := by
  rw [← map_PsiW hn he] at hi
  exact (hi.comp_measurable (measurable_PsiW nu ep)).congr
    (Eventually.of_forall fun q => GG_PsiW (period_pos hn he) hG q)

/-- The change of variables for a real integral. -/
theorem integral_Psi (hn : 0 < nu) (he : 0 < ep) (hG : ∀ t y, GG (t + period nu ep, y) = GG (t, y))
    (hi : Integrable GG (perMeas (period nu ep))) :
    ∫ t in Ioc 0 (period nu ep), ∫ y, GG (t, y)
      = ∫ aa in Ioo (-Real.pi) Real.pi, ∫ x in chartDomain nu, wPsi ep x * GG (Psi ep aa x) := by
  have h1 := integrable_Psi hn he hG hi
  have h2 : ∫ q, GG q ∂perMeas (period nu ep) = ∫ q, GG (Psi ep q.1 q.2) ∂muPsi nu ep := by
    have hi' := hi
    rw [← map_PsiW hn he] at hi' ⊢
    rw [integral_map (measurable_PsiW nu ep).aemeasurable hi'.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun q => GG_PsiW (period_pos hn he) hG q)
  rw [← integral_prod _ hi, h2, muPsi, integral_prod _ h1]
  refine integral_congr_ae (Eventually.of_forall fun aa => ?_)
  beta_reduce
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_wPsi ep) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_chartDomain nu) fun x hx => ?_
  have hs : 0 < x.2.2 := hx.2
  beta_reduce
  rw [ENNReal.toReal_ofReal (by unfold wPsi; positivity), smul_eq_mul]

/-- For almost every angle the integrand on the chart is integrable. -/
theorem integrable_Psi_slice (hn : 0 < nu) (he : 0 < ep) (hG : ∀ t y, GG (t + period nu ep, y) = GG (t, y))
    (hi : Integrable GG (perMeas (period nu ep))) : ∀ᵐ aa ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      IntegrableOn (fun x => wPsi ep x * GG (Psi ep aa x)) (chartDomain nu) := by
  have h1 := integrable_Psi hn he hG hi
  filter_upwards [h1.prod_right_ae] with aa ha
  rw [integrable_withDensity_iff_integrable_smul' (measurable_wPsi ep) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at ha
  refine ha.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_chartDomain nu)] with x hx
  have hs : 0 < x.2.2 := hx.2
  rw [ENNReal.toReal_ofReal (by unfold wPsi; positivity), smul_eq_mul]

end

end NoFeller.Ray
