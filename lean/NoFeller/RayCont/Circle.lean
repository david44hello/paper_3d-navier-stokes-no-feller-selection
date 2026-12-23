-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Tests
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# Fields on the phase circle times space, and strong continuity of substitutions
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

/-- The phase circle times space. -/
abbrev Cir := UnitAddCircle × E3

/-- The physical space `L^p` with normalized phase. -/
noncomputable abbrev XX := Lp E3 pX (volume : Measure Cir)

/-- The representative of a phase in `(0, 1]`. -/
noncomputable def rep (t : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 0 t : ℝ)

theorem rep_mem (t : UnitAddCircle) : rep t ∈ Ioc (0 : ℝ) 1 := by
  have h := (AddCircle.equivIoc (1 : ℝ) 0 t).2
  exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩

theorem coe_rep (t : UnitAddCircle) : ((rep t : ℝ) : UnitAddCircle) = t :=
  (AddCircle.equivIoc (1 : ℝ) 0).left_inv t

theorem rep_coe {θ : ℝ} (h : θ ∈ Ioc (0 : ℝ) 1) : rep θ = θ := by
  have h' : θ ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using h
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq h')

theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

/-- The projection to the circle. -/
noncomputable def pro (z : ℝ × E3) : Cir := (z.1, z.2)

/-- The section over one period. -/
noncomputable def sec (w : Cir) : ℝ × E3 := (rep w.1, w.2)

theorem mp_mk : MeasurePreserving (fun θ : ℝ => (θ : UnitAddCircle)) (volume.restrict (Ioc 0 1)) volume := by
  simpa using UnitAddCircle.measurePreserving_mk 0

theorem mp_rep : MeasurePreserving rep (volume : Measure UnitAddCircle) (volume.restrict (Ioc 0 1)) := by
  refine ⟨measurable_rep, ?_⟩
  rw [← mp_mk.map_eq, Measure.map_map measurable_rep mp_mk.measurable]
  have : (rep ∘ fun θ : ℝ => (θ : UnitAddCircle)) =ᵐ[volume.restrict (Ioc 0 1)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using rep_coe hθ
  rw [Measure.map_congr this, Measure.map_id]

theorem mp_pro : MeasurePreserving pro (phase 1) volume := mp_mk.prod (MeasurePreserving.id volume)

theorem mp_sec : MeasurePreserving sec volume (phase 1) := mp_rep.prod (MeasurePreserving.id volume)

/-- A function of phase and space as a function on the circle times space. -/
noncomputable def lf {F : Type*} (u : ℝ → E3 → F) (w : Cir) : F := u (rep w.1) w.2

theorem ae_ioc (P : ℝ) : ∀ᵐ z ∂phase P, z.1 ∈ Ioc 0 P :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem lf_pro {F : Type*} (u : ℝ → E3 → F) {z : ℝ × E3} (hz : z.1 ∈ Ioc (0 : ℝ) 1) : lf u (pro z) = u z.1 z.2 := by
  show u (rep (z.1 : UnitAddCircle)) z.2 = _
  rw [rep_coe hz]

theorem rep_shift (θ : ℝ) : ∃ n : ℤ, rep (θ : UnitAddCircle) = θ + n * 1 := by
  have h : ((rep (θ : UnitAddCircle) - θ : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_rep, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩

theorem lf_pro_per {F : Type*} {u : ℝ → E3 → F} (h : ∀ τ, u (τ + 1) = u τ) (z : ℝ × E3) :
    lf u (pro z) = u z.1 z.2 := by
  obtain ⟨n, hn⟩ := rep_shift z.1
  show u (rep (z.1 : UnitAddCircle)) z.2 = _
  rw [hn, Function.Periodic.int_mul (f := u) h n z.1]

/-! ### Tests -/

/-- Continuous fields of period one with bounded support. -/
structure Tame (φ : ℝ → E3 → E3) : Prop where
  cont : Continuous (Function.uncurry φ)
  periodic : ∀ τ, φ (τ + 1) = φ τ
  support : ∃ r, ∀ τ y, φ τ y ≠ 0 → ‖y‖ ≤ r

theorem Tame.continuous_lf {φ : ℝ → E3 → E3} (h : Tame φ) : Continuous (lf φ) := by
  have q : IsOpenQuotientMap (Prod.map (fun θ : ℝ => (θ : UnitAddCircle)) (id : E3 → E3)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
  refine q.isQuotientMap.continuous_iff.2 ?_
  have : lf φ ∘ Prod.map (fun θ : ℝ => (θ : UnitAddCircle)) (id : E3 → E3) = Function.uncurry φ :=
    funext fun z => lf_pro_per h.periodic z
  rw [this]; exact h.cont

theorem Tame.compact_lf {φ : ℝ → E3 → E3} (h : Tame φ) : HasCompactSupport (lf φ) := by
  obtain ⟨r, hr⟩ := h.support
  refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0 : E3) r)) fun w hw => ?_
  by_contra h0
  exact hw ⟨mem_univ _, by simpa using hr _ _ h0⟩

theorem Tame.memLp {φ : ℝ → E3 → E3} (h : Tame φ) (q : ℝ≥0∞) : MemLp (lf φ) q volume :=
  h.continuous_lf.memLp_of_hasCompactSupport h.compact_lf

/-- The conjugate exponent `11/7`. -/
noncomputable def pY : ℝ≥0∞ := ENNReal.ofReal (11 / 7)

instance : ENNReal.HolderConjugate pX pY := by
  refine ENNReal.holderConjugate_iff.2 ?_
  rw [pX, pY, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : Fact (1 ≤ pY) := ⟨by
  rw [pY, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

/-- The pairing of a field with a test. -/
noncomputable def pair (u : XX) (φ : ℝ → E3 → E3) : ℝ := ∫ w, inner ℝ (u w) (lf φ w)

/-- The pairing as a continuous linear form. -/
noncomputable def pairL {φ : ℝ → E3 → E3} (h : Tame φ) : XX →L[ℝ] ℝ :=
  ((innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).lpPairing volume pX pY).flip (h.memLp pY).toLp

theorem pairL_apply {φ : ℝ → E3 → E3} (h : Tame φ) (u : XX) : pairL h u = pair u φ := by
  rw [pairL, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral, pair]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp pY).coeFn_toLp] with w hw
  rw [hw]; rfl

theorem pair_int' {φ : ℝ → E3 → E3} (h : Tame φ) (u : XX) : Integrable (fun w => inner ℝ (u w) (lf φ w)) volume := by
  have h1 : MemLp (fun w => inner ℝ (u w) (lf φ w)) 1 volume := by
    refine MemLp.of_bilin (p := pX) (q := pY) (r := 1) (fun x y => inner ℝ x y) 1 (Lp.memLp u) (h.memLp pY)
      continuous_inner ?_
    exact Eventually.of_forall fun w => by
      rw [one_mul]; exact nnnorm_inner_le_nnnorm (𝕜 := ℝ) (u w) (lf φ w)
  exact memLp_one_iff_integrable.1 h1

/-! ### Substitutions are strongly continuous -/

section
variable {ι : Type*} {l : Filter ι} {Ψ : ι → Cir → Cir} {C : ℝ≥0∞}

theorem cc_tendsto [l.IsCountablyGenerated] (hm : ∀ᶠ n in l, Measurable (Ψ n))
    (hlim : ∀ᵐ w : Cir, Tendsto (fun n => Ψ n w) l (𝓝 w))
    (hK : ∀ R : ℝ, ∃ R' : ℝ, ∀ᶠ n in l, ∀ w, ‖(Ψ n w).2‖ ≤ R → ‖w.2‖ ≤ R') {g : Cir → E3} (hg : Continuous g)
    (hc : HasCompactSupport g) : Tendsto (fun n => eLpNorm (fun w => g (Ψ n w) - g w) pX volume) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have hz : ∀ w, R < ‖w.2‖ → g w = 0 := fun w hw => by
    by_contra h0
    exact absurd ((norm_snd_le w).trans (hR w (subset_tsupport g h0))) (not_le.2 hw)
  obtain ⟨R', hR'⟩ := hK R
  set B : Set Cir := univ ×ˢ Metric.closedBall (0 : E3) (max R R') with hB
  have mB : MeasurableSet B := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have fB : volume B < ⊤ := (isCompact_univ.prod (isCompact_closedBall _ _)).measure_lt_top
  have e : ∀ n, Measurable (Ψ n) → eLpNorm (fun w => g (Ψ n w) - g w) pX volume
      = (∫⁻ w, ‖g (Ψ n w) - g w‖ₑ ^ (11 / 4 : ℝ)) ^ (1 / (11 / 4) : ℝ) := fun n hn => by
    have m : AEStronglyMeasurable (fun w => g (Ψ n w) - g w) volume :=
      ((hg.measurable.comp hn).sub hg.measurable).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top m, pX_toReal]
  have t : Tendsto (fun n => ∫⁻ w, ‖g (Ψ n w) - g w‖ₑ ^ (11 / 4 : ℝ)) l (𝓝 (∫⁻ _ : Cir, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (B.indicator fun _ => ENNReal.ofReal (2 * M) ^ (11 / 4 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [hm] with n hn
      exact ((hg.measurable.comp hn).sub hg.measurable).enorm.pow_const _
    · filter_upwards [hR'] with n hn
      refine Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ B
      · rw [indicator_of_mem hw]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        linarith [hM (Ψ n w), hM w]
      · have h1 : max R R' < ‖w.2‖ := by
          by_contra hc'
          exact hw ⟨mem_univ _, by simpa using not_lt.1 hc'⟩
        have h2 : g w = 0 := hz w ((le_max_left _ _).trans_lt h1)
        have h3 : g (Ψ n w) = 0 := hz _ (by
          by_contra hc'
          exact absurd (hn w (not_lt.1 hc')) (not_le.2 ((le_max_right _ _).trans_lt h1)))
        rw [h2, h3, sub_zero, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        exact bot_le
    · rw [lintegral_indicator_const mB]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) fB.ne
    · filter_upwards [hlim] with w hw
      have h1 : Tendsto (fun n => g (Ψ n w) - g w) l (𝓝 0) := by
        simpa using ((hg.tendsto w).comp hw).sub_const (g w)
      have h2 := (ENNReal.continuous_rpow_const (y := (11 / 4 : ℝ))).tendsto 0 |>.comp
        ((continuous_enorm.tendsto (0 : E3)).comp h1 |>.trans (by rw [enorm_zero]))
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  rw [lintegral_zero] at t
  have t2 := (ENNReal.continuous_rpow_const (y := (1 / (11 / 4) : ℝ))).tendsto 0 |>.comp t
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at t2
  refine t2.congr' ?_
  filter_upwards [hm] with n hn
  exact (e n hn).symm

/-- A family of substitutions that tends to the identity is strongly continuous. -/
theorem comp_tendsto [l.IsCountablyGenerated] (hm : ∀ᶠ n in l, Measurable (Ψ n)) (hC : C ≠ ⊤)
    (hle : ∀ᶠ n in l, (volume : Measure Cir).map (Ψ n) ≤ C • volume)
    (hlim : ∀ᵐ w : Cir, Tendsto (fun n => Ψ n w) l (𝓝 w))
    (hK : ∀ R : ℝ, ∃ R' : ℝ, ∀ᶠ n in l, ∀ w, ‖(Ψ n w).2‖ ≤ R → ‖w.2‖ ≤ R') {U : Cir → E3}
    (hU : MemLp U pX volume) : Tendsto (fun n => eLpNorm (fun w => U (Ψ n w) - U w) pX volume) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  set K : ℝ≥0∞ := C ^ (1 / (11 / 4) : ℝ) + 1 with hKd
  have hK1 : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC, ENNReal.one_ne_top⟩
  have hK0 : K ≠ 0 := by simp [hKd]
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ≥0∞, η ≠ 0 ∧ K * η ≤ δ / 2 := by
    refine ⟨δ / 2 / K, (ENNReal.div_pos (ENNReal.half_pos hδ.ne').ne' hK1).ne', ?_⟩
    exact ENNReal.mul_div_le
  obtain ⟨g, hgc, hg1, hg2, hg3⟩ := hU.exists_hasCompactSupport_eLpNorm_sub_le pX_ne_top hη
  have t := ENNReal.tendsto_nhds_zero.1 (cc_tendsto hm hlim hK hg2 hgc) (δ / 2) (ENNReal.half_pos hδ.ne')
  filter_upwards [t, hm, hle] with n h1 h2 h3
  have a1 : eLpNorm ((U - g) ∘ Ψ n) pX volume ≤ C ^ (1 / (11 / 4) : ℝ) * η := by
    have ac : (volume : Measure Cir).map (Ψ n) ≪ volume :=
      (Measure.absolutelyContinuous_of_le h3).trans (Measure.smul_absolutelyContinuous)
    have m1 := (hU.aestronglyMeasurable.sub hg3.aestronglyMeasurable)
    rw [← eLpNorm_map_measure (m1.mono_ac ac) h2.aemeasurable]
    refine (eLpNorm_mono_measure _ h3).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top pX_ne_top, ENNReal.toReal_div, pX_toReal, ENNReal.toReal_one, smul_eq_mul]
    · gcongr
    · exact m1
  have e : (fun w => U (Ψ n w) - U w) = ((U - g) ∘ Ψ n + fun w => g (Ψ n w) - g w) - (U - g) := by
    funext w; simp only [Pi.sub_apply, Pi.add_apply, Function.comp]; abel
  rw [e]
  have hp : 1 ≤ pX := Fact.out
  calc _ ≤ eLpNorm ((U - g) ∘ Ψ n + fun w => g (Ψ n w) - g w) pX volume + eLpNorm (U - g) pX volume :=
        eLpNorm_sub_le hp
    _ ≤ (C ^ (1 / (11 / 4) : ℝ) * η + δ / 2) + η := by
        gcongr; exact (eLpNorm_add_le hp).trans (add_le_add a1 h1)
    _ = K * η + δ / 2 := by rw [hKd]; ring
    _ ≤ δ / 2 + δ / 2 := by gcongr
    _ = δ := ENNReal.add_halves δ
end

end NoFeller.RayC
