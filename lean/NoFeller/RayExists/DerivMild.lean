-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.MildDiff

@[expose] public section

/-!
# The derivative of a mild solution solves the linearized system, and the extended kernel
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]
variable {KK : E3 → Bil VV} {kk : E3 → ℝ} {aa bb MM : ℝ} {vv : ℝ → E3 → VV}

/-- If difference quotients in the direction `(h₀, y₀)` are bounded and converge to `A`, then `A` solves
the linearized mild equation. -/
theorem Mild.deriv_eq (hK : Ker KK kk) (hM : 0 ≤ MM) (h : Mild KK aa bb MM vv) {h0 : ℝ} (hh0 : 0 ≤ h0)
    {y0 : E3} {Ad : ℝ → E3 → VV} {LL aa' : ℝ} (haa : aa ≤ aa') (hL : 0 ≤ LL)
    (lip : ∀ r ∈ Ioo aa' bb, ∀ et : ℝ, 0 < et → r + et * h0 < bb → ∀ x,
      ‖vv (r + et * h0) (x + et • y0) - vv r x‖ ≤ LL * et)
    (lim : ∀ r ∈ Ioo aa' bb, ∀ x, Tendsto (fun et : ℝ =>
      et⁻¹ • (vv (r + et * h0) (x + et • y0) - vv r x)) (𝓝[>] 0) (𝓝 (Ad r x))) :
    ∀ s t, aa' < s → s < t → t < bb → ∀ x, Ad t x = ht (t - s) (Ad s) x
      + pot (fun z r x => KK z (Ad r x) (vv r x) + KK z (vv r x) (Ad r x)) (t - s) t x := by
  intro s t hs hst htb x
  have hsm : s ∈ Ioo aa' bb := ⟨hs, hst.trans htb⟩
  have hsub : ∀ {r}, r ∈ Ioo aa' bb → r ∈ Ioo aa bb := fun hr => ⟨haa.trans_lt hr.1, hr.2⟩
  have hrep := h.rep hK hM
  -- small steps
  have small : ∀ᶠ et : ℝ in 𝓝[>] 0, 0 < et ∧ t + et * h0 < bb := by
    refine (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds ?_)
    have : Tendsto (fun et : ℝ => t + et * h0) (𝓝 0) (𝓝 (t + 0 * h0)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at this
    exact this.eventually (gt_mem_nhds htb)
  let QQ : ℝ → ℝ → E3 → VV := fun et r x => et⁻¹ • (vv (r + et * h0) (x + et • y0) - vv r x)
  have eqn : ∀ᶠ et : ℝ in 𝓝[>] 0, QQ et t x = ht (t - s) (QQ et s) x
      + pot (fun z r x => et⁻¹ • (KK z (vv (r + et * h0) (x + et • y0)) (vv (r + et * h0) (x + et • y0))
        - KK z (vv r x) (vv r x))) (t - s) t x := by
    filter_upwards [small] with et het
    have r1 := ((hrep.shift_time (hh := et * h0) (by have := het.1; positivity)).shift_space
      (et • y0)).sub (hrep.mono le_rfl (by have := het.1; have : 0 ≤ et * h0 := by positivity
                                           linarith))
    have e1 := r1.eq s t (haa.trans_lt hs) hst (by linarith [het.2]) x
    simp only [QQ]
    rw [e1, smul_add]
    congr 1
    · simp only [ht]; rw [← integral_smul]; congr 1; funext z; rw [smul_comm]
    · simp only [pot]; rw [← integral_smul]; congr 1; funext z; rw [smul_comm]
  have bQ : ∀ {r et : ℝ}, r ∈ Ioo aa' bb → 0 < et → r + et * h0 < bb → ∀ x, ‖QQ et r x‖ ≤ LL := by
    intro r et hr het hb x
    simp only [QQ]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg het.le, inv_mul_le_iff₀ het]
    exact (lip r hr et het hb x).trans (le_of_eq (by ring))
  -- the two limits
  have lim1 : Tendsto (fun et => ht (t - s) (QQ et s) x) (𝓝[>] 0) (𝓝 (ht (t - s) (Ad s) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => gs z * LL) ?_ ?_
      (integrable_gs.mul_const LL) (Eventually.of_forall fun z => ?_)
    · filter_upwards [small] with et het
      have hb : s + et * h0 < bb := by linarith [het.2]
      have c1 := (h.slice (tt := s + et * h0) ⟨by
        have := het.1; have : 0 ≤ et * h0 := by positivity
        linarith [haa.trans_lt hs], hb⟩).cont
      have c2 := (h.slice (hsub hsm)).cont
      have : Continuous fun z : E3 => gs z • QQ et s (x - √(t - s) • z) := by
        refine continuous_gs.smul (continuous_const.smul ?_)
        exact (c1.comp (by fun_prop : Continuous fun z : E3 => x - √(t - s) • z + et • y0)).sub
          (c2.comp (by fun_prop))
      exact this.aestronglyMeasurable
    · filter_upwards [small] with et het
      refine Eventually.of_forall fun z => ?_
      rw [norm_smul, Real.norm_of_nonneg (gs_pos z).le]
      exact mul_le_mul_of_nonneg_left (bQ hsm het.1 (by linarith [het.2]) _) (gs_pos z).le
    · exact tendsto_const_nhds.smul (lim s hsm _)
  have lim2 : Tendsto (fun et => pot (fun z r x => et⁻¹ • (KK z (vv (r + et * h0) (x + et • y0))
        (vv (r + et * h0) (x + et • y0)) - KK z (vv r x) (vv r x))) (t - s) t x) (𝓝[>] 0)
      (𝓝 (pot (fun z r x => KK z (Ad r x) (vv r x) + KK z (vv r x) (Ad r x)) (t - s) t x)) := by
    have hin : ∀ {pp : ℝ × E3}, pp ∈ Ioo (0 : ℝ) (t - s) ×ˢ (univ : Set E3) →
        t - pp.1 ∈ Ioo aa' bb ∧ t - pp.1 < t := fun hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.1.1]⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun pp => (√pp.1)⁻¹ * (kk pp.2 * (2 * MM * LL))) ?_ ?_
      (integrableOn_weight (by linarith) (hK.int.mul_const _)) ?_
    · filter_upwards [small] with et het
      refine StronglyMeasurable.aestronglyMeasurable ?_
      refine (by fun_prop : Measurable fun pp : ℝ × E3 => (√pp.1)⁻¹).stronglyMeasurable.smul
        (StronglyMeasurable.const_smul (StronglyMeasurable.sub ?_ ?_) _)
      · have := h.sm.comp_measurable (g := fun pp : ℝ × E3 =>
          (t - pp.1 + et * h0, x - √pp.1 • pp.2 + et • y0)) (by fun_prop)
        exact hK.sm measurable_snd this this
      · have := h.sm.comp_measurable (g := fun pp : ℝ × E3 => (t - pp.1, x - √pp.1 • pp.2))
          (by fun_prop)
        exact hK.sm measurable_snd this this
    · filter_upwards [small] with et het
      refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun pp hp => ?_
      obtain ⟨hr, hrt⟩ := hin hp
      set r := t - pp.1
      set y := x - √pp.1 • pp.2
      have hb : r + et * h0 < bb := by linarith [het.2]
      have p0 : 0 ≤ et * h0 := by have := het.1; positivity
      have hr2 : r + et * h0 ∈ Ioo aa bb := ⟨by linarith [(hsub hr).1], hb⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
        Real.norm_of_nonneg het.1.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ het.1]
      have k0 := hK.nonneg pp.2
      have k1 : 0 ≤ LL * et := mul_nonneg hL het.1.le
      have l1 := lip r hr et het.1 hb y
      rw [quad_sub]
      refine (norm_add_le _ _).trans ?_
      have b1 := bil_le' (hK.le pp.2) (vv (r + et * h0) (y + et • y0) - vv r y)
        (vv (r + et * h0) (y + et • y0))
      have b2 := bil_le' (hK.le pp.2) (vv r y) (vv (r + et * h0) (y + et • y0) - vv r y)
      have c1 : kk pp.2 * ‖vv (r + et * h0) (y + et • y0) - vv r y‖
          * ‖vv (r + et * h0) (y + et • y0)‖ ≤ kk pp.2 * (LL * et) * MM := by
        have := h.le _ hr2 (y + et • y0)
        gcongr
      have c2 : kk pp.2 * ‖vv r y‖ * ‖vv (r + et * h0) (y + et • y0) - vv r y‖
          ≤ kk pp.2 * MM * (LL * et) := by
        have := h.le _ (hsub hr) y
        gcongr
      nlinarith
    · refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun pp hp => ?_
      obtain ⟨hr, hrt⟩ := hin hp
      set r := t - pp.1
      set y := x - √pp.1 • pp.2
      refine tendsto_const_nhds.smul ?_
      have q1 := lim r hr y
      have q2 : Tendsto (fun et : ℝ => vv (r + et * h0) (y + et • y0)) (𝓝[>] 0) (𝓝 (vv r y)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have z0 : Tendsto (fun et : ℝ => LL * et) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun et : ℝ => LL * et) (𝓝 0) (𝓝 (LL * 0)) :=
            tendsto_const_nhds.mul tendsto_id
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z0
        filter_upwards [small] with et het
        exact lip r hr et het.1 (by linarith [het.2]) y
      have q3 : Tendsto (fun et : ℝ => KK pp.2 (QQ et r y) (vv (r + et * h0) (y + et • y0))
          + KK pp.2 (vv r y) (QQ et r y)) (𝓝[>] 0)
          (𝓝 (KK pp.2 (Ad r y) (vv r y) + KK pp.2 (vv r y) (Ad r y))) :=
        (((KK pp.2).isBoundedBilinearMap.continuous.tendsto (Ad r y, vv r y)).comp
          (q1.prodMk_nhds q2)).add (((KK pp.2 (vv r y)).continuous.tendsto _).comp q1)
      refine q3.congr fun et => ?_
      simp only [QQ]
      rw [quad_sub, smul_add, map_smul, map_smul, smul_apply]
  exact tendsto_nhds_unique (lim t ⟨hs.trans hst, htb⟩ x)
    ((lim1.add lim2).congr' (eqn.mono fun et h => h.symm))

/-! ### The extended kernel -/

section Ext
variable (PP : Type) [NormedAddCommGroup PP] [NormedSpace ℝ PP]

/-- The bilinear map of the system for `(v, Dv)`:
`((u, A), (w, B)) ↦ (K(u, w), e ↦ K(A e, w) + K(u, B e))`. -/
noncomputable def extK (BB : Bil VV) : Bil (VV × (PP →L[ℝ] VV)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun p q : VV × (PP →L[ℝ] VV) =>
      ((BB p.1 q.1, (BB.flip q.1).comp p.2 + (BB p.1).comp q.2) : VV × (PP →L[ℝ] VV)))
      (fun p p' q => by
        refine Prod.ext (by simp) (ContinuousLinearMap.ext fun e => ?_)
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply]
        abel)
      (fun c p q => by
        refine Prod.ext (by simp) (ContinuousLinearMap.ext fun e => ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_add])
      (fun p q q' => by
        refine Prod.ext (by simp) (ContinuousLinearMap.ext fun e => ?_)
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply]
        abel)
      (fun c p q => by
        refine Prod.ext (by simp) (ContinuousLinearMap.ext fun e => ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_add]))
    (2 * ‖BB‖) (fun p q => by
      have n1 := norm_fst_le p
      have n2 := norm_snd_le p
      have n3 := norm_fst_le q
      have n4 := norm_snd_le q
      have b0 := BB.opNorm_nonneg
      rw [LinearMap.mk₂_apply, Prod.norm_def, max_le_iff]
      constructor
      · refine (bil_le BB p.1 q.1).trans ?_
        have : ‖BB‖ * ‖p.1‖ * ‖q.1‖ ≤ ‖BB‖ * ‖p‖ * ‖q‖ := by gcongr
        have : 0 ≤ ‖BB‖ * ‖p‖ * ‖q‖ := by positivity
        linarith
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
        refine (norm_add_le _ _).trans ?_
        have c1 := bil_le BB (p.2 e) q.1
        have c2 := bil_le BB p.1 (q.2 e)
        have d1 : ‖BB‖ * ‖p.2 e‖ * ‖q.1‖ ≤ ‖BB‖ * (‖p‖ * ‖e‖) * ‖q‖ := by
          have := (p.2.le_opNorm e).trans (mul_le_mul_of_nonneg_right n2 (norm_nonneg e))
          gcongr
        have d2 : ‖BB‖ * ‖p.1‖ * ‖q.2 e‖ ≤ ‖BB‖ * ‖p‖ * (‖q‖ * ‖e‖) := by
          have := (q.2.le_opNorm e).trans (mul_le_mul_of_nonneg_right n4 (norm_nonneg e))
          gcongr
        linarith)

variable {PP}

theorem extK_fst (BB : Bil VV) (p q : VV × (PP →L[ℝ] VV)) : (extK PP BB p q).1 = BB p.1 q.1 := rfl

theorem extK_snd (BB : Bil VV) (p q : VV × (PP →L[ℝ] VV)) (e : PP) :
    (extK PP BB p q).2 e = BB (p.2 e) q.1 + BB p.1 (q.2 e) := rfl

theorem norm_extK_le (BB : Bil VV) : ‖extK PP BB‖ ≤ 2 * ‖BB‖ :=
  LinearMap.mkContinuous₂_norm_le _ (mul_nonneg (by norm_num) BB.opNorm_nonneg) _

/-- A function with values in linear maps on a finite-dimensional space is measurable if all its
values are. -/
theorem sm_clm [FiniteDimensional ℝ PP] {Al : Type} [MeasurableSpace Al] {TT : Al → PP →L[ℝ] VV}
    (h : ∀ e, StronglyMeasurable fun a => TT a e) : StronglyMeasurable TT := by
  let bs := Module.finBasis ℝ PP
  have e : TT = fun a => ∑ i, ContinuousLinearMap.smulRightL ℝ PP VV
      (LinearMap.toContinuousLinearMap (bs.coord i)) (TT a (bs i)) := by
    funext a
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    calc TT a x = TT a (∑ i, bs.repr x i • bs i) := by rw [bs.sum_repr]
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_stronglyMeasurable (h (bs i))

theorem Ker.ext [FiniteDimensional ℝ PP] (hK : Ker KK kk) :
    Ker (fun z => extK PP (KK z)) fun z => 2 * kk z where
  sm hg hu hw := by
    have u1 := hu.fst
    have w1 := hw.fst
    refine StronglyMeasurable.prodMk (hK.sm hg u1 w1) (sm_clm fun e => ?_)
    have u2 : StronglyMeasurable fun a => (_ : PP →L[ℝ] VV) e :=
      (ContinuousLinearMap.apply ℝ VV e).continuous.comp_stronglyMeasurable hu.snd
    have w2 : StronglyMeasurable fun a => (_ : PP →L[ℝ] VV) e :=
      (ContinuousLinearMap.apply ℝ VV e).continuous.comp_stronglyMeasurable hw.snd
    exact (hK.sm hg u2 w1).add (hK.sm hg u1 w2)
  int := hK.int.const_mul 2
  meas := hK.meas.const_mul 2
  le z := (norm_extK_le _).trans (by have := hK.le z; linarith)

end Ext

end NoFeller.Ray
