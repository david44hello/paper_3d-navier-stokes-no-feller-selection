-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Shift

@[expose] public section

/-!
# The free response in the chart depends continuously on the lifting radius
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε : ℝ} {E : FreeResponse}

/-- The admissible inverse radii at viscosity `ν`: the period is at most one. -/
def adm (ν : ℝ) : Set ℝ := {ε | 0 < ε ∧ 2 * ε * cell ν ≤ 1}

theorem derv_congr {P : ℝ} {i : Fin 3} {w w' g : ℝ → E3 → E3} (h : ∀ᵐ z ∂phase P, w z.1 z.2 = w' z.1 z.2)
    (hw : IsPhysDeriv P i w g) : IsPhysDeriv P i w' g := by
  intro φ hφ
  rw [hw φ hφ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with τ hτ
  refine integral_congr_ae ?_
  filter_upwards [hτ] with y hy
  exact congrArg (fun v => inner ℝ v (fderiv ℝ (φ τ) y (EuclideanSpace.single i 1))) hy

/-- **The lifts of the four maps of the free response**, with the weak derivatives in space. -/
theorem free_phys (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : ε ∈ adm ν) (F : Src ν) :
    ∃ g : Fin 3 → ℝ → E3 → E3, IsPhysResponse ν (period ν ε) (lift ν ε F) (lift ν ε ((E.T ν ε).val F)) ∧
      (∀ i, IsPhysDeriv (period ν ε) i (lift ν ε ((E.T ν ε).val F)) (g i)) ∧
      (∀ i, MemLp (Function.uncurry (g i)) pX (phase (period ν ε))) ∧
      (∀ᵐ z ∂phase (period ν ε), g 2 z.1 z.2 = lift ν ε ((E.T ν ε).ax F) z.1 z.2) ∧
      ∀ᵐ z ∂phase (period ν ε), z.2 0 • g 0 z.1 z.2 + z.2 1 • g 1 z.1 z.2
        = cylRad z.2 • lift ν ε ((E.T ν ε).rad F) z.1 z.2 := by
  obtain ⟨h0, h1⟩ := hε
  have hP := period_pos hν h0
  have hP1 : period ν ε ≤ 1 := h1
  obtain ⟨K, -, S⟩ := solve_phys H hν hν1
  obtain ⟨w, g, a1, a2, mw, mg, -⟩ := S _ hP hP1 _ (lift_periodic hν h0 F) (memLp_lift hν h0 F)
  have fr := E.free ν ε hν hν1 h0 h1 F
  have r1 : IsPhysResponse ν (period ν ε) (lift ν ε F) (lift ν ε ((E.T ν ε).val F)) :=
    ⟨lift_periodic hν h0 _, fr.div_free, fr.equation⟩
  have e := H.unique ν _ hν hν1 hP hP1 _ _ _ (lift_periodic hν h0 F) (memLp_lift hν h0 F) mw
    (memLp_lift hν h0 ((E.T ν ε).val F)) a1 r1
  have d : ∀ i, IsPhysDeriv (period ν ε) i (lift ν ε ((E.T ν ε).val F)) (g i) := fun i => derv_congr e (a2 i)
  have gr := E.graph ν ε hν hν1 h0.le h1 F
  exact ⟨g, r1, d, mg, graph_ax hν h0 gr (d 2) (locInt (mg 2)), graph_rad hν h0 gr d fun i => locInt (mg i)⟩

/-- The same on the phase circle. -/
theorem free_rel (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : ε ∈ adm ν) (F : Src ν) :
    ∃ G : Fin 3 → XX, Rel ν (period ν ε)⁻¹ (nl ν ε F) (nl ν ε ((E.T ν ε).val F)) G ∧
      G 2 = nl ν ε ((E.T ν ε).ax F) ∧
      ∀ᵐ c : Cir, c.2 0 • G 0 c + c.2 1 • G 1 c = cylRad c.2 • nl ν ε ((E.T ν ε).rad F) c := by
  obtain ⟨g, r, d, m, e1, e2⟩ := free_phys H hν hν1 hε F
  have h0 := hε.1
  have hP := period_pos hν h0
  refine ⟨fun i => toC (period ν ε) (g i), rel_of_phys hP (nl_cir hν h0 F) (nl_cir hν h0 _)
    (fun i => toC_cir hP (m i)) r d, ?_, ?_⟩
  · refine Lp.ext ?_
    filter_upwards [toC_coe hP (m 2), nl_coe hν h0 ((E.T ν ε).ax F), ae_bck hP e1] with c h1 h2 h3
    rw [h1, h2, h3]
  · filter_upwards [toC_coe hP (m 0), toC_coe hP (m 1), nl_coe hν h0 ((E.T ν ε).rad F), ae_bck hP e2]
      with c h1 h2 h3 h4
    rw [h1, h2, h3]
    exact h4

theorem ae_axis' : ∀ᵐ c : Cir, cylRad c.2 ≠ 0 := ae_bck one_pos (ae_axis 1)

theorem abs_le_cylRad (y : E3) : |y 0| ≤ cylRad y ∧ |y 1| ≤ cylRad y :=
  ⟨Real.abs_le_sqrt (by linarith [sq_nonneg (y 1)]), Real.abs_le_sqrt (by linarith [sq_nonneg (y 0)])⟩

/-- The radial derivative is controlled by the horizontal derivatives. -/
theorem rad_le {G0 G1 G0' G1' R R' : XX}
    (h : ∀ᵐ c : Cir, c.2 0 • G0 c + c.2 1 • G1 c = cylRad c.2 • R c)
    (h' : ∀ᵐ c : Cir, c.2 0 • G0' c + c.2 1 • G1' c = cylRad c.2 • R' c) :
    ‖R' - R‖ ≤ ‖G0' - G0‖ + ‖G1' - G1‖ := by
  have hp : (1 : ℝ≥0∞) ≤ pX := Fact.out
  have key : ∀ᵐ c : Cir, ‖(R' - R : XX) c‖ ≤ ‖(G0' - G0 : XX) c‖ + ‖(G1' - G1 : XX) c‖ := by
    filter_upwards [h, h', ae_axis', Lp.coeFn_sub R' R, Lp.coeFn_sub G0' G0, Lp.coeFn_sub G1' G1]
      with c a a' hc s1 s2 s3
    have hρ : 0 < cylRad c.2 := (cylRad_nonneg _).lt_of_ne' hc
    obtain ⟨b0, b1⟩ := abs_le_cylRad c.2
    have e : cylRad c.2 • (R' - R : XX) c = c.2 0 • (G0' - G0 : XX) c + c.2 1 • (G1' - G1 : XX) c := by
      rw [s1, s2, s3, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, smul_sub, ← a, ← a', smul_sub, smul_sub]
      abel
    have n := congrArg norm e
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at n
    have n2 : cylRad c.2 * ‖(R' - R : XX) c‖
        ≤ cylRad c.2 * (‖(G0' - G0 : XX) c‖ + ‖(G1' - G1 : XX) c‖) := by
      rw [n, mul_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    exact le_of_mul_le_mul_left n2 hρ
  have l : eLpNorm (R' - R : XX) pX volume
      ≤ eLpNorm (G0' - G0 : XX) pX volume + eLpNorm (G1' - G1 : XX) pX volume := by
    have a0 := (Lp.aestronglyMeasurable (G0' - G0)).norm
    have a1 := (Lp.aestronglyMeasurable (G1' - G1)).norm
    calc eLpNorm (R' - R : XX) pX volume
        ≤ eLpNorm ((fun c => ‖(G0' - G0 : XX) c‖) + fun c => ‖(G1' - G1 : XX) c‖) pX volume :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) key
      _ ≤ _ := (eLpNorm_add_le hp).trans (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), eLpNorm_norm _ (Lp.aestronglyMeasurable _)])
  have t := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, Lp.eLpNorm_ne_top _⟩) l
  rwa [ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def] at t

/-- The filter of admissible inverse radii near `ε` and of sources near `F`. -/
noncomputable def near (ε : ℝ) (F : Src ν) : Filter (ℝ × Src ν) := 𝓝[adm ν] ε ×ˢ 𝓝 F

theorem near_fst (F : Src ν) : Tendsto Prod.fst (near ε F) (𝓝 ε) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem near_adm (F : Src ν) : ∀ᶠ p in near ε F, p.1 ∈ adm ν :=
  tendsto_fst.eventually self_mem_nhdsWithin

theorem continuousAt_nn (hε : 0 < ε) : ContinuousAt nn ε := by
  unfold nn
  exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hε.ne')).rpow_const (Or.inr (by norm_num))

theorem nl_joint (hν : 0 < ν) (hε : ε ∈ adm ν) (F : Src ν) :
    Tendsto (fun p : ℝ × Src ν => nl ν p.1 p.2) (near ε F) (𝓝 (nl ν ε F)) := by
  have a : Tendsto (fun p : ℝ × Src ν => nl ν p.1 F) (near ε F) (𝓝 (nl ν ε F)) :=
    (nl_tendsto hν hε.1 F).comp (near_fst F)
  have b : Tendsto (fun p : ℝ × Src ν => nn p.1 * ‖p.2 - F‖) (near ε F) (𝓝 0) := by
    have b1 : Tendsto (fun p : ℝ × Src ν => ‖p.2 - F‖) (near ε F) (𝓝 0) := by
      have : Tendsto (fun q : Src ν => ‖q - F‖) (𝓝 F) (𝓝 0) := by
        have := ((continuous_id.sub continuous_const).norm : Continuous fun q : Src ν => ‖q - F‖).tendsto F
        simpa using this
      exact this.comp tendsto_snd
    simpa using ((continuousAt_nn hε.1).tendsto.comp (near_fst F)).mul b1
  have c : Tendsto (fun p : ℝ × Src ν => nl ν p.1 p.2 - nl ν p.1 F) (near ε F) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ b
    filter_upwards [near_adm F] with p hp
    rw [← nl_sub hν hp.1, norm_nl hν hp.1]
  simpa using c.add a

/-- Convergence of the lifts gives convergence in the chart. -/
theorem tendsto_of_nl (hν : 0 < ν) (hε : ε ∈ adm ν) (F : Src ν) {b : ℝ × Src ν → Src ν} {b₀ : Src ν}
    (h : Tendsto (fun p => nl ν p.1 (b p)) (near ε F) (𝓝 (nl ν ε b₀))) : Tendsto b (near ε F) (𝓝 b₀) := by
  have h1 : Tendsto (fun p : ℝ × Src ν => nl ν p.1 b₀) (near ε F) (𝓝 (nl ν ε b₀)) :=
    (nl_tendsto hν hε.1 b₀).comp (near_fst F)
  have h2 : Tendsto (fun p => (nn p.1)⁻¹ * ‖nl ν p.1 (b p) - nl ν p.1 b₀‖) (near ε F) (𝓝 0) := by
    have := (((continuousAt_nn hε.1).inv₀ (nn_pos hε.1).ne').tendsto.comp (near_fst F)).mul (h.sub h1).norm
    simpa using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h2.congr' ?_)
  filter_upwards [near_adm F] with p hp
  rw [← nl_sub hν hp.1, norm_nl hν hp.1, inv_mul_cancel_left₀ (nn_pos hp.1).ne']

/-- All estimates at once, for admissible radii near `1/ε` and sources near `F`. -/
theorem free_near (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : ε ∈ adm ν) (F : Src ν) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in near ε F,
      ‖nl ν p.1 ((E.T ν p.1).val p.2) - nl ν ε ((E.T ν ε).val F)‖ ≤ r ∧
      ‖nl ν p.1 ((E.T ν p.1).ax p.2) - nl ν ε ((E.T ν ε).ax F)‖ ≤ r ∧
      ‖nl ν p.1 ((E.T ν p.1).rad p.2) - nl ν ε ((E.T ν ε).rad F)‖ ≤ 2 * r ∧
      ∀ᵐ c : Cir, ‖nl ν p.1 ((E.T ν p.1).val p.2) c - nl ν ε ((E.T ν ε).val F) c‖ ≤ r := by
  obtain ⟨G, R, a, b⟩ := free_rel H hν hν1 hε F
  obtain ⟨δ, hδ, D⟩ := resp_continuous H hν hν1 (period_pos hν hε.1) hε.2 R hr
  have p1 : ∀ᶠ p in near ε F, |period ν p.1 - period ν ε| < δ := by
    have c : Continuous fun e : ℝ => |period ν e - period ν ε| := by unfold period; fun_prop
    have := (c.tendsto ε).comp (near_fst F)
    exact this.eventually_lt_const (by simpa using hδ)
  have p2 : ∀ᶠ p in near ε F, ‖nl ν p.1 p.2 - nl ν ε F‖ < δ := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 (nl_joint hν hε F))
    exact this.eventually_lt_const hδ
  filter_upwards [near_adm F, p1, p2] with p h0 h1 h2
  obtain ⟨G', R', a', b'⟩ := free_rel H hν hν1 h0 p.2
  obtain ⟨c1, c2, c3⟩ := D _ (period_pos hν h0.1) h0.2 h1 _ _ _ R' h2
  refine ⟨c1, ?_, ?_, c3⟩
  · rw [← a, ← a']; exact c2 2
  · exact (rad_le b b').trans (by linarith [c2 0, c2 1])

variable (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : ε ∈ adm ν) (F : Src ν)
include H hν hν1 hε

/-- **Module C2**: the response, jointly continuous in the radius and in the source. -/
theorem val_tendsto : Tendsto (fun p : ℝ × Src ν => (E.T ν p.1).val p.2) (near ε F) (𝓝 ((E.T ν ε).val F)) := by
  refine tendsto_of_nl hν hε F (tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun r hr => ?_))
  filter_upwards [free_near H hν hν1 hε F (half_pos hr)] with p h
  rw [dist_zero_right, norm_norm]
  linarith [h.1]

/-- The axial derivative of the response. -/
theorem ax_tendsto : Tendsto (fun p : ℝ × Src ν => (E.T ν p.1).ax p.2) (near ε F) (𝓝 ((E.T ν ε).ax F)) := by
  refine tendsto_of_nl hν hε F (tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun r hr => ?_))
  filter_upwards [free_near H hν hν1 hε F (half_pos hr)] with p h
  rw [dist_zero_right, norm_norm]
  linarith [h.2.1]

/-- The radial derivative of the response. -/
theorem rad_tendsto : Tendsto (fun p : ℝ × Src ν => (E.T ν p.1).rad p.2) (near ε F) (𝓝 ((E.T ν ε).rad F)) := by
  refine tendsto_of_nl hν hε F (tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun r hr => ?_))
  filter_upwards [free_near H hν hν1 hε F (half_pos (half_pos hr))] with p h
  rw [dist_zero_right, norm_norm]
  linarith [h.2.2.1]

/-- **Uniform convergence** of the lifted response with normalized phase. -/
theorem lift_val_uniform {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ ε' ∈ adm ν, |ε' - ε| < δ → ∀ F' : Src ν, ‖F' - F‖ < δ →
    ∀ᵐ z ∂phase 1, ‖lift ν ε' ((E.T ν ε').val F') (period ν ε' * z.1) z.2
      - lift ν ε ((E.T ν ε).val F) (period ν ε * z.1) z.2‖ ≤ r := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.1 (free_near H hν hν1 hε F hr)
  obtain ⟨δ₁, h1, h1'⟩ := Metric.mem_nhdsWithin_iff.1 hs
  obtain ⟨δ₂, h2, h2'⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun ε' h0 he F' hF => ?_⟩
  have h3 := hst (show (ε', F') ∈ s ×ˢ t from
    ⟨h1' ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact he.trans_le (min_le_left _ _), h0⟩,
      h2' (by rw [Metric.mem_ball, dist_eq_norm]; exact hF.trans_le (min_le_right _ _))⟩)
  have a1 := mp_pro.quasiMeasurePreserving.ae h3.2.2.2
  have a2 := mp_pro.quasiMeasurePreserving.ae (nl_coe hν h0.1 ((E.T ν ε').val F'))
  have a3 := mp_pro.quasiMeasurePreserving.ae (nl_coe hν hε.1 ((E.T ν ε).val F))
  filter_upwards [a1, a2, a3, ae_ioc 1] with z b1 b2 b3 hz
  have k : ∀ e : ℝ, bck (period ν e) (pro z) = (period ν e * z.1, z.2) := fun e => by
    show (rep (z.1 : UnitAddCircle) * period ν e, z.2) = _
    rw [rep_coe hz, mul_comm]
  rw [b2, b3, k, k] at b1
  exact b1

end NoFeller.RayC
