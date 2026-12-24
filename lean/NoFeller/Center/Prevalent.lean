-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Center.Shift
public import NoFeller.Local.Interface

@[expose] public section

/-!
# The centered data are prevalent
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Sobolev norms of translates -/

theorem Dom.enorm_tr (D : Dom) (y : E3) (v : D.L2) : ‖D.tr y v‖ₑ = ‖v‖ₑ := by
  rw [← ofReal_norm_eq_enorm, (D.tr y).norm_map, ofReal_norm_eq_enorm]

theorem Dom.sobSq_tr (D : Dom) (s : ℝ) (y : E3) (u : D.L2) : D.sobSq s (D.tr y u) = D.sobSq s u := by
  unfold Dom.sobSq
  rw [D.enorm_tr, D.sobSemi_eq', D.sobSemi_eq']
  congr 1
  refine lintegral_congr fun z => ?_
  have e : D.tr z (D.tr y u) - D.tr y u = D.tr y (D.tr z u - u) := by
    rw [map_sub, D.tr_tr, D.tr_tr, add_comm]
  rw [e, D.enorm_tr]

/-- Translation is continuous in `H^s`. -/
theorem Dom.tendsto_sobSq_tr (D : Dom) (s : ℝ) (u : D.L2) (hu : D.sobSq s u < ⊤) {z : ℕ → E3}
    (hz : Tendsto z atTop (𝓝 0)) : Tendsto (fun n => D.sobSq s (D.tr (z n) u - u)) atTop (𝓝 0) := by
  have small : ∀ w : D.L2, Tendsto (fun n => ‖D.tr (z n) w - w‖ₑ ^ 2) atTop (𝓝 0) := fun w => by
    have h1 : Tendsto (fun n => D.tr (z n) w - w) atTop (𝓝 (w - w)) :=
      ((D.tendsto_tr_zero w).comp hz).sub_const w
    have h2 := ENNReal.Tendsto.pow (n := 2) h1.enorm
    simpa using h2
  have comm : ∀ n y, D.tr y (D.tr (z n) u - u) - (D.tr (z n) u - u)
      = D.tr (z n) (D.tr y u - u) - (D.tr y u - u) := fun n y => by
    rw [map_sub, map_sub, D.tr_tr, D.tr_tr, add_comm y]; abel
  have fin : ∫⁻ y in Metric.ball (0 : E3) 1, sobWeight s y * ‖D.tr y u - u‖ₑ ^ 2 ≠ ⊤ := by
    rw [← D.sobSemi_eq']
    exact ((le_add_left le_rfl).trans_lt hu).ne
  have h2 : Tendsto (fun n => D.sobSemi s ⇑(D.tr (z n) u - u)) atTop (𝓝 0) := by
    simp only [D.sobSemi_eq']
    have h := tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Metric.ball (0 : E3) 1))
      (F := fun n y => sobWeight s y * ‖D.tr y (D.tr (z n) u - u) - (D.tr (z n) u - u)‖ₑ ^ 2)
      (f := fun _ => 0) (fun y => 4 * (sobWeight s y * ‖D.tr y u - u‖ₑ ^ 2))
      (fun n => D.measurable_tr_sub s _)
      (fun n => Eventually.of_forall fun y => by
        simp only [comm]
        have h4 : ‖D.tr (z n) (D.tr y u - u) - (D.tr y u - u)‖ₑ ≤ 2 * ‖D.tr y u - u‖ₑ := by
          refine (enorm_sub_le).trans ?_
          rw [D.enorm_tr, two_mul]
        calc _ ≤ sobWeight s y * (2 * ‖D.tr y u - u‖ₑ) ^ 2 := by gcongr
          _ = _ := by ring)
      (by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        exact ENNReal.mul_ne_top (by norm_num) fin)
      (Eventually.of_forall fun y => by
        simp only [comm]
        have h4 := ENNReal.Tendsto.const_mul (a := sobWeight s y) (small (D.tr y u - u))
          (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
        simpa using h4)
    simpa using h
  have h3 := (small u).add h2
  rw [add_zero] at h3
  exact h3

/-! ### The space `H^s` is a Borel set -/

theorem Dom.isClosed_sobSq_le (D : Dom) (s : ℝ) (c : ℝ≥0∞) : IsClosed {u : D.H | D.sobSq s u.1 ≤ c} := by
  refine IsSeqClosed.isClosed fun x u hx hu => ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact (le_top : D.sobSq s u.1 ≤ ⊤)
  have hu' : Tendsto (fun n => (x n).1) atTop (𝓝 u.1) := (continuous_subtype_val.tendsto u).comp hu
  have h1 : Tendsto (fun n => ‖(x n).1‖ₑ ^ 2) atTop (𝓝 (‖u.1‖ₑ ^ 2)) :=
    ENNReal.Tendsto.pow (n := 2) hu'.enorm
  have h2 : D.sobSemi s u.1 ≤ liminf (fun n => D.sobSemi s (x n).1) atTop := by
    simp only [D.sobSemi_eq']
    refine le_trans (lintegral_mono fun y => ?_) (lintegral_liminf_le fun n => D.measurable_tr_sub s (x n).1)
    have h3 : Tendsto (fun n => sobWeight s y * ‖D.tr y (x n).1 - (x n).1‖ₑ ^ 2) atTop
        (𝓝 (sobWeight s y * ‖D.tr y u.1 - u.1‖ₑ ^ 2)) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) ?_)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      exact ((((D.tr y).continuous.tendsto _).comp hu').sub hu').enorm
    exact h3.liminf_eq.ge
  change ‖u.1‖ₑ ^ 2 + D.sobSemi s u.1 ≤ c
  have bound : ∀ n, ‖(x n).1‖ₑ ^ 2 + D.sobSemi s (x n).1 ≤ c := hx
  have h4 : ‖u.1‖ₑ ^ 2 ≤ c := le_of_tendsto' h1 fun n => le_self_add.trans (bound n)
  have h5 : Tendsto (fun n => c - ‖(x n).1‖ₑ ^ 2) atTop (𝓝 (c - ‖u.1‖ₑ ^ 2)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl hc)
  have h6 : D.sobSemi s u.1 ≤ c - ‖u.1‖ₑ ^ 2 := by
    refine h2.trans ?_
    rw [← h5.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    exact ENNReal.le_sub_of_add_le_left (by finiteness) (bound n)
  calc _ ≤ ‖u.1‖ₑ ^ 2 + (c - ‖u.1‖ₑ ^ 2) := by gcongr
    _ = c := add_tsub_cancel_of_le h4

theorem Dom.mem_Hs_iff (D : Dom) (s : ℝ) (u : D.H) : u ∈ D.Hs s ↔ D.sobSq s u.1 < ⊤ := by
  change D.sobNorm s u < ⊤ ↔ _
  rw [← D.sobNorm_sq]
  exact (ENNReal.pow_lt_top_iff.trans (by simp)).symm

theorem Dom.measurableSet_Hs (D : Dom) (s : ℝ) : MeasurableSet (D.Hs s) := by
  have h : D.Hs s = ⋃ m : ℕ, {u : D.H | D.sobSq s u.1 ≤ m} := by
    ext u
    rw [D.mem_Hs_iff, mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h.ne
      exact ⟨m, hm.le⟩
    · rintro ⟨m, hm⟩
      exact lt_of_le_of_lt hm (ENNReal.natCast_lt_top m)
  rw [h]
  exact MeasurableSet.iUnion fun m => (D.isClosed_sobSq_le s m).measurableSet

/-! ### Periodic extension and null sets -/

theorem quasi_wrap3 : Measure.QuasiMeasurePreserving wrap3 (volume : Measure E3) (volume.restrict cube) := by
  refine ⟨measurable_wrap3, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply measurable_wrap3 hS]
  rw [Measure.restrict_apply hS] at h0
  refine measure_mono_null (t := ⋃ k : Fin 3 → ℤ, (fun x => x + latt k) ⁻¹' (S ∩ cube)) (fun x hx => ?_) ?_
  · obtain ⟨k, hk⟩ := wrap3_eq x
    refine mem_iUnion.2 ⟨k, ?_⟩
    change x + latt k ∈ S ∩ cube
    rw [← hk]; exact ⟨hx, wrap3_mem x⟩
  · refine measure_iUnion_null fun k => ?_
    rw [measure_preimage_add_right]; exact h0

/-- Properties that hold almost everywhere on the domain pass to the extended field. -/
theorem Dom.ext_ae_of_ae (D : Dom) {p : E3 → Prop} (h : ∀ᵐ x ∂D.vol, p x) :
    ∀ᵐ x ∂(volume : Measure E3), p (D.shift 0 x) := by
  have e : ∀ x : E3, wrap3 (x + 0) = wrap3 x := fun x => by rw [add_zero]
  cases D
  · filter_upwards [h] with x hx
    change p (x + 0); rwa [add_zero]
  · filter_upwards [MeasureTheory.Measure.QuasiMeasurePreserving.ae quasi_wrap3 h] with x hx
    change p (wrap3 (x + 0)); rwa [e]
  · filter_upwards [MeasureTheory.Measure.QuasiMeasurePreserving.ae quasi_wrap3 h] with x hx
    change p (wrap3 (x + 0)); rwa [e]

theorem Dom.ext_eq (D : Dom) {G : Type*} (f : E3 → G) (x : E3) : D.ext f x = f (D.shift 0 x) := by
  have := D.ext_add f x 0
  rwa [add_zero] at this

theorem Dom.ext_sub_ae (D : Dom) (u v : D.L2) :
    ∀ᵐ x ∂(volume : Measure E3), D.ext (u - v : D.L2) x = D.ext u x - D.ext v x := by
  filter_upwards [D.ext_ae_of_ae (Lp.coeFn_sub u v)] with x hx
  rw [D.ext_eq, D.ext_eq, D.ext_eq]; exact hx

theorem Dom.ext_tr_ae (D : Dom) (y : E3) (u : D.L2) :
    ∀ᵐ x ∂(volume : Measure E3), D.ext (D.tr y u) x = D.ext u (x + y) := by
  filter_upwards [D.ext_ae_of_ae (D.tr_shift y u)] with x hx
  rw [D.ext_eq, hx, D.shift_shift, zero_add, D.ext_add]

/-! ### The local square integral -/

theorem Dom.lintegral_ext_ball (D : Dom) : ∃ m : ℕ, ∀ u : D.L2,
    ∫⁻ x in Metric.ball (0 : E3) 1, ‖D.ext u x‖ₑ ^ 2 ≤ m * ‖u‖ₑ ^ 2 := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : E3) 1).elim_finite_subcover_image
    (b := univ) (c := fun x : E3 => Metric.ball x (1 / 2)) (fun x _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion₂.2 ⟨x, mem_univ x, Metric.mem_ball_self (by norm_num)⟩)
  obtain ⟨tf, ht⟩ := ht
  have := tf.fintype
  refine ⟨Fintype.card t, fun u => ?_⟩
  have loc : ∀ x : E3, ∫⁻ z in Metric.ball x (1 / 2), ‖D.ext u z‖ₑ ^ 2 ≤ ‖u‖ₑ ^ 2 := fun x => by
    have h1 := (Measure.measurePreserving_sub_left (volume : Measure E3) x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖D.ext u z‖ₑ ^ 2)
      (Metric.ball x (1 / 2))
    have e : (fun z => x - z) ⁻¹' Metric.ball x (1 / 2) = Metric.ball (0 : E3) (1 / 2) := by
      ext z; simp
    rw [← h1, e]; exact D.loc_le u x
  calc ∫⁻ x in Metric.ball (0 : E3) 1, ‖D.ext u x‖ₑ ^ 2
      ≤ ∫⁻ x in ⋃ i : t, Metric.ball (i : E3) (1 / 2), ‖D.ext u x‖ₑ ^ 2 := by
        refine lintegral_mono_set (Metric.ball_subset_closedBall.trans (ht.trans ?_))
        rw [biUnion_eq_iUnion]
    _ ≤ ∑' i : t, ∫⁻ x in Metric.ball (i : E3) (1 / 2), ‖D.ext u x‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ = ∑ i : t, ∫⁻ x in Metric.ball (i : E3) (1 / 2), ‖D.ext u x‖ₑ ^ 2 := tsum_fintype _
    _ ≤ ∑ _i : t, ‖u‖ₑ ^ 2 := Finset.sum_le_sum fun i _ => loc i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- The square integral of the extended field over a ball, in `[0, ∞]`. -/
noncomputable def Dom.cball (D : Dom) (r : ℝ) (u : D.L2) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : E3) r, ‖D.ext u x‖ₑ ^ 2

theorem Dom.integral_cball (D : Dom) {r : ℝ} (hr : r ≤ 1) (u : D.L2) :
    ∫ x in Metric.ball (0 : E3) r, ‖D.ext u x‖ ^ 2 = (D.cball r u).toReal ∧ D.cball r u < ⊤ := by
  obtain ⟨m, hm⟩ := D.lintegral_ext_ball
  have fin : D.cball r u < ⊤ := lt_of_le_of_lt
    ((lintegral_mono_set (Metric.ball_subset_ball hr)).trans (hm u)) (by finiteness)
  refine ⟨?_, fin⟩
  have ms : AEStronglyMeasurable (fun x => ‖D.ext u x‖ ^ 2)
      ((volume : Measure E3).restrict (Metric.ball 0 r)) :=
    ((D.measurable_ext u).norm.pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) ms]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

theorem Dom.centered_iff (D : Dom) (g : D.H) :
    D.Centered g ↔ ∃ k : ℕ, ∀ r, 0 < r → r < 1 → D.cball r g.1 ≤ ENNReal.ofReal (k * r ^ 3) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_ge C
    refine ⟨k, fun r h0 h1 => ?_⟩
    obtain ⟨e, fin⟩ := D.integral_cball h1.le g.1
    rw [ENNReal.le_ofReal_iff_toReal_le fin.ne (by positivity), ← e]
    exact (hC r h0 h1).trans (by gcongr)
  · rintro ⟨k, hk⟩
    refine ⟨k, fun r h0 h1 => ?_⟩
    obtain ⟨e, fin⟩ := D.integral_cball h1.le g.1
    rw [e, ← ENNReal.le_ofReal_iff_toReal_le fin.ne (by positivity)]
    exact hk r h0 h1

/-- The bound on a ball is a closed condition. -/
theorem Dom.cball_le_of_tendsto (D : Dom) {r : ℝ} (hr : r ≤ 1) {v : ℕ → D.L2} {w : D.L2}
    (h : Tendsto v atTop (𝓝 w)) {c : ℝ≥0∞} (hv : ∀ n, D.cball r (v n) ≤ c) : D.cball r w ≤ c := by
  obtain ⟨m, hm⟩ := D.lintegral_ext_ball
  -- along a subsequence the extended fields converge almost everywhere
  have h1 : TendstoInMeasure D.vol (fun n => ⇑(v n)) atTop w := tendstoInMeasure_of_tendsto_Lp h
  obtain ⟨φ, -, hφ⟩ := h1.exists_seq_tendsto_ae
  have h2 : ∀ᵐ x ∂(volume : Measure E3), Tendsto (fun n => D.ext (v (φ n)) x) atTop (𝓝 (D.ext w x)) := by
    filter_upwards [D.ext_ae_of_ae hφ] with x hx
    simpa only [D.ext_eq] using hx
  calc D.cball r w ≤ ∫⁻ x in Metric.ball (0 : E3) r, liminf (fun n => ‖D.ext (v (φ n)) x‖ₑ ^ 2) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae h2] with x hx
        exact (ENNReal.Tendsto.pow (n := 2) hx.enorm).liminf_eq.ge
    _ ≤ liminf (fun n => D.cball r (v (φ n))) atTop :=
        lintegral_liminf_le fun n => (D.measurable_ext _).enorm.pow_const 2
    _ ≤ c := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hv _)

/-! ### Almost every center is good -/

theorem Dom.ae_centered (D : Dom) (g : D.H) : ∀ᵐ y ∂(volume : Measure E3), D.Centered (D.trH y g) := by
  set f : E3 → ℝ := fun x => ‖D.ext g.1 x‖ ^ 2 with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have loc : LocallyIntegrable f volume := by
    intro x
    refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩
    refine ⟨((D.measurable_ext g.1).norm.pow 2).aestronglyMeasurable, ?_⟩
    have h1 := (Measure.measurePreserving_sub_left (volume : Measure E3) x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖D.ext g.1 z‖ₑ ^ 2)
      (Metric.ball x (1 / 2))
    have e : (fun z => x - z) ⁻¹' Metric.ball x (1 / 2) = Metric.ball (0 : E3) (1 / 2) := by
      ext z; simp
    rw [e] at h1
    have h2 : ∫⁻ z in Metric.ball x (1 / 2), ‖f z‖ₑ = D.loc g.1 x := by
      rw [Dom.loc, h1]
      refine lintegral_congr fun z => ?_
      rw [hf]; simp only [enorm_pow, enorm_norm]
    rw [HasFiniteIntegral, h2]
    exact (D.loc_le _ _).trans_lt (by finiteness)
  have shift_ball : ∀ (y : E3) (r : ℝ), D.cball r (D.tr y g.1) = ∫⁻ z in Metric.ball y r, ‖D.ext g.1 z‖ₑ ^ 2 := by
    intro y r
    have h1 : D.cball r (D.tr y g.1) = ∫⁻ x in Metric.ball (0 : E3) r, ‖D.ext g.1 (x + y)‖ₑ ^ 2 :=
      lintegral_congr_ae (by
        filter_upwards [ae_restrict_of_ae (D.ext_tr_ae y g.1)] with x hx
        rw [hx])
    have h2 := (measurePreserving_add_right (volume : Measure E3) y).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight y).measurableEmbedding (fun z => ‖D.ext g.1 z‖ₑ ^ 2) (Metric.ball y r)
    have e : (fun z => z + y) ⁻¹' Metric.ball y r = Metric.ball (0 : E3) r := by ext z; simp
    rw [h1, ← h2, e]
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure E3)) loc 1
  filter_upwards [hae] with y hy
  have htend : Tendsto (fun r : ℝ => ⨍ z in Metric.closedBall y r, f z) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
    refine hy (fun _ => y) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Metric.mem_closedBall, dist_self]; simp [hr.le]
  obtain ⟨r0, hr0, hr1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (htend.eventually (gt_mem_nhds (by linarith : f y < f y + 1)))
  have hr0 : 0 < r0 := hr0
  set v : ℝ := (volume : Measure E3).real (Metric.closedBall (0 : E3) 1) with hv
  have vol_r : ∀ r, 0 < r → (volume : Measure E3).real (Metric.closedBall y r) = r ^ 3 * v := fun r hr => by
    rw [Measure.addHaar_real_closedBall _ _ hr.le, hv, Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
    simp
  have int_ball : ∀ r, 0 < r → r < 1 → ∫ x in Metric.ball (0 : E3) r, ‖D.ext (D.trH y g).1 x‖ ^ 2
      = ∫ z in Metric.ball y r, f z := fun r h0 h1 => by
    obtain ⟨e, -⟩ := D.integral_cball h1.le (D.tr y g.1)
    change ∫ x in Metric.ball (0 : E3) r, ‖D.ext (D.tr y g.1) x‖ ^ 2 = _
    have ms : AEStronglyMeasurable f ((volume : Measure E3).restrict (Metric.ball y r)) :=
      ((D.measurable_ext g.1).norm.pow 2).aestronglyMeasurable
    rw [e, shift_ball, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => f0 x) ms]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [hf]; simp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  obtain ⟨m, hm⟩ := D.lintegral_ext_ball
  set B : ℝ := (D.cball 1 (D.tr y g.1)).toReal with hB
  have B0 : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨v * (f y + 1) + B / r0 ^ 3, fun r h0 h1 => ?_⟩
  have fy : 0 ≤ f y := f0 y
  have v0 : 0 ≤ v := measureReal_nonneg
  rcases lt_or_ge r r0 with hlt | hge
  · rw [int_ball r h0 h1]
    have h2 : ⨍ z in Metric.closedBall y r, f z < f y + 1 := hr1 ⟨h0, hlt⟩
    rw [setAverage_eq, smul_eq_mul, vol_r r h0] at h2
    have hint : IntegrableOn f (Metric.closedBall y r) :=
      loc.integrableOn_isCompact (isCompact_closedBall _ _)
    have h3 : ∫ z in Metric.ball y r, f z ≤ ∫ z in Metric.closedBall y r, f z :=
      setIntegral_mono_set hint (Eventually.of_forall f0) Metric.ball_subset_closedBall.eventuallyLE
    have vpos : 0 < v := by
      rw [hv]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne'
        (isCompact_closedBall _ _).measure_lt_top.ne
    have h4 : ∫ z in Metric.closedBall y r, f z ≤ r ^ 3 * v * (f y + 1) := by
      have := (inv_mul_lt_iff₀ (by positivity : 0 < r ^ 3 * v)).1 h2
      exact this.le
    have h5 : 0 ≤ B / r0 ^ 3 * r ^ 3 := by positivity
    nlinarith
  · have h2 : ∫ x in Metric.ball (0 : E3) r, ‖D.ext (D.trH y g).1 x‖ ^ 2 ≤ B := by
      obtain ⟨e, -⟩ := D.integral_cball h1.le (D.tr y g.1)
      obtain ⟨-, fin⟩ := D.integral_cball le_rfl (D.tr y g.1)
      change ∫ x in Metric.ball (0 : E3) r, ‖D.ext (D.tr y g.1) x‖ ^ 2 ≤ B
      rw [e]
      exact ENNReal.toReal_mono fin.ne (lintegral_mono_set (Metric.ball_subset_ball h1.le))
    have h3 : B ≤ B / r0 ^ 3 * r ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    have h4 : 0 ≤ v * (f y + 1) * r ^ 3 := by positivity
    linarith [add_mul (v * (f y + 1)) (B / r0 ^ 3) (r ^ 3)]

/-! ### The cube -/

theorem volume_cube : (volume : Measure E3) cube = 1 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (s := univ.pi fun _ => Ico (-(1 / 2) : ℝ) (1 / 2))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  have e : (fun x : E3 => WithLp.ofLp x) ⁻¹' (univ.pi fun _ => Ico (-(1 / 2) : ℝ) (1 / 2)) = cube := by
    ext x; simp [cube]
  rw [← e]
  refine h.trans ?_
  rw [volume_pi_pi]
  simp only [Real.volume_Ico]
  norm_num

theorem isCompact_closure_cube : IsCompact (closure cube) := by
  refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_
  have : ∀ i, ‖x i‖ ^ 2 ≤ 1 / 4 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]
  rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]

theorem Dom.continuous_trH_left (D : Dom) (u : D.H) : Continuous fun y => D.trH y u :=
  (D.continuous_tr u.1).subtype_mk _

/-! ### Prevalence -/

/-- The data that, seen from some center `y` in the unit cube, differ from `ψ` by a field with the
centered condition. -/
def centeredData (D : Dom) (s : ℝ) (ψ : D.H) : Set D.H :=
  {h | h ∈ D.Hs s ∧ ∃ y ∈ closure cube, D.Centered (D.trH y h - ψ)}

/-- The data with the centered condition at one constant form a closed set. -/
theorem isClosed_centered (D : Dom) (ψ : D.H) (k : ℕ) : IsClosed {h : D.H | ∃ y ∈ closure cube,
    ∀ r, 0 < r → r < 1 → D.cball r (D.trH y h - ψ).1 ≤ ENNReal.ofReal (k * r ^ 3)} := by
  refine IsSeqClosed.isClosed fun x h hx hlim => ?_
  choose y hy hb using hx
  obtain ⟨z, hz, φ, hφ, hyz⟩ := isCompact_closure_cube.tendsto_subseq hy
  refine ⟨z, hz, fun r h0 h1 => ?_⟩
  have lim : Tendsto (fun n => (D.trH (y (φ n)) (x (φ n)) - ψ).1) atTop (𝓝 (D.trH z h - ψ).1) := by
    refine (continuous_subtype_val.tendsto _).comp (Tendsto.sub_const ?_ ψ)
    have h2 : Tendsto (fun n => D.trH (y (φ n)) h) atTop (𝓝 (D.trH z h)) :=
      ((D.continuous_trH_left h).tendsto z).comp hyz
    have h3 : Tendsto (fun n => D.trH (y (φ n)) (x (φ n)) - D.trH (y (φ n)) h) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h4 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).comp hφ.tendsto_atTop
      refine h4.congr fun n => ?_
      rw [← D.trH_sub, D.norm_trH]; rfl
    have h5 := h3.add h2
    simpa only [sub_add_cancel, zero_add] using h5
  exact D.cball_le_of_tendsto h1.le lim fun n => hb (φ n) r h0 h1

theorem measurableSet_centeredData (D : Dom) (s : ℝ) (ψ : D.H) :
    MeasurableSet (centeredData D s ψ) := by
  have e : centeredData D s ψ = D.Hs s ∩ ⋃ k : ℕ, {h : D.H | ∃ y ∈ closure cube,
      ∀ r, 0 < r → r < 1 → D.cball r (D.trH y h - ψ).1 ≤ ENNReal.ofReal (k * r ^ 3)} := by
    ext h
    simp only [centeredData, mem_setOf_eq, mem_inter_iff, mem_iUnion, D.centered_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy, k, hk⟩; exact ⟨k, y, hy, hk⟩
    · rintro ⟨k, y, hy, hk⟩; exact ⟨y, hy, k, hk⟩
  rw [e]
  exact (D.measurableSet_Hs s).inter (MeasurableSet.iUnion fun k => (isClosed_centered D ψ k).measurableSet)

theorem centered_prevalent_aux (D : Dom) {s : ℝ} {ψ : D.H} (hψ : ψ ∈ D.Hs s) :
    D.Prevalent s (centeredData D s ψ) := by
  have cont : Continuous fun y : E3 => D.trH (-y) ψ := (D.continuous_trH_left ψ).comp continuous_neg
  have hψ' := (D.mem_Hs_iff s ψ).1 hψ
  have memHs : ∀ y, D.trH y ψ ∈ D.Hs s := fun y => by
    rw [D.mem_Hs_iff]; change D.sobSq s (D.tr y ψ.1) < ⊤
    rw [D.sobSq_tr]; exact hψ'
  have prob : IsProbabilityMeasure ((volume : Measure E3).restrict cube) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cube]⟩
  refine ⟨fun h hh => hh.1, measurableSet_centeredData D s ψ,
    ((volume : Measure E3).restrict cube).map (fun y => D.trH (-y) ψ),
    ⟨by rw [Measure.map_apply cont.measurable MeasurableSet.univ, preimage_univ]; exact measure_univ⟩,
    ⟨(fun y => D.trH (-y) ψ) '' closure cube, ⟨?_, ?_⟩, ?_⟩, fun g hg => ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact memHs _
  · intro x hx
    choose y hy hyx using hx
    obtain ⟨z, hz, φ, hφ, hyz⟩ := isCompact_closure_cube.tendsto_subseq hy
    refine ⟨_, ⟨z, hz, rfl⟩, φ, hφ, ?_⟩
    have h1 : Tendsto (fun n => z - y (φ n)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := z)).sub hyz
      rwa [sub_self] at this
    have h2 := D.tendsto_sobSq_tr s ψ.1 hψ' h1
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞)).comp h2
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
    refine h3.congr fun n => ?_
    rw [D.sobNorm_eq, ← hyx (φ n)]
    change D.sobSq s _ ^ (1 / 2 : ℝ) = D.sobSq s (D.tr (-y (φ n)) ψ.1 - D.tr (-z) ψ.1) ^ (1 / 2 : ℝ)
    rw [← D.sobSq_tr s (-z), map_sub, D.tr_tr, show -z + (z - y (φ n)) = -y (φ n) by abel]
  · have hK : IsCompact ((fun y => D.trH (-y) ψ) '' closure cube) := isCompact_closure_cube.image cont
    rw [Measure.map_apply cont.measurable hK.isClosed.measurableSet.compl]
    refine (ae_iff (p := fun y => D.trH (-y) ψ ∈ (fun y => D.trH (-y) ψ) '' closure cube)).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_cube] with y hy
    exact ⟨y, subset_closure hy, rfl⟩
  · have mT : MeasurableSet {φ : D.H | g + φ ∉ centeredData D s ψ} :=
      (measurableSet_centeredData D s ψ).compl.preimage (continuous_const.add continuous_id).measurable
    rw [Measure.map_apply cont.measurable mT]
    refine (ae_iff (p := fun y => g + D.trH (-y) ψ ∈ centeredData D s ψ)).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_cube, ae_restrict_of_ae (D.ae_centered g)] with y hy hc
    refine ⟨?_, y, subset_closure hy, ?_⟩
    · rw [D.mem_Hs_iff]
      refine (D.sobSq_add_le s g.1 (D.trH (-y) ψ).1).trans_lt ?_
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ((D.mem_Hs_iff s g).1 hg),
        ENNReal.mul_lt_top (by simp) ((D.mem_Hs_iff s _).1 (memHs _))⟩
    · rw [D.trH_add, D.trH_self_neg, add_sub_cancel_right]; exact hc

end NoFeller
