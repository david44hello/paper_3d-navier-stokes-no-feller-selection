-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Quad

@[expose] public section

/-!
# The quadratic term is continuous in the radius
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε : ℝ}

/-! ### Products of a convergent bounded factor and a convergent factor -/

/-- An element of the source space is close to one that is bounded, also with the weight `√s`. -/
theorem exists_trunc (G : Src ν) {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℝ, 0 ≤ k ∧ ∃ G' : Src ν, ‖G - G'‖ ≤ δ ∧
    ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖G' x‖ ≤ k := by
  have mG : Measurable G := (Lp.stronglyMeasurable G).measurable
  set A : ℕ → Set Pt := fun n => {x | √x.2.2 ≤ n ∧ ‖G x‖ ≤ n} with hA
  have ms : Measurable fun x : Pt => √x.2.2 := by fun_prop
  have mA : ∀ n, MeasurableSet (A n) := fun n => by
    have h1 : MeasurableSet {x : Pt | √x.2.2 ≤ n} := measurableSet_le ms measurable_const
    have h2 : MeasurableSet {x : Pt | ‖G x‖ ≤ n} := measurableSet_le mG.norm measurable_const
    exact h1.inter h2
  have fin : ∫⁻ x, ‖G x‖ₑ ^ (11 / 4 : ℝ) ∂chartMeasure ν ≠ ⊤ := by
    have h := (Lp.memLp G)
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top pX_ne_zero pX_ne_top h.aestronglyMeasurable).1 h
    rw [pX_toReal] at h2
    exact h2.ne
  have t : Tendsto (fun n => ∫⁻ x, (A n)ᶜ.indicator (fun x => ‖G x‖ₑ ^ (11 / 4 : ℝ)) x ∂chartMeasure ν) atTop
      (𝓝 (∫⁻ _, 0 ∂chartMeasure ν)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => ‖G x‖ₑ ^ (11 / 4 : ℝ))
      (fun n => (mG.enorm.pow_const _).indicator (mA n).compl) (fun n => Eventually.of_forall fun x => ?_) fin
      (Eventually.of_forall fun x => ?_)
    · exact indicator_le_self _ _ _
    · obtain ⟨n, hn⟩ := exists_nat_ge (max (√x.2.2) ‖G x‖)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      have h1 : max (√x.2.2) ‖G x‖ ≤ m := hn.trans (by exact_mod_cast hm)
      rw [indicator_of_notMem]
      exact fun h => h ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  rw [lintegral_zero] at t
  have t2 := ((ENNReal.continuous_rpow_const (y := (1 / (11 / 4) : ℝ))).tendsto 0).comp t
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at t2
  obtain ⟨n, hn⟩ := (t2.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal δ by simpa using hδ)).exists
  have m' : MemLp ((A n).indicator G) pX (chartMeasure ν) := (Lp.memLp G).indicator (mA n).nullMeasurableSet
  refine ⟨n * n, by positivity, m'.toLp _, ?_, ?_⟩
  · have e : ‖G - m'.toLp _‖ₑ = (∫⁻ x, (A n)ᶜ.indicator (fun x => ‖G x‖ₑ ^ (11 / 4 : ℝ)) x ∂chartMeasure ν)
        ^ (1 / (11 / 4) : ℝ) := by
      rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal pX_ne_zero pX_ne_top (Lp.aestronglyMeasurable _),
        pX_toReal]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub G (m'.toLp _), m'.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      by_cases hx : x ∈ A n
      · rw [indicator_of_mem hx, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num),
          indicator_of_notMem (show x ∉ (A n)ᶜ from fun h => h hx)]
      · rw [indicator_of_notMem hx, sub_zero, indicator_of_mem (show x ∈ (A n)ᶜ from hx)]
    have h3 : ‖G - m'.toLp _‖ₑ ≤ ENNReal.ofReal δ := e.trans_le hn.le
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [toReal_enorm, ENNReal.toReal_ofReal hδ.le] at this
  · filter_upwards [m'.coeFn_toLp] with x h2
    rw [h2]
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact mul_le_mul hx.1 hx.2 (norm_nonneg _) (Nat.cast_nonneg n)
    · rw [indicator_of_notMem hx, norm_zero, mul_zero]; positivity

/-- The weighted component as a bounded function. -/
theorem comp_bm {A : ℝ} {u : Src ν} (h : ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖u x‖ ≤ A) (j : Fin 2) :
    Bm ν A fun x => √x.2.2 * u x j := by
  refine ⟨?_, ?_⟩
  · have m2 : AEStronglyMeasurable (fun x => u x j) (chartMeasure ν) :=
      (EuclideanSpace.proj j : V2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    exact (by fun_prop : Measurable fun x : Pt => √x.2.2).aestronglyMeasurable.mul m2
  · filter_upwards [h] with x hx
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (abs_coord _ j) (Real.sqrt_nonneg _)).trans hx

theorem prod_tendsto {ι : Type*} {l : Filter ι} {u : ι → Src ν} {u₀ : Src ν} {G : ι → Src ν} {G₀ : Src ν} {A : ℝ}
    (hA : 0 ≤ A) (hu : Tendsto u l (𝓝 u₀)) (hG : Tendsto G l (𝓝 G₀))
    (h : ∀ᶠ i in l, ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖u i x‖ ≤ A) (h₀ : ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖u₀ x‖ ≤ A)
    (j : Fin 2) : Tendsto (fun i => sm ν (fun x => √x.2.2 * u i x j) (G i)) l
      (𝓝 (sm ν (fun x => √x.2.2 * u₀ x j) G₀)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun r hr => ?_)
  obtain ⟨k, hk, G', h1, h2⟩ := exists_trunc G₀ (show 0 < r / (4 * (2 * A + 1)) by positivity)
  have t : Tendsto (fun i => A * ‖G i - G₀‖ + k * ‖u i - u₀‖) l (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hG).const_mul A).add ((tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul k)
  filter_upwards [h, t.eventually_lt_const (half_pos hr)] with i hi ht
  have b := comp_bm hi j
  have b₀ := comp_bm h₀ j
  set H := sm ν fun x => √x.2.2 * u i x j with hH
  set H₀ := sm ν fun x => √x.2.2 * u₀ x j with hH₀
  have p1 : ‖H (G i) - H G₀‖ ≤ A * ‖G i - G₀‖ := by rw [← map_sub]; exact b.norm_le hA _
  have p2 : ‖H G₀ - H G'‖ ≤ A * ‖G₀ - G'‖ := by rw [← map_sub]; exact b.norm_le hA _
  have p3 : ‖H₀ G₀ - H₀ G'‖ ≤ A * ‖G₀ - G'‖ := by rw [← map_sub]; exact b₀.norm_le hA _
  have p4 : ‖H G' - H₀ G'‖ ≤ k * ‖u i - u₀‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (H G') (H₀ G'), b.coe G', b₀.coe G', Lp.coeFn_sub (u i) u₀, h2] with x a1 a2 a3 a4 a5
    rw [a1, Pi.sub_apply, a2, a3, a4, Pi.sub_apply, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have a6 : |u i x j - u₀ x j| ≤ ‖u i x - u₀ x‖ := abs_coord (u i x - u₀ x) j
    calc _ ≤ √x.2.2 * ‖u i x - u₀ x‖ * ‖G' x‖ := by gcongr
      _ = √x.2.2 * ‖G' x‖ * ‖u i x - u₀ x‖ := by ring
      _ ≤ _ := by gcongr
  have p5 : 2 * (A * ‖G₀ - G'‖) ≤ r / 4 := by
    calc 2 * (A * ‖G₀ - G'‖) ≤ 2 * (A * (r / (4 * (2 * A + 1)))) := by gcongr
      _ = r / 4 * (2 * A / (2 * A + 1)) := by field_simp
      _ ≤ r / 4 := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have e : H (G i) - H₀ G₀ = (H (G i) - H G₀) + (H G₀ - H G') + (H G' - H₀ G') - (H₀ G₀ - H₀ G') := by abel
  rw [dist_zero_right, norm_norm, e]
  have n1 := norm_sub_le ((H (G i) - H G₀) + (H G₀ - H G') + (H G' - H₀ G')) (H₀ G₀ - H₀ G')
  have n2 := norm_add_le ((H (G i) - H G₀) + (H G₀ - H G')) (H G' - H₀ G')
  have n3 := norm_add_le (H (G i) - H G₀) (H G₀ - H G')
  linarith

/-- Norm convergence of operators and convergence of the arguments. -/
theorem clm_tendsto {ι : Type*} {l : Filter ι} {L : ι → Src ν →L[ℝ] Src ν} {L₀ : Src ν →L[ℝ] Src ν} {G : ι → Src ν}
    {G₀ : Src ν} (h : Tendsto L l (𝓝 L₀)) (hG : Tendsto G l (𝓝 G₀)) : Tendsto (fun i => L i (G i)) l (𝓝 (L₀ G₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L₀, G₀)).comp (h.prodMk_nhds hG)

/-! ### The parts of the quadratic term -/

variable {φ : Fin 2 → Pt → ℝ} {b B S : ℝ}

theorem vel_op_cont (hφ : InB ν b φ) (l j : Fin 2) :
    Continuous fun e => sm ν fun x => √x.2.2 * vel e (φ l) j x := by
  refine mulOp_poly one_pos (M := fun e => diag fun x => √x.2.2 * vel e (φ l) j x) (fun i i' x hx => ?_) fun e he => ?_
  · by_cases h : i = i'
    · simp only [diag, h, if_true]
      exact (((li_vel (hφ.sm l) j).pn hx).mono (by norm_num)).cmul _
    · simp only [diag, h, if_false]; exact Pn.const 0
  · exact Bm.memLp (A := b) ⟨aesm_of_continuousOn (cont_sqrt.mul ((hφ.sm l).vel e j).continuousOn) ν, by
      filter_upwards [ae_ages ν] with x hx using hφ.sup e he.1.le he.2 l j x hx⟩

theorem rad_src_cont (hφ : InB ν b φ) (l : Fin 2) :
    Continuous fun e => srcOf ν fun i x => √x.2.2 * radial e (vel e (φ l) i) x :=
  (srcOf_poly one_pos (f := fun e i x => √x.2.2 * radial e (vel e (φ l) i) x)
    (fun i _ hx => (((li_vel (hφ.sm l) i).radial hx).mono (by norm_num)).cmul _)
    fun e he => (hφ.rad e he.1.le he.2 l).1).2

theorem ax_src_cont (hφ : InB ν b φ) (l : Fin 2) :
    Continuous fun e => srcOf ν fun i x => √x.2.2 * pd 1 (vel e (φ l) i) x :=
  (srcOf_poly one_pos (f := fun e i x => √x.2.2 * pd 1 (vel e (φ l) i) x)
    (fun i _ hx => ((((li_vel (hφ.sm l) i).pd 1).pn hx).mono (by norm_num)).cmul _)
    fun e he => (hφ.ax e he.1.le he.2 l).1).2

theorem vv_split {T : Response ν} (hφ : InB ν b φ) (hT : TB T B S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hb : 0 ≤ b) (hS : 0 ≤ S) (z : Src ν × V2) (j : Fin 2) (G : Src ν) :
    sm ν (vv ε φ T z j) G = z.2 0 • sm ν (fun x => √x.2.2 * vel ε (φ 0) j x) G
      + z.2 1 • sm ν (fun x => √x.2.2 * vel ε (φ 1) j x) G + sm ν (fun x => √x.2.2 * T.val z.1 x j) G := by
  have bl : ∀ l, Bm ν b fun x => √x.2.2 * vel ε (φ l) j x := fun l =>
    ⟨aesm_of_continuousOn (cont_sqrt.mul ((hφ.sm l).vel ε j).continuousOn) ν, by
      filter_upwards [ae_ages ν] with x hx using hφ.sup ε h0 h1 l j x hx⟩
  set K0 := sm ν fun x => √x.2.2 * vel ε (φ 0) j x with hK0
  set K1 := sm ν fun x => √x.2.2 * vel ε (φ 1) j x with hK1
  set K2 := sm ν fun x => √x.2.2 * T.val z.1 x j with hK2
  refine Lp.ext ?_
  filter_upwards [(vv_bm hφ hT hb hS h0 h1 z j).coe G, (bl 0).coe G, (bl 1).coe G, (comp_bm (hT.sup z.1) j).coe G,
    Lp.coeFn_add (z.2 0 • K0 G + z.2 1 • K1 G) (K2 G), Lp.coeFn_add (z.2 0 • K0 G) (z.2 1 • K1 G),
    Lp.coeFn_smul (z.2 0) (K0 G), Lp.coeFn_smul (z.2 1) (K1 G)] with x a1 a2 a3 a4 a5 a6 a7 a8
  rw [a1, a5, Pi.add_apply, a6, Pi.add_apply, a7, a8, Pi.smul_apply, Pi.smul_apply, a2, a3, a4, smul_smul, smul_smul,
    ← add_smul, ← add_smul]
  congr 1
  simp only [vv, corrVal, Fin.sum_univ_two]
  ring

/-- **The quadratic term is continuous in the radius**, for a fixed argument. -/
theorem BQ_tendsto {E : FreeResponse} (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) {ε₀ : ℝ} (h₀ : ε₀ ≤ 1)
    (ha : ∀ e ∈ Ioc 0 ε₀, e ∈ adm ν) (hφ : InB ν b φ) (hb : 0 ≤ b) {S : ℝ} (hS : 0 ≤ S)
    (hT : ∀ e ∈ Ioc 0 ε₀, TB (E.T ν e) B (S * e ^ (-(8 / 11) : ℝ))) (z : Src ν × V2) (hε : ε ∈ Ioc 0 ε₀) :
    Tendsto (fun e => BQ e φ (E.T ν e) z z) (𝓝[Ioc 0 ε₀] ε) (𝓝 (BQ ε φ (E.T ν ε) z z)) := by
  have hs : ∀ e ∈ Ioc 0 ε₀, 0 ≤ S * e ^ (-(8 / 11) : ℝ) := fun e he =>
    mul_nonneg hS (Real.rpow_nonneg he.1.le _)
  have hn : Tendsto (fun e => (e, z.1)) (𝓝[Ioc 0 ε₀] ε) (near ε z.1) :=
    (tendsto_id.mono_right (nhdsWithin_mono _ ha)).prodMk tendsto_const_nhds
  have c : ∀ {Y : Type} [TopologicalSpace Y] {f : ℝ → Y}, Continuous f → Tendsto f (𝓝[Ioc 0 ε₀] ε) (𝓝 (f ε)) :=
    fun h => (h.tendsto ε).mono_left nhdsWithin_le_nhds
  have tv := (val_tendsto H hν hν1 (ha ε hε) z.1).comp hn
  have tr := (rad_tendsto H hν hν1 (ha ε hε) z.1).comp hn
  have ta := (ax_tendsto H hν hν1 (ha ε hε) z.1).comp hn
  have gR : Tendsto (fun e => GR e φ (E.T ν e) z) (𝓝[Ioc 0 ε₀] ε) (𝓝 (GR ε φ (E.T ν ε) z)) := by
    simp only [GR, Fin.sum_univ_two]
    exact ((c ((rad_src_cont hφ 0).const_smul (z.2 0))).add (c ((rad_src_cont hφ 1).const_smul (z.2 1)))).add tr
  have gA : Tendsto (fun e => GA e φ (E.T ν e) z) (𝓝[Ioc 0 ε₀] ε) (𝓝 (GA ε φ (E.T ν ε) z)) := by
    simp only [GA, Fin.sum_univ_two]
    exact ((c ((ax_src_cont hφ 0).const_smul (z.2 0))).add (c ((ax_src_cont hφ 1).const_smul (z.2 1)))).add ta
  -- a common bound for the weighted velocity
  set A := S * (ε / 2) ^ (-(8 / 11) : ℝ) * ‖z.1‖ with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hS (Real.rpow_nonneg (by linarith [hε.1]) _)) (norm_nonneg _)
  have up : ∀ e ∈ Ioc 0 ε₀, ε / 2 ≤ e → ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖(E.T ν e).val z.1 x‖ ≤ A := fun e he h2 => by
    filter_upwards [(hT e he).sup z.1] with x hx
    refine hx.trans ?_
    have : e ^ (-(8 / 11) : ℝ) ≤ (ε / 2) ^ (-(8 / 11) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hε.1]) h2 (by norm_num)
    rw [hA]; gcongr
  have ev : ∀ᶠ e in 𝓝[Ioc 0 ε₀] ε, ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖(E.T ν e).val z.1 x‖ ≤ A := by
    filter_upwards [self_mem_nhdsWithin, (eventually_ge_nhds (show ε / 2 < ε by linarith [hε.1])).filter_mono nhdsWithin_le_nhds]
      with e he h2 using up e he h2
  have part : ∀ (j : Fin 2) (G : ℝ → Src ν) (G₀ : Src ν), Tendsto G (𝓝[Ioc 0 ε₀] ε) (𝓝 G₀) →
      Tendsto (fun e => sm ν (vv e φ (E.T ν e) z j) (G e)) (𝓝[Ioc 0 ε₀] ε) (𝓝 (sm ν (vv ε φ (E.T ν ε) z j) G₀)) := by
    intro j G G₀ hG
    have p := prod_tendsto hA0 tv hG ev (up ε hε (by linarith [hε.1])) j
    have q := fun l => (clm_tendsto (c (vel_op_cont hφ l j)) hG).const_smul (z.2 l)
    rw [vv_split hφ (hT ε hε) hε.1.le (hε.2.trans h₀) hb (hs ε hε) z j G₀]
    refine (((q 0).add (q 1)).add p).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (vv_split hφ (hT e he) he.1.le (he.2.trans h₀) hb (hs e he) z j (G e)).symm
  exact (part 0 _ _ gR).add (part 1 _ _ gA)

end NoFeller.RayC
