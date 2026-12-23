-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Scale

@[expose] public section

/-!
# The response of the free equation depends continuously on the period
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν P : ℝ} {E : FreeResponse}

/-! ### Physical fields as elements of the space on the circle -/

open Classical in
/-- A field on one period as an element of the space on the circle (`0` if it is not in `L^p`). -/
noncomputable def toC (P : ℝ) (w : ℝ → E3 → E3) : XX :=
  if h : MemLp (fun c => w (bck P c).1 (bck P c).2) pX volume then h.toLp _ else 0

theorem memLp_bck (hP : 0 < P) {w : ℝ → E3 → E3} (h : MemLp (Function.uncurry w) pX (phase P)) :
    MemLp (fun c => w (bck P c).1 (bck P c).2) pX volume := by
  show eLpNorm _ _ _ < ⊤
  rw [← physNorm_bck hP h.aestronglyMeasurable, physNorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem toC_coe (hP : 0 < P) {w : ℝ → E3 → E3} (h : MemLp (Function.uncurry w) pX (phase P)) :
    ∀ᵐ c : Cir, toC P w c = w (bck P c).1 (bck P c).2 := by
  rw [toC, dif_pos (memLp_bck hP h)]
  exact MemLp.coeFn_toLp _

theorem toC_cir (hP : 0 < P) {w : ℝ → E3 → E3} (h : MemLp (Function.uncurry w) pX (phase P)) :
    ∀ᵐ z ∂phase P, w z.1 z.2 = toC P w (cir P z) := by
  filter_upwards [ae_cir hP (toC_coe hP h), ae_ioc P] with z hz hz'
  rw [hz, bck_cir hP hz']

theorem enorm_toC (hP : 0 < P) {w : ℝ → E3 → E3} (h : MemLp (Function.uncurry w) pX (phase P)) :
    ‖toC P w‖ₑ = physNorm P w := by
  rw [physNorm_bck hP h.aestronglyMeasurable, Lp.enorm_def]
  exact eLpNorm_congr_ae (toC_coe hP h)

theorem memLp_of_physNorm (hP : 0 < P) {w : ℝ → E3 → E3} (h : physNorm P w < ⊤) :
    MemLp (Function.uncurry w) pX (phase P) := by
  show eLpNorm _ _ _ < ⊤
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  unfold phase at hc
  rw [physNorm, hc, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)] at h
  exact lt_irrefl _ h

theorem toC_phy (hP : 0 < P) (u : XX) : toC P (phy P u) = u := by
  refine Lp.ext ?_
  filter_upwards [toC_coe hP (memLp_phy hP u)] with c hc
  rw [hc]
  exact congrArg u (cir_bck hP c)

/-! ### Existence, uniqueness and bounds -/

theorem real_of_enorm {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] {a : A} {b : B} {K : ℝ}
    (h : ‖a‖ₑ ≤ ENNReal.ofReal K * ‖b‖ₑ) : ‖a‖ ≤ max K 0 * ‖b‖ := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) h
  rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal'] at this

/-- The solution of the free equation, with all bounds, in physical form. -/
theorem solve_phys (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ P, 0 < P → P ≤ 1 →
    ∀ f : ℝ → E3 → E3, (∀ τ, f (τ + P) = f τ) → MemLp (Function.uncurry f) pX (phase P) →
    ∃ (w : ℝ → E3 → E3) (g : Fin 3 → ℝ → E3 → E3), IsPhysResponse ν P f w ∧ (∀ i, IsPhysDeriv P i w (g i)) ∧
      MemLp (Function.uncurry w) pX (phase P) ∧ (∀ i, MemLp (Function.uncurry (g i)) pX (phase P)) ∧
      ‖toC P w‖ ≤ K * ‖toC P f‖ ∧ (∀ i, ‖toC P (g i)‖ ≤ K * ‖toC P f‖) ∧
      ∀ᵐ c : Cir, ‖toC P w c‖ ≤ K * ‖toC P f‖ := by
  obtain ⟨C, N, h⟩ := H.solve
  refine ⟨max (C * ν⁻¹ ^ N) 0, le_max_right _ _, fun P hP hP1 f hf hm => ?_⟩
  obtain ⟨w, g, g₂, a1, a2, -, b1, b2, -, b3⟩ := h ν P hν hν1 hP hP1 f hf hm
  have fin : ENNReal.ofReal (C * ν⁻¹ ^ N) * physNorm P f < ⊤ := by
    rw [← enorm_toC hP hm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  have mw := memLp_of_physNorm hP (b1.trans_lt fin)
  have mg := fun i => memLp_of_physNorm hP ((b2 i).trans_lt fin)
  rw [← enorm_toC hP hm] at b1 b2 b3
  refine ⟨w, g, a1, a2, mw, mg, real_of_enorm ((enorm_toC hP mw).trans_le b1),
    fun i => real_of_enorm ((enorm_toC hP (mg i)).trans_le (b2 i)), ?_⟩
  filter_upwards [toC_coe hP mw, ae_bck hP b3] with c h1 h2
  rw [h1]
  exact real_of_enorm h2

theorem rel_unique (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) (hP : 0 < P) (hP1 : P ≤ 1) {F W W' : XX}
    {G G' : Fin 3 → XX} (h : Rel ν P⁻¹ F W G) (h' : Rel ν P⁻¹ F W' G') : W = W' ∧ G = G' := by
  have e : W = W' := by
    have u := H.unique ν P hν hν1 hP hP1 _ _ _ (phy_periodic hP F) (memLp_phy hP F) (memLp_phy hP W)
      (memLp_phy hP W') (phys_of_rel hP h) (phys_of_rel hP h')
    refine Lp.ext ?_
    filter_upwards [ae_bck hP u] with c hc
    have h1 : ∀ v : XX, phy P v (bck P c).1 (bck P c).2 = v c := fun v => congrArg v (cir_bck hP c)
    rw [h1, h1] at hc
    exact hc
  subst e
  refine ⟨rfl, funext fun i => ?_⟩
  have z : ∀ᵐ z ∂phase 1, phy 1 (G i - G' i) z.1 z.2 = 0 := by
    refine ae_zero_of_tests one_pos (A := Function.uncurry (phy 1 (G i - G' i))) (locInt (memLp_phy one_pos _))
      fun Φ hΦ => ?_
    have t := hΦ.test
    have p1 := pair_iter (A := phy 1 (G i - G' i)) (locInt (memLp_phy one_pos _)) one_pos hΦ.nice
    have p2 := iter_pair one_pos (u := G i - G' i) (w := phy 1 (G i - G' i)) (Eventually.of_forall fun z => rfl)
      (tame_of_test t) (χ' := Φ) fun τ y => by rw [div_one]
    rw [p2, pair_sub (tame_of_test t), h.der i Φ t, h'.der i Φ t, sub_self, mul_zero] at p1
    exact p1.symm
  have z' : G i - G' i = 0 := by
    refine Lp.ext ?_
    filter_upwards [ae_bck one_pos z, Lp.coeFn_zero E3 pX (volume : Measure Cir)] with c hc h0
    rw [h0, Pi.zero_apply, ← hc]
    exact (congrArg _ (cir_bck one_pos c)).symm
  exact sub_eq_zero.1 z'

/-- **Uniform bounds** for everything that satisfies the relation. -/
theorem rel_bound (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ P, 0 < P → P ≤ 1 →
    ∀ (F W : XX) (G : Fin 3 → XX), Rel ν P⁻¹ F W G →
      ‖W‖ ≤ K * ‖F‖ ∧ (∀ i, ‖G i‖ ≤ K * ‖F‖) ∧ ∀ᵐ c : Cir, ‖W c‖ ≤ K * ‖F‖ := by
  obtain ⟨K, hK, h⟩ := solve_phys H hν hν1
  refine ⟨K, hK, fun P hP hP1 F W G hR => ?_⟩
  obtain ⟨w, g, a1, a2, mw, mg, b1, b2, b3⟩ := h P hP hP1 _ (phy_periodic hP F) (memLp_phy hP F)
  have hR' : Rel ν P⁻¹ F (toC P w) fun i => toC P (g i) :=
    rel_of_phys hP (Eventually.of_forall fun z => rfl) (toC_cir hP mw) (fun i => toC_cir hP (mg i)) a1 a2
  obtain ⟨e1, e2⟩ := rel_unique H hν hν1 hP hP1 hR hR'
  rw [toC_phy hP] at b1 b2 b3
  rw [e1, e2]
  exact ⟨b1, b2, b3⟩

/-! ### Continuity in the period -/

/-- **Module C1.** The solution, its derivatives, and the uniform norm depend continuously on the period and on
the source. -/
theorem resp_continuous (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) (hP : 0 < P) (hP1 : P ≤ 1) {F W : XX}
    {G : Fin 3 → XX} (h : Rel ν P⁻¹ F W G) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ P', 0 < P' → P' ≤ 1 → |P' - P| < δ →
    ∀ (F' W' : XX) (G' : Fin 3 → XX), Rel ν P'⁻¹ F' W' G' → ‖F' - F‖ < δ →
      ‖W' - W‖ ≤ r ∧ (∀ i, ‖G' i - G i‖ ≤ r) ∧ ∀ᵐ c : Cir, ‖W' c - W c‖ ≤ r := by
  obtain ⟨K, hK, B⟩ := rel_bound H hν hν1
  have hK1 : 0 < K + 1 := by linarith
  set η := r / (4 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  -- the average
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ ‖F - avg s F‖ < η := by
    have t := (Metric.tendsto_nhds.1 (avg_tendsto F) η hη0)
    have t' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ ‖F - avg s F‖ < η := by
      filter_upwards [self_mem_nhdsWithin, t.filter_mono nhdsWithin_le_nhds] with s h1 h2
      exact ⟨h1, by rw [← dist_eq_norm, dist_comm]; exact h2⟩
    exact t'.exists
  set V : XX := s⁻¹ • (TT s W - W) with hV
  -- the periods
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ P' : ℝ, |P' - P| < δ → |P'⁻¹ - P⁻¹| * ‖V‖ < η := by
    have c : ContinuousAt (fun P' : ℝ => |P'⁻¹ - P⁻¹| * ‖V‖) P :=
      ((continuousAt_inv₀ hP.ne').sub continuousAt_const).abs.mul continuousAt_const
    have h0 : (fun P' : ℝ => |P'⁻¹ - P⁻¹| * ‖V‖) P < η := by simpa using hη0
    obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.1 (c.eventually_lt continuousAt_const h0)
    exact ⟨δ, hδ, fun P' h1 => hh (by rwa [Real.dist_eq])⟩
  refine ⟨min δ η, lt_min hδ hη0, fun P' hP' hP1' hd F' W' G' h' hF => ?_⟩
  have R1 := h'.sub (h.change hs0 P'⁻¹)
  have R2 := h.sub (h.avg s)
  obtain ⟨a1, a2, a3⟩ := B P' hP' hP1' _ _ _ R1
  obtain ⟨b1, b2, b3⟩ := B P hP hP1 _ _ _ R2
  have s1 : ‖F' - (avg s F + (P'⁻¹ - P⁻¹) • V)‖ ≤ 3 * η := by
    have e : F' - (avg s F + (P'⁻¹ - P⁻¹) • V) = (F' - F) + (F - avg s F) - (P'⁻¹ - P⁻¹) • V := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have n1 := norm_add_le (F' - F) (F - avg s F)
    have n2 : ‖(P'⁻¹ - P⁻¹) • V‖ < η := by
      rw [norm_smul, Real.norm_eq_abs]; exact hδ' P' (hd.trans_le (min_le_left _ _))
    linarith [hF.trans_le (min_le_right δ η)]
  have fin : K * (3 * η) + K * η ≤ r := by
    have : K * (3 * η) + K * η = r * (K / (K + 1)) := by rw [hη]; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right hr.le ((div_le_one hK1).2 (by linarith))
  have k1 : K * ‖F' - (avg s F + (P'⁻¹ - P⁻¹) • V)‖ ≤ K * (3 * η) := by gcongr
  have k2 : K * ‖F - avg s F‖ ≤ K * η := by gcongr
  refine ⟨?_, fun i => ?_, ?_⟩
  · have e : W' - W = (W' - avg s W) - (W - avg s W) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  · have e : G' i - G i = (G' i - avg s (G i)) - (G i - avg s (G i)) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [a2 i, b2 i])
  · filter_upwards [a3, b3, Lp.coeFn_sub W' (avg s W), Lp.coeFn_sub W (avg s W)] with c h1 h2 h3 h4
    rw [h3, Pi.sub_apply] at h1
    rw [h4, Pi.sub_apply] at h2
    have e : W' c - W c = (W' c - avg s W c) - (W c - avg s W c) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)

end NoFeller.RayC
