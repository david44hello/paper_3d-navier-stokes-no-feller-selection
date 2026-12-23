-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.LiftCont

@[expose] public section

/-!
# The free response in the chart is strongly continuous in `ε`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {nu : ℝ}

theorem WD.unscale {P : ℝ} (hP : 0 < P) {k : Fin 3} {ff gg : ℝ × E3 → ℝ}
    (h : WD 1 k (fun q => ff (scT P q)) (fun q => gg (scT P q))) (mf : MemLp ff pX (perMeas P))
    (mg : MemLp gg pX (perMeas P)) : WD P k ff gg := by
  have sc : ∀ {f1 : ℝ × E3 → ℝ}, MemLp f1 pX (perMeas P) → MemLp (fun q => f1 (scT P q)) pX (perMeas 1) := fun hm => by
    refine ((scT_emb hP).memLp_map_measure_iff).1 ?_
    rw [map_scT hP]; exact hm.smul_measure ENNReal.ofReal_ne_top
  rw [wd_iff hP mf mg]
  intro th ht
  have w := (wd_iff one_pos (sc mf) (sc mg)).1 h _ ht.scale
  simp only [dX_scT ht.smooth] at w
  rw [int_scT hP, int_scT hP, w]; ring

/-- The difference of the lifts of two families. -/
noncomputable def dlf (nu ep e0 : ℝ) (b1 b2 : Pt → V2) : ℝ≥0∞ := SN fun i q => ulf nu ep b1 i q - ulf nu e0 b2 i q

theorem dlf_le {ep e0 : ℝ} {b1 b2 : Pt → V2} {c : ℝ≥0∞}
    (h : ∀ j, nrm (fun q => ulf nu ep b1 j q - ulf nu e0 b2 j q) ≤ c) : dlf nu ep e0 b1 b2 ≤ 3 * c := by
  unfold dlf SN
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem SN_sub_comm (F1 F2 : Fin 3 → ℝ × E3 → ℝ) : SN (fun i q => F1 i q - F2 i q) = SN fun i q => F2 i q - F1 i q :=
  Finset.sum_congr rfl fun _ _ => eLpNorm_sub_comm _ _ _ _

/-- The norm in the chart is bounded by the norm of the lift. -/
theorem src_le_ulf (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ep, 0 < ep → ep < 2 * e0 →
    ∀ FF : Src nu, eLpNorm FF pX (chartMeasure nu) ≤ C * SN (ulf nu ep FF) := by
  set c1 : ℝ := (Real.pi / (2 * e0) ^ 2) ^ (4 / 11 : ℝ)
  have hc1 : 0 < c1 := by positivity
  refine ⟨ENNReal.ofReal c1⁻¹, ENNReal.ofReal_ne_top, fun ep hep hlt FF => ?_⟩
  have hP := period_pos hn hep
  have mF : Measurable FF := (Lp.stronglyMeasurable FF).measurable
  have h1 : physNorm (period nu ep) (lift nu ep FF) ≤ SN (ulf nu ep FF) := by
    rw [physNorm_eq hP (measurable_lift mF).aestronglyMeasurable]
    exact eLpNorm_toL fun i => (ulf_lp hn hep FF i).mem
  rw [physNorm_lift hn hep mF] at h1
  have h2 : ENNReal.ofReal c1 ≤ ENNReal.ofReal ((Real.pi / ep ^ 2) ^ (4 / 11 : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (pow_le_pow_left₀ hep.le hlt.le 2)
  calc eLpNorm FF pX (chartMeasure nu) = ENNReal.ofReal c1⁻¹ * (ENNReal.ofReal c1 * eLpNorm FF pX (chartMeasure nu)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc1.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c1⁻¹ * SN (ulf nu ep FF) := by
        gcongr
        exact (mul_le_mul_left h2 _).trans h1

theorem ulf_congr (hn : 0 < nu) {ep : ℝ} (he : 0 < ep) {b1 b2 : Pt → V2} (h : b1 =ᵐ[chartMeasure nu] b2) (i : Fin 3) :
    ulf nu ep b1 i =ᵐ[perMeas 1] ulf nu ep b2 i := by
  have := ae_scT (period_pos hn he) (lift_congr hn he h)
  filter_upwards [this] with q hq
  exact congrArg (fun v : E3 => v i) hq

theorem ulf_src_sub (hn : 0 < nu) {ep : ℝ} (he : 0 < ep) (F1 F2 : Src nu) (i : Fin 3) :
    ulf nu ep (F1 - F2 : Src nu) i =ᵐ[perMeas 1] fun q => ulf nu ep F1 i q - ulf nu ep F2 i q := by
  refine (ulf_congr hn he (Lp.coeFn_sub F1 F2) i).trans (Eventually.of_forall fun q => ?_)
  exact ulf_sub ep _ _ i q

theorem dlf_src (hn : 0 < nu) {ep : ℝ} (he : 0 < ep) (F1 F2 : Src nu) :
    SN (ulf nu ep (F1 - F2 : Src nu)) = dlf nu ep ep F1 F2 :=
  Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae (ulf_src_sub hn he F1 F2 i)

theorem dlf_tri (ep e1 e2 : ℝ) (b1 b2 b3 : Pt → V2) : dlf nu ep e2 b1 b3 ≤ dlf nu ep e1 b1 b2 + dlf nu e1 e2 b2 b3 :=
  SN_add_le _ _ _ fun i q => by ring

theorem dlf_comm (ep e0 : ℝ) (b1 b2 : Pt → V2) : dlf nu ep e0 b1 b2 = dlf nu e0 ep b2 b1 := SN_sub_comm _ _

/-- Convergence of the lifts from convergence in the chart. -/
theorem dlf_of_src (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) {S : Set ℝ} {ff : ℝ → Src nu} {f0 : Src nu}
    (h : Tendsto ff (𝓝[S] e0) (𝓝 f0)) : Tendsto (fun ep => dlf nu ep e0 (ff ep) f0) (𝓝[S] e0) (𝓝 0) := by
  set c0 := ENNReal.ofReal ((Real.pi / (e0 / 2) ^ 2) ^ (4 / 11 : ℝ))
  have t1 : Tendsto (fun ep => 3 * (c0 * ‖ff ep - f0‖ₑ)) (𝓝[S] e0) (𝓝 0) := by
    have a1 : Tendsto (fun ep => ‖ff ep - f0‖ₑ) (𝓝[S] e0) (𝓝 0) := by
      have := (h.sub_const f0).enorm
      simpa using this
    have a2 := ENNReal.Tendsto.const_mul (a := c0) a1 (Or.inr ENNReal.ofReal_ne_top)
    have a3 := ENNReal.Tendsto.const_mul (a := 3) a2 (Or.inr (by simp))
    simpa using a3
  have t2 : Tendsto (fun ep => dlf nu ep e0 f0 f0) (𝓝[S] e0) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ => lift_cont hn he f0 i
    simp only [Finset.sum_const_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show e0 / 2 < e0 by linarith))] with ep hep
  have he' : 0 < ep := by linarith
  refine (dlf_tri ep ep e0 _ f0 _).trans (add_le_add_left ?_ _)
  rw [← dlf_src hn he']
  have mD : Measurable (ff ep - f0 : Src nu) := (Lp.stronglyMeasurable _).measurable
  have hle : ENNReal.ofReal ((Real.pi / ep ^ 2) ^ (4 / 11 : ℝ)) ≤ c0 := by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (pow_le_pow_left₀ (by linarith) hep.le 2)
  have h3 : ∀ i, nrm (ulf nu ep (ff ep - f0 : Src nu) i) ≤ c0 * ‖ff ep - f0‖ₑ := fun i => by
    refine (ulf_nrm_le hn he' mD i).trans ?_
    rw [← Lp.enorm_def]
    gcongr
  calc SN (ulf nu ep (ff ep - f0 : Src nu)) ≤ ∑ _i : Fin 3, c0 * ‖ff ep - f0‖ₑ := Finset.sum_le_sum fun i _ => h3 i
    _ = 3 * (c0 * ‖ff ep - f0‖ₑ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- Convergence in the chart from convergence of the lifts. -/
theorem src_of_dlf (hn : 0 < nu) {e0 : ℝ} (he : 0 < e0) {S : Set ℝ} {ff : ℝ → Src nu} {f0 : Src nu}
    (h : Tendsto (fun ep => dlf nu ep e0 (ff ep) f0) (𝓝[S] e0) (𝓝 0)) : Tendsto ff (𝓝[S] e0) (𝓝 f0) := by
  obtain ⟨C, hC, bd⟩ := src_le_ulf hn he
  have t2 : Tendsto (fun ep => dlf nu e0 ep f0 f0) (𝓝[S] e0) (𝓝 0) := by
    simp only [dlf_comm (nu := nu) e0]
    exact dlf_of_src hn he tendsto_const_nhds
  have t3 := ENNReal.Tendsto.const_mul (a := C) (h.add t2) (Or.inr hC)
  rw [add_zero, mul_zero] at t3
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show e0 / 2 < e0 by linarith)),
    nhdsWithin_le_nhds (eventually_lt_nhds (show e0 < 2 * e0 by linarith))] with ep hep hlt
  have he' : 0 < ep := by linarith
  rw [edist_eq_enorm_sub, Lp.enorm_def]
  refine (bd ep he' hlt _).trans ?_
  gcongr
  rw [dlf_src hn he']
  exact dlf_tri ep e0 ep _ _ _

/-- The admissible values of `ε`. -/
def Eok (nu : ℝ) : Set ℝ := {ep | 0 < ep ∧ 2 * ep * cell nu ≤ 1}

variable {E : FreeResponse}

theorem free_ru (hn : 0 < nu) (hn1 : nu ≤ 1) {ep : ℝ} (he : ep ∈ Eok nu) (FF : Src nu) :
    RU nu (period nu ep) (ulf nu ep FF) (ulf nu ep ((E.T nu ep).val FF)) := by
  have hP := period_pos hn he.1
  have hf := E.free nu ep hn hn1 he.1 he.2 FF
  refine RU.of_phys hP ⟨lift_period hn he.1 _, hf.div_free, hf.equation⟩ (lift_period hn he.1 _)
    (measurable_lift (Lp.stronglyMeasurable _).measurable) (measurable_lift (Lp.stronglyMeasurable _).measurable)
    (memLp_lift hn he.1 _) (memLp_lift hn he.1 _)

/-- The weak gradient on the unit phase gives the lifts of the chart derivatives. -/
theorem grad_unit (hn : 0 < nu) (hn1 : nu ≤ 1) {ep : ℝ} (he : ep ∈ Eok nu) (FF : Src nu)
    {GG : Fin 3 → Fin 3 → ℝ × E3 → ℝ}
    (hG : ∀ k j, MemLp (GG k j) pX (perMeas 1) ∧ WD 1 k (ulf nu ep ((E.T nu ep).val FF) j) (GG k j)) (j : Fin 3) :
    (∀ᵐ q ∂perMeas 1, er 0 q * GG 0 j q + er 1 q * GG 1 j q = ulf nu ep ((E.T nu ep).rad FF) j q) ∧
    ∀ᵐ q ∂perMeas 1, GG 2 j q = ulf nu ep ((E.T nu ep).ax FF) j q := by
  have hP := period_pos hn he.1
  have gr := E.graph nu ep hn hn1 he.1.le he.2 FF
  set g1 : Fin 3 → ℝ × E3 → ℝ := fun k q => GG k j (scT (period nu ep)⁻¹ q)
  have e1 : ∀ k q, g1 k (scT (period nu ep) q) = GG k j q := fun k q => by simp only [g1, scT_inv hP]
  have m1 : ∀ k, MemLp (g1 k) pX (perMeas (period nu ep)) := by
    intro k
    have h2 : MemLp (fun q => g1 k (scT (period nu ep) q)) pX (perMeas 1) := by simpa only [e1] using (hG k j).1
    have h3 : MemLp (g1 k) pX (Measure.map (scT (period nu ep)) (perMeas 1)) := ((scT_emb hP).memLp_map_measure_iff).2 h2
    rw [map_scT hP] at h3
    have h4 := h3.smul_measure (c := ENNReal.ofReal (period nu ep)) ENNReal.ofReal_ne_top
    rwa [smul_smul, ← ENNReal.ofReal_mul hP.le, mul_inv_cancel₀ hP.ne', ENNReal.ofReal_one, one_smul] at h4
  have w1 : ∀ k, WD (period nu ep) k (fun q => lift nu ep ((E.T nu ep).val FF) q.1 q.2 j) (g1 k) := fun k => by
    refine WD.unscale hP ?_ (memLp_comp (memLp_lift hn he.1 _) j) (m1 k)
    simp only [e1]
    exact (hG k j).2
  obtain ⟨a1, a2⟩ := grad_ae hn he.1 gr j m1 w1
  constructor
  · filter_upwards [ae_scT hP a1] with q hq
    simp only [e1] at hq
    exact hq
  · filter_upwards [ae_scT hP a2] with q hq
    simp only [e1] at hq
    exact hq

/-- **Strong continuity of the free response in the chart**, with the uniform norm of the lift. -/
theorem resp_cont (H : FreeEquation E) (hn : 0 < nu) (hn1 : nu ≤ 1) {e0 : ℝ} (he : e0 ∈ Eok nu) {S : Set ℝ} (hS : S ⊆ Eok nu)
    {ff : ℝ → Src nu} {f0 : Src nu} (h : Tendsto ff (𝓝[S] e0) (𝓝 f0)) :
    Tendsto (fun ep => (E.T nu ep).val (ff ep)) (𝓝[S] e0) (𝓝 ((E.T nu e0).val f0)) ∧
    Tendsto (fun ep => (E.T nu ep).rad (ff ep)) (𝓝[S] e0) (𝓝 ((E.T nu e0).rad f0)) ∧
    Tendsto (fun ep => (E.T nu ep).ax (ff ep)) (𝓝[S] e0) (𝓝 ((E.T nu e0).ax f0)) ∧
    ∀ et : ℝ≥0∞, et ≠ 0 → ∀ᶠ ep in 𝓝[S] e0, ∀ᵐ q ∂perMeas 1, ∀ j,
      ‖ulf nu ep ((E.T nu ep).val (ff ep)) j q - ulf nu e0 ((E.T nu e0).val f0) j q‖ₑ ≤ et := by
  have hc := cell_pos hn
  have hP0 := period_pos hn he.1
  have r0 := free_ru (E := E) hn hn1 he f0
  obtain ⟨K, hK, bd⟩ := ru_bounds H hn hn1
  obtain ⟨G0, g0, _⟩ := bd _ hP0 he.2 _ _ r0
  have T0 := dlf_of_src hn he.1 h
  -- the uniform statement
  have key : ∀ et : ℝ≥0∞, et ≠ 0 → ∀ᶠ ep in 𝓝[S] e0,
      dlf nu ep e0 ((E.T nu ep).val (ff ep)) ((E.T nu e0).val f0) ≤ 3 * et ∧
      dlf nu ep e0 ((E.T nu ep).rad (ff ep)) ((E.T nu e0).rad f0) ≤ 6 * et ∧
      dlf nu ep e0 ((E.T nu ep).ax (ff ep)) ((E.T nu e0).ax f0) ≤ 3 * et ∧
      ∀ᵐ q ∂perMeas 1, ∀ j, ‖ulf nu ep ((E.T nu ep).val (ff ep)) j q - ulf nu e0 ((E.T nu e0).val f0) j q‖ₑ ≤ et := by
    intro et het
    obtain ⟨d, hd0, hd⟩ := phase_cont H hn hn1 hP0 he.2 r0 het
    have c1 : ∀ᶠ ep in 𝓝[S] e0, |period nu ep - period nu e0| < d := by
      have : ContinuousAt (fun ep => |period nu ep - period nu e0|) e0 := by unfold period; fun_prop
      have t := this.tendsto
      simp only [sub_self, abs_zero] at t
      exact nhdsWithin_le_nhds (t.eventually_lt_const hd0)
    filter_upwards [c1, T0.eventually_le_const (ENNReal.ofReal_pos.2 hd0), self_mem_nhdsWithin] with ep h1 h2 h3
    have hep := hS h3
    have r1 := free_ru (E := E) hn hn1 hep (ff ep)
    obtain ⟨G1, g1, _⟩ := bd _ (period_pos hn hep.1) hep.2 _ _ r1
    obtain ⟨a1, a2, a3⟩ := hd _ _ _ (period_pos hn hep.1) hep.2 h1 r1 h2
    have a4 := a3 G1 G0 (fun k j => ⟨(g1 k j).1, (g1 k j).2.1⟩) (fun k j => ⟨(g0 k j).1, (g0 k j).2.1⟩)
    refine ⟨dlf_le a1, ?_, ?_, a2⟩
    · have e6 : 6 * et = 3 * (2 * et) := by rw [← mul_assoc]; norm_num
      rw [e6]
      refine dlf_le fun j => ?_
      have b1 := (grad_unit (E := E) hn hn1 hep (ff ep) (fun k j => ⟨(g1 k j).1, (g1 k j).2.1⟩) j).1
      have b0 := (grad_unit (E := E) hn hn1 he f0 (fun k j => ⟨(g0 k j).1, (g0 k j).2.1⟩) j).1
      have e : (fun q => ulf nu ep ((E.T nu ep).rad (ff ep)) j q - ulf nu e0 ((E.T nu e0).rad f0) j q) =ᵐ[perMeas 1]
          (fun q => er 0 q * (G1 0 j q - G0 0 j q)) + fun q => er 1 q * (G1 1 j q - G0 1 j q) := by
        filter_upwards [b1, b0] with q q1 q0
        simp only [Pi.add_apply]
        rw [← q1, ← q0]; ring
      refine (le_of_eq (eLpNorm_congr_ae (p := pX) e)).trans ?_
      refine (eLpNorm_add_le Fact.out).trans ?_
      rw [two_mul]
      have mk : ∀ k : Fin 2, nrm (fun q => er (hz k) q * (G1 (hz k) j q - G0 (hz k) j q)) ≤ et := fun k => by
        refine le_trans (eLpNorm_mono_ae ?_ (Eventually.of_forall fun q => ?_)) (a4 (hz k) j)
        · exact (measurable_er _).aestronglyMeasurable.mul ((g1 (hz k) j).1.sub (g0 (hz k) j).1).aestronglyMeasurable
        · rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_er_le k q)
      exact add_le_add (mk 0) (mk 1)
    · refine dlf_le fun j => ?_
      have b1 := (grad_unit (E := E) hn hn1 hep (ff ep) (fun k j => ⟨(g1 k j).1, (g1 k j).2.1⟩) j).2
      have b0 := (grad_unit (E := E) hn hn1 he f0 (fun k j => ⟨(g0 k j).1, (g0 k j).2.1⟩) j).2
      have e : (fun q => ulf nu ep ((E.T nu ep).ax (ff ep)) j q - ulf nu e0 ((E.T nu e0).ax f0) j q) =ᵐ[perMeas 1]
          fun q => G1 2 j q - G0 2 j q := by
        filter_upwards [b1, b0] with q q1 q0
        rw [← q1, ← q0]
      refine (le_of_eq (eLpNorm_congr_ae (p := pX) e)).trans ?_
      exact a4 2 j
  -- conclusions
  have conv : ∀ {ff : ℝ → ℝ≥0∞} {c : ℝ≥0∞}, c ≠ 0 → c ≠ ⊤ → (∀ et : ℝ≥0∞, et ≠ 0 → ∀ᶠ ep in 𝓝[S] e0, ff ep ≤ c * et) →
      Tendsto ff (𝓝[S] e0) (𝓝 0) := by
    intro ff c hc0 hct hh
    rw [ENNReal.tendsto_nhds_zero]
    intro et het
    filter_upwards [hh (et / c) (ENNReal.div_pos het.ne' hct).ne'] with ep hep
    exact hep.trans (ENNReal.mul_div_cancel hc0 hct).le
  refine ⟨src_of_dlf hn he.1 (conv (c := 3) (by norm_num) (by simp) fun et het => (key et het).mono fun _ h => h.1),
    src_of_dlf hn he.1 (conv (c := 6) (by norm_num) (by simp) fun et het => (key et het).mono fun _ h => h.2.1),
    src_of_dlf hn he.1 (conv (c := 3) (by norm_num) (by simp) fun et het => (key et het).mono fun _ h => h.2.2.1),
    fun et het => (key et het).mono fun _ h => h.2.2.2⟩

end

end NoFeller.Ray
