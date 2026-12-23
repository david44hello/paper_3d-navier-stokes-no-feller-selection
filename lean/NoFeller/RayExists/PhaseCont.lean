-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhaseBound

@[expose] public section

/-!
# The free response is continuous in the period
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {nu P0 : ℝ} {F0 W0 : Fin 3 → ℝ × E3 → ℝ}

theorem SN_add_le (F1 F2 F3 : Fin 3 → ℝ × E3 → ℝ) (h : ∀ i q, F1 i q = F2 i q + F3 i q) : SN F1 ≤ SN F2 + SN F3 := by
  rw [SN, SN, SN, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : F1 i = F2 i + F3 i := funext fun q => h i q
  rw [e]
  exact eLpNorm_add_le Fact.out

theorem SN_cmul (c : ℝ) (F1 : Fin 3 → ℝ × E3 → ℝ) : SN (fun i q => c * F1 i q) = ‖c‖ₑ * SN F1 := by
  rw [SN, SN, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => eLpNorm_const_smul c (F1 i) pX (perMeas 1)

/-- **Continuity of the free response in the period and in the source**: in `L^p`, uniformly, and for the
weak gradient in `L^p`. -/
theorem phase_cont {E : FreeResponse} (H : FreeEquation E) (hn : 0 < nu) (hn1 : nu ≤ 1) (hP0 : 0 < P0) (hP1 : P0 ≤ 1)
    (h0 : RU nu P0 F0 W0) {et : ℝ≥0∞} (het : et ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ P FF WW, 0 < P → P ≤ 1 → |P - P0| < d → RU nu P FF WW →
      SN (fun i q => FF i q - F0 i q) ≤ ENNReal.ofReal d →
      (∀ j, nrm (fun q => WW j q - W0 j q) ≤ et) ∧ (∀ᵐ q ∂perMeas 1, ∀ j, ‖WW j q - W0 j q‖ₑ ≤ et) ∧
      ∀ GG G0 : Fin 3 → Fin 3 → ℝ × E3 → ℝ, (∀ k j, MemLp (GG k j) pX (perMeas 1) ∧ WD 1 k (WW j) (GG k j)) →
        (∀ k j, MemLp (G0 k j) pX (perMeas 1) ∧ WD 1 k (W0 j) (G0 k j)) → ∀ k j, nrm (fun q => GG k j q - G0 k j q) ≤ et := by
  obtain ⟨K, hK, bd⟩ := ru_bounds H hn hn1
  -- the size of the errors
  obtain ⟨a, ha0, haK⟩ : ∃ a : ℝ, 0 < a ∧ 4 * (K * ENNReal.ofReal a) ≤ et := by
    have hp : 0 < et / (4 * (K + 1)) := by
      refine ENNReal.div_pos het (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩))
    obtain ⟨a, ha, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
    refine ⟨a, by exact_mod_cast ha, ?_⟩
    rw [ENNReal.ofReal_coe_nnreal]
    have h1 : (4 * (K + 1)) * (a : ℝ≥0∞) ≤ et := by
      rw [mul_comm]
      exact ENNReal.mul_le_of_le_div hb.le
    refine le_trans ?_ h1
    rw [← mul_assoc]
    gcongr
    exact le_self_add
  -- the average
  obtain ⟨hh, hh0, hav⟩ : ∃ hh : ℝ, 0 < hh ∧ SN (fun i q => F0 i q - avg hh (F0 i) q) ≤ ENNReal.ofReal a := by
    have ht : ∀ i, ∀ᶠ sg in 𝓝[>] (0 : ℝ), nrm (fun q => trs sg (F0 i) q - F0 i q) ≤ ENNReal.ofReal (a / 3) := fun i =>
      (trs_cont (h0.sF i) (h0.perF i) (h0.mF i)).eventually_le_const (ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨b, hb0, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_all.2 ht)
    refine ⟨b, hb0, ?_⟩
    have e : ENNReal.ofReal a = ∑ _i : Fin 3, ENNReal.ofReal (a / 3) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      congr 1; simp; ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := avg_sub_le (h0.lpF i) hb0 (om := ENNReal.ofReal (a / 3)) fun sg hsg => hb hsg i
    refine le_trans (le_of_eq ?_) h1
    exact eLpNorm_sub_comm _ _ _ _
  set M := SN fun i => dqt hh (W0 i)
  have hM : M ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => ((h0.lpW i).dqt hh).mem.eLpNorm_lt_top).ne
  -- the choice of `d`
  obtain ⟨d, hd0, hda, hd⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ a ∧ ∀ P, 0 < P → |P - P0| < d →
      ‖P⁻¹ - P0⁻¹‖ₑ * M ≤ ENNReal.ofReal a := by
    have c1 : Tendsto (fun P : ℝ => ‖P⁻¹ - P0⁻¹‖ₑ * M) (𝓝 P0) (𝓝 0) := by
      have c2 : Tendsto (fun P : ℝ => ‖P⁻¹ - P0⁻¹‖ₑ) (𝓝 P0) (𝓝 0) := by
        have := ((tendsto_inv₀ hP0.ne').sub_const P0⁻¹).enorm
        simpa using this
      have := ENNReal.Tendsto.mul_const c2 (Or.inr hM)
      rwa [zero_mul] at this
    obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff.1 (c1.eventually_le_const (ENNReal.ofReal_pos.2 ha0))
    exact ⟨min d a, lt_min hd0 ha0, min_le_right _ _, fun P _ hP => hd (by rw [Real.dist_eq]; exact hP.trans_le (min_le_left _ _))⟩
  refine ⟨d, hd0, fun P FF WW hP hPle hPd h hF => ?_⟩
  -- the two differences with the average
  have r1 := h0.sub (h0.avg hh0 P0)
  have r2 := h.sub (h0.avg hh0 P)
  have s1 : SN (fun i q => F0 i q - (avg hh (F0 i) q + (P0⁻¹ - P0⁻¹) * dqt hh (W0 i) q)) ≤ ENNReal.ofReal a := by
    refine le_trans (le_of_eq ?_) hav
    congr 1; funext i q; ring
  have s2 : SN (fun i q => FF i q - (avg hh (F0 i) q + (P⁻¹ - P0⁻¹) * dqt hh (W0 i) q)) ≤ 3 * ENNReal.ofReal a := by
    have t1 := SN_add_le (fun i q => FF i q - (avg hh (F0 i) q + (P⁻¹ - P0⁻¹) * dqt hh (W0 i) q))
      (fun i q => (FF i q - F0 i q) + (F0 i q - avg hh (F0 i) q)) (fun i q => (-(P⁻¹ - P0⁻¹)) * dqt hh (W0 i) q)
      (fun i q => by ring)
    have t2 := SN_add_le (fun i q => (FF i q - F0 i q) + (F0 i q - avg hh (F0 i) q)) (fun i q => FF i q - F0 i q)
      (fun i q => F0 i q - avg hh (F0 i) q) (fun i q => rfl)
    rw [SN_cmul, enorm_neg] at t1
    have t3 := hd P hP hPd
    have t4 : SN (fun i q => FF i q - F0 i q) ≤ ENNReal.ofReal a := hF.trans (ENNReal.ofReal_le_ofReal hda)
    calc _ ≤ _ := t1
      _ ≤ (ENNReal.ofReal a + ENNReal.ofReal a) + ENNReal.ofReal a := add_le_add (t2.trans (add_le_add t4 hav)) t3
      _ = 3 * ENNReal.ofReal a := by ring
  obtain ⟨G1, g1, w1, u1⟩ := bd P0 hP0 hP1 _ _ r1
  obtain ⟨G2, g2, w2, u2⟩ := bd P hP hPle _ _ r2
  have fin : K * (3 * ENNReal.ofReal a) + K * ENNReal.ofReal a ≤ et := by
    refine le_trans (le_of_eq ?_) haK; ring
  have k1 : K * SN (fun i q => F0 i q - (avg hh (F0 i) q + (P0⁻¹ - P0⁻¹) * dqt hh (W0 i) q)) ≤ K * ENNReal.ofReal a := by gcongr
  have k2 : K * SN (fun i q => FF i q - (avg hh (F0 i) q + (P⁻¹ - P0⁻¹) * dqt hh (W0 i) q)) ≤ K * (3 * ENNReal.ofReal a) := by gcongr
  refine ⟨fun j => ?_, ?_, fun GG G0 hG hG0 k j => ?_⟩
  · have e : (fun q => WW j q - W0 j q) = (fun q => WW j q - avg hh (W0 j) q) - fun q => W0 j q - avg hh (W0 j) q := by
      funext q; simp
    rw [nrm, e]
    exact (eLpNorm_sub_le Fact.out).trans ((add_le_add ((w2 j).trans k2) ((w1 j).trans k1)).trans fin)
  · filter_upwards [u1, u2] with q a1 a2 j
    have e : WW j q - W0 j q = (WW j q - avg hh (W0 j) q) - (W0 j q - avg hh (W0 j) q) := by ring
    rw [e]
    exact enorm_sub_le.trans ((add_le_add ((a2 j).trans k2) ((a1 j).trans k1)).trans fin)
  · -- the gradients
    have d1 := WD.sub one_pos (hG k j).2 (hG0 k j).2 (h.mW j) (h0.mW j) (hG k j).1 (hG0 k j).1
    have d2 := WD.sub one_pos (g2 k j).2.1 (g1 k j).2.1 (r2.mW j) (r1.mW j) (g2 k j).1 (g1 k j).1
    have ae1 := wd_unique one_pos ((h.mW j).sub (h0.mW j)) ((r2.mW j).sub (r1.mW j))
      (Eventually.of_forall fun q => by simp) ((hG k j).1.sub (hG0 k j).1) ((g2 k j).1.sub (g1 k j).1) d1 d2
    have : nrm (fun q => GG k j q - G0 k j q) = nrm (fun q => G2 k j q - G1 k j q) := eLpNorm_congr_ae ae1
    rw [this]
    exact (eLpNorm_sub_le Fact.out).trans ((add_le_add ((g2 k j).2.2.trans k2) ((g1 k j).2.2.trans k1)).trans fin)

end

end NoFeller.Ray
