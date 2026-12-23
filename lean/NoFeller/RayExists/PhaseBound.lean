-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhaseAvg

@[expose] public section

/-!
# Operations on solutions of the free equation, and its bounds
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {nu P : ℝ} {FF WW F2 W2 : Fin 3 → ℝ × E3 → ℝ}

theorem RU.lpF (h : RU nu P FF WW) (i : Fin 3) : LP1 (FF i) := ⟨h.sF i, h.perF i, h.mF i⟩
theorem RU.lpW (h : RU nu P FF WW) (i : Fin 3) : LP1 (WW i) := ⟨h.sW i, h.perW i, h.mW i⟩

theorem LP1.sub {f1 f2 : ℝ × E3 → ℝ} (h1 : LP1 f1) (h2 : LP1 f2) : LP1 fun q => f1 q - f2 q :=
  ⟨h1.meas.sub h2.meas, fun t y => by rw [h1.per, h2.per], h1.mem.sub h2.mem⟩

theorem LP1.add {f1 f2 : ℝ × E3 → ℝ} (h1 : LP1 f1) (h2 : LP1 f2) : LP1 fun q => f1 q + f2 q :=
  ⟨h1.meas.add h2.meas, fun t y => by rw [h1.per, h2.per], h1.mem.add h2.mem⟩

theorem LP1.cmul {f1 : ℝ × E3 → ℝ} (h1 : LP1 f1) (c : ℝ) : LP1 fun q => c * f1 q :=
  ⟨h1.meas.const_mul c, fun t y => by rw [h1.per], h1.mem.const_mul c⟩

theorem PT.lsP {th : ℝ × E3 → ℝ} (h : PT 1 th) (nu P : ℝ) : PT 1 (LsP nu P th) :=
  (h.lst nu).add (h.dT.cmul _)

theorem LP1.pt_int {f1 th : ℝ × E3 → ℝ} (h1 : LP1 f1) (h : PT 1 th) : Integrable (fun q => f1 q * th q) (perMeas 1) :=
  h.int_lp one_pos h1.mem

/-- Construction of a solution from `LP1` data. -/
theorem RU.mk' (hF : ∀ i, LP1 (FF i)) (hW : ∀ i, LP1 (WW i))
    (div : ∀ th, PT 1 th → ∑ i, ∫ q, WW i q * dX i th q ∂perMeas 1 = 0)
    (eqn : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, PT 1 (et i)) → (∀ p, ∑ i, dX i (et i) p = 0) →
      ∑ i, ∫ q, WW i q * LsP nu P (et i) q ∂perMeas 1 = ∑ i, ∫ q, FF i q * et i q ∂perMeas 1) : RU nu P FF WW := by
  refine ⟨fun i => (hF i).meas, fun i => (hW i).meas, fun i => (hF i).per, fun i => (hW i).per, fun i => (hF i).mem,
    fun i => (hW i).mem, fun th h => ?_, fun et he hd => ?_⟩
  · rw [integral_finset_sum _ fun i _ => (hW i).pt_int (h.dX i)]; exact div th h
  · rw [integral_finset_sum _ fun i _ => (hW i).pt_int ((he i).lsP nu P),
      integral_finset_sum _ fun i _ => (hF i).pt_int (he i)]
    exact eqn et he hd

theorem RU.div' (h : RU nu P FF WW) {th : ℝ × E3 → ℝ} (ht : PT 1 th) :
    ∑ i, ∫ q, WW i q * dX i th q ∂perMeas 1 = 0 := by
  rw [← integral_finset_sum _ fun i _ => (h.lpW i).pt_int (ht.dX i)]; exact h.div th ht

theorem RU.eqn' (h : RU nu P FF WW) {et : Fin 3 → ℝ × E3 → ℝ} (he : ∀ i, PT 1 (et i))
    (hd : ∀ p, ∑ i, dX i (et i) p = 0) :
    ∑ i, ∫ q, WW i q * LsP nu P (et i) q ∂perMeas 1 = ∑ i, ∫ q, FF i q * et i q ∂perMeas 1 := by
  rw [← integral_finset_sum _ fun i _ => (h.lpW i).pt_int ((he i).lsP nu P),
    ← integral_finset_sum _ fun i _ => (h.lpF i).pt_int (he i)]
  exact h.eqn et he hd

theorem RU.sub (h : RU nu P FF WW) (h2 : RU nu P F2 W2) :
    RU nu P (fun i q => FF i q - F2 i q) (fun i q => WW i q - W2 i q) := by
  have sp : ∀ {f1 f2 th : ℝ × E3 → ℝ}, LP1 f1 → LP1 f2 → PT 1 th → ∫ q, (f1 q - f2 q) * th q ∂perMeas 1
      = (∫ q, f1 q * th q ∂perMeas 1) - ∫ q, f2 q * th q ∂perMeas 1 := fun a b c => by
    rw [← integral_sub (a.pt_int c) (b.pt_int c)]
    exact integral_congr_ae (Eventually.of_forall fun q => sub_mul _ _ _)
  refine RU.mk' (fun i => (h.lpF i).sub (h2.lpF i)) (fun i => (h.lpW i).sub (h2.lpW i)) (fun th ht => ?_)
    fun et he hd => ?_
  · simp only [sp (h.lpW _) (h2.lpW _) (ht.dX _), Finset.sum_sub_distrib, h.div' ht, h2.div' ht, sub_zero]
  · simp only [sp (h.lpW _) (h2.lpW _) ((he _).lsP nu P), sp (h.lpF _) (h2.lpF _) (he _), Finset.sum_sub_distrib,
      h.eqn' he hd, h2.eqn' he hd]

theorem LsP_tsh (nu P sg : ℝ) (th : ℝ × E3 → ℝ) : LsP nu P (tsh sg th) = tsh sg (LsP nu P th) := by
  funext q
  simp only [LsP, Lst, dT_tsh, dX_tsh]; rfl

theorem PT.tsh {th : ℝ × E3 → ℝ} (h : PT 1 th) (sg : ℝ) : PT 1 (tsh sg th) := by
  refine ⟨h.smooth.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd), fun q => ?_, ?_⟩
  · simp only [Ray.tsh]
    rw [show q.1 + 1 - sg = q.1 - sg + 1 by ring]
    exact h.periodic (q.1 - sg, q.2)
  · obtain ⟨r, hr⟩ := h.support
    exact ⟨r, fun q hq => hr (q.1 - sg, q.2) hq⟩

/-- **The average of a solution**, for another period. -/
theorem RU.avg (h : RU nu P FF WW) {hh : ℝ} (h0 : 0 < hh) (P' : ℝ) :
    RU nu P' (fun i q => avg hh (FF i) q + (P'⁻¹ - P⁻¹) * dqt hh (WW i) q) (fun i => avg hh (WW i)) := by
  haveI := kap_prob h0
  have bp' : ∀ {ps : ℝ × E3 → ℝ} (_ : PT 1 ps), ∃ Cr : ℝ × ℝ, BP Cr.1 Cr.2 ps := fun hp => by
    obtain ⟨C, r, hb⟩ := hp.bp; exact ⟨(C, r), hb⟩
  -- the inner integrals are bounded functions of the translation
  have isg : ∀ {f1 ps : ℝ × E3 → ℝ}, LP1 f1 → PT 1 ps → Integrable (fun sg => ∫ q, trs sg f1 q * ps q ∂perMeas 1) (kap hh) := by
    intro f1 ps hf hp
    obtain ⟨C, r, hb⟩ := hp.bp
    exact (fub_trs hf hb h0).integral_prod_right
  have ap : ∀ {f1 ps : ℝ × E3 → ℝ}, LP1 f1 → PT 1 ps → ∫ q, Ray.avg hh f1 q * ps q ∂perMeas 1
      = ∫ sg, (∫ q, trs sg f1 q * ps q ∂perMeas 1) ∂kap hh := by
    intro f1 ps hf hp
    obtain ⟨C, r, hb⟩ := hp.bp
    exact avg_pair hf hb h0
  have shp : ∀ {f1 ps : ℝ × E3 → ℝ}, LP1 f1 → PT 1 ps → ∀ sg, ∫ q, trs sg f1 q * ps q ∂perMeas 1
      = ∫ q, f1 q * Ray.tsh sg ps q ∂perMeas 1 := by
    intro f1 ps hf hp sg
    obtain ⟨C, r, hb⟩ := hp.bp
    exact shift_pair hf hb sg
  refine RU.mk' (fun i => ((h.lpF i).avg h0).add (((h.lpW i).dqt hh).cmul _)) (fun i => (h.lpW i).avg h0) (fun th ht => ?_)
    fun et he hd => ?_
  · simp only [ap (h.lpW _) (ht.dX _)]
    rw [← integral_finset_sum _ fun i _ => isg (h.lpW i) (ht.dX i)]
    refine (integral_congr_ae (Eventually.of_forall fun sg => ?_)).trans (integral_zero _ _)
    beta_reduce
    simp only [shp (h.lpW _) (ht.dX _), ← dX_tsh]
    exact h.div' (ht.tsh sg)
  · -- the equation for the period `P`
    have e1 : ∑ i, ∫ q, Ray.avg hh (WW i) q * LsP nu P (et i) q ∂perMeas 1
        = ∑ i, ∫ q, Ray.avg hh (FF i) q * et i q ∂perMeas 1 := by
      simp only [ap (h.lpW _) ((he _).lsP nu P), ap (h.lpF _) (he _)]
      rw [← integral_finset_sum _ fun i _ => isg (h.lpW i) ((he i).lsP nu P),
        ← integral_finset_sum _ fun i _ => isg (h.lpF i) (he i)]
      refine integral_congr_ae (Eventually.of_forall fun sg => ?_)
      beta_reduce
      simp only [shp (h.lpW _) ((he _).lsP nu P), shp (h.lpF _) (he _), ← LsP_tsh]
      refine h.eqn' (fun i => (he i).tsh sg) fun p => ?_
      simp only [dX_tsh]
      exact hd (p.1 - sg, p.2)
    have e2 : ∀ i, ∫ q, Ray.avg hh (WW i) q * LsP nu P' (et i) q ∂perMeas 1
        = (∫ q, Ray.avg hh (WW i) q * LsP nu P (et i) q ∂perMeas 1)
          + (P'⁻¹ - P⁻¹) * ∫ q, dqt hh (WW i) q * et i q ∂perMeas 1 := by
      intro i
      have a1 := ((h.lpW i).avg h0).pt_int ((he i).lsP nu P)
      have a2 := (((h.lpW i).avg h0).pt_int (he i).dT).const_mul (P⁻¹ - P'⁻¹)
      have a3 := avg_dT (h.lpW i) (he i) h0
      have a4 : ∫ q, dqt hh (WW i) q * et i q ∂perMeas 1 = -∫ q, Ray.avg hh (WW i) q * dT (et i) q ∂perMeas 1 := by
        rw [a3, neg_neg]
      rw [a4, mul_neg, ← neg_mul, neg_sub, ← integral_const_mul, ← integral_add a1 a2]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [LsP]; ring
    have e3 : ∀ i, ∫ q, (Ray.avg hh (FF i) q + (P'⁻¹ - P⁻¹) * dqt hh (WW i) q) * et i q ∂perMeas 1
        = (∫ q, Ray.avg hh (FF i) q * et i q ∂perMeas 1) + (P'⁻¹ - P⁻¹) * ∫ q, dqt hh (WW i) q * et i q ∂perMeas 1 := by
      intro i
      have a1 := ((h.lpF i).avg h0).pt_int (he i)
      have a2 := (((h.lpW i).dqt hh).pt_int (he i)).const_mul (P'⁻¹ - P⁻¹)
      rw [← integral_const_mul, ← integral_add a1 a2]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      ring
    simp only [e2, e3, Finset.sum_add_distrib, e1]

/-- Weak derivatives on the unit phase. -/
theorem WD.scale (hP : 0 < P) {k : Fin 3} {ff gg : ℝ × E3 → ℝ} (h : WD P k ff gg) (mf : MemLp ff pX (perMeas P))
    (mg : MemLp gg pX (perMeas P)) : WD 1 k (fun q => ff (scT P q)) (fun q => gg (scT P q)) := by
  have sc : ∀ {f1 : ℝ × E3 → ℝ}, MemLp f1 pX (perMeas P) → MemLp (fun q => f1 (scT P q)) pX (perMeas 1) := fun hm => by
    refine ((scT_emb hP).memLp_map_measure_iff).1 ?_
    rw [map_scT hP]; exact hm.smul_measure ENNReal.ofReal_ne_top
  rw [wd_iff one_pos (sc mf) (sc mg)]
  intro th ht
  have w := (wd_iff hP mf mg).1 h _ (ht.unscale hP)
  rw [int_scT hP, int_scT hP, ← mul_neg] at w
  have w2 := mul_left_cancel₀ hP.ne' w
  simp only [scT_inv hP, dX_scT ht.smooth] at w2
  exact w2

theorem WD.congr {per : ℝ} {k : Fin 3} {f1 f2 g1 : ℝ × E3 → ℝ} (hP : 0 < per) (h : WD per k f1 g1)
    (m1 : MemLp f1 pX (perMeas per)) (m2 : MemLp f2 pX (perMeas per)) (mg : MemLp g1 pX (perMeas per))
    (he : f1 =ᵐ[perMeas per] f2) : WD per k f2 g1 := by
  rw [wd_iff hP m2 mg]
  intro th ht
  rw [(wd_iff hP m1 mg).1 h th ht]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he] with q hq
  rw [hq]

theorem WD.sub {per : ℝ} {k : Fin 3} {f1 f2 g1 g2 : ℝ × E3 → ℝ} (hP : 0 < per) (h1 : WD per k f1 g1) (h2 : WD per k f2 g2)
    (m1 : MemLp f1 pX (perMeas per)) (m2 : MemLp f2 pX (perMeas per)) (n1 : MemLp g1 pX (perMeas per))
    (n2 : MemLp g2 pX (perMeas per)) : WD per k (fun q => f1 q - f2 q) (fun q => g1 q - g2 q) := by
  refine (wd_iff hP (m1.sub m2) (n1.sub n2)).2 fun th ht => ?_
  have a1 := (wd_iff hP m1 n1).1 h1 th ht
  have a2 := (wd_iff hP m2 n2).1 h2 th ht
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (ht.int_lp hP n1) (ht.int_lp hP n2), a1, a2,
    integral_sub ((ht.dX k).int_lp hP m1) ((ht.dX k).int_lp hP m2)]
  ring

/-- **The bounds of the free equation**, on the unit phase. -/
theorem ru_bounds {E : FreeResponse} (H : FreeEquation E) (hn : 0 < nu) (hn1 : nu ≤ 1) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ P, 0 < P → P ≤ 1 → ∀ FF WW, RU nu P FF WW →
      ∃ GG : Fin 3 → Fin 3 → ℝ × E3 → ℝ,
        (∀ k j, MemLp (GG k j) pX (perMeas 1) ∧ WD 1 k (WW j) (GG k j) ∧ nrm (GG k j) ≤ K * SN FF) ∧
        (∀ j, nrm (WW j) ≤ K * SN FF) ∧ ∀ᵐ q ∂perMeas 1, ∀ j, ‖WW j q‖ₑ ≤ K * SN FF := by
  obtain ⟨C, N, hs⟩ := H.solve
  refine ⟨ENNReal.ofReal (C * nu⁻¹ ^ N), ENNReal.ofReal_ne_top, fun P hP hP1 FF WW h => ?_⟩
  set K := ENNReal.ofReal (C * nu⁻¹ ^ N)
  have mF := vcP_memLp hP h.mF
  have mW := vcP_memLp hP h.mW
  obtain ⟨w, g, g2, w1, w2, w3, b1, b2, b3, b4⟩ := hs nu P hn hn1 hP hP1 (vcP P FF) (vcP_periodic hP h.perF) mF
  -- the norm of the source
  have nF : physNorm P (vcP P FF) ≤ SN FF := by
    rw [physNorm_eq hP mF.aestronglyMeasurable]
    have e : (fun q => Function.uncurry (vcP P FF) (scT P q)) = fun q => (WithLp.toLp 2 fun i => FF i q : E3) := by
      funext q
      simp only [Function.uncurry, vcP]
      congr 1; funext i
      rw [show ((scT P q).1, (scT P q).2) = scT P q from rfl, scT_inv hP]
    rw [e]; exact eLpNorm_toL h.mF
  have fF : SN FF < ⊤ := ENNReal.sum_lt_top.2 fun i _ => (h.mF i).eLpNorm_lt_top
  have cp : 0 < ENNReal.ofReal (P ^ (-(4 / 11) : ℝ)) := ENNReal.ofReal_pos.2 (by positivity)
  have memOf : ∀ {u : ℝ → E3 → E3}, physNorm P u ≤ K * physNorm P (vcP P FF) → MemLp (Function.uncurry u) pX (perMeas P) := by
    intro u hu
    have h1 : physNorm P u < ⊤ := hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (nF.trans_lt fF))
    rw [physNorm] at h1
    by_contra hc
    have h2 : eLpNorm (Function.uncurry u) pX (perMeas P) = ⊤ := by
      by_contra h3
      exact hc (lt_top_iff_ne_top.2 h3)
    rw [h2, ENNReal.mul_top cp.ne'] at h1
    exact lt_irrefl _ h1
  have mw := memOf b1
  have mg := fun i => memOf (b2 i)
  have hu := H.unique nu P hn hn1 hP hP1 (vcP P FF) (vcP P WW) w (vcP_periodic hP h.perF) mF mW mw (h.phys hP) w1
  have hu1 := ae_scT hP hu
  have eW : ∀ᵐ q ∂perMeas 1, ∀ j, WW j q = cpP P w j q := by
    filter_upwards [hu1] with q hq j
    rw [← cpP_vcP hP WW j q]
    simp only [cpP]
    exact congrArg (fun v : E3 => v j) hq
  have cb : ∀ {u : ℝ → E3 → E3}, MemLp (Function.uncurry u) pX (perMeas P) → physNorm P u ≤ K * physNorm P (vcP P FF) →
      ∀ j, nrm (cpP P u j) ≤ K * SN FF := by
    intro u mu hu j
    rw [physNorm_eq hP mu.aestronglyMeasurable] at hu
    refine le_trans ?_ (hu.trans (mul_le_mul_right nF _))
    refine eLpNorm_mono_ae (cpP_memLp hP mu j).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    exact PiLp.norm_apply_le _ _
  refine ⟨fun k j => cpP P (g k) j, fun k j => ⟨cpP_memLp hP (mg k) j, ?_, cb (mg k) (b2 k) j⟩, fun j => ?_, ?_⟩
  · have a1 := (wd_of_phys (w2 k) j).scale hP (memLp_comp mw j) (memLp_comp (mg k) j)
    refine WD.congr one_pos a1 (cpP_memLp hP mw j) (h.mW j) (cpP_memLp hP (mg k) j) ?_
    filter_upwards [eW] with q hq
    exact (hq j).symm
  · have : nrm (WW j) = nrm (cpP P w j) := eLpNorm_congr_ae (eW.mono fun q hq => hq j)
    rw [this]; exact cb mw b1 j
  · have b4' := ae_scT hP b4
    filter_upwards [eW, b4'] with q hq hb j
    rw [hq j]
    refine le_trans ?_ (hb.trans (mul_le_mul_right nF _))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)

end

end NoFeller.Ray
