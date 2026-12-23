-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.NLProd

@[expose] public section

/-!
# The weak equation of a smooth field plus a corrector with a weak gradient
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {per : ℝ}

theorem PT.lst {th : ℝ × E3 → ℝ} (h : PT per th) (nu : ℝ) : PT per (Lst nu th) := by
  have := (((h.dT.cmul (-1)).add ((PT.sum3 fun k => (h.dX k).coord_mul k).cmul (1 / 2))).add h).add
    ((PT.sum3 fun k => (h.dX k).dX k).cmul (-nu))
  refine cast (congrArg (PT per) (funext fun p => ?_)) this
  simp only [Lst]; ring

/-- A locally integrable periodic function times a test. -/
theorem loc_mul_pt (hP : 0 < per) {gg th : ℝ × E3 → ℝ} (lg : LocallyIntegrable gg) (h : PT per th) :
    Integrable (fun q => gg q * th q) (perMeas per) := by
  obtain ⟨C, _, hC⟩ := h.bounded hP
  obtain ⟨r, hr⟩ := h.support
  have mS : MeasurableSet (univ ×ˢ Metric.closedBall (0 : E3) r : Set (ℝ × E3)) :=
    MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hK : IsCompact (Icc (0 : ℝ) per ×ˢ Metric.closedBall (0 : E3) r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have h1 : IntegrableOn gg (univ ×ˢ Metric.closedBall (0 : E3) r) (perMeas per) := by
    rw [IntegrableOn, perMeas_eq, Measure.restrict_restrict mS]
    refine (lg.integrableOn_isCompact hK).mono_set ?_
    rintro q ⟨⟨_, b⟩, ⟨c, _⟩⟩
    exact ⟨Ioc_subset_Icc_self c, b⟩
  have h2 : IntegrableOn (fun q => gg q * th q) (univ ×ˢ Metric.closedBall (0 : E3) r) (perMeas per) :=
    Integrable.mul_bdd (c := C) h1 h.measurable.aestronglyMeasurable (Eventually.of_forall fun q => hC q)
  refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1 h2
  exact ⟨mem_univ _, by simpa using hr q (right_ne_zero_of_mul hq)⟩

/-- A smooth function has its derivative as the weak derivative. -/
theorem SP1.wd {FF : ℝ × E3 → ℝ} (hF : SP1 per FF) (hP : 0 < per) (k : Fin 3) : WD per k FF (Ray.dX k FF) := by
  intro th h
  have h1 := iint_dX (h.smul_sp hF) k
  simp only [dX_mulS hF.smooth h.smooth] at h1
  rw [iint_add (f1 := fun q => Ray.dX k FF q * th q) (f2 := fun q => FF q * Ray.dX k th q)
    ((h.smul_sp (hF.dX k)).integrable hP) (((h.dX k).smul_sp hF).integrable hP)] at h1
  linarith

/-- **The weak equation.** `Sf` is smooth, `Wk` is the corrector with source `Fs`, `Pg` is a gradient. -/
theorem weak_eq (hP : 0 < per) {nu C : ℝ} (hC0 : 0 ≤ C) {Sf Wk Fs Pg : Fin 3 → ℝ × E3 → ℝ}
    {Gk : Fin 3 → Fin 3 → ℝ × E3 → ℝ}
    (sS : ∀ i, SP1 per (Sf i)) (bS : ∀ i q, |Sf i q| ≤ C) (dS : ∀ q, ∑ k, dX k (Sf k) q = 0)
    (mW : ∀ k, Measurable (Wk k)) (pW : ∀ k t y, Wk k (t + per, y) = Wk k (t, y)) (bW : ∀ k q, |Wk k q| ≤ C)
    (dW : ∀ th, PT per th → ZI per fun q => ∑ k, Wk k q * dX k th q)
    (mG : ∀ k j, Measurable (Gk k j)) (pG : ∀ k j t y, Gk k j (t + per, y) = Gk k j (t, y))
    (lG : ∀ k j, LocallyIntegrable (Gk k j)) (hG : ∀ k j, WD per k (Wk j) (Gk k j))
    (iF : ∀ j th, PT per th → Integrable (fun q => Fs j q * th q) (perMeas per))
    (lin : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, PT per (et i)) → (∀ p, ∑ i, dX i (et i) p = 0) →
      ∫ q, ∑ i, Wk i q * Lst nu (et i) q ∂perMeas per = ∫ q, ∑ i, Fs i q * et i q ∂perMeas per)
    (pres : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, PT per (et i)) → (∀ p, ∑ i, dX i (et i) p = 0) →
      ∫ q, ∑ i, Pg i q * et i q ∂perMeas per = 0)
    (eqn : ∀ᵐ q ∂perMeas per, ∀ j, Fs j q
      = -(Fwd nu (Sf j) q + ∑ k, (Sf k q + Wk k q) * (dX k (Sf j) q + Gk k j q) + Pg j q))
    (et : Fin 3 → ℝ × E3 → ℝ) (he : ∀ i, PT per (et i)) (hd : ∀ p, ∑ i, dX i (et i) p = 0) :
    ∫ q, ∑ i, (Sf i q + Wk i q) * Lst nu (et i) q ∂perMeas per
      = ∫ q, ∑ j, ∑ k, (Sf j q + Wk j q) * (Sf k q + Wk k q) * dX k (et j) q ∂perMeas per := by
  have lS : ∀ j k, LocallyIntegrable (dX k (Sf j)) := fun j k => ((sS j).dX k).smooth.continuous.locallyIntegrable
  -- the total field
  have mU : ∀ k, Measurable fun q => Sf k q + Wk k q := fun k => (sS k).smooth.continuous.measurable.add (mW k)
  have pU : ∀ k t y, Sf k (t + per, y) + Wk k (t + per, y) = Sf k (t, y) + Wk k (t, y) := fun k t y => by
    rw [(sS k).periodic (t, y), pW]
  have bU : ∀ k q, |Sf k q + Wk k q| ≤ 2 * C := fun k q => by
    refine (abs_add_le _ _).trans ?_
    linarith [bS k q, bW k q]
  have bWi : ∀ k th, PT per th → Integrable (fun q => Wk k q * th q) (perMeas per) := fun k th h =>
    (h.integrable hP).bdd_mul (c := C) (mW k).aestronglyMeasurable (Eventually.of_forall fun q => bW k q)
  have bSi : ∀ k th, PT per th → Integrable (fun q => Sf k q * th q) (perMeas per) := fun k th h =>
    (h.smul_sp (sS k)).integrable hP
  have dU : ∀ th, PT per th → ZI per fun q => ∑ k, (Sf k q + Wk k q) * dX k th q := by
    intro th h
    have a1 : ZI per fun q => ∑ k, Sf k q * dX k th q := by
      have b1 : ∀ k, PT per (dX k fun q => Sf k q * th q) := fun k => (h.smul_sp (sS k)).dX k
      have b2 : ZI per fun q => ∑ k, dX k (fun q => Sf k q * th q) q := by
        simp only [Fin.sum_univ_three]
        exact ((ZI.add (iint_dX (h.smul_sp (sS 0)) 0) (iint_dX (h.smul_sp (sS 1)) 1) ((b1 0).integrable hP)
          ((b1 1).integrable hP))).add (iint_dX (h.smul_sp (sS 2)) 2) (((b1 0).add (b1 1)).integrable hP)
          ((b1 2).integrable hP)
      have e : ∀ q, ∑ k, dX k (fun q => Sf k q * th q) q = ∑ k, Sf k q * dX k th q := fun q => by
        simp only [dX_mulS (sS _).smooth h.smooth, Finset.sum_add_distrib, ← Finset.sum_mul, dS, zero_mul, zero_add]
      simpa only [e] using b2
    have a2 := ZI.add a1 (dW th h) (integrable_finsetSum _ fun k _ => bSi k _ (h.dX k))
      (integrable_finsetSum _ fun k _ => bWi k _ (h.dX k))
    have e : ∀ q, ∑ k, (Sf k q + Wk k q) * dX k th q = ∑ k, Sf k q * dX k th q + ∑ k, Wk k q * dX k th q := fun q => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    simpa only [e] using a2
  have mH : ∀ k j, Measurable fun q => dX k (Sf j) q + Gk k j q := fun k j =>
    ((sS j).dX k).smooth.continuous.measurable.add (mG k j)
  have hH : ∀ j k, WD per k (fun q => Sf j q + Wk j q) (fun q => dX k (Sf j) q + Gk k j q) := by
    intro j k th h
    have a1 := (sS j).wd hP k th h
    have a2 := hG k j th h
    have e1 := iint_add (f1 := fun q => dX k (Sf j) q * th q) (f2 := fun q => Gk k j q * th q)
      ((h.smul_sp ((sS j).dX k)).integrable hP) (loc_mul_pt hP (lG k j) h)
    have e2 := iint_add (f1 := fun q => Sf j q * dX k th q) (f2 := fun q => Wk j q * dX k th q)
      (bSi j _ (h.dX k)) (bWi j _ (h.dX k))
    simp only [add_mul]
    rw [e1, e2, a1, a2]; ring
  have key := fun j => nl_prod hP (C := 2 * C) (by linarith) mU pU bU dU (mU j) (pU j) (bU j)
    (fun k => mH k j) (fun k t y => by rw [((sS j).dX k).periodic (t, y), pG]) (fun k => (lS j k).add (lG k j)) (hH j) (he j)
  -- integrability
  have i1 : ∀ i, Integrable (fun q => Sf i q * Lst nu (et i) q) (perMeas per) := fun i => bSi i _ ((he i).lst nu)
  have i2 : ∀ i, Integrable (fun q => Wk i q * Lst nu (et i) q) (perMeas per) := fun i => bWi i _ ((he i).lst nu)
  have i3 : ∀ i, Integrable (fun q => Fwd nu (Sf i) q * et i q) (perMeas per) := fun i =>
    loc_mul_pt hP (contDiff_Fwd nu (sS i).smooth).continuous.locallyIntegrable (he i)
  have i4 : ∀ j, Integrable (fun q => (∑ k, (Sf k q + Wk k q) * (dX k (Sf j) q + Gk k j q)) * et j q) (perMeas per) := by
    intro j
    have : ∀ k, Integrable (fun q => (Sf k q + Wk k q) * ((dX k (Sf j) q + Gk k j q) * et j q)) (perMeas per) := fun k =>
      (loc_mul_pt hP ((lS j k).add (lG k j)) (he j)).bdd_mul (c := 2 * C) (mU k).aestronglyMeasurable
        (Eventually.of_forall fun q => bU k q)
    refine (integrable_finsetSum Finset.univ fun k _ => this k).congr (Eventually.of_forall fun q => ?_)
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have i5 : ∀ j, Integrable (fun q => ∑ k, (Sf k q + Wk k q) * (Sf j q + Wk j q) * dX k (et j) q) (perMeas per) := fun j => by
    refine integrable_finsetSum _ fun k _ => ?_
    refine (((he j).dX k).integrable hP).bdd_mul (c := 2 * C * (2 * C)) ((mU k).mul (mU j)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul (bU k q) (bU j q) (norm_nonneg _) (by linarith)
  have i6 : ∀ j, Integrable (fun q => Pg j q * et j q) (perMeas per) := by
    intro j
    have := (((iF j _ (he j)).add (i3 j)).add (i4 j)).neg
    refine this.congr ?_
    filter_upwards [eqn] with q hq
    simp only [Pi.neg_apply, Pi.add_apply, hq j]
    ring
  -- the linear part
  have s1 : ∀ i, ∫ q, Sf i q * Lst nu (et i) q ∂perMeas per = ∫ q, Fwd nu (Sf i) q * et i q ∂perMeas per := fun i => by
    rw [integral_prod _ (i1 i), integral_prod _ (i3 i)]
    exact per_adjoint hP nu (sS i) (he i)
  have s2 : ∫ q, ∑ i, (Sf i q + Wk i q) * Lst nu (et i) q ∂perMeas per
      = ∑ i, ∫ q, Fwd nu (Sf i) q * et i q ∂perMeas per + ∑ i, ∫ q, Fs i q * et i q ∂perMeas per := by
    have a1 := lin et he hd
    rw [integral_finset_sum _ fun i _ => i2 i, integral_finset_sum _ fun i _ => iF i _ (he i)] at a1
    simp only [← s1]
    rw [← a1, ← Finset.sum_add_distrib]
    have e : ∀ q, ∑ i, (Sf i q + Wk i q) * Lst nu (et i) q
        = ∑ i, (Sf i q * Lst nu (et i) q + Wk i q * Lst nu (et i) q) := fun q =>
      Finset.sum_congr rfl fun k _ => by ring
    have i12 : ∀ i, Integrable (fun q => Sf i q * Lst nu (et i) q + Wk i q * Lst nu (et i) q) (perMeas per) :=
      fun i => (i1 i).add (i2 i)
    simp only [e]
    rw [integral_finset_sum _ fun i _ => i12 i]
    exact Finset.sum_congr rfl fun i _ => integral_add (i1 i) (i2 i)
  -- the source
  have s3 : ∀ j, ∫ q, Fs j q * et j q ∂perMeas per = -((∫ q, Fwd nu (Sf j) q * et j q ∂perMeas per)
      + (∫ q, (∑ k, (Sf k q + Wk k q) * (dX k (Sf j) q + Gk k j q)) * et j q ∂perMeas per)
      + ∫ q, Pg j q * et j q ∂perMeas per) := by
    intro j
    rw [← integral_add (i3 j) (i4 j)]
    have i34 : Integrable (fun q => Fwd nu (Sf j) q * et j q
        + (∑ k, (Sf k q + Wk k q) * (dX k (Sf j) q + Gk k j q)) * et j q) (perMeas per) := (i3 j).add (i4 j)
    rw [← integral_add i34 (i6 j), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [eqn] with q hq
    rw [hq j]; ring
  have s4 := pres et he hd
  rw [integral_finset_sum _ fun i _ => i6 i] at s4
  have s5 : ∫ q, ∑ j, ∑ k, (Sf j q + Wk j q) * (Sf k q + Wk k q) * dX k (et j) q ∂perMeas per
      = ∑ j, ∫ q, ∑ k, (Sf k q + Wk k q) * (Sf j q + Wk j q) * dX k (et j) q ∂perMeas per := by
    rw [← integral_finset_sum _ fun j _ => i5 j]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [s2, s5]
  simp only [s3, key, Finset.sum_add_distrib, Finset.sum_neg_distrib, s4]
  ring

end

end NoFeller.Ray
