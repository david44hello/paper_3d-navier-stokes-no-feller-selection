-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Setup

@[expose] public section

/-!
# The limit velocity on the Loeb space
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth NoFeller.Loeb
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Φ : Diffusion D ι}

/-- The drift along measurable curves is measurable. -/
theorem measurable_drift₂ {S : Type*} [MeasurableSpace S] {u b : S → D.H} (hu : Measurable u) (hb : Measurable b)
    {φ : E3 → E3} (hφ : D.IsTest φ) : Measurable fun s => D.drift₂ (u s) (b s) φ := by
  obtain ⟨f, hf, hfu⟩ := exists_joint_H hu
  obtain ⟨g, hg, hgb⟩ := exists_joint_H hb
  have h1 : (fun s => D.drift₂ (u s) (b s) φ) = fun s => ∫ x, drI φ (fun x => f (s, x)) (fun x => g (s, x)) x ∂D.vol := by
    funext s
    refine integral_congr_ae ?_
    filter_upwards [hfu s, hgb s] with x h1 h2
    simp only [drI, h1, h2]
  rw [h1]
  refine (StronglyMeasurable.integral_prod_right (f := fun s x => drI φ (fun x => f (s, x)) (fun x => g (s, x)) x)
    (Measurable.stronglyMeasurable ?_)).measurable
  unfold Function.uncurry drI
  refine (hf.inner ((isTest_lap3 hφ).smooth.continuous.measurable.comp measurable_snd)).add (hf.inner ?_)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := E3)).continuous.measurable.comp
    (((isTest_fderiv_clm hφ).smooth.continuous.measurable.comp measurable_snd).prodMk hg)

/-- Integrals of bounded functions are equicontinuous in time. -/
theorem equi_timeInt {l : Filter ℕ} {g : ℕ → ℝ≥0 → ℝ} (hg : ∀ n, Measurable (g n))
    (hb : ∀ T : ℝ≥0, ∃ K : ℝ≥0, ∀ᶠ n in l, ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) T)), ‖g n r.toNNReal‖ₑ ≤ K) :
    Equi l fun n t => timeInt t (g n) := by
  intro T ε hε
  obtain ⟨K, hK⟩ := hb T
  refine ⟨ε.toNNReal / (K + 1), by have := Real.toNNReal_pos.2 hε; positivity, hK.mono fun n hn s t hst ht hts => ?_⟩
  have hi : IntegrableOn (fun r : ℝ => g n r.toNNReal) (Icc 0 t) := by
    refine Measure.integrableOn_of_bounded (M := K) (by simp)
      ((hg n).comp measurable_real_toNNReal).aestronglyMeasurable ?_
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast ht)
    have hn' : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) t)), ‖g n r.toNNReal‖ₑ ≤ K :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hn
    refine hn'.mono fun r hr => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hr
    exact (ENNReal.ofReal_le_ofReal_iff K.coe_nonneg).1 hr
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have e1 : timeInt t (g n) - timeInt s (g n) = ∫ r in Ioc (s : ℝ) t, g n r.toNNReal := by
    have h1 : Icc (0 : ℝ) t = Icc (0 : ℝ) s ∪ Ioc (s : ℝ) t := (Icc_union_Ioc_eq_Icc s.coe_nonneg hst').symm
    have h2 : Disjoint (Icc (0 : ℝ) s) (Ioc (s : ℝ) t) := by
      rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_le.2 hx'.1)
    rw [timeInt, timeInt]
    nth_rewrite 1 [h1]
    rw [setIntegral_union h2 measurableSet_Ioc (hi.mono_set (Icc_subset_Icc_right hst'))
      (hi.mono_set fun r hr => ⟨s.coe_nonneg.trans hr.1.le, hr.2⟩)]
    ring
  rw [e1, ← Real.norm_eq_abs]
  have h3 : ∀ᵐ r ∂(volume.restrict (Ioc (s : ℝ) t)), ‖g n r.toNNReal‖ ≤ K := by
    have hsub : Ioc (s : ℝ) t ⊆ Icc (0 : ℝ) T := fun r hr =>
      ⟨s.coe_nonneg.trans hr.1.le, hr.2.trans (by exact_mod_cast ht)⟩
    have hn' : ∀ᵐ r ∂(volume.restrict (Ioc (s : ℝ) t)), ‖g n r.toNNReal‖ₑ ≤ K :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hn
    refine hn'.mono fun r hr => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hr
    exact (ENNReal.ofReal_le_ofReal_iff K.coe_nonneg).1 hr
  refine (norm_integral_le_of_norm_le_const h3).trans ?_
  have h4 : (volume.restrict (Ioc (s : ℝ) t)).real univ = t - s := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hst')]
  rw [h4]
  have h5 : (t : ℝ) - s ≤ ε / (K + 1) := by
    have : (t : ℝ) ≤ s + (ε.toNNReal / (K + 1) : ℝ≥0) := by exact_mod_cast hts
    push_cast at this
    rw [Real.coe_toNNReal _ hε.le] at this
    linarith
  calc (K : ℝ) * (t - s) ≤ K * (ε / (K + 1)) := by gcongr
    _ ≤ (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- A progressive process from weakly continuous adapted paths. -/
theorem prog_weak {Ω : Type} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → D.H}
    (hc : ∀ ω, ∀ w : D.H, Continuous fun t => (inner ℝ (u t ω) w : ℝ))
    (hm : ∀ t, ∀ w : D.H, Measurable[ℱ t] fun ω => (inner ℝ (u t ω) w : ℝ)) : IsProgressive ℱ u := by
  intro i
  haveI : CompleteSpace D.H := (NoFeller.Sch.isClosed_sol D).completeSpace_coe
  letI : MeasurableSpace (Iic i × Ω) := Subtype.instMeasurableSpace.prod (ℱ i)
  refine StronglyMeasurable.measurable (Cut.stronglyMeasurable_of_inner fun w => ?_)
  have h1 : StronglyAdapted ℱ fun t ω => (inner ℝ (u t ω) w : ℝ) := fun t => (hm t w).stronglyMeasurable
  exact (h1.isStronglyProgressive_of_continuous fun ω => hc ω w).isProgressive i

variable {h : D.H} {hn : ℕ → D.H} {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}
  {ℱn : ∀ n, Filtration ℝ≥0 (mn n)} {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {F : ℕ → Set ι}
  {un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H} {pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ} [Countable ι]

/-- **The pairing with a test converges uniformly.** -/
theorem ASeq.ae_test (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) {φ : E3 → E3}
    (hφ : D.IsSolTest φ) : ∀ᵐ ω ∂P, ∃ G : ℝ≥0 → ℝ, Continuous G ∧
      UnifTo U (fun n t => D.pair (un n t (ω n)) φ) G := by
  obtain ⟨N, err, hI, herr, heq⟩ := A.eqn φ hφ
  obtain ⟨M, -, -, hM⟩ := noise_mart L hI (A.mom_eq hφ.1)
  obtain ⟨C, hC⟩ := drift_bounds hφ.1
  filter_upwards [A.ae_raw L, hM, ae_small_all L herr, L.ae_box (Eventually.of_forall heq)] with ω h1 h2 h3 h4
  -- the drift
  obtain ⟨I, hIc, hIu⟩ := exists_unifTo (U := U) (g := fun n t => timeInt t fun r =>
      D.drift₂ (un n r (ω n)) (bn n r (ω n)) φ) ⟨0, Eventually.of_forall fun n => by simp [timeInt]⟩
    (equi_timeInt (fun n => measurable_drift₂ (h1.mun n) (h1.mbn n) hφ.1) fun T => by
      obtain ⟨M, hM⟩ := h1.bdd T
      refine ⟨C * (M * (1 + M)), ?_⟩
      filter_upwards [hM, h1.b_le] with n e1 e2
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_Icc_of_ae (p := fun r => ‖bn n r (ω n)‖ₑ
        ≤ ‖un n r (ω n)‖ₑ ∧ D.dissip (bn n r (ω n)) ≤ D.dissip (un n r (ω n))) e2] with r e3 e4
      have e5 := e1.1 _ (toNN_le e3)
      refine (hC _ (bn n r.toNNReal (ω n)) (un n r.toNNReal (ω n))).1.trans ?_
      push_cast
      gcongr
      exact e4.1.trans e5)
  refine ⟨fun t => D.pair h φ + I t + M t ω, (continuous_const.add hIc).add h2.1, fun T ε hε => ?_⟩
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  have e1 : Tendsto (fun n => D.pair (hn n) φ) U (𝓝 (D.pair h φ)) :=
    (((continuous_pair hφ.1).tendsto h).comp A.data).mono_left L.le_atTop
  have e2 : Tendsto (fun n => (err n T' (ω n)).toReal) U (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h3 T')
    rwa [ENNReal.toReal_zero] at this
  filter_upwards [h4, hIu T (ε / 4) (by positivity), h2.2.1 T (ε / 4) (by positivity),
    (Metric.tendsto_nhds.1 e1) (ε / 4) (by positivity), (tendsto_order.1 e2).2 (ε / 4) (by positivity),
    (tendsto_order.1 (h3 T')).2 ⊤ (by simp)] with n n1 n2 n3 n4 n5 n6 t ht
  have a1 := (ENNReal.ofReal_le_iff_le_toReal n6.ne).1 (n1 T' t (ht.trans hT'))
  have a2 := n2 t ht
  have a3 := n3 t ht
  rw [Real.dist_eq] at n4
  rw [abs_le] at a1 a2 a3 ⊢
  rw [abs_lt] at n4
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, n4.1, n4.2]

/-- The weak limits exist almost surely. -/
theorem ASeq.ae_wlim (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∀ᵐ ω ∂P, WLim U (fun n t => un n t (ω n)) fun t => wlim U fun n => un n t (ω n) := by
  obtain ⟨ψ, hψ, hψd⟩ := exists_tests D
  filter_upwards [A.ae_bdd L, ae_all_iff.2 fun i => A.ae_test L (hψ i)] with ω h1 h2
  obtain ⟨h3, h4⟩ := weak_path (un := fun n t => un n t (ω n)) hψ hψd
    (fun T => (h1 T).imp fun M hM => hM.mono fun n hn => hn.1) h2
  exact ⟨h3, fun w => (h4 w).1, fun w => (h4 w).2⟩

/-- **The limit velocity**: progressive, with weakly continuous paths. -/
theorem ASeq.exists_u (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∃ u : ℝ≥0 → Om Ωn → D.H, (∀ ω, ∀ w : D.H, Continuous fun t => (inner ℝ (u t ω) w : ℝ)) ∧
      IsProgressive (L.fil ℱn) u ∧ ∀ᵐ ω ∂P, WLim U (fun n t => un n t (ω n)) fun t => u t ω := by
  classical
  let G : Set (Om Ωn) := {ω | WLim U (fun n t => un n t (ω n)) fun t => wlim U fun n => un n t (ω n)}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := A.ae_wlim L
  let u : ℝ≥0 → Om Ωn → D.H := fun t ω => if ω ∈ G then wlim U fun n => un n t (ω n) else 0
  have hu : ∀ᵐ ω ∂P, ∀ t, u t ω = wlim U fun n => un n t (ω n) := hG.mono fun ω h t => ite_eq_left h
  have hc : ∀ ω, ∀ w : D.H, Continuous fun t => (inner ℝ (u t ω) w : ℝ) := fun ω w => by
    by_cases hω : ω ∈ G
    · simp only [u, ite_eq_left hω]; exact WLim.cont hω w
    · simp only [u, ite_eq_right hω, inner_zero_left]; exact continuous_const
  refine ⟨u, hc, prog_weak hc fun t w => ?_, ?_⟩
  · refine measurable_lim (m := fun n => ℱn n t) (X := fun n ω => (inner ℝ (un n t ω) w : ℝ)) (fun n => ?_) ?_
    · have h1 : Continuous fun v : D.H => (inner ℝ v w : ℝ) := continuous_id.inner continuous_const
      exact h1.measurable.comp ((A.uprog n).adapted t)
    · filter_upwards [hG, hu] with ω h1 h2
      rw [h2 t]; exact (WLim.unif h1 w).tendsto t
  · filter_upwards [hG, hu] with ω h1 h2
    simp only [h2]; exact h1

end NoFeller.Lim
