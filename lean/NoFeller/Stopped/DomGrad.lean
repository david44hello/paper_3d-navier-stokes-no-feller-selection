-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.VbFacts
public import NoFeller.Stopped.Approx
public import NavierStokesPrevalence.Analysis.AubinLions.WeakCompact

@[expose] public section

/-!
# Section 6: the weak gradient and the dissipation
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem weakGrad_unique {D : Dom} {u : D.L2} {g g' : Fin 3 → D.L2} (h : D.IsWeakGrad u g)
    (h' : D.IsWeakGrad u g') : g = g' := by
  funext i
  refine sub_eq_zero.1 (eq_zero_of_tests D (g i - g' i) fun φ hφ => ?_)
  rw [← inner_tL _ hφ, inner_sub_left, inner_tL _ hφ, inner_tL _ hφ, h φ hφ i, h' φ hφ i, sub_self]

theorem dissip_eq {D : Dom} {u : D.H} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u.1 g) :
    D.dissip u = ∑ i, ‖g i‖ₑ ^ 2 :=
  le_antisymm (iInf₂_le g h) (le_iInf₂ fun g' h' => by rw [weakGrad_unique h h'])

theorem exists_weakGrad {D : Dom} {u : D.H} (h : D.dissip u < ⊤) :
    ∃ g, D.IsWeakGrad u.1 g ∧ D.dissip u = ∑ i, ‖g i‖ₑ ^ 2 := by
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 h
  obtain ⟨hg, -⟩ := iInf_lt_iff.1 hg
  exact ⟨g, hg, dissip_eq hg⟩

instance (D : Dom) : SigmaFinite D.vol := by rw [vol_eq]; infer_instance

theorem separable_L2 (D : Dom) : SecondCountableTopology D.L2 := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

/-- Three gradients as one vector: the square of its norm. -/
theorem enorm_sq_piLp {D : Dom} (g : Fin 3 → D.L2) :
    ‖(WithLp.toLp 2 g : PiLp 2 fun _ : Fin 3 => D.L2)‖ₑ ^ 2 = ∑ i, ‖g i‖ₑ ^ 2 := by
  have h : ‖(WithLp.toLp 2 g : PiLp 2 fun _ : Fin 3 => D.L2)‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  have h1 : ∀ {E : Type} [NormedAddCommGroup E] (x : E), ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) :=
    fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h1, h, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => (h1 _).symm

/-- The dissipation is lower semicontinuous, hence Borel measurable. -/
theorem lsc_dissip (D : Dom) : LowerSemicontinuous D.dissip := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  have hu' : ∀ n, D.dissip (u n) ≤ c := hu
  choose g hg hgc using fun n => exists_weakGrad ((hu' n).trans_lt hc.lt_top)
  set M : ℝ := √c.toReal with hM
  have hb : ∀ n, ‖(WithLp.toLp 2 (g n) : PiLp 2 fun _ : Fin 3 => D.L2)‖ ≤ M := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_piLp, ← hgc]
    exact hu' n
  haveI := separable_L2 D
  haveI : SecondCountableTopology (PiLp 2 fun _ : Fin 3 => D.L2) :=
    PiLp.secondCountableTopology 2 _
  haveI : TopologicalSpace.SeparableSpace (PiLp 2 fun _ : Fin 3 => D.L2) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨s, hs, G, hG, hlim⟩ := AubinLions.exists_subseq_weak (ι := Unit)
    (fun n _ => (WithLp.toLp 2 (g n) : PiLp 2 fun _ : Fin 3 => D.L2)) (fun n _ => hb n)
  have hlim' : ∀ i (e : D.L2), Tendsto (fun n => (inner ℝ (g (s n) i) e : ℝ)) atTop
      (𝓝 (inner ℝ ((G ()).ofLp i) e)) := fun i e => by
    have := hlim () (WithLp.toLp 2 (Pi.single i e))
    simp only [PiLp.inner_apply] at this
    have h2 : ∀ a : Fin 3 → D.L2, ∑ j, (inner ℝ (a j) ((Pi.single i e : Fin 3 → D.L2) j) : ℝ)
        = inner ℝ (a i) e := fun a => by
      rw [Finset.sum_eq_single i, Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, inner_zero_right]
      · simp
    simp only [h2] at this
    exact this
  have hw : D.IsWeakGrad v.1 (G ()).ofLp := fun φ hφ i => by
    rw [← inner_tL _ hφ, ← inner_tL _ (isTest_fderiv hφ (EuclideanSpace.single i 1))]
    refine tendsto_nhds_unique (hlim' i (tL hφ)) ?_
    have h1 : Tendsto (fun n => (u (s n)).1) atTop (𝓝 v.1) :=
      (continuous_subtype_val.tendsto v).comp (hv.comp hs.tendsto_atTop)
    have h2 := (h1.inner (𝕜 := ℝ) (tendsto_const_nhds
      (x := tL (isTest_fderiv hφ (EuclideanSpace.single i 1))))).neg
    refine h2.congr fun n => ?_
    rw [inner_tL, inner_tL]
    exact (hg (s n) φ hφ i).symm
  change D.dissip v ≤ c
  rw [dissip_eq hw, ← enorm_sq_piLp, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_toReal hc]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖WithLp.toLp 2 (G ()).ofLp‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hG ()
    _ = c.toReal := Real.sq_sqrt ENNReal.toReal_nonneg

theorem measurable_dissip (D : Dom) : Measurable D.dissip := (lsc_dissip D).measurable

end NoFeller.Stp
