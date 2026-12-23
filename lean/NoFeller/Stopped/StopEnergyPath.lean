-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.StopEnergyFam

@[expose] public section

/-!
# Section 6: the moving test along one path

The identity below replaces a partition of time: the pairing `A τ τ` of the path at time `τ` with
the test at time `τ` is written with the tests frozen at the times `r ∈ [0, T]`, each of them paired
with the path stopped at `min τ r`.
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem setInt_deriv {a c : ℝ} (hac : a ≤ c) {f f' : ℝ → ℝ} (hd : ∀ r ∈ Icc a c, HasDerivAt f (f' r) r)
    (hc : ContinuousOn f' (Icc a c)) : ∫ r in Icc a c, f' r = f c - f a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hac]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x ?_) ?_
  · rwa [uIcc_of_le hac] at hx
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hac])

theorem setInt_split {a m c : ℝ} (h1 : a ≤ m) (h2 : m ≤ c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a c)) :
    ∫ r in Icc a c, f r = (∫ r in Icc a m, f r) + ∫ r in Icc m c, f r := by
  have hi : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ c → IntervalIntegrable f volume x y := fun h3 h4 h5 => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h4]
    exact hf.mono_set (Icc_subset_Icc h3 h5)
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2,
    ← intervalIntegral.integral_of_le (h1.trans h2)]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi le_rfl h1 h2) (hi h1 h2 le_rfl)).symm

/-- The double time integral over the triangle. -/
theorem triangle {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {κ : ℝ → ℝ} (hκ : IntegrableOn κ (Icc 0 T))
    {B B' : ℝ → ℝ → ℝ} (hB : ∀ s, ∀ r ∈ Icc 0 T, HasDerivAt (B s) (B' s r) r)
    (cB : ∀ s, ContinuousOn (B' s) (Icc 0 T))
    (hm : AEStronglyMeasurable (Function.uncurry B')
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))))
    (hb : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, |B' s r| ≤ κ s) :
    IntegrableOn (fun r => ∫ s in Icc 0 (min τ r), B' s r) (Icc 0 T) ∧
    ∫ r in Icc 0 T, ∫ s in Icc 0 (min τ r), B' s r = ∫ s in Icc 0 τ, (B s T - B s s) := by
  set μ : Measure ℝ := volume.restrict (Icc 0 T) with hμ
  set E : Set (ℝ × ℝ) := {p | p.1 ≤ τ ∧ p.1 ≤ p.2} with hE
  have hEm : MeasurableSet E := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_fst measurable_snd)
  set g : ℝ → ℝ → ℝ := fun s r => E.indicator (Function.uncurry B') (s, r) with hg
  have hgi : Integrable (Function.uncurry g) (μ.prod μ) := by
    refine (Integrable.comp_fst hκ μ).mono' (hm.indicator hEm) ?_
    have h1 : ∀ᵐ p ∂μ.prod μ, p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T := by
      rw [hμ, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [h1] with p hp
    refine (norm_indicator_le_norm_self (Function.uncurry B') p).trans ?_
    exact hb p.1 hp.1 p.2 hp.2
  have hinner : ∀ r ∈ Icc 0 T, ∫ s, g s r ∂μ = ∫ s in Icc 0 (min τ r), B' s r := by
    intro r hr
    have h1 : (fun s => g s r) = (Iic (min τ r)).indicator fun s => B' s r := by
      funext s
      by_cases hs : s ≤ min τ r
      · rw [indicator_of_mem (show s ∈ Iic (min τ r) from hs)]
        exact indicator_of_mem (show (s, r) ∈ E from le_min_iff.1 hs) _
      · rw [indicator_of_notMem (show s ∉ Iic (min τ r) from hs)]
        exact indicator_of_notMem (show (s, r) ∉ E from fun h => hs (le_min_iff.2 h)) _
    rw [h1, integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic]
    have h2 : Iic (min τ r) ∩ Icc 0 T = Icc 0 (min τ r) := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (h.2.trans (min_le_right _ _)).trans hr.2⟩⟩
    rw [h2]
  have houter : ∀ s ∈ Icc 0 T, ∫ r, g s r ∂μ = (Iic τ).indicator (fun s => B s T - B s s) s := by
    intro s hs
    by_cases hsτ : s ≤ τ
    · rw [indicator_of_mem (show s ∈ Iic τ from hsτ)]
      have h1 : (fun r => g s r) = (Ici s).indicator fun r => B' s r := by
        funext r
        by_cases hr : s ≤ r
        · rw [indicator_of_mem (show r ∈ Ici s from hr)]
          exact indicator_of_mem (show (s, r) ∈ E from ⟨hsτ, hr⟩) _
        · rw [indicator_of_notMem (show r ∉ Ici s from hr)]
          exact indicator_of_notMem (show (s, r) ∉ E from fun h => hr h.2) _
      have h2 : Ici s ∩ Icc 0 T = Icc s T := by
        ext r
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans h.1, h.2⟩⟩
      rw [h1, integral_indicator measurableSet_Ici, hμ, Measure.restrict_restrict measurableSet_Ici, h2]
      have h3 : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
      exact setInt_deriv hs.2 (fun r hr => hB s r (h3 hr)) ((cB s).mono h3)
    · rw [indicator_of_notMem (show s ∉ Iic τ from hsτ)]
      have h1 : (fun r => g s r) = fun _ => 0 := by
        funext r
        exact indicator_of_notMem (show (s, r) ∉ E from fun h => hsτ h.1) _
      rw [h1]; simp
  constructor
  · refine (hgi.integral_prod_right).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hinner r hr
  · calc ∫ r in Icc 0 T, ∫ s in Icc 0 (min τ r), B' s r = ∫ r, ∫ s, g s r ∂μ ∂μ :=
          (setIntegral_congr_fun measurableSet_Icc fun r hr => (hinner r hr)).symm
      _ = ∫ s, ∫ r, g s r ∂μ ∂μ := (integral_integral_swap hgi).symm
      _ = ∫ s in Icc 0 T, (Iic τ).indicator (fun s => B s T - B s s) s :=
          setIntegral_congr_fun measurableSet_Icc fun s hs => houter s hs
      _ = ∫ s in Icc 0 τ, (B s T - B s s) := by
          rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
          have h2 : Iic τ ∩ Icc 0 T = Icc 0 τ := by
            ext s
            simp only [mem_inter_iff, mem_Iic, mem_Icc]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hτT⟩⟩
          rw [h2]

theorem path_identity {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {κ : ℝ → ℝ}
    (hκ : IntegrableOn κ (Icc 0 T)) {Ah Ah' : ℝ → ℝ} {A A' B B' : ℝ → ℝ → ℝ}
    (hAh : ∀ r ∈ Icc 0 T, HasDerivAt Ah (Ah' r) r) (cAh : ContinuousOn Ah' (Icc 0 T))
    (hA : ∀ s, ∀ r ∈ Icc 0 T, HasDerivAt (A s) (A' s r) r) (cA : ∀ s, ContinuousOn (A' s) (Icc 0 T))
    (hB : ∀ s, ∀ r ∈ Icc 0 T, HasDerivAt (B s) (B' s r) r) (cB : ∀ s, ContinuousOn (B' s) (Icc 0 T))
    (hm : AEStronglyMeasurable (Function.uncurry B')
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))))
    (hb : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, |B' s r| ≤ κ s)
    (iB : IntegrableOn (fun s => B s T) (Icc 0 T)) (iBd : IntegrableOn (fun s => B s s) (Icc 0 T))
    (iAd : IntegrableOn (fun s => A' s s) (Icc 0 T)) :
    A τ τ - Ah 0 - ∫ s in Icc 0 τ, (B s s + A' s s)
      = (A τ T - Ah T - ∫ s in Icc 0 τ, B s T)
        - ∫ r in Icc 0 T, (A' (min τ r) r - Ah' r - ∫ s in Icc 0 (min τ r), B' s r) := by
  have hT : 0 ≤ T := hτ.trans hτT
  obtain ⟨t1, t2⟩ := triangle hτ hτT hκ hB cB hm hb
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have hsub' : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ
  have iAh : IntegrableOn Ah' (Icc 0 T) := cAh.integrableOn_Icc
  have e1 : EqOn (fun r => A' (min τ r) r) (fun r => A' r r) (Icc 0 τ) := fun r hr => by
    simp only [min_eq_right hr.2]
  have e2 : EqOn (fun r => A' (min τ r) r) (fun r => A' τ r) (Icc τ T) := fun r hr => by
    simp only [min_eq_left hr.1]
  have iA : IntegrableOn (fun r => A' (min τ r) r) (Icc 0 T) := by
    rw [← Icc_union_Icc_eq_Icc hτ hτT]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_congr_fun e1 measurableSet_Icc).2 (iAd.mono_set hsub)
    · exact (integrableOn_congr_fun e2 measurableSet_Icc).2 ((cA τ).mono hsub').integrableOn_Icc
  have s1 : ∫ r in Icc 0 T, A' (min τ r) r = (∫ r in Icc 0 τ, A' r r) + (A τ T - A τ τ) := by
    rw [setInt_split hτ hτT iA, setIntegral_congr_fun measurableSet_Icc e1,
      setIntegral_congr_fun measurableSet_Icc e2,
      setInt_deriv hτT (fun r hr => hA τ r (hsub' hr)) ((cA τ).mono hsub')]
  have s2 : ∫ r in Icc 0 T, Ah' r = Ah T - Ah 0 := setInt_deriv hT hAh cAh
  have i1 : IntegrableOn (fun r => A' (min τ r) r - Ah' r) (Icc 0 T) := iA.sub iAh
  rw [integral_sub i1 t1, integral_sub iA iAh, s1, s2, t2,
    integral_sub (iB.mono_set hsub) (iBd.mono_set hsub),
    integral_add (iBd.mono_set hsub) (iAd.mono_set hsub)]
  ring

/-! ### Measurability of the tested terms of a family -/

variable {ρ : ℝ} {W : ℝ → E3 → E3} {D : Dom}

/-- The point of `[a, c]` next to `q`. -/
noncomputable def clp (a c q : ℝ) : ℝ := max a (min q c)

theorem continuous_clp (a c : ℝ) : Continuous (clp a c) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clp_mem {a c : ℝ} (h : a ≤ c) (q : ℝ) : clp a c q ∈ Icc a c :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clp_eq {a c q : ℝ} (h : q ∈ Icc a c) : clp a c q = q := by
  rw [clp, min_eq_left h.2, max_eq_right h.1]

namespace Fam

theorem memLp_of {G : Type*} [NormedAddCommGroup G] {φ : E3 → G}
    (hφ : Continuous φ) (h0 : ∀ x, ρ < ‖x‖ → φ x = 0) (p : ℝ≥0∞) : MemLp φ p D.vol := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) ρ) fun x hx =>
      h0 x (by simpa using hx)
  exact (hφ.memLp_of_hasCompactSupport (μ := volume) hc).mono_measure (vol_le D)

theorem fderiv_zero (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : E3) (hx : ρ < ‖x‖) :
    fderiv ℝ (W q) x = 0 := by
  ext1 v
  exact (h.dx v).zero q hq x hx

theorem continuous_drift (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Continuous fun u : D.H => D.drift u (W q) :=
  continuous_quad (memLp_of (h.lap.contDiff hq).continuous (h.lap.zero q hq) 2)
    (memLp_of ((h.contDiff hq).continuous_fderiv (by simp)) (h.fderiv_zero hq) ∞)

theorem continuous_pair (h : Fam ρ W) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Continuous fun u : D.H => D.pair u (W q) := by
  have h0 : MemLp (fun _ : E3 => (0 : E3 →L[ℝ] E3)) ∞ D.vol :=
    memLp_top_of_bound aestronglyMeasurable_const 0 (Eventually.of_forall fun _ => norm_zero.le)
  have h1 := continuous_quad (D := D) (memLp_of (h.contDiff hq).continuous (h.zero q hq) 2) h0
  simpa only [pair_eq_quad] using h1

theorem measurable_drift (h : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) :
    Measurable fun p : ℝ × D.H => D.drift p.2 (W (clp a c p.1)) := by
  have hs : ∀ r, clp a c r ∈ Ioo (0 : ℝ) 1 := fun r => Icc_subset_Ioo ha hc (clp_mem hac r)
  refine measurable_uncurry_of_continuous_of_measurable (u := fun r u => D.drift u (W (clp a c r)))
    (fun u => ?_) fun r => (h.continuous_drift (hs r)).measurable
  exact continuous_iff_continuousAt.2 fun r =>
    ContinuousAt.comp (g := fun q => D.drift u (W q)) (h.hasDerivAt_drift u (hs r)).continuousAt
      (continuous_clp a c).continuousAt

theorem measurable_pair (h : Fam ρ W) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) :
    Measurable fun p : ℝ × D.H => D.pair p.2 (W (clp a c p.1)) := by
  have hs : ∀ r, clp a c r ∈ Ioo (0 : ℝ) 1 := fun r => Icc_subset_Ioo ha hc (clp_mem hac r)
  refine measurable_uncurry_of_continuous_of_measurable (u := fun r u => D.pair u (W (clp a c r)))
    (fun u => ?_) fun r => (h.continuous_pair (hs r)).measurable
  exact continuous_iff_continuousAt.2 fun r =>
    ContinuousAt.comp (g := fun q => D.pair u (W q)) (h.hasDerivAt_pair u (hs r)).continuousAt
      (continuous_clp a c).continuousAt

end Fam

end NoFeller.Stp
