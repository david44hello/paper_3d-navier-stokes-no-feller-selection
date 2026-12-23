-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Good

@[expose] public section

/-!
# Martingales of a cylindrical Brownian motion

`Wᵏ` and `Wᵏ Wˡ - δ t` are martingales, all moments are finite.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ι : Type}
  {W : ι → ℝ≥0 → Ω → ℝ}

theorem timeInt_const (t : ℝ≥0) (c : ℝ) : timeInt t (fun _ => c) = t * c := by
  simp [timeInt]

theorem brown_memLp (hW : IsCylBrownian ℱ P W) (k : ι) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (W k t) p P := by
  have h := (hW.brownian k).toIsPreBrownianReal.hasLaw_eval t
  have h1 := memLp_id_gaussianReal' (μ := 0) (v := t) p hp
  rw [← h.map_eq] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable).1 h1

/-- The increments after the time `s`. -/
def futureS (W : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap (fun ω => W k (s + t) ω - W k s ω) inferInstance

theorem incr_meas_future (W : ι → ℝ≥0 → Ω → ℝ) (k : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[futureS W s] fun ω => W k t ω - W k s ω := by
  have h1 : MeasurableSpace.comap (fun ω => W k (s + (t - s)) ω - W k s ω) inferInstance ≤ futureS W s :=
    le_iSup₂_of_le k (t - s) le_rfl
  rw [add_tsub_cancel_of_le hst] at h1
  exact (comap_measurable _).mono h1 le_rfl

theorem futureS_le (hW : IsCylBrownian ℱ P W) (s : ℝ≥0) : futureS W s ≤ mΩ := by
  refine iSup₂_le fun k t => ?_
  rw [← measurable_iff_comap_le]
  exact (((hW.adapted k (s + t)).measurable).mono (ℱ.le _) le_rfl).sub
    (((hW.adapted k s).measurable).mono (ℱ.le _) le_rfl)

/-- The future is independent of the past. -/
theorem condExp_future [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (s : ℝ≥0) {Z : Ω → ℝ}
    (hZ : Measurable[futureS W s] Z) : P[Z | ℱ s] =ᵐ[P] fun _ => ∫ ω, Z ω ∂P :=
  condExp_indep_eq (futureS_le hW s) (ℱ.le s) hZ.stronglyMeasurable (hW.future s)

theorem incr_mean (hW : IsCylBrownian ℱ P W) [IsProbabilityMeasure P] (k : ι) (s t : ℝ≥0) :
    ∫ ω, (W k t ω - W k s ω) ∂P = 0 := by
  have h := (hW.brownian k).toIsPreBrownianReal
  have h1 := integral_sub (h.integrable_eval t) (h.integrable_eval s)
  have h2 := h.integral_eval t
  have h3 := h.integral_eval s
  rw [h1, h2, h3, sub_zero]

theorem brown_mart [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (k : ι) : Martingale (W k) ℱ P := by
  have hi := fun t => (hW.brownian k).toIsPreBrownianReal.integrable_eval t
  refine ⟨hW.adapted k, fun s t hst => ?_⟩
  have h1 := condExp_future hW s (incr_meas_future W k hst)
  have h2 := condExp_sub (hi t) (hi s) (ℱ s)
  have h3 : P[W k s | ℱ s] = W k s := condExp_of_stronglyMeasurable (ℱ.le s) (hW.adapted k s) (hi s)
  filter_upwards [h1, h2] with ω e1 e2
  rw [incr_mean hW] at e1
  have e3 : (P[W k t - W k s | ℱ s]) ω = 0 := e1
  rw [e2, Pi.sub_apply, h3] at e3
  linarith

theorem incr_sq (hW : IsCylBrownian ℱ P W) [IsProbabilityMeasure P] (k : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W k t ω - W k s ω) * (W k t ω - W k s ω) ∂P = (t : ℝ) - s := by
  have h := (hW.brownian k).toIsPreBrownianReal.hasLaw_sub t s
  have h1 : ∫ ω, (W k t ω - W k s ω) * (W k t ω - W k s ω) ∂P
      = ∫ x, x ^ 2 ∂(gaussianReal 0 (nndist t.1 s.1)) := by
    rw [← h.map_eq, integral_map h.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have h2 := variance_id_gaussianReal (μ := 0) (v := nndist t.1 s.1)
  rw [variance_eq_integral (by fun_prop)] at h2
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at h2
  rw [h1, h2, coe_nndist, Real.dist_eq]
  exact abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))

open Classical in
theorem incr_mul (hW : IsCylBrownian ℱ P W) [IsProbabilityMeasure P] (k l : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W k t ω - W k s ω) * (W l t ω - W l s ω) ∂P = if k = l then (t : ℝ) - s else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true, incr_sq hW k hst]
  · have h1 := (hW.independent.indepFun hkl).comp (φ := fun f : ℝ≥0 → ℝ => f t - f s)
      (ψ := fun f : ℝ≥0 → ℝ => f t - f s) (by fun_prop) (by fun_prop)
    have hm : ∀ k, AEStronglyMeasurable (fun ω => W k t ω - W k s ω) P := fun k =>
      ((brown_memLp hW k t (p := 2) (by simp)).sub (brown_memLp hW k s (by simp))).aestronglyMeasurable
    have h2 := h1.integral_fun_mul_eq_mul_integral (hm k) (hm l)
    simp only [Function.comp_apply] at h2
    rw [ite_eq_right hkl, h2, incr_mean hW, zero_mul]

open Classical in
/-- The bracket of two coordinates. -/
theorem brown_cross [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (k l : ι) :
    Martingale (fun t ω => W k t ω * W l t ω - timeInt t fun _ => if k = l then (1 : ℝ) else 0) ℱ P := by
  set c : ℝ := if k = l then (1 : ℝ) else 0 with hc
  have hm : ∀ k t, MemLp (W k t) 2 P := fun k t => brown_memLp hW k t (by simp)
  have hi : ∀ t, Integrable (fun ω => W k t ω * W l t ω) P := fun t => (hm k t).integrable_mul (hm l t)
  refine ⟨fun t => ((hW.adapted k t).mul (hW.adapted l t)).sub stronglyMeasurable_const, fun s t hst => ?_⟩
  set D : ι → Ω → ℝ := fun k ω => W k t ω - W k s ω with hD
  have hDm : ∀ k, MemLp (D k) 2 P := fun k => (hm k t).sub (hm k s)
  have hDf : ∀ k, Measurable[futureS W s] (D k) := fun k => incr_meas_future W k hst
  have e1 : (fun ω => W k t ω * W l t ω - timeInt t fun _ => c)
      = (fun ω => W k s ω * D l ω) + (fun ω => W l s ω * D k ω) + (fun ω => D k ω * D l ω)
        + fun ω => W k s ω * W l s ω - timeInt t fun _ => c := by
    funext ω
    simp only [Pi.add_apply, hD]
    ring
  have i1 : Integrable (fun ω => W k s ω * D l ω) P := (hm k s).integrable_mul (hDm l)
  have i2 : Integrable (fun ω => W l s ω * D k ω) P := (hm l s).integrable_mul (hDm k)
  have i3 : Integrable (fun ω => D k ω * D l ω) P := (hDm k).integrable_mul (hDm l)
  have i4 : Integrable (fun ω => W k s ω * W l s ω - timeInt t fun _ => c) P := (hi s).sub (integrable_const _)
  have zero : ∀ k, P[D k | ℱ s] =ᵐ[P] 0 := fun k => by
    refine (condExp_future hW s (hDf k)).trans (ae_of_all _ fun ω => ?_)
    exact incr_mean hW k s t
  have c1 : P[fun ω => W k s ω * D l ω | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW.adapted k s) i1 ((hDm l).integrable (by simp)),
      zero l] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.mul_apply, h2]; simp
  have c2 : P[fun ω => W l s ω * D k ω | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW.adapted l s) i2 ((hDm k).integrable (by simp)),
      zero k] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.mul_apply, h2]; simp
  have c3 : P[fun ω => D k ω * D l ω | ℱ s] =ᵐ[P] fun _ => ((t : ℝ) - s) * c := by
    refine (condExp_future hW s ((hDf k).mul (hDf l))).trans (ae_of_all _ fun ω => ?_)
    refine (incr_mul hW k l hst).trans ?_
    rw [hc]
    split <;> simp
  have c4 : P[fun ω => W k s ω * W l s ω - timeInt t fun _ => c | ℱ s]
      = fun ω => W k s ω * W l s ω - timeInt t fun _ => c :=
    condExp_of_stronglyMeasurable (ℱ.le s)
      (((hW.adapted k s).mul (hW.adapted l s)).sub stronglyMeasurable_const) i4
  change P[fun ω => W k t ω * W l t ω - timeInt t fun _ => c | ℱ s]
    =ᵐ[P] fun ω => W k s ω * W l s ω - timeInt s fun _ => c
  rw [e1]
  filter_upwards [condExp_add ((i1.add i2).add i3) i4 (ℱ s), condExp_add (i1.add i2) i3 (ℱ s),
    condExp_add i1 i2 (ℱ s), c1, c2, c3] with ω h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, h6, c4, timeInt_const, timeInt_const]
  simp only [Pi.zero_apply]
  ring

theorem brown_cont (hW : IsCylBrownian ℱ P W) (k : ι) : ∀ᵐ ω ∂P, Continuous fun t => W k t ω :=
  (hW.brownian k).cont

theorem brown_brk [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (k : ι) :
    Brk ℱ P (W k) fun _ _ => 1 where
  mart := ⟨brown_cont hW k, Locally.of_prop (brown_mart hW k)⟩
  zero := (hW.brownian k).toIsPreBrownianReal.eval_zero_ae_eq_zero
  sq := by
    refine ⟨fun _ _ => 1, ⟨?_, Locally.of_prop ?_⟩, ae_of_all _ fun ω t _ => ?_⟩
    · filter_upwards [brown_cont hW k] with ω h
      simp only [timeInt_const, mul_one]
      exact (h.pow 2).sub NNReal.continuous_coe
    · have h := brown_cross hW k k
      simp only [if_true, ← sq] at h
      exact h
    · simp [timeInt_const, timeLInt]
  meas := measurable_const
  adap := fun _ => measurable_const

/-- Fourth moments of the supremum of a Brownian motion. -/
theorem brown_four [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (k : ι) (T : ℝ≥0) :
    ∫⁻ ω, absSup (W k) (fun _ => T) ω ^ 4 ∂P ≤ 2 ^ 16 * (T : ℝ≥0∞) ^ 2 := by
  refine (bdg_four (brown_brk hW k) (isOpt_const T) (T := T) fun _ => le_rfl).trans ?_
  simp [timeLInt]

end NoFeller.Exa
