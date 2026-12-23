-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Slice
public import NoFeller.Cut.Riesz

@[expose] public section

/-!
# Jointly measurable versions, and a measurable pressure
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

/-- **A measurable family in `L²` has a jointly measurable version.** -/
theorem exists_joint {S X E : Type*} [MeasurableSpace S] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology (Lp E 2 μ)] {F : S → Lp E 2 μ} (hF : ∀ g : Lp E 2 μ, Measurable fun s => ‖F s - g‖ₑ) :
    ∃ f : S × X → E, Measurable f ∧ ∀ s, ∀ᵐ x ∂μ, f (s, x) = F s x := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp E 2 μ)
  have hex : ∀ (n : ℕ) s, ∃ j : ℕ, ‖F s - d j‖ₑ ^ 2 < (2⁻¹ : ℝ≥0∞) ^ n := fun n s => by
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.pow_pos (by simp) n
    have h1 : IsOpen {g : Lp E 2 μ | ‖F s - g‖ₑ ^ 2 < (2⁻¹ : ℝ≥0∞) ^ n} :=
      isOpen_lt ((ENNReal.continuous_pow 2).comp (continuous_const.sub continuous_id).enorm) continuous_const
    exact hd.exists_mem_open h1 ⟨F s, by simpa using hpos⟩
  let j : ℕ → S → ℕ := fun n s => Nat.find (hex n s)
  have hj : ∀ n, Measurable (j n) := fun n => measurable_find (hex n) fun k =>
    measurableSet_lt ((hF (d k)).pow_const 2) measurable_const
  have hjs : ∀ n s, ‖F s - d (j n s)‖ₑ ^ 2 < (2⁻¹ : ℝ≥0∞) ^ n := fun n s => Nat.find_spec (hex n s)
  let f : ℕ → S × X → E := fun n z => d (j n z.1) z.2
  have hdm : Measurable fun z : ℕ × X => d z.1 z.2 :=
    measurable_from_prod_countable_right fun k => (Lp.stronglyMeasurable (d k)).measurable
  have hf : ∀ n, Measurable (f n) := fun n =>
    hdm.comp (((hj n).comp measurable_fst).prodMk measurable_snd)
  have hlim : ∀ s, ∀ᵐ x ∂μ, Tendsto (fun n => f n (s, x)) atTop (𝓝 (F s x)) := fun s => by
    have h1 : ∀ n, ∫⁻ x, ‖F s x - f n (s, x)‖ₑ ^ 2 ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n => by
      refine le_trans (le_of_eq ?_) (hjs n s).le
      rw [Stp.enorm_sq_Lp]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F s) (d (j n s))] with x hx
      rw [hx]; rfl
    have hm : ∀ n, AEMeasurable (fun x => ‖F s x - f n (s, x)‖ₑ ^ 2) μ := fun n =>
      (((Lp.stronglyMeasurable (F s)).measurable.sub ((hf n).comp (measurable_const.prodMk
        measurable_id))).enorm.pow_const 2).aemeasurable
    have h2 : ∫⁻ x, ∑' n, ‖F s x - f n (s, x)‖ₑ ^ 2 ∂μ < ⊤ := by
      rw [lintegral_tsum hm]
      refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
      rw [ENNReal.tsum_geometric]; norm_num
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) h2.ne] with x hx
    have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have h4 : Tendsto (fun n => ‖F s x - f n (s, x)‖ₑ) atTop (𝓝 0) := by
      have h5 := h3.ennrpow_const (1 / 2 : ℝ)
      have h6 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := by simp
      rw [h6] at h5
      refine h5.congr fun n => ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have h7 : Tendsto (fun n => F s x - f n (s, x)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_enorm_tendsto_zero]; exact h4
    simpa using (tendsto_const_nhds (x := F s x)).sub h7
  have hsm : ∀ n, StronglyMeasurable (f n) := fun n => (hf n).stronglyMeasurable
  refine ⟨fun z => limUnder atTop fun n => f n z, (StronglyMeasurable.limUnder hsm).measurable, fun s => ?_⟩
  filter_upwards [hlim s] with x hx using hx.limUnder_eq

variable {D : Dom} {S : Type*} [MeasurableSpace S]

/-- A jointly measurable version of a measurable family of velocities. -/
theorem exists_joint_H {w : S → D.H} (hw : Measurable w) :
    ∃ f : S × E3 → E3, Measurable f ∧ ∀ s, ∀ᵐ x ∂D.vol, f (s, x) = (w s).1 x := by
  haveI := separable_L2 D
  refine exists_joint (F := fun s => (w s).1) fun g => ?_
  have h1 : Continuous fun u : D.H => ‖u.1 - g‖ₑ := (continuous_subtype_val.sub continuous_const).enorm
  exact h1.measurable.comp hw

/-- The time integrals of the flux are integrals of measurable functions. -/
theorem measurable_flux {χ : E3 → ℝ} {c : ℝ≥0} (hχ : WD χ c) {u b : S → D.H} (hu : Measurable u)
    (hb : Measurable b) {p : S → E3 → ℝ} (hp : Measurable fun z : S × E3 => p z.1 z.2) :
    Measurable fun s => D.fluxOn₂ χ (u s) (b s) (p s) := by
  obtain ⟨f, hf, hfu⟩ := exists_joint_H hu
  obtain ⟨g, hg, hgb⟩ := exists_joint_H hb
  have h1 : (fun s => D.fluxOn₂ χ (u s) (b s) (p s))
      = fun s => ∫ x, fxI χ (fun x => f (s, x)) (fun x => g (s, x)) (p s) x ∂D.vol := by
    funext s
    rw [fluxOn₂_eq]
    refine integral_congr_ae ?_
    filter_upwards [hfu s, hgb s] with x h1 h2
    simp only [fxI, h1, h2]
  rw [h1]
  refine (StronglyMeasurable.integral_prod_right (f := fun s x => fxI χ (fun x => f (s, x)) (fun x => g (s, x))
    (p s) x) (Measurable.stronglyMeasurable ?_)).measurable
  unfold Function.uncurry fxI
  have m1 : Measurable fun z : S × E3 => ‖f z‖ ^ 2 / 2 := (hf.norm.pow_const 2).div_const 2
  refine (m1.mul (hχ.cont_lap.measurable.comp measurable_snd)).add ?_
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := ℝ)).continuous.measurable.comp
    ((hχ.cont_grad.measurable.comp measurable_snd).prodMk ((m1.smul hg).add (hp.smul hf)))

open Classical in
/-- **A measurable pressure.** -/
theorem exists_pressure {w : S → D.H} (hw : Measurable w) : ∃ p : S → E3 → ℝ,
    (Measurable fun z : S × E3 => p z.1 z.2) ∧ ∀ s, D.dissip (w s) < ⊤ → D.IsPressure (w s) (p s) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  haveI hsep : SecondCountableTopology (S2 D) := Lp.SecondCountableTopology
  obtain ⟨f, hf, hfu⟩ := exists_joint_H hw
  let A : Set S := {s | D.dissip (w s) < ⊤}
  have hA : MeasurableSet A := measurableSet_lt ((measurable_dissip D).comp hw) measurable_const
  let P : S → S2 D := fun s => if D.dissip (w s) < ⊤ then pressD D (tens (w s).1 (w s).1) else 0
  have hPw : ∀ e : S2 D, Measurable fun s => (inner ℝ (P s) e : ℝ) := fun e => by
    set T : T2 D := ContinuousLinearMap.adjoint (pressD D) e with hT
    have h1 : (fun s => (inner ℝ (P s) e : ℝ)) = A.indicator fun s => ∑ q : Fin 3 × Fin 3,
        ∫ x, f (s, x) q.1 * f (s, x) q.2 * T q x ∂D.vol := by
      funext s
      by_cases hs : D.dissip (w s) < ⊤
      · have hs' : s ∈ A := hs
        rw [indicator_of_mem hs']
        have h2 : P s = pressD D (tens (w s).1 (w s).1) := ite_eq_left hs
        rw [h2, ← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [tens_ae (h4_lt hs) (h4_lt hs) q.1 q.2, hfu s] with x h3 h4
        have h5 : tens (w s).1 (w s).1 q x = (w s).1 x q.1 * (w s).1 x q.2 := h3
        rw [h5, h4]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [mul_comm]
      · have hs' : s ∉ A := hs
        rw [indicator_of_notMem hs']
        have h2 : P s = 0 := ite_eq_right hs
        rw [h2, inner_zero_left]
    rw [h1]
    refine Measurable.indicator (Finset.measurable_sum _ fun q _ => ?_) hA
    refine (StronglyMeasurable.integral_prod_right (f := fun s x => f (s, x) q.1 * f (s, x) q.2 * T q x)
      (Measurable.stronglyMeasurable ?_)).measurable
    have hc : ∀ i : Fin 3, Measurable fun z : S × E3 => f z i := fun i =>
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable.comp hf
    exact ((hc q.1).mul (hc q.2)).mul ((Lp.stronglyMeasurable (T q)).measurable.comp measurable_snd)
  have hPs : StronglyMeasurable P := Cut.stronglyMeasurable_of_inner hPw
  obtain ⟨p, hp, hpP⟩ := exists_joint (F := P) fun g => (hPs.sub stronglyMeasurable_const).enorm
  refine ⟨fun s x => p (s, x), hp, fun s hs => isPressure_of_ae hs ?_⟩
  have h2 : P s = pressD D (tens (w s).1 (w s).1) := ite_eq_left hs
  rw [← h2]
  exact hpP s

end NoFeller.Lim
