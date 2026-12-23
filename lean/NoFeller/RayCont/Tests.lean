-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.LiftNorm
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Periodic tests with support away from the axis determine a field
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

/-- A physical test that vanishes near the axis. -/
structure OffAxis (P : ℝ) (Φ : ℝ → E3 → E3) : Prop where
  test : IsPhysTest P Φ
  off : ∃ r > 0, ∀ τ y, Φ τ y ≠ 0 → r ≤ cylRad y

theorem continuous_cylRad : Continuous cylRad := by unfold cylRad; fun_prop

/-- Near every time the wrapped function is a translate, when the support keeps away from both ends. -/
theorem wrap_local {P δ : ℝ} (hP : 0 < P) (hδP : δ ≤ P) {g : ℝ × E3 → ℝ}
    (h : ∀ z, g z ≠ 0 → δ ≤ z.1 ∧ z.1 ≤ P - δ) (τ₀ : ℝ) :
    ∃ a : ℝ, ∀ τ y, |τ - τ₀| < δ → g (wrap P τ, y) = g (τ - a, y) := by
  refine ⟨⌊τ₀ / P⌋ * P, fun τ y hτ => ?_⟩
  set t := τ - ⌊τ₀ / P⌋ * P with ht
  have e : wrap P τ = wrap P t := by
    rw [← wrap_add P t hP.ne' ⌊τ₀ / P⌋]; congr 1; rw [ht]; ring
  have h0 : 0 ≤ τ₀ - ⌊τ₀ / P⌋ * P := by
    have := (le_div_iff₀ hP).1 (Int.floor_le (τ₀ / P)); linarith
  have h1 : τ₀ - ⌊τ₀ / P⌋ * P < P := by
    have := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (τ₀ / P)); linarith
  rw [abs_lt] at hτ
  rw [e]
  rcases lt_or_ge t 0 with h2 | h2
  · have e1 : wrap P t = t + P := by
      rw [← wrap_add P t hP.ne' 1, wrap_of_mem hP ⟨by push_cast; linarith, by push_cast; linarith⟩]
      push_cast; ring
    have z1 : g (t, y) = 0 := by
      by_contra hne; have := (h _ hne).1; simp only at this; linarith
    have z2 : g (t + P, y) = 0 := by
      by_contra hne; have := (h _ hne).2; simp only at this; linarith
    rw [e1, z1, z2]
  · rcases lt_or_ge t P with h3 | h3
    · rw [wrap_of_mem hP ⟨h2, h3⟩]
    · have e1 : wrap P t = t - P := by
        rw [← wrap_add P t hP.ne' (-1), wrap_of_mem hP ⟨by push_cast; linarith, by push_cast; linarith⟩]
        push_cast; ring
      have z1 : g (t, y) = 0 := by
        by_contra hne; have := (h _ hne).2; simp only at this; linarith
      have z2 : g (t - P, y) = 0 := by
        by_contra hne; have := (h _ hne).1; simp only at this; linarith
      rw [e1, z1, z2]

/-- The periodic extension of a compactly supported test. -/
theorem offAxis_wrap {P : ℝ} (hP : 0 < P) {g : ℝ × E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioo 0 P ×ˢ {y | cylRad y ≠ 0}) (v : E3) :
    OffAxis P fun τ y => g (wrap P τ, y) • v := by
  obtain ⟨δ, hδ, h1⟩ := hc.isCompact.exists_forall_le' (f := fun z : ℝ × E3 => min z.1 (P - z.1))
    (by fun_prop) (a := 0) fun z hz => lt_min (hs hz).1.1 (by linarith [(hs hz).1.2])
  obtain ⟨r, hr, h2⟩ := hc.isCompact.exists_forall_le' (f := fun z : ℝ × E3 => cylRad z.2)
    (continuous_cylRad.comp continuous_snd).continuousOn (a := 0)
    fun z hz => (cylRad_nonneg z.2).lt_of_ne' (hs hz).2
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have hsup : ∀ z, g z ≠ 0 → min δ P ≤ z.1 ∧ z.1 ≤ P - min δ P := fun z hz => by
    have := h1 z (subset_tsupport g hz)
    exact ⟨(min_le_left _ _).trans (this.trans (min_le_left _ _)), by
      linarith [min_le_left δ P, this.trans (min_le_right _ _)]⟩
  refine ⟨⟨?_, fun τ => ?_, R, fun τ y hne => ?_⟩, r, hr, fun τ y hne => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
    obtain ⟨a, ha⟩ := wrap_local hP (min_le_right δ P) hsup z₀.1
    have e : (Function.uncurry fun τ y => g (wrap P τ, y) • v) =ᶠ[𝓝 z₀] fun z => g (z.1 - a, z.2) • v := by
      have : ∀ᶠ z : ℝ × E3 in 𝓝 z₀, |z.1 - z₀.1| < min δ P :=
        (by fun_prop : Continuous fun z : ℝ × E3 => |z.1 - z₀.1|).continuousAt.eventually_lt
          continuousAt_const (by simpa using ⟨hδ, hP⟩)
      filter_upwards [this] with z hz
      show g (wrap P z.1, z.2) • v = _
      rw [ha z.1 z.2 hz]
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact ((hg.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).smul contDiff_const).contDiffAt
  · funext y
    have := wrap_add P τ hP.ne' 1
    rw [Int.cast_one, one_mul, add_comm] at this
    simp only [this]
  · have h3 := hR _ (subset_tsupport g (left_ne_zero_of_smul hne))
    exact (norm_snd_le _).trans h3
  · exact h2 _ (subset_tsupport g (left_ne_zero_of_smul hne))

theorem phase_eq (P : ℝ) : phase P = (volume : Measure (ℝ × E3)).restrict (Ioc 0 P ×ˢ univ) := by
  rw [phase, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

instance (P : ℝ) : IsLocallyFiniteMeasure (phase P) := by unfold phase; infer_instance

theorem locInt {P : ℝ} {A : ℝ × E3 → E3} (hA : MemLp A pX (phase P)) : LocallyIntegrable A (phase P) :=
  hA.locallyIntegrable Fact.out

/-- Tests away from the axis determine a field on one period. -/
theorem ae_zero_of_tests {P : ℝ} (hP : 0 < P) {A : ℝ × E3 → E3} (h1 : LocallyIntegrable A (phase P))
    (h : ∀ Φ, OffAxis P Φ → ∫ z, inner ℝ (A z) (Φ z.1 z.2) ∂phase P = 0) : A =ᵐ[phase P] 0 := by
  have hU : IsOpen (Ioo 0 P ×ˢ {y : E3 | cylRad y ≠ 0}) :=
    isOpen_Ioo.prod (isOpen_ne_fun continuous_cylRad continuous_const)
  have h2 : LocallyIntegrableOn A (Ioo 0 P ×ˢ {y : E3 | cylRad y ≠ 0}) volume := by
    rw [phase_eq] at h1
    exact (locallyIntegrableOn_of_locallyIntegrable_restrict h1).mono_set
      (prod_mono Ioo_subset_Ioc_self (subset_univ _))
  have key : ∀ᵐ z : ℝ × E3, z ∈ Ioo 0 P ×ˢ {y : E3 | cylRad y ≠ 0} → A z = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero h2 fun g hg hc hs => ?_
    have hz : ∀ z, z ∉ Ioo 0 P ×ˢ {y : E3 | cylRad y ≠ 0} → g z = 0 := fun z hz => by
      by_contra hne; exact hz (hs (subset_tsupport g hne))
    have hI : Integrable (fun z => g z • A z) (volume : Measure (ℝ × E3)) := by
      have h3 := (h2.integrableOn_compact_subset hs hc.isCompact).continuousOn_smul
        hg.continuous.continuousOn hc.isCompact
      refine (integrableOn_iff_integrable_of_support_subset fun z hz' => ?_).1 h3
      exact subset_tsupport g (left_ne_zero_of_smul hz')
    refine ext_inner_left ℝ fun v => ?_
    rw [inner_zero_right, ← integral_inner hI]
    have h3 := h _ (offAxis_wrap hP hg hc hs v)
    rw [phase_eq] at h3
    rw [← h3, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 P ×ˢ univ)]
    · refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_
      have hn : ∀ᵐ z : ℝ × E3, z.1 ≠ P := by
        have : ∀ᵐ t : ℝ, t ≠ P := by simp [ae_iff, measure_singleton]
        exact Measure.quasiMeasurePreserving_fst.ae this
      filter_upwards [hn] with z hzP hz
      rw [wrap_of_mem hP ⟨hz.1.1.le, lt_of_le_of_ne hz.1.2 hzP⟩, inner_smul_right, inner_smul_right,
        real_inner_comm]
    · intro z hz'
      rw [hz z fun h' => hz' ⟨Ioo_subset_Ioc_self h'.1, mem_univ _⟩, zero_smul, inner_zero_right]
  have h4 : ∀ᵐ z ∂phase P, z.1 ∈ Ioo 0 P := by
    have : ∀ᵐ t ∂(volume.restrict (Ioc 0 P)), t ∈ Ioo 0 P := by
      rw [restrict_Ioo_eq_restrict_Ioc.symm]; exact ae_restrict_mem measurableSet_Ioo
    exact Measure.quasiMeasurePreserving_fst.ae this
  have h5 : ∀ᵐ z ∂phase P, z ∈ Ioo 0 P ×ˢ {y : E3 | cylRad y ≠ 0} → A z = 0 := by
    rw [phase_eq]; exact ae_restrict_of_ae key
  filter_upwards [h4, h5, ae_axis P] with z a b c using b ⟨a, c⟩

end NoFeller.RayC
