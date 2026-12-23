-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PerIBP
public import NoFeller.RayExists.SimPhys

@[expose] public section

/-!
# Mollification of periodic functions
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

instance haar_st : (volume : Measure (ℝ × E3)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure E3)).IsAddHaarMeasure

/-- The mollification with the kernel `rr`. -/
noncomputable def mol (rr FF : ℝ × E3 → ℝ) (p : ℝ × E3) : ℝ := ∫ q, FF q * rr (p - q)

section
variable {per : ℝ}

/-- A periodic function that is integrable over one period and balls is locally integrable. -/
theorem loc_int_per (hP : 0 < per) {GG : ℝ × E3 → ℝ} (hG : ∀ t y, GG (t + per, y) = GG (t, y))
    (h : ∀ r : ℝ, IntegrableOn GG (univ ×ˢ Metric.closedBall 0 r) (perMeas per)) : LocallyIntegrable GG := by
  have e0 : perMeas per = (volume : Measure (ℝ × E3)).restrict (Ioc 0 per ×ˢ univ) := by
    rw [perMeas, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h0 : ∀ r : ℝ, IntegrableOn GG (Ioc 0 per ×ˢ Metric.closedBall 0 r) := by
    intro r
    have := h r
    rw [e0, IntegrableOn, Measure.restrict_restrict (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)] at this
    have e : (univ ×ˢ Metric.closedBall (0 : E3) r) ∩ (Ioc 0 per ×ˢ univ) = Ioc 0 per ×ˢ Metric.closedBall 0 r := by
      ext q; simp [and_comm]
    rwa [e] at this
  have h1 : ∀ (r : ℝ) (n : ℤ), IntegrableOn GG (Ioc (n * per) (n * per + per) ×ˢ Metric.closedBall 0 r) := by
    intro r n
    have mp : MeasurePreserving (fun q : ℝ × E3 => q + (n * per, 0)) volume volume :=
      measurePreserving_add_right volume _
    have me : MeasurableEmbedding fun q : ℝ × E3 => q + (n * per, 0) := measurableEmbedding_addRight _
    rw [← mp.integrableOn_comp_preimage me]
    have e1 : (GG ∘ fun q : ℝ × E3 => q + (n * per, 0)) = GG := by
      funext q
      have hper : Function.Periodic (fun t => GG (t, q.2)) per := fun t => hG t _
      have := hper.int_mul n q.1
      have e2 : q + ((n : ℝ) * per, 0) = (q.1 + n * per, q.2) := by ext <;> simp
      simp only [Function.comp, e2]; exact this
    have e2 : (fun q : ℝ × E3 => q + ((n : ℝ) * per, 0)) ⁻¹' (Ioc (n * per) (n * per + per) ×ˢ Metric.closedBall 0 r)
        = Ioc 0 per ×ˢ Metric.closedBall 0 r := by
      ext q
      simp only [mem_preimage, mem_prod, mem_Ioc, Prod.fst_add, Prod.snd_add, add_zero]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by linarith, by linarith⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by linarith, by linarith⟩, c⟩
    rw [e1, e2]
    exact h0 r
  have h2 : ∀ (r : ℝ) (N : ℕ), IntegrableOn GG (Ioc (-(N * per)) (N * per) ×ˢ Metric.closedBall 0 r) := by
    intro r N
    induction N with
    | zero => simp
    | succ N ih =>
      have a1 := h1 r (-(N + 1 : ℤ))
      have a2 := h1 r (N : ℤ)
      refine ((a1.union ih).union a2).mono_set ?_
      rintro ⟨t, y⟩ ⟨⟨b1, b2⟩, b3⟩
      push_cast at b1 b2 ⊢
      by_cases c1 : t ≤ -(N * per)
      · exact Or.inl (Or.inl ⟨⟨by simp only; linarith, by simp only; linarith⟩, b3⟩)
      · by_cases c2 : t ≤ N * per
        · exact Or.inl (Or.inr ⟨⟨not_le.1 c1, c2⟩, b3⟩)
        · exact Or.inr ⟨⟨not_le.1 c2, by simp only; linarith⟩, b3⟩
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (R / per)
  rw [div_lt_iff₀ hP] at hN
  refine (h2 R N).mono_set fun q hq => ?_
  have h3 := hR hq
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at h3
  have h4 := abs_le.1 (show |q.1| ≤ R from h3.1)
  exact ⟨⟨by linarith, by linarith⟩, by simpa using h3.2⟩

/-- The weak derivative tested with compactly supported tests. -/
theorem WD.cc (hP : 0 < per) {k : Fin 3} {ff gg : ℝ × E3 → ℝ} (h : WD per k ff gg)
    (pf : ∀ t y, ff (t + per, y) = ff (t, y)) (pg : ∀ t y, gg (t + per, y) = gg (t, y))
    (lf : LocallyIntegrable ff) (lg : LocallyIntegrable gg) {th : ℝ × E3 → ℝ} (hh : Cc th) :
    ∫ q, gg q * th q = -∫ q, ff q * dX k th q := by
  have mul_int : ∀ {F : ℝ × E3 → ℝ}, LocallyIntegrable F → ∀ {ta : ℝ × E3 → ℝ}, Cc ta →
      Integrable (fun q => F q * ta q) ((volume : Measure ℝ).prod (volume : Measure E3)) := by
    intro F lF ta ha
    have := lF.integrable_smul_right_of_hasCompactSupport ha.smooth.continuous ha.compact
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using this
  have unf : ∀ {F : ℝ × E3 → ℝ}, LocallyIntegrable F → (∀ t y, F (t + per, y) = F (t, y)) →
      ∀ {ta tb : ℝ × E3 → ℝ}, Cc ta → (∃ NN : ℤ, ∀ M : ℤ, NN ≤ M → ∀ p : ℝ × E3, p.1 ∈ Icc 0 per →
        tb p = ∑ n ∈ Finset.Icc (-M) M, ta (p.1 + n * per, p.2)) →
      ∫ t in Ioc 0 per, ∫ y, F (t, y) * tb (t, y) = ∫ q, F q * ta q := by
    intro F lF pF ta tb ha hb
    obtain ⟨NN, hN⟩ := hb
    obtain ⟨TT, hT0, hT⟩ := ha.time_bound
    obtain ⟨M0, hM0⟩ := exists_int_gt ((TT + per) / per)
    rw [div_lt_iff₀ hP] at hM0
    set M := max NN M0
    have hMM : (M0 : ℝ) * per ≤ M * per := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hP.le
    have key := unfold_st hP (FF := fun q => F q * ta q) (GG := fun q => F q * tb q) (mul_int lF ha) (TT := TT)
      (fun p hp => (hT p (right_ne_zero_of_mul hp)).1) (M := M) (by linarith) fun p hp => by
        have h1 := hN M (le_max_left _ _) p (Ioc_subset_Icc_self hp)
        have h2 : ∀ n : ℤ, F (p.1 + n * per, p.2) = F p := fun n => by
          have hper : Function.Periodic (fun t => F (t, p.2)) per := fun t => pF t _
          exact hper.int_mul n p.1
        simp only [h1, h2, Finset.mul_sum]
    rw [key, Measure.volume_eq_prod, integral_prod _ (mul_int lF ha)]
  have w := h _ (pz_pt hP hh)
  obtain ⟨N1, h1⟩ := pz_eventually hP hh
  obtain ⟨N2, h2⟩ := dX_pz hP hh
  rw [unf lg pg hh ⟨N1, fun M hM p hp => by
      have := (h1 M hM p hp).self_of_nhds
      simpa only [tsh, sub_neg_eq_add] using this⟩,
    unf lf pf (hh.dX k) ⟨N2, fun M hM p hp => (h2 M hM p hp).2.2.1 k⟩] at w
  exact w

/-! ### The mollified function -/

theorem mol_eq_conv (rr FF : ℝ × E3 → ℝ) : mol rr FF = convolution FF rr (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext p; rfl

theorem mol_eq_sub (rr FF : ℝ × E3 → ℝ) (p : ℝ × E3) : mol rr FF p = ∫ z, FF (p - z) * rr z := by
  rw [mol, ← integral_sub_left_eq_self _ volume p]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp

theorem mol_sp {rr FF : ℝ × E3 → ℝ} (hr : Cc rr) (lF : LocallyIntegrable FF)
    (pF : ∀ t y, FF (t + per, y) = FF (t, y)) : SP1 per (mol rr FF) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [mol_eq_conv]
    exact hr.compact.contDiff_convolution_right _ lF hr.smooth
  · rw [mol_eq_sub, mol_eq_sub]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    have : ((p.1 + per, p.2) : ℝ × E3) - z = (p.1 - z.1 + per, p.2 - z.2) := by
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_sub]; ring
    rw [this, pF]; rfl

/-- The derivative of the mollification is the mollification of the weak derivative. -/
theorem dX_mol (hP : 0 < per) {k : Fin 3} {ff gg : ℝ × E3 → ℝ} (h : WD per k ff gg)
    (pf : ∀ t y, ff (t + per, y) = ff (t, y)) (pg : ∀ t y, gg (t + per, y) = gg (t, y))
    (lf : LocallyIntegrable ff) (lg : LocallyIntegrable gg) {rr : ℝ × E3 → ℝ} (hr : Cc rr) (p : ℝ × E3) :
    dX k (mol rr ff) p = mol rr gg p := by
  have h1 := hr.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) lf
    (hr.smooth.of_le (by simp)) p
  have h2 : dX k (mol rr ff) p = mol (dX k rr) ff p := by
    rw [dX, mol_eq_conv, h1.fderiv, convolution_precompR_apply _ lf (hr.compact.fderiv ℝ)
      (hr.smooth.continuous_fderiv (by simp))]
    rfl
  have hq : Cc fun q => rr (p - q) := by
    refine ⟨hr.smooth.comp (contDiff_const.sub contDiff_id), ?_⟩
    exact hr.compact.comp_homeomorph (Homeomorph.subLeft p)
  have h3 : ∀ q, dX k (fun q => rr (p - q)) q = -dX k rr (p - q) := by
    intro q
    have hd := (hr.smooth.differentiable (by simp) (p - q)).hasFDerivAt.comp q ((hasFDerivAt_id q).const_sub p)
    have e : fderiv ℝ (fun q => rr (p - q)) q = _ := hd.fderiv
    rw [dX, e]; simp [dX]
  have h4 := h.cc hP pf pg lf lg hq
  rw [h2, mol, mol, h4, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [h3]; ring

end

end NoFeller.Ray
