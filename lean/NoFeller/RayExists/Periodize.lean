-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.SteklovWeak

@[expose] public section

/-!
# Periodic tests from compactly supported tests
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Smooth, periodic in time, with bounded support in space. -/
structure PT (per : ℝ) (th : ℝ × E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ th
  periodic : ∀ p : ℝ × E3, th (p.1 + per, p.2) = th p
  support : ∃ r, ∀ p : ℝ × E3, th p ≠ 0 → ‖p.2‖ ≤ r

/-- The periodic sum. -/
noncomputable def pz (per : ℝ) (th : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ := ∑ᶠ n : ℤ, th (pp.1 + n * per, pp.2)

theorem Cc.time_bound {th : ℝ × E3 → ℝ} (h : Cc th) : ∃ TT, 0 < TT ∧ ∀ p : ℝ × E3, th p ≠ 0 →
    |p.1| < TT ∧ ‖p.2‖ < TT := by
  obtain ⟨TT, h0, hr⟩ := h.compact.isCompact.isBounded.subset_ball_lt 0 0
  refine ⟨TT, h0, fun p hp => ?_⟩
  have h1 := hr (subset_tsupport _ hp)
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h1
  exact h1

section
variable {per : ℝ} {th : ℝ × E3 → ℝ}

/-- On a bounded time interval the periodic sum is a finite sum. -/
theorem pz_eq_sum (hP : 0 < per) {TT LL : ℝ} (hT : ∀ p : ℝ × E3, th p ≠ 0 → |p.1| < TT) {NN : ℤ}
    (hN : TT + LL ≤ NN * per) (p : ℝ × E3) (hp : |p.1| ≤ LL) :
    pz per th p = ∑ n ∈ Finset.Icc (-NN) NN, th (p.1 + n * per, p.2) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  have h1 := hT _ hn
  simp only at h1
  rw [Finset.coe_Icc]
  rw [abs_lt] at h1
  rw [abs_le] at hp
  constructor
  · have : (-NN : ℝ) * per < (n : ℝ) * per + per * 0 := by nlinarith
    have h2 : (-NN : ℝ) < n := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast h2.le
  · have h2 : (n : ℝ) < NN := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast h2.le

theorem pz_periodic (p : ℝ × E3) : pz per th (p.1 + per, p.2) = pz per th p := by
  simp only [pz]
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun n : ℤ => th (p.1 + n * per, p.2))]
  refine finsum_congr fun n => ?_
  simp only [Equiv.coe_addRight]
  push_cast
  congr 2; ring

theorem pz_shift (m : ℤ) (p : ℝ × E3) : pz per th (p.1 + m * per, p.2) = pz per th p := by
  simp only [pz]
  rw [← finsum_comp_equiv (Equiv.addRight m) (f := fun n : ℤ => th (p.1 + n * per, p.2))]
  refine finsum_congr fun n => ?_
  simp only [Equiv.coe_addRight]
  push_cast
  congr 2; ring

/-- The finite sum near a time in the first period. -/
theorem pz_eventually (hP : 0 < per) (h : Cc th) : ∃ NN : ℤ, ∀ M : ℤ, NN ≤ M → ∀ p : ℝ × E3,
    p.1 ∈ Icc 0 per → pz per th =ᶠ[𝓝 p] fun q => ∑ n ∈ Finset.Icc (-M) M, tsh (-(n * per)) th q := by
  obtain ⟨TT, hT0, hT⟩ := h.time_bound
  obtain ⟨NN, hN⟩ := exists_int_gt ((TT + (per + 1)) / per)
  rw [div_lt_iff₀ hP] at hN
  refine ⟨NN, fun M hM p hp => ?_⟩
  have o1 : {q : ℝ × E3 | |q.1| < per + 1} ∈ 𝓝 p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      simp only [mem_setOf_eq]; rw [abs_of_nonneg hp.1]; linarith [hp.2])
  filter_upwards [o1] with q hq
  have hM' : (NN : ℝ) * per ≤ M * per := mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hP.le
  rw [pz_eq_sum hP (LL := per + 1) (fun p hp => (hT p hp).1) (NN := M) (by linarith) q (le_of_lt hq)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [tsh, sub_neg_eq_add]

theorem Cc.finset_sum {EE II : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] (SS : Finset II)
    {p1 : II → EE → ℝ} (h : ∀ i, Cc (p1 i)) : Cc fun x => ∑ i ∈ SS, p1 i x := by
  classical
  induction SS using Finset.induction_on with
  | empty => simpa using (⟨contDiff_const, HasCompactSupport.zero⟩ : Cc fun _ : EE => (0 : ℝ))
  | insert a S ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

/-- A shift of the time into the first period. -/
theorem exists_shift (hP : 0 < per) (t : ℝ) : ∃ m : ℤ, t + m * per ∈ Icc 0 per := by
  refine ⟨-⌊t / per⌋, ?_⟩
  push_cast
  have h1 := Int.floor_le (t / per)
  have h2 := Int.lt_floor_add_one (t / per)
  rw [le_div_iff₀ hP] at h1
  rw [div_lt_iff₀ hP] at h2
  constructor <;> nlinarith

theorem pz_pt (hP : 0 < per) (h : Cc th) : PT per (pz per th) := by
  obtain ⟨NN, hN⟩ := pz_eventually hP h
  obtain ⟨TT, hT0, hT⟩ := h.time_bound
  refine ⟨?_, pz_periodic, TT, fun p hp => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨m, hm⟩ := exists_shift hP p.1
    have h1 : ContDiffAt ℝ ∞ (pz per th) (p.1 + m * per, p.2) := by
      have := hN NN le_rfl (p.1 + m * per, p.2) hm
      exact ((Cc.finset_sum (Finset.Icc (-NN) NN) fun n : ℤ => h.tsh (-((n : ℝ) * per))).smooth.contDiffAt).congr_of_eventuallyEq this
    have h2 : pz per th = pz per th ∘ fun q : ℝ × E3 => (q.1 + m * per, q.2) :=
      funext fun q => (pz_shift m q).symm
    rw [h2]
    exact h1.comp p (by fun_prop)
  · by_contra hc
    refine hp (finsum_eq_zero_of_forall_eq_zero fun n => ?_)
    by_contra h1
    exact hc (hT _ h1).2.le

/-- Derivatives of the periodic sum in the first period. -/
theorem dX_pz (hP : 0 < per) (h : Cc th) : ∃ NN : ℤ, ∀ M : ℤ, NN ≤ M → ∀ p : ℝ × E3, p.1 ∈ Icc 0 per →
    pz per th p = ∑ n ∈ Finset.Icc (-M) M, th (p.1 + n * per, p.2) ∧
    dT (pz per th) p = ∑ n ∈ Finset.Icc (-M) M, dT th (p.1 + n * per, p.2) ∧
    (∀ k, dX k (pz per th) p = ∑ n ∈ Finset.Icc (-M) M, dX k th (p.1 + n * per, p.2)) ∧
    ∀ k, dX k (dX k (pz per th)) p = ∑ n ∈ Finset.Icc (-M) M, dX k (dX k th) (p.1 + n * per, p.2) := by
  obtain ⟨NN, hN⟩ := pz_eventually hP h
  refine ⟨NN, fun M hM p hp => ?_⟩
  have e0 := hN M hM p hp
  have sumd : ∀ {ps : ℤ → ℝ × E3 → ℝ}, (∀ n, Cc (ps n)) → ∀ q vv : ℝ × E3,
      fderiv ℝ (fun x => ∑ n ∈ Finset.Icc (-M) M, ps n x) q vv = ∑ n ∈ Finset.Icc (-M) M, fderiv ℝ (ps n) q vv := by
    intro ps hps q vv
    rw [fderiv_fun_sum fun n _ => (hps n).smooth.differentiable (by simp) q]
    simp
  have t1 : ∀ (th : ℝ × E3 → ℝ) (n : ℤ) (q : ℝ × E3), tsh (-(n * per)) th q = th (q.1 + n * per, q.2) :=
    fun th n q => by rw [tsh, sub_neg_eq_add]
  have d1 : ∀ k, dX k (pz per th) =ᶠ[𝓝 p] fun q => ∑ n ∈ Finset.Icc (-M) M, tsh (-(n * per)) (dX k th) q := by
    intro k
    filter_upwards [e0.eventuallyEq_nhds] with q hq
    rw [dX, hq.fderiv_eq, sumd fun n => h.tsh _]
    exact Finset.sum_congr rfl fun n _ => congrFun (dX_tsh (-(n * per)) th k) q
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_⟩
  · rw [e0.self_of_nhds]; exact Finset.sum_congr rfl fun n _ => t1 _ _ _
  · rw [dT, e0.fderiv_eq, sumd fun n => h.tsh _]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (congrFun (dT_tsh (-(n * per)) th) p).trans (t1 _ _ _)
  · rw [(d1 k).self_of_nhds]; exact Finset.sum_congr rfl fun n _ => t1 _ _ _
  · rw [dX, (d1 k).fderiv_eq, sumd fun n => (h.dX k).tsh _]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (congrFun (dX_tsh (-(n * per)) (dX k th) k) p).trans (t1 _ _ _)

/-- Unfolding of the integral over a period. -/
theorem unfold_period (hP : 0 < per) {mm : ℝ → ℝ} (hm : Integrable mm) {TT : ℝ} (hT : ∀ t, mm t ≠ 0 → |t| < TT)
    {NN : ℤ} (hN : TT + per ≤ NN * per) :
    ∑ n ∈ Finset.Icc (-NN) NN, ∫ t in Ioc 0 per, mm (t + n * per) = ∫ t, mm t := by
  have h1 : Integrable fun s => mm (per * s) := hm.comp_mul_left' hP.ne'
  have h2 := h1.hasSum_intervalIntegral_comp_add_int
  have e1 : ∀ n : ℤ, ∫ s in (0 : ℝ)..1, mm (per * (s + n)) = per⁻¹ * ∫ t in Ioc 0 per, mm (t + n * per) := by
    intro n
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun t => mm (t + n * per)) hP.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    rw [← intervalIntegral.integral_of_le hP.le, ← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1; ring
  have e2 : ∫ s, mm (per * s) = per⁻¹ * ∫ t, mm t := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hP), smul_eq_mul]
  simp only [e1] at h2
  rw [e2] at h2
  have z : ∀ n ∉ Finset.Icc (-NN) NN, per⁻¹ * ∫ t in Ioc 0 per, mm (t + n * per) = 0 := by
    intro n hn
    have : ∫ t in Ioc 0 per, mm (t + n * per) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      by_contra hc
      have h3 := hT _ hc
      rw [abs_lt] at h3
      refine hn (Finset.mem_Icc.2 ⟨?_, ?_⟩)
      · have : (-NN : ℝ) < n := by
          by_contra h4; push Not at h4
          nlinarith [ht.2]
        exact_mod_cast this.le
      · have : (n : ℝ) < NN := by
          by_contra h4; push Not at h4
          nlinarith [ht.1]
        exact_mod_cast this.le
    rw [this, mul_zero]
  have h4 := h2.unique (hasSum_sum_of_ne_finset_zero z)
  rw [← Finset.mul_sum] at h4
  exact (mul_left_cancel₀ (inv_ne_zero hP.ne') h4).symm

end

end NoFeller.Ray
