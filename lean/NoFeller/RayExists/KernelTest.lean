-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Kernel

@[expose] public section

/-!
# The kernel against test functions, and the backward heat equation for tests
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Smooth functions with compact support. -/
structure Cc {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] (psi : EE → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ psi
  compact : HasCompactSupport psi

theorem Cc.deriv {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {psi : EE → ℝ} (h : Cc psi)
    (ee : EE) : Cc fun x => fderiv ℝ psi x ee :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.compact.fderiv_apply ℝ ee⟩

theorem Cc.affine {psi : E3 → ℝ} (h : Cc psi) (yy : E3) {al : ℝ} (ha : al ≠ 0) :
    Cc fun z => psi (yy + al • z) :=
  ⟨h.smooth.comp (contDiff_const.add (contDiff_const_smul al)),
    h.compact.comp_homeomorph ((Homeomorph.smulOfNeZero al ha).trans (Homeomorph.addLeft yy))⟩

theorem Cc.integrable_mul {psi GG : E3 → ℝ} (h : Cc psi) (hG : Continuous GG) :
    Integrable fun z => GG z * psi z :=
  (hG.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left

theorem Cc.bounded {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {psi : EE → ℝ}
    (h : Cc psi) : ∃ CC : ℝ, 0 ≤ CC ∧ ∀ x, |psi x| ≤ CC := by
  obtain ⟨CC, hC⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  exact ⟨CC, (norm_nonneg _).trans (hC 0), hC⟩

/-- Integration by parts with dilations. -/
theorem ibp {GG psi : E3 → ℝ} (hG : ContDiff ℝ ∞ GG) (h : Cc psi) (cc : ℝ) {al : ℝ} (ha : al ≠ 0)
    (yy : E3) (i : Fin 3) :
    cc * ∫ z, fderiv ℝ GG (cc • z) (ue i) * psi (yy + al • z)
      = -(al * ∫ z, GG (cc • z) * fderiv ℝ psi (yy + al • z) (ue i)) := by
  have h1 := h.affine yy ha
  have h2 := (h.deriv (ue i)).affine yy ha
  have dG : ∀ z, fderiv ℝ (fun z => GG (cc • z)) z (ue i) = cc * fderiv ℝ GG (cc • z) (ue i) := by
    intro z
    have := ((hG.differentiable (by simp) (cc • z)).hasFDerivAt).comp z
      ((hasFDerivAt_id z).const_smul cc)
    have e : fderiv ℝ (fun z => GG (cc • z)) z = _ := this.fderiv
    rw [e]; simp
  have dp : ∀ z, fderiv ℝ (fun z => psi (yy + al • z)) z (ue i)
      = al * fderiv ℝ psi (yy + al • z) (ue i) := by
    intro z
    have := ((h.smooth.differentiable (by simp) (yy + al • z)).hasFDerivAt).comp z
      (((hasFDerivAt_id z).const_smul al).const_add yy)
    have e : fderiv ℝ (fun z => psi (yy + al • z)) z = _ := this.fderiv
    rw [e]; simp
  have cG : Continuous fun z : E3 => GG (cc • z) := hG.continuous.comp (by fun_prop)
  have cG' : Continuous fun z : E3 => fderiv ℝ GG (cc • z) (ue i) :=
    ((hG.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := fun z => GG (cc • z)) (g := fun z => psi (yy + al • z)) (v := ue i) ?_ ?_ ?_
    (fun z _ => (hG.differentiable (by simp) _).comp z (by fun_prop))
    (fun z _ => (h1.smooth.differentiable (by simp)) z)
  · simp only [dG, dp] at key
    rw [← integral_const_mul, ← integral_const_mul]
    have e1 : ∀ z, cc * (fderiv ℝ GG (cc • z) (ue i) * psi (yy + al • z))
        = cc * fderiv ℝ GG (cc • z) (ue i) * psi (yy + al • z) := fun z => by ring
    have e2 : ∀ z, al * (GG (cc • z) * fderiv ℝ psi (yy + al • z) (ue i))
        = GG (cc • z) * (al * fderiv ℝ psi (yy + al • z) (ue i)) := fun z => by ring
    simp only [e1, e2]
    linarith
  · simp only [dG]; exact h1.integrable_mul (continuous_const.mul cG')
  · simp only [dp]
    refine (h2.integrable_mul (cG.mul (continuous_const (y := al)))).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply]; ring
  · exact h1.integrable_mul cG

/-! ### The nonlocal part -/

theorem kb_pair {psi : E3 → ℝ} (h : Cc psi) {al : ℝ} (ha : al ≠ 0) (yy : E3) (i j k : Fin 3) :
    Integrable (fun r => rh r ^ 6 * ∫ z, gc i j k (rh r • z) * psi (yy + al • z))
      (volume.restrict (Ioi (1 : ℝ))) ∧
    ∫ z, kb i j k z * psi (yy + al • z)
      = ∫ r in Ioi (1 : ℝ), rh r ^ 6 * ∫ z, gc i j k (rh r • z) * psi (yy + al • z) := by
  have h1 := h.affine yy ha
  obtain ⟨CC, hC0, hC⟩ := h1.bounded
  have hj : Integrable (fun pp : ℝ × E3 => rh pp.1 ^ 6 * gc i j k (rh pp.1 • pp.2) *
      psi (yy + al • pp.2)) ((volume.restrict (Ioi (1 : ℝ))).prod volume) :=
    (kb_joint i j k).mul_bdd (c := CC) (h1.smooth.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun pp => hC pp.2)
  have e : ∀ r, rh r ^ 6 * ∫ z, gc i j k (rh r • z) * psi (yy + al • z)
      = ∫ z, rh r ^ 6 * gc i j k (rh r • z) * psi (yy + al • z) := fun r => by
    rw [← integral_const_mul]; simp only [mul_assoc]
  simp only [e]
  refine ⟨hj.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun r z => rh r ^ 6 * gc i j k (rh r • z) * psi (yy + al • z)) hj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [kb]
  rw [integral_mul_const]

/-- The nonlocal part of the kernel does not see solenoidal tests. -/
theorem kb_solenoidal {et : Fin 3 → E3 → ℝ} (h : ∀ i, Cc (et i))
    (hd : ∀ x, ∑ i, fderiv ℝ (et i) x (ue i) = 0) {al : ℝ} (ha : al ≠ 0) (yy : E3) (j k : Fin 3) :
    ∑ i, ∫ z, kb i j k z * et i (yy + al • z) = 0 := by
  simp only [fun i => (kb_pair (h i) ha yy i j k).2]
  rw [← integral_finset_sum _ fun i _ => (kb_pair (h i) ha yy i j k).1]
  refine (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_)).trans
    (integral_zero ℝ ℝ)
  have r0 := rh_pos (one_pos.trans hr)
  have e : ∀ i, rh r * ∫ z, gc i j k (rh r • z) * et i (yy + al • z)
      = -(al * ∫ z, gb j k (rh r • z) * fderiv ℝ (et i) (yy + al • z) (ue i)) := fun i => by
    have := ibp (contDiff_gb j k) (h i) (rh r) ha yy i
    simpa only [fderiv_gb] using this
  have s : ∑ i, rh r * ∫ z, gc i j k (rh r • z) * et i (yy + al • z) = 0 := by
    have hi : ∀ i, Integrable fun z => gb j k (rh r • z) * fderiv ℝ (et i) (yy + al • z) (ue i) :=
      fun i => (((h i).deriv (ue i)).affine yy ha).integrable_mul
        ((contDiff_gb j k).continuous.comp (by fun_prop : Continuous fun z : E3 => rh r • z))
    simp only [e]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← integral_finset_sum _ fun i _ => hi i]
    simp only [← Finset.mul_sum, hd, mul_zero, integral_zero, neg_zero]
  calc ∑ i, rh r ^ 6 * ∫ z, gc i j k (rh r • z) * et i (yy + al • z)
      = rh r ^ 5 * ∑ i, rh r * ∫ z, gc i j k (rh r • z) * et i (yy + al • z) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [s, mul_zero]

theorem hasDerivAt_rh {r : ℝ} (h : 0 < r) : HasDerivAt rh (-(1 / 2) * rh r ^ 3) r := by
  have h0 : √r ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have := (Real.hasDerivAt_sqrt h.ne').inv h0
  refine this.congr_deriv ?_
  rw [rh]; field_simp

/-- `∫_1^∞ r^{-7/2} (Δ ∂_j ∂_k g)(z/√r) dr = -∂_j ∂_k g(z)`. -/
theorem integral_ge (z : E3) (j k : Fin 3) :
    IntegrableOn (fun r => rh r ^ 7 * ∑ i, ge i i j k (rh r • z)) (Ioi (1 : ℝ)) ∧
    ∫ r in Ioi (1 : ℝ), rh r ^ 7 * ∑ i, ge i i j k (rh r • z) = -gb j k z := by
  have hd : ∀ r ∈ Ici (1 : ℝ), HasDerivAt (fun r => rh r ^ 5 * gb j k (rh r • z))
      (rh r ^ 7 * ∑ i, ge i i j k (rh r • z)) r := by
    intro r hr
    have r0 : (0 : ℝ) < r := one_pos.trans_le hr
    have d1 := hasDerivAt_rh r0
    have d2 := ((contDiff_gb j k).differentiable (by simp) (rh r • z)).hasFDerivAt.comp_hasDerivAt r
      (d1.smul_const z)
    refine ((d1.pow 5).mul d2).congr_deriv ?_
    have e : fderiv ℝ (gb j k) (rh r • z) ((-(1 / 2) * rh r ^ 3) • z)
        = (-(1 / 2) * rh r ^ 3) * ∑ i, z i * gc i j k (rh r • z) := by
      rw [map_smul, smul_eq_mul]
      congr 1
      have ez : z = ∑ i : Fin 3, z i • ue i := by
        ext l; fin_cases l <;> simp [Fin.sum_univ_three]
      conv_lhs => rw [ez, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, fderiv_gb]
      congr 2
      exact congrArg (fun y => rh r • y) ez.symm
    simp only [Function.comp, Pi.pow_apply]
    rw [e, sum_ge]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    push_cast
    ring
  have hi : IntegrableOn (fun r => rh r ^ 7 * ∑ i, ge i i j k (rh r • z)) (Ioi (1 : ℝ)) := by
    choose C0 _ hC using fun i => (ge_facts i i j k).1
    have hb : ∀ r, |∑ i, ge i i j k (rh r • z)| ≤ ∑ i, C0 i := fun r =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i _)
    refine (rh_pow_integrable (nn := 7) (by norm_num)).mul_bdd (c := ∑ i, C0 i) ?_
      (Eventually.of_forall hb)
    have : ∀ i, Measurable fun r => ge i i j k (rh r • z) := fun i =>
      (contDiff_ge i i j k).continuous.measurable.comp (measurable_rh.smul_const z)
    exact (Finset.measurable_fun_sum _ fun i _ => this i).aestronglyMeasurable
  refine ⟨hi, ?_⟩
  have lim : Tendsto (fun r => rh r ^ 5 * gb j k (rh r • z)) atTop (𝓝 0) := by
    obtain ⟨C0, hC0, hC⟩ := (gb_facts j k).1
    have t0 : Tendsto rh atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have t1 : Tendsto (fun r => rh r ^ 5 * C0) atTop (𝓝 0) := by
      have := (t0.pow 5).mul_const C0
      simpa using this
    refine squeeze_zero_norm' ?_ t1
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_mul, Real.norm_of_nonneg (pow_pos (rh_pos hr) 5).le]
    exact mul_le_mul_of_nonneg_left (hC _) (pow_pos (rh_pos hr) 5).le
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi lim]
  simp [rh]

/-- The kernel is divergence free. -/
theorem kker_div {phi : E3 → ℝ} (h : Cc phi) {al : ℝ} (ha : al ≠ 0) (yy : E3) (j k : Fin 3) :
    ∑ i, ∫ z, kker i j k z * fderiv ℝ phi (yy + al • z) (ue i) = 0 := by
  have hh := fun i : Fin 3 => h.deriv (ue i)
  have h1 := h.affine yy ha
  obtain ⟨CC, hC0, hC⟩ := h1.bounded
  -- the local part
  have p1 : al * ∑ i, ∫ z, dl i j * ga k z * fderiv ℝ phi (yy + al • z) (ue i)
      = -∫ z, gb j k z * phi (yy + al • z) := by
    have e : ∑ i, ∫ z, dl i j * ga k z * fderiv ℝ phi (yy + al • z) (ue i)
        = ∫ z, ga k z * fderiv ℝ phi (yy + al • z) (ue j) := by
      have : ∀ i, ∫ z, dl i j * ga k z * fderiv ℝ phi (yy + al • z) (ue i)
          = dl i j * ∫ z, ga k z * fderiv ℝ phi (yy + al • z) (ue i) := fun i => by
        rw [← integral_const_mul]; simp only [mul_assoc]
      simp only [this]
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [dl, ite_eq_right hb, zero_mul]) (by simp)]
      rw [dl, ite_eq_left rfl, one_mul]
    rw [e]
    have := ibp (contDiff_ga k) h 1 ha yy j
    simp only [one_smul, one_mul, fderiv_ga] at this
    linarith
  -- the nonlocal part
  have p2 : al * ∑ i, ∫ z, kb i j k z * fderiv ℝ phi (yy + al • z) (ue i)
      = ∫ z, gb j k z * phi (yy + al • z) := by
    simp only [fun i => (kb_pair (hh i) ha yy i j k).2]
    rw [← integral_finset_sum _ fun i _ => (kb_pair (hh i) ha yy i j k).1, ← integral_const_mul]
    have q1 : ∀ r ∈ Ioi (1 : ℝ), al * ∑ i, rh r ^ 6 * ∫ z, gc i j k (rh r • z)
          * fderiv ℝ phi (yy + al • z) (ue i)
        = -∫ z, (rh r ^ 7 * ∑ i, ge i i j k (rh r • z)) * phi (yy + al • z) := by
      intro r hr
      have e : ∀ i, al * ∫ z, gc i j k (rh r • z) * fderiv ℝ phi (yy + al • z) (ue i)
          = -(rh r * ∫ z, ge i i j k (rh r • z) * phi (yy + al • z)) := fun i => by
        have := ibp (contDiff_gc i j k) h (rh r) ha yy i
        simp only [fderiv_gc] at this
        linarith
      calc _ = rh r ^ 6 * ∑ i, al * ∫ z, gc i j k (rh r • z) * fderiv ℝ phi (yy + al • z) (ue i) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = -(rh r ^ 7 * ∑ i, ∫ z, ge i i j k (rh r • z) * phi (yy + al • z)) := by
            simp only [e]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
        _ = _ := by
            have hi : ∀ i, Integrable fun z => ge i i j k (rh r • z) * phi (yy + al • z) :=
              fun i => h1.integrable_mul ((contDiff_ge i i j k).continuous.comp
                (by fun_prop : Continuous fun z : E3 => rh r • z))
            rw [← integral_finset_sum _ fun i _ => hi i, ← integral_const_mul]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi q1, integral_neg]
    have hj : Integrable (fun pp : ℝ × E3 => (rh pp.1 ^ 7 * ∑ i, ge i i j k (rh pp.1 • pp.2)) *
        phi (yy + al • pp.2)) ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
      choose C0 hC0' hC' using fun i => (ge_facts i i j k).1
      have hb : ∀ y : E3, |∑ i, ge i i j k y| ≤ ∑ i, C0 i := fun y =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC' i _)
      have base : Integrable (fun pp : ℝ × E3 => rh pp.1 ^ 7 * phi (yy + al • pp.2))
          ((volume.restrict (Ioi (1 : ℝ))).prod volume) :=
        (rh_pow_integrable (nn := 7) (by norm_num)).mul_prod
          (h1.smooth.continuous.integrable_of_hasCompactSupport h1.compact)
      have m1 : Measurable fun pp : ℝ × E3 => ∑ i, ge i i j k (rh pp.1 • pp.2) :=
        Finset.measurable_fun_sum _ fun i _ => (contDiff_ge i i j k).continuous.measurable.comp
          ((measurable_rh.comp measurable_fst).smul measurable_snd)
      refine (base.mul_bdd (c := ∑ i, C0 i) m1.aestronglyMeasurable
        (Eventually.of_forall fun pp => hb _)).congr (Eventually.of_forall fun pp => ?_)
      simp only; ring
    rw [integral_integral_swap (f := fun r z => (rh r ^ 7 * ∑ i, ge i i j k (rh r • z)) *
      phi (yy + al • z)) hj, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_mul_const, (integral_ge z j k).2]; ring
  have sp : ∀ i, ∫ z, kker i j k z * fderiv ℝ phi (yy + al • z) (ue i)
      = (∫ z, dl i j * ga k z * fderiv ℝ phi (yy + al • z) (ue i))
        + ∫ z, kb i j k z * fderiv ℝ phi (yy + al • z) (ue i) := fun i => by
    have h2 := (hh i).affine yy ha
    obtain ⟨C2, _, hC2⟩ := h2.bounded
    rw [← integral_add]
    · simp only [kker, add_mul]
    · exact h2.integrable_mul ((contDiff_ga k).continuous.const_mul _)
    · exact (integrable_kb i j k).mul_bdd (c := C2) h2.smooth.continuous.aestronglyMeasurable
        (Eventually.of_forall hC2)
  have tot : al * ∑ i, ∫ z, kker i j k z * fderiv ℝ phi (yy + al • z) (ue i) = 0 := by
    simp only [sp]
    rw [Finset.sum_add_distrib, mul_add, p1, p2]; ring
  exact (mul_eq_zero.1 tot).resolve_left ha

end NoFeller.Ray
