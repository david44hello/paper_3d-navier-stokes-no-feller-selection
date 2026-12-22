-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PotPair

@[expose] public section

/-!
# The potential `∫ e^{cΔ} P div G(t - c) dc` against tests
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The components of the potential `∫_0^τ e^{cΔ} P div G(t - c) dc`. -/
noncomputable def ptn (GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (tau tt : ℝ) (xx : E3) : ℝ :=
  ∑ j, ∑ k, pot (fun z r x => kker i j k z * GG r x j k) tau tt xx

/-- The kernel against a solenoidal test. -/
theorem bracket_sol {zt : Fin 3 → E3 → ℝ} (h : ∀ i, Cc (zt i))
    (hd : ∀ x, ∑ i, fderiv ℝ (zt i) x (ue i) = 0) {cc : ℝ} (hc : 0 < cc) (y : E3) (j k : Fin 3) :
    ∑ i, ∫ z, kker i j k z * zt i (y + √cc • z)
      = -(√cc * ht cc (fun x => fderiv ℝ (zt j) x (ue k)) y) := by
  have s0 := (Real.sqrt_pos.2 hc).ne'
  have sp : ∀ i, ∫ z, kker i j k z * zt i (y + √cc • z)
      = dl i j * (∫ z, ga k z * zt i (y + √cc • z)) + ∫ z, kb i j k z * zt i (y + √cc • z) := fun i => by
    have h2 := (h i).affine y s0
    obtain ⟨C2, _, hC2⟩ := h2.bounded
    rw [← integral_const_mul, ← integral_add]
    · simp only [kker, add_mul, mul_assoc]
    · exact (h2.integrable_mul (contDiff_ga k).continuous).const_mul _
    · exact (integrable_kb i j k).mul_bdd (c := C2) h2.smooth.continuous.aestronglyMeasurable
        (Eventually.of_forall hC2)
  simp only [sp]
  rw [Finset.sum_add_distrib, kb_solenoidal h hd s0 y j k, add_zero,
    Finset.sum_eq_single j (fun b _ hb => by rw [dl, ite_eq_right hb, zero_mul]) (by simp),
    dl, ite_eq_left rfl, one_mul]
  have := ibp contDiff_gs (h j) 1 s0 y k
  simp only [one_smul, one_mul, fderiv_gs_ue] at this
  rw [this, ← ht_eq_add cc (fun x => fderiv ℝ (zt j) x (ue k))]

section
variable {GG : ℝ → E3 → Fin 3 → Fin 3 → ℝ} {AA : ℝ}

/-- The pairing with a vector test. -/
theorem ptn_pair (hG : ∀ j k, L2F (fun r x => GG r x j k) AA) {zt : Fin 3 → E3 → ℝ}
    (h : ∀ i, Cc (zt i)) {tau : ℝ} (h0 : 0 ≤ tau) (tt : ℝ) :
    (∀ i, Integrable fun x => ptn GG i tau tt x * zt i x) ∧
    ∫ x, ∑ i, ptn GG i tau tt x * zt i x = ∫ c in Ioo (0 : ℝ) tau,
      ∑ j, ∑ k, ∫ y, (√c)⁻¹ * (GG (tt - c) y j k * ∑ i, ∫ z, kker i j k z * zt i (y + √c • z)) := by
  choose rho MM _ hz using fun i => (h i).tb
  have key := fun i j k =>
    pot_pair (integrable_kker i j k) (sm_kker i j k).measurable (hG j k) (hz i) h0 tt
  have int1 : ∀ i, Integrable fun x => ptn GG i tau tt x * zt i x := fun i => by
    simp only [ptn, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (key i j k).1
  refine ⟨int1, ?_⟩
  rw [integral_finset_sum _ fun i _ => int1 i]
  have e1 : ∀ i, ∫ x, ptn GG i tau tt x * zt i x
      = ∑ j, ∑ k, ∫ c in Ioo (0 : ℝ) tau, (√c)⁻¹ * ∫ y, GG (tt - c) y j k *
        ∫ z, kker i j k z * zt i (y + √c • z) := fun i => by
    simp only [ptn, Finset.sum_mul]
    rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => (key i j k).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun k _ => (key i j k).1]
    exact Finset.sum_congr rfl fun k _ => (key i j k).2.2.2
  simp only [e1]
  have e2 : ∀ᵐ c ∂(volume.restrict (Ioo (0 : ℝ) tau)),
      ∑ j, ∑ k, ∫ y, (√c)⁻¹ * (GG (tt - c) y j k * ∑ i, ∫ z, kker i j k z * zt i (y + √c • z))
      = ∑ i, ∑ j, ∑ k, (√c)⁻¹ * ∫ y, GG (tt - c) y j k * ∫ z, kker i j k z * zt i (y + √c • z) := by
    have hh := ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k => (key i j k).2.2.1
    filter_upwards [hh] with c hc
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => ∑ k, _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    rw [integral_finset_sum _ fun i _ => hc i j k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  rw [integral_congr_ae e2, integral_finset_sum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => (key i j k).2.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => (key i j k).2.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ => (key i j k).2.1]

/-- Against a solenoidal test. -/
theorem ptn_pair_sol (hG : ∀ j k, L2F (fun r x => GG r x j k) AA) {zt : Fin 3 → E3 → ℝ}
    (h : ∀ i, Cc (zt i)) (hd : ∀ x, ∑ i, fderiv ℝ (zt i) x (ue i) = 0) {tau : ℝ} (h0 : 0 ≤ tau)
    (tt : ℝ) : ∫ x, ∑ i, ptn GG i tau tt x * zt i x = -∫ c in Ioo (0 : ℝ) tau,
      ∑ j, ∑ k, ∫ y, GG (tt - c) y j k * ht c (fun x => fderiv ℝ (zt j) x (ue k)) y := by
  rw [(ptn_pair hG h h0 tt).2, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
  have s0 := (Real.sqrt_pos.2 hc.1).ne'
  simp only [← Finset.sum_neg_distrib, ← integral_neg]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [bracket_sol h hd hc.1 y j k]
  field_simp

/-- The potential is weakly divergence free. -/
theorem ptn_pair_grad (hG : ∀ j k, L2F (fun r x => GG r x j k) AA) {phi : E3 → ℝ} (h : Cc phi)
    {tau : ℝ} (h0 : 0 ≤ tau) (tt : ℝ) :
    ∫ x, ∑ i, ptn GG i tau tt x * fderiv ℝ phi x (ue i) = 0 := by
  rw [(ptn_pair hG (fun i => h.deriv (ue i)) h0 tt).2]
  refine (setIntegral_congr_fun measurableSet_Ioo fun c hc => ?_).trans (integral_zero ℝ ℝ)
  have s0 := (Real.sqrt_pos.2 hc.1).ne'
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero E3 ℝ)
  rw [kker_div h s0 y j k, mul_zero, mul_zero]

/-- The potential is measurable in space. -/
theorem measurable_ptn (hG : ∀ j k, L2F (fun r x => GG r x j k) AA) (i : Fin 3) (tau tt : ℝ) :
    Measurable (ptn GG i tau tt) := by
  refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => ?_
  refine (StronglyMeasurable.integral_prod_right (f := fun (x : E3) (pp : ℝ × E3) =>
    (√pp.1)⁻¹ • (kker i j k pp.2 * GG (tt - pp.1) (x - √pp.1 • pp.2) j k)) ?_).measurable
  have m1 := (sm_kker i j k).measurable
  have m2 := (hG j k).sm.comp (by fun_prop : Measurable fun qq : E3 × (ℝ × E3) =>
    (tt - qq.2.1, qq.1 - √qq.2.1 • qq.2.2))
  exact ((by fun_prop : Measurable fun qq : E3 × (ℝ × E3) => (√qq.2.1)⁻¹).smul
    ((m1.comp (by fun_prop)).mul m2)).stronglyMeasurable

/-- The mass of the kernel. -/
noncomputable def kmass : ℝ≥0∞ := ∑ i, ∑ j, ∑ k, ∫⁻ z, ‖kker i j k z‖ₑ

theorem kmass_lt : kmass < ⊤ :=
  ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => ENNReal.sum_lt_top.2 fun k _ =>
    (integrable_kker i j k).2

/-- One term of the potential in a norm. -/
theorem IsNorm.pot_kker_le {NN : (E3 → ℝ≥0∞) → ℝ≥0∞} (hN : IsNorm NN) (i j k : Fin 3)
    {gg : ℝ → E3 → ℝ} (mg : Measurable (Function.uncurry gg)) {beta : ℝ → ℝ≥0∞} (mb : Measurable beta)
    {tau tt : ℝ} (hb : ∀ c ∈ Ioo (0 : ℝ) tau, NN (fun x => ‖gg (tt - c) x‖ₑ) ≤ beta (tt - c)) :
    NN (fun x => ‖pot (fun z r x => kker i j k z * gg r x) tau tt x‖ₑ)
      ≤ (∫⁻ z, ‖kker i j k z‖ₑ) * ∫⁻ c in Ioo (0 : ℝ) tau, ENNReal.ofReal (√c)⁻¹ * beta (tt - c) := by
  have m1 := (sm_kker i j k).measurable
  refine hN.pot_le (HH := fun z r x => kker i j k z * gg r x) (tt := tt) (AA := Ioo (0 : ℝ) tau)
    (((m1.comp measurable_fst).mul (mg.comp measurable_snd)).stronglyMeasurable) measurableSet_Ioo
    m1.enorm mb fun z c hc => ?_
  simp only [enorm_mul]
  have ms : Measurable fun x => ‖gg (tt - c) x‖ₑ := (mg.comp measurable_prodMk_left).enorm
  rw [hN.smul _ ms]
  gcongr
  exact hb c hc

/-- The potential in the norm of `L²`. -/
theorem ptn_two_le (hG : ∀ j k, L2F (fun r x => GG r x j k) AA) (i : Fin 3) {tau : ℝ} (h0 : 0 ≤ tau)
    (tt : ℝ) : twoN (fun x => ‖ptn GG i tau tt x‖ₑ)
      ≤ kmass * (ENNReal.ofReal (2 * √tau) * ENNReal.ofReal AA) := by
  have m0 : ∀ j k, Measurable fun x => ‖pot (fun z r x => kker i j k z * GG r x j k) tau tt x‖ₑ := by
    intro j k
    refine ((StronglyMeasurable.integral_prod_right (f := fun (x : E3) (pp : ℝ × E3) =>
      (√pp.1)⁻¹ • (kker i j k pp.2 * GG (tt - pp.1) (x - √pp.1 • pp.2) j k)) ?_).measurable).enorm
    have m1 := (sm_kker i j k).measurable
    have m2 := (hG j k).sm.comp (by fun_prop : Measurable fun qq : E3 × (ℝ × E3) =>
      (tt - qq.2.1, qq.1 - √qq.2.1 • qq.2.2))
    exact ((by fun_prop : Measurable fun qq : E3 × (ℝ × E3) => (√qq.2.1)⁻¹).smul
      ((m1.comp (by fun_prop)).mul m2)).stronglyMeasurable
  have one : ∀ j k, twoN (fun x => ‖pot (fun z r x => kker i j k z * GG r x j k) tau tt x‖ₑ)
      ≤ (∫⁻ z, ‖kker i j k z‖ₑ) * (ENNReal.ofReal (2 * √tau) * ENNReal.ofReal AA) := fun j k => by
    refine (isNorm_two.pot_kker_le i j k (hG j k).sm (beta := fun _ => ENNReal.ofReal AA)
      measurable_const fun c _ => (hG j k).twoN_le _).trans (le_of_eq ?_)
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_inv_sqrt h0]
  have pt : ∀ x, ‖ptn GG i tau tt x‖ₑ
      ≤ ∑ j, ∑ k, ‖pot (fun z r x => kker i j k z * GG r x j k) tau tt x‖ₑ := fun x =>
    (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => enorm_sum_le _ _)
  have add3 : ∀ {ff : Fin 3 → E3 → ℝ≥0∞} {bb : Fin 3 → ℝ≥0∞}, (∀ j, Measurable (ff j)) →
      (∀ j, twoN (ff j) ≤ bb j) → twoN (fun x => ∑ j, ff j x) ≤ ∑ j, bb j := by
    intro ff bb mf hf
    simp only [Fin.sum_univ_three]
    exact (isNorm_two.add ((mf 0).add (mf 1)) (mf 2)).trans (add_le_add ((isNorm_two.add (mf 0)
      (mf 1)).trans (add_le_add (hf 0) (hf 1))) (hf 2))
  refine (isNorm_two.mono pt).trans ((add3 (fun j => Finset.measurable_fun_sum _ fun k _ => m0 j k)
    fun j => add3 (m0 j) (one j)).trans ?_)
  simp only [← Finset.sum_mul]
  gcongr
  exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∫⁻ z, ‖kker i j k z‖ₑ) (fun _ _ => zero_le)
    (Finset.mem_univ i)

end

end NoFeller.Ray
