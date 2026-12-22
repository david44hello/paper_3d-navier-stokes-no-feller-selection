-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.SpecGrad
public import NoFeller.LocalPath.L4Dom
public import NoFeller.Center.Shift
import Mathlib

@[expose] public section

/-!
# The trilinear form `∫ ∑ a_j ⟨p, ∂_j q⟩`

For `a` and `p` in `L⁴` the three fields `a_j p` are a vector `mG a p` of `GradSp`, and the form is the inner product
of this vector with the gradient of `q`. It is antisymmetric in `p` and `q` when `a` is in `H`.
-/

namespace NoFeller.Rom

open MeasureTheory Set Filter NoFeller.Evt NoFeller.Stp
open scoped ENNReal NNReal Topology ContDiff

variable {D : Dom}

/-! ### Products of fields in `L⁴` -/

instance holder442 : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num

instance fact14 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Fields in `L⁴`. -/
abbrev LF (D : Dom) : Type := Lp E3 4 D.vol

/-- `a_j p`. -/
noncomputable def crd (j : Fin 3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)

theorem crd_apply (j : Fin 3) (a p : E3) : crd j a p = a j • p := rfl

theorem norm_crd_le (j : Fin 3) : ‖crd j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a p => by
    rw [crd_apply, norm_smul, one_mul]
    exact mul_le_mul_of_nonneg_right (abs_coord_le a j) (norm_nonneg _)

/-- The three fields `a_j p`. -/
noncomputable def mG (a p : LF D) : GradSp D := gvec fun j => (crd j).holderL D.vol 4 4 2 a p

theorem mG_ae (a p : LF D) (j : Fin 3) : (crd j).holderL D.vol 4 4 2 a p =ᵐ[D.vol] fun x => a x j • p x :=
  (crd j).coeFn_holder (r := 2) a p

theorem norm_mG_le (a p : LF D) : ‖mG a p‖ ≤ √3 * (‖a‖ * ‖p‖) := by
  have h1 : ∀ j, ‖(crd j).holderL D.vol 4 4 2 a p‖ ≤ ‖a‖ * ‖p‖ := fun j => by
    refine ((crd j).norm_holder_apply_apply_le (r := 2) a p).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (norm_crd_le j)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mG, norm_gvec_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2).trans (le_of_eq ?_)
  simp

theorem continuous_mG (a : LF D) : Continuous (mG a) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact ((crd j).holderL D.vol 4 4 2 a).continuous

theorem inner_mG (a p : LF D) (g : Fin 3 → D.L2) {a' p' : E3 → E3} {g' : Fin 3 → E3 → E3} (ha : a =ᵐ[D.vol] a')
    (hp : p =ᵐ[D.vol] p') (hg : ∀ j, g j =ᵐ[D.vol] g' j) :
    (inner ℝ (mG a p) (gvec g) : ℝ) = ∫ x, ∑ j, a' x j * inner ℝ (p' x) (g' j x) ∂D.vol := by
  rw [mG, inner_gvec]
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ fun j _ => L2.integrable_inner _ _]
  refine integral_congr_ae ?_
  filter_upwards [ha, hp, ae_all_iff.2 hg, ae_all_iff.2 fun j => mG_ae a p j] with x h1 h2 h3 h4
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h4 j, h3 j, h1, h2, real_inner_smul_left]

/-! ### The interpolation inequality in real numbers -/

theorem four_pow {f : E3 → E3} (hf : AEStronglyMeasurable f D.vol) : eLpNorm f 4 D.vol ^ 4 = ∫⁻ x, ‖f x‖ₑ ^ 4 ∂D.vol := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ENNReal.toReal_ofNat]
  norm_num

/-- A field with a weak gradient is in `L⁴`. -/
theorem mem4 {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) : MemLp u 4 D.vol := by
  obtain ⟨C, hC⟩ := NoFeller.Pth.l4_dom D
  have hm := Lp.aestronglyMeasurable u
  have h1 : eLpNorm u 4 D.vol ^ 4 < ⊤ := by
    rw [four_pow hm]
    refine (hC u g h).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top) ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.add_lt_top.2 ⟨sum_enorm_lt_top g, ENNReal.pow_lt_top enorm_lt_top⟩).ne
  change eLpNorm u 4 D.vol < ⊤
  exact (ENNReal.pow_lt_top_iff.1 h1).resolve_right (by norm_num)

/-- The class in `L⁴`. -/
noncomputable def to4 {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) : LF D := (mem4 h).toLp u

theorem to4_ae {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) : to4 h =ᵐ[D.vol] u := (mem4 h).coeFn_toLp

theorem l4_real (D : Dom) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : D.L2) (g : Fin 3 → D.L2) (h : D.IsWeakGrad u g),
    ‖to4 h‖ ^ 4 ≤ C * ‖u‖ * (‖gvec g‖ ^ 2 + ‖u‖ ^ 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := NoFeller.Pth.l4_dom D
  refine ⟨C, C.2, fun u g h => ?_⟩
  have h1 := hC u g h
  rw [← four_pow (Lp.aestronglyMeasurable u)] at h1
  have h2 : ∑ i, ‖g i‖ₑ ^ 2 = ENNReal.ofReal (‖gvec g‖ ^ 2) := by
    rw [← enorm_sq_piLp, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have h3 : ‖u‖ₑ ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h2, h3, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ofReal_norm u, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_mul (by positivity)] at h1
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at h4
  rw [to4, Lp.norm_toLp]
  exact h4

/-- Convergence with the gradients implies convergence in `L⁴`. -/
theorem tendsto_to4 {u : ℕ → D.L2} {g : ℕ → Fin 3 → D.L2} {v : D.L2} {k : Fin 3 → D.L2} (h : ∀ n, D.IsWeakGrad (u n) (g n))
    (hv : D.IsWeakGrad v k) (h1 : Tendsto u atTop (𝓝 v)) (h2 : Tendsto (fun n => gvec (g n)) atTop (𝓝 (gvec k))) :
    Tendsto (fun n => to4 (h n)) atTop (𝓝 (to4 hv)) := by
  obtain ⟨C, hC0, hC⟩ := l4_real D
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e1 : ∀ n, to4 (h n) - to4 hv = to4 (weakGrad_sub (h n) hv) := fun n => by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (to4 (h n)) (to4 hv), to4_ae (h n), to4_ae hv, to4_ae (weakGrad_sub (h n) hv),
      Lp.coeFn_sub (u n) v] with x a1 a2 a3 a4 a5
    rw [a1, a4, a5, Pi.sub_apply, Pi.sub_apply, a2, a3]
  have a1 : Tendsto (fun n => ‖u n - v‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h1
  have a2 : Tendsto (fun n => ‖gvec (g n) - gvec k‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h2
  have a3 : Tendsto (fun n => C * ‖u n - v‖ * (‖gvec (g n) - gvec k‖ ^ 2 + ‖u n - v‖ ^ 2) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have h3 := (a1.const_mul C).mul (((a2.pow 2).add (a1.pow 2)).rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num)))
    simpa using h3
  have a4 : Tendsto (fun n => ‖to4 (h n) - to4 hv‖ ^ 4) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) a3
    rw [e1]
    exact hC _ _ (weakGrad_sub (h n) hv)
  have a5 := a4.rpow_const (p := ((4 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by norm_num)] at a5
  exact a5.congr fun n => Real.pow_rpow_inv_natCast (norm_nonneg _) (by norm_num)

/-! ### The form is antisymmetric -/

/-- Tests that approximate a field in `H` with its gradient. -/
theorem exists_test_seq (w : D.H) {g : Fin 3 → D.L2} (hg : D.IsWeakGrad w.1 g) :
    ∃ (φ : ℕ → E3 → E3) (h : ∀ n, D.IsSolTest (φ n)), Tendsto (fun n => tL (h n).1) atTop (𝓝 w.1) ∧
      Tendsto (fun n => gradT (h n).1) atTop (𝓝 (gvec g)) := by
  have hδ : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => ENNReal.inv_pos.2 (by finiteness)
  choose φ h h1 h2 using fun n : ℕ => exists_sol_approx D w g hg (hδ n)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have h4 : ∀ (u : D.L2) {ψ : E3 → E3} (h : D.IsTest ψ), eLpNorm (fun x => u x - ψ x) 2 D.vol = edist (tL h) u :=
    fun u ψ h => by
      rw [edist_comm, Lp.edist_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [tL_ae h] with x hx
      rw [Pi.sub_apply, hx]
  refine ⟨φ, h, ?_, ?_⟩
  · rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_
    simp only [← h4]
    exact (h1 n).le
  · refine ((PiLp.continuous_toLp 2 _).tendsto g).comp (tendsto_pi_nhds.2 fun j => ?_)
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_
    simp only [← h4]
    exact (h2 n j).le

theorem cancel_test {u : D.H} {gu : Fin 3 → D.L2} (hu : D.IsWeakGrad u.1 gu) {φ ψ : E3 → E3} (hφ : D.IsTest φ)
    (hψ : D.IsTest ψ) : (inner ℝ (mG (to4 hu) (to4 (weakGrad_test hφ))) (gradT hψ) : ℝ)
      + inner ℝ (mG (to4 hu) (to4 (weakGrad_test hψ))) (gradT hφ) = 0 := by
  have hq := isTest_inner hφ hψ
  have hf := (gradient_memLp hq).coeFn_toLp
  have h0 := (Dom.mem_sol D u.1).1 u.2 _ (Or.inl ⟨_, hq, hf⟩)
  rw [inner_grad u.1 hf] at h0
  have e1 := inner_mG (to4 hu) (to4 (weakGrad_test hφ)) _ (to4_ae hu) ((to4_ae (weakGrad_test hφ)).trans (tL_ae hφ))
    fun j => tL_ae (isTest_fderiv hψ (ej j))
  have e2 := inner_mG (to4 hu) (to4 (weakGrad_test hψ)) _ (to4_ae hu) ((to4_ae (weakGrad_test hψ)).trans (tL_ae hψ))
    fun j => tL_ae (isTest_fderiv hφ (ej j))
  have i1 : ∀ {φ ψ : E3 → E3} (_ : D.IsTest φ) (_ : D.IsTest ψ),
      Integrable (fun x => ∑ j, u.1 x j * (inner ℝ (φ x) (fderiv ℝ ψ x (ej j)) : ℝ)) D.vol := fun {φ ψ} hφ hψ => by
    refine integrable_finsetSum _ fun j _ => ?_
    have hc : Per D fun _ : E3 => ej j := ⟨contDiff_const, fun _ _ _ => rfl⟩
    refine (integrable_inner_test u.1 ((isTest_inner hφ (isTest_fderiv hψ (ej j))).smul hc)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  rw [gradT, gradT, e1, e2, ← integral_add (i1 hφ hψ) (i1 hψ hφ), ← h0]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_comm, inner_gradient_left, clm_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_inner_apply' hφ.smooth hψ.smooth, smul_eq_mul, real_inner_comm (ψ x), mul_add]

/-- **The form is antisymmetric.** -/
theorem cancel {u p q : D.H} {gu gp gq : Fin 3 → D.L2} (hu : D.IsWeakGrad u.1 gu) (hp : D.IsWeakGrad p.1 gp)
    (hq : D.IsWeakGrad q.1 gq) :
    (inner ℝ (mG (to4 hu) (to4 hp)) (gvec gq) : ℝ) + inner ℝ (mG (to4 hu) (to4 hq)) (gvec gp) = 0 := by
  obtain ⟨φ, hφ, a1, a2⟩ := exists_test_seq p hp
  obtain ⟨ψ, hψ, b1, b2⟩ := exists_test_seq q hq
  have c1 := tendsto_to4 (fun n => weakGrad_test (hφ n).1) hp a1 a2
  have c2 := tendsto_to4 (fun n => weakGrad_test (hψ n).1) hq b1 b2
  have d1 := ((((continuous_mG (to4 hu)).tendsto _).comp c1).inner (𝕜 := ℝ) b2).add
    ((((continuous_mG (to4 hu)).tendsto _).comp c2).inner (𝕜 := ℝ) a2)
  refine tendsto_nhds_unique d1 (tendsto_const_nhds.congr fun n => ?_)
  exact (cancel_test hu (hφ n).1 (hψ n).1).symm

/-- The work as a value of the form. -/
theorem work_eq {z a v : D.H} {gz ga gv : Fin 3 → D.L2} (hz : D.IsWeakGrad z.1 gz) (ha : D.IsWeakGrad a.1 ga)
    (hv : D.IsWeakGrad v.1 gv) : D.work z a v = inner ℝ (mG (to4 ha) (to4 hz)) (gvec gv) := by
  rw [inner_mG _ _ _ (to4_ae ha) (to4_ae hz) fun j => ae_eq_refl _, Dom.work, Dom.wgrad_eq hv]

end NoFeller.Rom
