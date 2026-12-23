-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Combine

@[expose] public section

/-!
# The common trace of the localized family
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

theorem loc_fb (Q : Profile lam) (b : ℝ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    Loc R fun i => Vt R (fb Q b) i t :=
  loc_Vt hR (flow_fb Q b).smooth ht ((flow_fb Q b).div t ht)

open Classical in
/-- The localized fields as elements of `H`. -/
noncomputable def VHf (Q : Profile lam) (D : Dom) {R : ℝ} (hR : 0 < R) (hR2 : R < 1 / 2)
    (b t : ℝ) : D.H := if ht : 0 < t then (loc_fb Q b hR ht).toH D hR2 else 0

theorem VHf_eq (Q : Profile lam) (D : Dom) {R : ℝ} (hR : 0 < R) (hR2 : R < 1 / 2) (b : ℝ) {t : ℝ}
    (ht : 0 < t) : VHf Q D hR hR2 b t = (loc_fb Q b hR ht).toH D hR2 := by
  rw [VHf, dite_eq_left ht]

/-- The increments of the family in `H`, uniformly in the radius. -/
theorem incr_H {Q : Profile lam} {C : ℝ} (B : FamB Q C) : ∃ G, 0 < G ∧ ∀ (D : Dom) {R : ℝ}
    (hR : 0 < R) (hR2 : R < 1 / 2), ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc 0 t,
    ‖VHf Q D hR hR2 b t - VHf Q D hR hR2 b' s‖ ≤ G * t ^ (1 / 4 : ℝ) := by
  obtain ⟨K, hK, h⟩ := Vs_L2
  have hC := B.pos
  refine ⟨3 * (K * C), by positivity, ?_⟩
  intro D R hR hR2 b hb b' hb' t ht s hs
  have ht4 : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
  have s1 : ∀ i, ContDiff ℝ ∞ (fb Q b i t) := fun i => ((flow_fb Q b).smooth i).slice ht.1
  have s2 : ∀ i, ContDiff ℝ ∞ (fb Q b' i s) := fun i => ((flow_fb Q b').smooth i).slice hs.1
  rw [VHf_eq Q D hR hR2 b ht.1, VHf_eq Q D hR hR2 b' hs.1]
  refine (Loc.dist_le (loc_fb Q b hR ht.1) (loc_fb Q b' hR hs.1) hR2 hR2
    (N := K * (C * t ^ (1 / 4 : ℝ))) (by positivity) fun i => ?_).trans (le_of_eq (by ring))
  have e : (fun x => Vt R (fb Q b) i t x - Vt R (fb Q b') i s x)
      = Vs R (fun i x => fb Q b i t x + (-1) * fb Q b' i s x) i := by
    funext x
    rw [Vs_lin hR (fun i => (s1 i).continuous) (fun i => (s2 i).continuous)]
    simp only [Vt]; ring
  rw [e]
  refine h hR (by positivity) (fun i => (s1 i).add (contDiff_const.mul (s2 i))) (fun i => ?_) i
  refine le_trans (le_of_eq ?_) (B.diff b hb b' hb' i t ht s hs)
  congr 1; funext x; ring

/-- The size of the family in `H`. -/
theorem size_H {Q : Profile lam} {C : ℝ} (B : FamB Q C) : ∃ N, 0 < N ∧ ∀ (D : Dom) {R : ℝ}
    (hR : 0 < R) (hR2 : R < 1 / 2), ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    ‖VHf Q D hR hR2 b t‖ ≤ N * √R := by
  obtain ⟨K, hK, h⟩ := Vs_size
  have hC := B.pos
  have hN := cN2_nonneg
  refine ⟨3 * (K * C * √cN2) + 1, by positivity, ?_⟩
  intro D R hR hR2 b hb t ht
  have s1 : ∀ i, ContDiff ℝ ∞ (fb Q b i t) := fun i => ((flow_fb Q b).smooth i).slice ht.1
  have hL := loc_fb Q b hR ht.1
  rw [VHf_eq Q D hR hR2 b ht.1]
  refine (hL.norm_le hR2 (N := K * C * √(cN2 * R)) (by positivity) fun i => ?_).trans ?_
  · refine cc_eL (hL.cc i) (by positivity) ?_
    have h1 := sq_ball hR (hL.cc i).smooth.continuous (C := K * C) fun x hx =>
      (h hR hC.le s1 (fun i x hx => (B.flow b hb).size i t ht x hx) i x).2 hx
    have e : ∫ x, Vt R (fb Q b) i t x ^ 2 = ∫ x in closedBall 0 R, Vt R (fb Q b) i t x ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hL.off i x (by simpa using hx)]; ring).symm
    rw [e]
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow _ (√(cN2 * R)), Real.sq_sqrt (by positivity)]
  · rw [Real.sqrt_mul hN]
    have : 0 ≤ √R := Real.sqrt_nonneg R
    nlinarith

theorem fderiv_vec_le {V : Fin 3 → E3 → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i)) (x : E3) :
    ‖fderiv ℝ (vec V) x‖ ≤ ∑ i, ∑ j, |dd j (V i) x| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) fun w => ?_
  refine (norm_le_sum _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [fderiv_vec (smooth_vec hV), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_coord_le w j) (abs_nonneg _)

/-- The gradient of the family. -/
theorem grad_L2 {Q : Profile lam} {C : ℝ} (B : FamB Q C) : ∃ K, 0 < K ∧ ∀ {R : ℝ}, 0 < R →
    ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, eLpNorm (fderiv ℝ (Vf R (fb Q b) t)) 2 volume
      ≤ ENNReal.ofReal (K * (t ^ (-(1 / 4) : ℝ) + (√R)⁻¹)) := by
  obtain ⟨K, hK, h⟩ := Vs_grad
  have hC := B.pos
  refine ⟨3 * (3 * (K * C)), by positivity, ?_⟩
  intro R hR b hb t ht
  have ht4 : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
  have s1 : ∀ i, ContDiff ℝ ∞ (fb Q b i t) := fun i => ((flow_fb Q b).smooth i).slice ht.1
  have hL := loc_fb Q b hR ht.1
  have sV : ∀ i, ContDiff ℝ ∞ (Vt R (fb Q b) i t) := fun i => (hL.cc i).smooth
  have n1 : ∀ i j, eLpNorm (fun x => |dd j (Vt R (fb Q b) i t) x|) 2 volume
      ≤ ENNReal.ofReal (K * (C * t ^ (-(1 / 4) : ℝ) + C * (√R)⁻¹)) := fun i j =>
    (eLpNorm_mono (smooth_dd (sV i) j).continuous.abs.aestronglyMeasurable fun x => by
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]; exact le_rfl).trans
      (h hR (by positivity) hC.le s1 (fun i x hx => (B.flow b hb).size i t ht x hx)
        (fun i l => B.grad b hb i l t ht) i j)
  have n2 := eL_sum fun i => eL_sum fun j => n1 i j
  refine (eLpNorm_mono (measurable_fderiv ℝ _).aestronglyMeasurable fun x => ?_).trans
    (eL_le n2 (le_of_eq (by ring)))
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)]
  exact fderiv_vec_le sV x

/-- **The common trace.** -/
theorem exists_trace {Q : Profile lam} {D : Dom} {R G : ℝ} (hR : 0 < R) (hR2 : R < 1 / 2)
    (hG : ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc 0 t,
      ‖VHf Q D hR hR2 b t - VHf Q D hR hR2 b' s‖ ≤ G * t ^ (1 / 4 : ℝ)) :
    ∃ ψ : D.H, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖VHf Q D hR hR2 b t - ψ‖ ≤ G * t ^ (1 / 4 : ℝ) := by
  have hc : CompleteSpace D.H :=
    (Submodule.isClosed_orthogonal (Submodule.span ℝ D.gradients)).completeSpace_coe
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hr0 : ∀ n, r n ∈ Ioc (0 : ℝ) 1 := fun n => ⟨by positivity, by
    simp only [hr]; rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hmono : ∀ n m, n ≤ m → r m ≤ r n := fun n m h => one_div_le_one_div_of_le (by positivity)
    (by have : (n : ℝ) ≤ m := by exact_mod_cast h
        linarith)
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcs : CauchySeq fun n => VHf Q D hR hR2 0 (r n) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => G * r n ^ (1 / 4 : ℝ)) (fun n m hnm => ?_) ?_
    · rw [dist_eq_norm]
      exact hG 0 h0 0 h0 (r n) (hr0 n) (r m) ⟨(hr0 m).1, hmono n m hnm⟩
    · have h1 := ((Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto.comp
        hrt).const_mul G
      simpa [Real.zero_rpow] using h1
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨ψ, fun b hb t ht => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub hψ).norm ?_
  filter_upwards [hrt.eventually_le_const ht.1] with n hn
  exact hG b hb 0 h0 t ht (r n) ⟨(hr0 n).1, hn⟩

/-! ### The modulus of translation -/

theorem enorm_sq_ofReal {F : Type*} [NormedAddCommGroup F] (f : F) :
    ‖f‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The modulus of an element of `H` depends on the class only, up to a constant. -/
theorem Md_congr {D : Dom} {v w : E3 → E3} (hv : Measurable v) (hw : Measurable w)
    (h : v =ᵐ[D.vol] w) {y : E3} (hy : y ∈ ball (0 : E3) 1) : Md D y v ≤ 2 * Md D y w := by
  have h1 : Md D y (fun x => v x - w x) = 0 := by
    refine le_antisymm ((Md_le D (hv.sub hw) hy).trans (le_of_eq ?_)) zero_le
    have : ∫⁻ x, ‖(v - w) x‖ₑ ^ 2 ∂D.vol = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) (by
        filter_upwards [h] with x hx; rw [Pi.sub_apply, hx]; simp)]
      simp
    rw [this, mul_zero]
  have h2 := Md_split D hv hw y
  rwa [h1, mul_zero, zero_add] at h2

theorem Md_neg (D : Dom) (y : E3) (w : E3 → E3) : Md D y (fun x => -w x) = Md D y w := by
  have e : ∀ x, D.ext (fun x => -w x) x = -D.ext w x := fun x => by cases D <;> rfl
  refine lintegral_congr fun x => ?_
  rw [e, e, ← neg_sub', enorm_neg]

theorem Md_sub {D : Dom} (u v : D.H) {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    Md D y (u - v).1 ≤ 4 * Md D y u.1 + 4 * Md D y v.1 := by
  have hu : Measurable (u.1 : E3 → E3) := (Lp.stronglyMeasurable u.1).measurable
  have hv : Measurable (v.1 : E3 → E3) := (Lp.stronglyMeasurable v.1).measurable
  have huv : Measurable ((u - v).1 : E3 → E3) := (Lp.stronglyMeasurable (u - v).1).measurable
  have h1 := Md_congr huv (hu.sub hv) (Lp.coeFn_sub u.1 v.1) hy
  have h2 := Md_split D (hu.sub hv) hv.neg y
  have e : (fun x => (u.1 x - v.1 x) - -v.1 x) = u.1 := by funext x; abel
  have h3 : Md D y (fun x => (u.1 x - v.1 x) - -v.1 x) = Md D y u.1 := by rw [e]
  have h4 : Md D y (fun x => -v.1 x) = Md D y v.1 := Md_neg D y _
  refine h1.trans ?_
  calc 2 * Md D y (fun x => u.1 x - v.1 x)
      ≤ 2 * (2 * Md D y (fun x => (u.1 x - v.1 x) - -v.1 x) + 2 * Md D y (fun x => -v.1 x)) := by
        gcongr; exact h2
    _ = _ := by rw [h3, h4]; ring

/-- The modulus of the localized field for small shifts. -/
theorem Md_VHf {Q : Profile lam} {K : ℝ} (hK : 0 ≤ K) {D : Dom} {R : ℝ} (hR : 0 < R)
    (hR2 : R < 1 / 2) (hR8 : R < 1 / 8) {b t : ℝ} (ht : 0 < t)
    (hg : eLpNorm (fderiv ℝ (Vf R (fb Q b) t)) 2 volume ≤ ENNReal.ofReal K) {y : E3}
    (hy : ‖y‖ ≤ 1 / 4) :
    Md D y (VHf Q D hR hR2 b t).1 ≤ ENNReal.ofReal (2 * (‖y‖ ^ 2 * K ^ 2)) := by
  have hL := loc_fb Q b hR ht
  have hy1 : y ∈ ball (0 : E3) 1 := mem_ball_zero_iff.2 (by linarith)
  have h1 : (VHf Q D hR hR2 b t).1 =ᵐ[D.vol] vec fun i => Vt R (fb Q b) i t := by
    rw [VHf_eq Q D hR hR2 b ht]; exact hL.toH_ae hR2
  refine (Md_congr (Lp.stronglyMeasurable _).measurable hL.cont.measurable h1 hy1).trans ?_
  have h2 := (Md_loc D hL hR8 hy).trans (mul_le_mul_right (lintegral_sq_le hK hg) _)
  refine (mul_le_mul_right h2 2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two]
  norm_num

end NoFeller.Cut
