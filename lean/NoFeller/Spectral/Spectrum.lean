-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.FredholmRiesz.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib

@[expose] public section

/-!
# Eigenvalues of `S + W` with `‖S‖ ≤ q` and `W` compact, under strong convergence of `S` and norm convergence of `W`

Limits of eigenvalues outside the free disk are eigenvalues, and an eigenvalue outside the unit disk cannot appear
suddenly in the limit. The second fact is proved with the maximum principle and not with contour integrals.
-/

namespace NoFeller.Spectral

open Set Filter Metric
open scoped Topology
open NavierStokesPrevalence.FredholmRiesz

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A sequence of operators `S_j + W_j` with its limit. -/
structure ConvSys (q : ℝ) (Sj Wj : ℕ → X →L[ℂ] X) (S W : X →L[ℂ] X) : Prop where
  q_nonneg : 0 ≤ q
  bound : ∀ j, ‖Sj j‖ ≤ q
  bound₀ : ‖S‖ ≤ q
  strong : ∀ x, Tendsto (fun j => Sj j x) atTop (𝓝 (S x))
  conv : Tendsto Wj atTop (𝓝 W)
  compactj : ∀ j, IsCompactOperator (Wj j)
  compact : IsCompactOperator W

variable {q : ℝ} {Sj Wj : ℕ → X →L[ℂ] X} {S W : X →L[ℂ] X}

omit [CompleteSpace X] in
theorem ConvSys.comp (h : ConvSys q Sj Wj S W) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ConvSys q (Sj ∘ φ) (Wj ∘ φ) S W :=
  ⟨h.q_nonneg, fun j => h.bound _, h.bound₀, fun x => (h.strong x).comp hφ, h.conv.comp hφ, fun j => h.compactj _, h.compact⟩

/-- Limits of approximate eigenvectors. -/
theorem ConvSys.limit_eigen (h : ConvSys q Sj Wj S W) {ρ : ℝ} (hq : q < ρ) {z : ℕ → ℂ} (hz : ∀ j, ρ ≤ ‖z j‖) {z₀ : ℂ}
    (hzl : Tendsto z atTop (𝓝 z₀)) {f : ℕ → X} (hf : ∀ j, ‖f j‖ = 1)
    (hr : Tendsto (fun j => (Sj j + Wj j) (f j) - z j • f j) atTop (𝓝 0)) :
    ∃ v : X, ‖v‖ = 1 ∧ (S + W) v = z₀ • v := by
  have hcpt : IsCompact (closure ((W : X →ₗ[ℂ] X) '' closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (W : X →ₗ[ℂ] X)) h.compact 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hcpt.tendsto_subseq (x := fun j => W (f j)) fun j =>
    subset_closure ⟨f j, by simp [hf j], rfl⟩
  have h' := h.comp hφ.tendsto_atTop
  -- the compact part converges along the subsequence
  have h1 : Tendsto (fun j => Wj (φ j) (f (φ j))) atTop (𝓝 y) := by
    have h2 : Tendsto (fun j => (Wj (φ j) - W) (f (φ j))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j => ‖Wj (φ j) - W‖) (fun j => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 h'.conv)
      simpa [hf] using (Wj (φ j) - W).le_opNorm (f (φ j))
    have h3 := h2.add hy
    rw [zero_add] at h3
    refine h3.congr fun j => ?_
    simp only [sub_apply, Function.comp_apply]; abel
  have h2 : Tendsto (fun j => z (φ j) • f (φ j) - Sj (φ j) (f (φ j))) atTop (𝓝 y) := by
    have h3 := h1.sub (hr.comp hφ.tendsto_atTop)
    rw [sub_zero] at h3
    refine h3.congr fun j => ?_
    simp only [add_apply, Function.comp_apply]; abel
  have hz₀ : ρ ≤ ‖z₀‖ := ge_of_tendsto hzl.norm (Eventually.of_forall hz)
  have hres := mem_resolventSet_of_norm_lt h.q_nonneg h.bound₀ (hq.trans_le hz₀)
  set v : X := resolvent S z₀ y with hv
  have hv1 : z₀ • v - S v = y := by
    have h3 : (algebraMap ℂ (X →L[ℂ] X) z₀ - S) * resolvent S z₀ = 1 := Ring.mul_inverse_cancel _ hres
    have h4 := congrArg (fun M : X →L[ℂ] X => M y) h3
    rw [Algebra.algebraMap_eq_smul_one] at h4
    exact h4
  have hconv : Tendsto (fun j => f (φ j)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun j => (z (φ j) • f (φ j) - Sj (φ j) (f (φ j))) - (z (φ j) • v - Sj (φ j) v)) atTop (𝓝 0) := by
      have h4 := h2.sub (((hzl.comp hφ.tendsto_atTop).smul_const v).sub (h'.strong v))
      rw [hv1, sub_self] at h4
      exact h4
    have h5 : Tendsto (fun j => (ρ - q)⁻¹ * ‖(z (φ j) • f (φ j) - Sj (φ j) (f (φ j))) - (z (φ j) • v - Sj (φ j) v)‖) atTop (𝓝 0) := by
      simpa using h3.norm.const_mul (ρ - q)⁻¹
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h5
    rw [le_inv_mul_iff₀ (sub_pos.2 hq)]
    have e : (z (φ j) • f (φ j) - Sj (φ j) (f (φ j))) - (z (φ j) • v - Sj (φ j) v) =
        z (φ j) • (f (φ j) - v) - Sj (φ j) (f (φ j) - v) := by rw [smul_sub, map_sub]; abel
    rw [e]
    have h6 := norm_sub_norm_le (z (φ j) • (f (φ j) - v)) (Sj (φ j) (f (φ j) - v))
    have h7 := (Sj (φ j)).le_of_opNorm_le (h.bound (φ j)) (f (φ j) - v)
    rw [norm_smul] at h6
    nlinarith [norm_nonneg (f (φ j) - v), hz (φ j)]
  refine ⟨v, ?_, ?_⟩
  · exact tendsto_nhds_unique hconv.norm (by simp [hf])
  · have h3 : W v = y := tendsto_nhds_unique ((W.continuous.tendsto v).comp hconv) hy
    rw [add_apply, h3, ← hv1]; abel

/-- The set of moduli of the eigenvalues. -/
def HasEig (A : X →L[ℂ] X) (z : ℂ) : Prop := ∃ v : X, v ≠ 0 ∧ A v = z • v

omit [CompleteSpace X] in
theorem HasEig.unit {A : X →L[ℂ] X} {z : ℂ} (h : HasEig A z) : ∃ v : X, ‖v‖ = 1 ∧ A v = z • v := by
  obtain ⟨v, hv, h1⟩ := h
  have h0 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_, by rw [map_smul, h1, smul_comm]⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

omit [CompleteSpace X] in
theorem HasEig.norm_le {A : X →L[ℂ] X} {z : ℂ} (h : HasEig A z) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨v, hv, h1⟩ := h.unit
  have h2 := A.le_opNorm v
  rwa [h1, norm_smul, hv, mul_one, mul_one] at h2

/-- Limits of eigenvalues are eigenvalues: closedness of the first set. -/
theorem ConvSys.closed_large (h : ConvSys q Sj Wj S W) {r : ℕ → ℝ} {r₀ ρ : ℝ} (hq : q < ρ) (hr : ∀ j, ρ ≤ r j)
    (hrl : Tendsto r atTop (𝓝 r₀)) (he : ∀ j, ∃ z, r j ≤ ‖z‖ ∧ HasEig (Sj j + Wj j) z) :
    ∃ z, r₀ ≤ ‖z‖ ∧ HasEig (S + W) z := by
  choose z hz1 hz2 using he
  choose f hf1 hf2 using fun j => (hz2 j).unit
  obtain ⟨B, hB⟩ := h.conv.norm.bddAbove_range
  have hzb : ∀ j, z j ∈ closedBall (0 : ℂ) (q + B) := fun j => by
    rw [mem_closedBall_zero_iff]
    refine ((hz2 j).norm_le.trans (norm_add_le _ _)).trans (add_le_add (h.bound j) (hB ⟨j, rfl⟩))
  obtain ⟨z₀, -, φ, hφ, hz₀⟩ := (isCompact_closedBall (0 : ℂ) (q + B)).tendsto_subseq hzb
  obtain ⟨v, hv1, hv2⟩ := (h.comp hφ.tendsto_atTop).limit_eigen hq (z := z ∘ φ) (fun j => (hr _).trans (hz1 _)) hz₀
    (f := f ∘ φ) (fun j => hf1 _) (by
      refine tendsto_const_nhds.congr fun j => ?_
      simp only [Function.comp_apply, hf2, sub_self])
  refine ⟨z₀, ?_, v, fun h0 => by simp [h0] at hv1, hv2⟩
  exact le_of_tendsto_of_tendsto' (hrl.comp hφ.tendsto_atTop) hz₀.norm fun j => hz1 _

/-- If no `S_j + W_j` has an eigenvalue outside the unit disk then neither has the limit: closedness of the second set. -/
theorem ConvSys.closed_small (h : ConvSys q Sj Wj S W) (hq : q < 1) (he : ∀ j z, HasEig (Sj j + Wj j) z → ‖z‖ ≤ 1)
    {z₀ : ℂ} (hz₀ : HasEig (S + W) z₀) : ‖z₀‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  -- a circle without eigenvalues of the limit
  have hcount := countable_specRadii (A := S + W) h.q_nonneg h.bound₀ (by rw [add_sub_cancel_left]; exact h.compact)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := (hcount.dense_compl ℝ).exists_between hlt
  have hρ0 : 0 < ρ := one_pos.trans hρ1
  have hnoeig : ∀ z, ‖z‖ = ρ → ¬ HasEig (S + W) z := fun z hz h1 => by
    have h2 : q < ‖z‖ := by rw [hz]; linarith
    exact hρ ⟨z, ⟨(mem_spectrum_iff_exists_eigenvector h.q_nonneg h.bound₀
      (by rw [add_sub_cancel_left]; exact h.compact) h2).2 h1, h2⟩, hz⟩
  -- uniform bound of the inverse on the circle
  have hunif : ∃ n : ℕ, ∀ j ≥ n, ∀ z : ℂ, ‖z‖ = ρ → ∀ u : X, ‖u‖ ≤ (n + 1) * ‖(Sj j + Wj j) u - z • u‖ := by
    by_contra hcon
    push Not at hcon
    choose j hj z hz u hu using hcon
    have hu0 : ∀ n, 0 < ‖u n‖ := fun n => (by positivity : (0 : ℝ) ≤ (n + 1) * ‖(Sj (j n) + Wj (j n)) (u n) - z n • u n‖).trans_lt (hu n)
    have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
    obtain ⟨z₁, hz₁, φ, hφ, hzl⟩ := (isCompact_sphere (0 : ℂ) ρ).tendsto_subseq (x := z) fun n => by simp [hz n]
    set f : ℕ → X := fun n => (‖u n‖ : ℂ)⁻¹ • u n with hf
    have hf1 : ∀ n, ‖f n‖ = 1 := fun n => by
      simp only [hf]; rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (hu0 n).ne']
    have hf2 : ∀ n, ‖(Sj (j n) + Wj (j n)) (f n) - z n • f n‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
      have e : (Sj (j n) + Wj (j n)) (f n) - z n • f n = (‖u n‖ : ℂ)⁻¹ • ((Sj (j n) + Wj (j n)) (u n) - z n • u n) := by
        simp only [hf]; rw [map_smul, smul_sub, smul_comm]
      rw [e, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ (hu0 n), mul_one_div, le_div_iff₀ (by positivity)]
      linarith [hu n]
    have hjφ : Tendsto (j ∘ φ) atTop atTop := hjt.comp hφ.tendsto_atTop
    obtain ⟨v, hv1, hv2⟩ := (h.comp hjφ).limit_eigen (ρ := ρ) (by linarith) (z := z ∘ φ) (fun n => (hz _).ge) hzl
      (f := f ∘ φ) (fun n => hf1 _) (by
        refine squeeze_zero_norm (fun n => hf2 (φ n)) ?_
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    exact hnoeig z₁ (by simpa using hz₁) ⟨v, fun h0 => by simp [h0] at hv1, hv2⟩
  obtain ⟨n, hn⟩ := hunif
  obtain ⟨v, hv1, hv2⟩ := hz₀.unit
  -- the maximum principle
  have hz₀0 : z₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have key : ∀ j ≥ n, 1 ≤ (n + 1) * ‖(Sj j + Wj j) v - z₀ • v‖ := by
    intro j hj
    set A := Sj j + Wj j with hA
    have hunit : ∀ w : ℂ, ‖w‖ ≤ ρ⁻¹ → IsUnit ((1 : X →L[ℂ] X) - w • A) := by
      intro w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      have h1 : 1 < ‖w⁻¹‖ := by
        rw [norm_inv]; exact hρ1.trans_le ((le_inv_comm₀ hρ0 (norm_pos_iff.2 hw0)).2 hw)
      have h2 : w⁻¹ ∈ resolventSet ℂ A := by
        by_contra hns
        have h3 := (mem_spectrum_iff_exists_eigenvector h.q_nonneg (h.bound j)
          (by rw [hA, add_sub_cancel_left]; exact h.compactj j) (hq.trans h1)).1 hns
        exact absurd (he j _ h3) (not_le.2 h1)
      have h4 : (1 : X →L[ℂ] X) - w • A = algebraMap ℂ (X →L[ℂ] X) w * (algebraMap ℂ (X →L[ℂ] X) w⁻¹ - A) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
          mul_inv_cancel₀ hw0, one_smul]
      rw [h4]
      exact ((algebraMap ℂ (X →L[ℂ] X)).isUnit_map hw0.isUnit).mul h2
    set Ψ : ℂ → X := fun w => (1 - w * z₀) • (Ring.inverse ((1 : X →L[ℂ] X) - w • A) v) - v with hΨ
    have hd : DifferentiableOn ℂ Ψ (closedBall 0 ρ⁻¹) := by
      have h1 : DifferentiableOn ℂ (fun w : ℂ => Ring.inverse ((1 : X →L[ℂ] X) - w • A)) (closedBall 0 ρ⁻¹) :=
        DifferentiableOn.inverse (by fun_prop) fun w hw => hunit w (by simpa using hw)
      exact ((by fun_prop : DifferentiableOn ℂ (fun w : ℂ => 1 - w * z₀) (closedBall 0 ρ⁻¹)).smul
        (h1.clm_apply (differentiableOn_const v))).sub_const v
    have hbd : ∀ w ∈ frontier (ball (0 : ℂ) ρ⁻¹), ‖Ψ w‖ ≤ (n + 1) * ‖A v - z₀ • v‖ := by
      intro w hw
      rw [frontier_ball _ (inv_ne_zero hρ0.ne'), mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact inv_ne_zero hρ0.ne')
      have hu := hunit w hw.le
      set R := Ring.inverse ((1 : X →L[ℂ] X) - w • A) with hR
      have h1 : ∀ x, x - w • A (R x) + (R x - x) = R x - w • A (R x) := fun x => by abel
      have hr1 : ∀ x, R x - w • A (R x) = x := fun x => by
        have := congrArg (fun M : X →L[ℂ] X => M x) (Ring.mul_inverse_cancel _ hu)
        exact this
      have hr2 : ∀ x, R (x - w • A x) = x := fun x => by
        have := congrArg (fun M : X →L[ℂ] X => M x) (Ring.inverse_mul_cancel _ hu)
        exact this
      have e : Ψ w = R (w • (A v - z₀ • v)) := by
        have e1 : w • (A v - z₀ • v) = (1 - w * z₀) • v - (v - w • A v) := by
          rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
        rw [e1, map_sub, hr2, map_smul]
      rw [e]
      refine (hn j hj w⁻¹ (by rw [norm_inv, hw, inv_inv]) _).trans ?_
      have e2 : A (R (w • (A v - z₀ • v))) - w⁻¹ • R (w • (A v - z₀ • v)) = -(A v - z₀ • v) := by
        have h3 := hr1 (w • (A v - z₀ • v))
        have h4 := congrArg (fun y => w⁻¹ • y) h3
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul] at h4 ⊢
        rw [← neg_sub (w⁻¹ • R _), h4]
        simp [mul_assoc, hw0]
      rw [e2, norm_neg]
    have hmem : z₀⁻¹ ∈ closure (ball (0 : ℂ) ρ⁻¹) := by
      refine subset_closure ?_
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_strictAnti₀ hρ0 hρ2
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.diffContOnCl_ball subset_rfl) hbd hmem
    have h2 : Ψ z₀⁻¹ = -v := by simp only [hΨ]; rw [inv_mul_cancel₀ hz₀0]; simp
    rwa [h2, norm_neg, hv1] at h1
  have hlim : Tendsto (fun j => ((n : ℝ) + 1) * ‖(Sj j + Wj j) v - z₀ • v‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (Sj j + Wj j) v - z₀ • v) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j => Wj j v) atTop (𝓝 (W v)) :=
        ((ContinuousLinearMap.apply ℂ X v).continuous.tendsto W).comp h.conv
      have h3 := ((h.strong v).add h2).sub_const (z₀ • v)
      rw [← add_apply, hv2, sub_self] at h3
      exact h3
    simpa using h1.norm.const_mul ((n : ℝ) + 1)
  have h1 := ge_of_tendsto hlim (eventually_ge_atTop n |>.mono key)
  linarith

/-- An eigenvalue of largest modulus, and the growth of the powers. -/
theorem exists_max_eig {S W : X →L[ℂ] X} (hq0 : 0 ≤ q) (hS : ‖S‖ ≤ q) (hW : IsCompactOperator W) {z₁ : ℂ}
    (hz₁ : HasEig (S + W) z₁) (hq : q < ‖z₁‖) :
    ∃ z₀, HasEig (S + W) z₀ ∧ ‖z₁‖ ≤ ‖z₀‖ ∧ ∀ r > ‖z₀‖, ∃ C : ℝ, ∀ n : ℕ, ‖(S + W) ^ n‖ ≤ C * r ^ n := by
  set A := S + W with hA
  have hK : IsCompactOperator (A - S) := by rw [hA, add_sub_cancel_left]; exact hW
  have hnt : Nontrivial X := by
    obtain ⟨v, hv, -⟩ := hz₁; exact ⟨v, 0, hv⟩
  obtain ⟨z₀, hz₀, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
  have h1 : z₁ ∈ spectrum ℂ A := (mem_spectrum_iff_exists_eigenvector hq0 hS hK hq).2 hz₁
  have h2 : ‖z₁‖ ≤ ‖z₀‖ := by
    have h3 : (‖z₁‖₊ : ENNReal) ≤ spectralRadius ℂ A := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ A) => (‖k‖₊ : ENNReal)) z₁ h1
    rw [← hr] at h3
    exact_mod_cast h3
  refine ⟨z₀, (mem_spectrum_iff_exists_eigenvector hq0 hS hK (hq.trans_le h2)).1 hz₀, h2, fun r hrr => ?_⟩
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hrr
  have hG := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  have h4 : spectralRadius ℂ A < ENNReal.ofReal r := by
    rw [← hr, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 hrr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hG.eventually_lt_const h4)
  have h5 : ∀ n ≥ N + 1, ‖A ^ n‖ ≤ r ^ n := by
    intro n hn
    have h6 := hN n (by omega)
    rw [ENNReal.ofReal_lt_ofReal_iff hr0] at h6
    have hn0 : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                                 exact_mod_cast this.ne'
    have h7 := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h6.le n
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hn0, Real.rpow_one] at h7
  refine ⟨1 + ∑ n ∈ Finset.range (N + 1), ‖A ^ n‖ / r ^ n, fun n => ?_⟩
  have hsum : 0 ≤ ∑ n ∈ Finset.range (N + 1), ‖A ^ n‖ / r ^ n := Finset.sum_nonneg fun _ _ => by positivity
  rcases lt_or_ge n (N + 1) with hn | hn
  · have h6 : ‖A ^ n‖ / r ^ n ≤ ∑ n ∈ Finset.range (N + 1), ‖A ^ n‖ / r ^ n :=
      Finset.single_le_sum (f := fun n => ‖A ^ n‖ / r ^ n) (fun _ _ => by positivity) (Finset.mem_range.2 hn)
    rw [← div_le_iff₀ (by positivity)]; linarith
  · have h6 := h5 n hn
    have : 0 ≤ r ^ n := by positivity
    nlinarith

end NoFeller.Spectral
