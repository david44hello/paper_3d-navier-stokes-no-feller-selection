-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Separate
public import NoFeller.Local
public import NoFeller.Laws

@[expose] public section

/-!
# A continuum of mutually singular laws, with the center at the origin
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

theorem tendsto_gain {c a : ℝ} (hc : 0 < c) (ha : lam < a) (C : ℝ) :
    Tendsto (fun t : ℝ => (√(c * t ^ (2 * lam + 1 / 2)))⁻¹ * (C * (2 * t) ^ ((1 / 2 + 2 * a) / 2)))
      (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ := (√c)⁻¹ * C * 2 ^ ((1 / 2 + 2 * a) / 2) with hK
  have h : Tendsto (fun r : ℝ => K * r ^ (a - lam)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (a - lam) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : a - lam ≠ 0)] at this
    have h2 := (this.const_mul K).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h1
  have h1 : 0 < t := h1
  have e1 : (√(c * t ^ (2 * lam + 1 / 2)))⁻¹ = (√c)⁻¹ * t ^ (-(lam + 1 / 4)) := by
    rw [Real.sqrt_mul hc.le, mul_inv, Real.sqrt_eq_rpow (t ^ _), ← Real.rpow_mul h1.le,
      ← Real.rpow_neg h1.le]
    congr 2; ring
  have e2 : t ^ (a - lam) = t ^ (-(lam + 1 / 4)) * t ^ ((1 / 2 + 2 * a) / 2) := by
    rw [← Real.rpow_add h1]; congr 1; ring
  rw [e1, Real.mul_rpow (by norm_num) h1.le, hK, e2]; ring

/-- The test function that detects a deviation of size `2 δ` in one of finitely many numbers. -/
noncomputable def devTest {m : ℕ} (p δ : Fin m → ℝ) : (Fin m → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (∑ i, max 0 ((|x i - p i| - δ i) / δ i))) (by fun_prop) 1 fun x => by
      have h : 0 ≤ ∑ i, max 0 ((|x i - p i| - δ i) / δ i) :=
        Finset.sum_nonneg fun i _ => le_max_left _ _
      rw [Real.norm_of_nonneg (le_min zero_le_one h)]
      exact min_le_left _ _

theorem devTest_apply {m : ℕ} (p δ : Fin m → ℝ) (x : Fin m → ℝ) :
    devTest p δ x = min 1 (∑ i, max 0 ((|x i - p i| - δ i) / δ i)) := rfl

theorem devTest_nonneg {m : ℕ} (p δ x : Fin m → ℝ) : 0 ≤ devTest p δ x :=
  le_min zero_le_one (Finset.sum_nonneg fun i _ => le_max_left _ _)

theorem devTest_zero {m : ℕ} {p δ x : Fin m → ℝ} (hδ : ∀ i, 0 < δ i) (h : ∀ i, |x i - p i| ≤ δ i) :
    devTest p δ x = 0 := by
  rw [devTest_apply]
  have : ∑ i, max 0 ((|x i - p i| - δ i) / δ i) = 0 := Finset.sum_eq_zero fun i _ =>
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [h i]) (hδ i).le)
  rw [this]; norm_num

theorem devTest_one {m : ℕ} {p δ x : Fin m → ℝ} (hδ : ∀ i, 0 < δ i) {i : Fin m}
    (h : 2 * δ i ≤ |x i - p i|) : devTest p δ x = 1 := by
  rw [devTest_apply]
  refine min_eq_left ?_
  have h1 : 1 ≤ max 0 ((|x i - p i| - δ i) / δ i) :=
    le_max_of_le_right ((one_le_div (hδ i)).2 (by linarith))
  exact h1.trans (Finset.single_le_sum (f := fun i => max 0 ((|x i - p i| - δ i) / δ i))
    (fun i _ => le_max_left _ _) (Finset.mem_univ i))

theorem Dom.tendsto_mollH (D : Dom) (g : D.H) {ε : ℕ → ℝ≥0} (hε0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => D.mollH (ε n) (hε0 n) g) atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro r hr
  obtain ⟨d, hd, hd2⟩ := (Metric.tendsto_nhds_nhds.1 (D.tendsto_tr_zero g.1)) (r / 2) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (NNReal.tendsto_coe.2 hε)) d hd
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (ε n : ℝ) < d := by
    have := hN n hn
    rwa [Real.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at this
  have h2 := D.norm_moll_sub_le (kernelBump (ε n) (hε0 n)) g.1 (r := r / 2) fun y hy => by
    have h3 : dist (-y) 0 < d := by
      rw [dist_zero_right, norm_neg]
      have h4 : ‖y‖ < (ε n : ℝ) / 2 := hy
      have h5 : (0 : ℝ) < ε n := hε0 n
      linarith
    have := hd2 h3
    rw [dist_eq_norm] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h3 : ‖D.mollH (ε n) (hε0 n) g - g‖ ≤ r / 2 := h2
  linarith

theorem CutFamily.tendsto_trace (F : CutFamily Q D ρ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {ε : ℕ → ℝ≥0}
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => F.VH b (ε n)) atTop (𝓝 F.ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hε' : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.2 hε
  have h1 : Tendsto (fun n => F.C * (ε n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto).comp hε'
    rw [Real.zero_rpow (by norm_num)] at this
    simpa using this.const_mul F.C
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
  filter_upwards [hε'.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact F.trace b hb _ ⟨hε0 n, hn.le⟩

/-- For every `b` there is a suitable solution from `ψ + g` whose observations at the times `q_j`
converge to `b` almost surely. The observations do not depend on `b`. -/
theorem exists_limit_solution (h0 : 0 < lam) (h8 : lam < 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 8)
    (F : CutFamily Q D ρ) {g : D.H} (hg : D.Centered g) {ι : Type} [Countable ι] (Φ : Diffusion D ι)
    {R c : ℝ} (hR1 : 1 ≤ R) (hc : 0 < c) {q : ℕ → ℝ≥0} (hq0 : ∀ j, 0 < q j)
    (hq1 : ∀ j, (q j : ℝ) < 1) (hq : Tendsto q atTop (𝓝 0)) {ℓ : ℕ → D.H}
    (hℓ : ∀ j, ∀ b ∈ Icc (0 : ℝ) 1, inner ℝ (ℓ j) (F.VH b (q j) - F.VH 0 (q j)) = b)
    (hℓ2 : ∀ j, ∀ v : D.H, |inner ℝ (ℓ j) v|
      ≤ (√(c * (q j : ℝ) ^ (2 * lam + 1 / 2)))⁻¹ * D.ballNorm (R * √(q j : ℝ)) v)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ (Ω : Type) (X : MartSol Φ (F.ψ + g) Ω), X.IsSuitable ∧
      X.P {ω | ¬ Tendsto (fun j => (inner ℝ (ℓ j) (X.u (q j) ω - F.VH 0 (q j)) : ℝ)) atTop (𝓝 b)} = 0 := by
  -- the approximating solutions
  let ε : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have εlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Ωn Xn hXn using fun n => suitable_exists Φ (F.VH b (ε n) + D.mollH (ε n) (ε0 n) g)
  have dlim : Tendsto (fun n => F.VH b (ε n) + D.mollH (ε n) (ε0 n) g) atTop (𝓝 (F.ψ + g)) :=
    (F.tendsto_trace hb ε0 εlim).add (D.tendsto_mollH g ε0 εlim)
  obtain ⟨φ, hφ, Ω, X, hX, hlaw⟩ := suitable_closure Φ dlim Xn hXn
  refine ⟨Ω, X, hX, ?_⟩
  letI := X.mΩ
  have := X.prob
  -- it is enough to bound the probability by every positive number
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) zero_le
  rw [zero_add]
  have hη' : (0 : ℝ) < η := hη
  obtain ⟨T, hT0, hT1, est⟩ := local_estimate h0 (by linarith) Q D hρ0 hρ F (a := 3 / 2 * lam)
    (by linarith) (by linarith) (by linarith) hg Φ hη'
  obtain ⟨C, est⟩ := est R hR1
  set K : ℕ → ℝ := fun j => (√(c * (q j : ℝ) ^ (2 * lam + 1 / 2)))⁻¹ with hK
  have K0 : ∀ j, 0 ≤ K j := fun j => by positivity
  set e : ℝ := (1 / 2 + 2 * (3 / 2 * lam)) / 2 with he
  set δ : ℕ → ℝ := fun j => K j * (√|C| * (2 * (q j : ℝ)) ^ e) + (1 / 2) ^ j with hδ
  have δ0 : ∀ j, 0 < δ j := fun j => by
    have h1 : 0 ≤ K j * (√|C| * (2 * (q j : ℝ)) ^ e) := by
      have := K0 j; positivity
    have h2 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    simp only [hδ]; linarith
  have qlim : Tendsto (fun j => (q j : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 hq, Eventually.of_forall fun j => hq0 j⟩
  have δlim : Tendsto δ atTop (𝓝 0) := by
    have h1 := (tendsto_gain (lam := lam) (a := 3 / 2 * lam) hc (by linarith) (√|C|)).comp qlim
    have h2 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  obtain ⟨J, hJ⟩ : ∃ J, ∀ j ≥ J, (q j : ℝ) < T / 2 :=
    eventually_atTop.1 ((NNReal.tendsto_coe.2 hq).eventually (gt_mem_nhds (by simpa using hT0)))
  set p : ℕ → ℝ := fun j => b + inner ℝ (ℓ j) (F.VH 0 (q j)) with hp
  -- finitely many times
  have fin : ∀ m : ℕ, X.P {ω | ∃ i : Fin m,
      2 * δ (J + i) ≤ |inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) - p (J + i)|} ≤ η := by
    intro m
    set f := devTest (fun i : Fin m => p (J + i)) (fun i : Fin m => δ (J + i)) with hf
    have late : ∀ᶠ n in atTop, ∀ i : Fin m, ε n ≤ q (J + i) ∧
        |inner ℝ (ℓ (J + i)) (F.VH b ((q (J + i) + ε n : ℝ≥0) : ℝ))
          - inner ℝ (ℓ (J + i)) (F.VH b (q (J + i)))| ≤ (1 / 2) ^ (J + (i : ℕ)) := by
      refine eventually_all.2 fun i => ?_
      refine ((εlim.eventually (gt_mem_nhds (hq0 _))).mono fun n hn => hn.le).and ?_
      have h1 : Tendsto (fun n => ((q (J + i) + ε n : ℝ≥0) : ℝ)) atTop (𝓝 (q (J + i) : ℝ)) := by
        have h2 : Tendsto (fun n => q (J + i) + ε n) atTop (𝓝 (q (J + i) + 0)) :=
          tendsto_const_nhds.add εlim
        rw [add_zero] at h2
        exact (NNReal.continuous_coe.tendsto _).comp h2
      have h3 := (F.tendsto_VH hb (hq0 (J + i)) (hq1 _)).comp h1
      have h4 := ((continuous_const.inner continuous_id :
        Continuous fun v : D.H => (inner ℝ (ℓ (J + i)) v : ℝ)).tendsto _).comp h3
      have h5 := (Metric.tendsto_nhds.1 h4) ((1 / 2) ^ (J + (i : ℕ))) (by positivity)
      filter_upwards [h5] with n hn
      rw [Real.dist_eq] at hn; exact hn.le
    have small : ∀ᶠ n in atTop, (ε n : ℝ) ≤ T :=
      ((NNReal.tendsto_coe.2 εlim).eventually (gt_mem_nhds (by simpa using hT0))).mono fun n hn => hn.le
    have bound : ∀ᶠ n in atTop, (Xn n).toWeakSol.meanMany (fun i : Fin m => q (J + i))
        (fun i => ℓ (J + i)) f ≤ η := by
      filter_upwards [late, small] with n hn hnT
      letI := (Xn n).mΩ
      have := (Xn n).prob
      obtain ⟨S, hS, hPS, hgood⟩ := est b hb (ε n) (ε0 n) hnT (Ωn n) (Xn n) (hXn n)
      have mu : ∀ i : Fin m, Measurable fun ω => (inner ℝ (ℓ (J + i)) ((Xn n).u (q (J + i)) ω) : ℝ) :=
        fun i => (continuous_const.inner continuous_id).measurable.comp ((Xn n).toWeakSol.measurable_u _)
      have mf : Measurable fun ω => f fun i : Fin m => inner ℝ (ℓ (J + i)) ((Xn n).u (q (J + i)) ω) :=
        f.continuous.measurable.comp (measurable_pi_iff.2 mu)
      have h1 : (Xn n).toWeakSol.meanMany (fun i : Fin m => q (J + i)) (fun i => ℓ (J + i)) f
          ≤ ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂(Xn n).P := by
        refine integral_mono (Integrable.of_bound mf.aestronglyMeasurable 1
          (Eventually.of_forall fun ω => ?_)) ((integrable_const _).indicator hS) fun ω => ?_
        · rw [Real.norm_of_nonneg (devTest_nonneg _ _ _)]; exact min_le_left _ _
        · by_cases hω : ω ∈ S
          · simp only [indicator_of_mem hω]; exact min_le_left _ _
          · simp only [indicator_of_notMem hω]
            refine (devTest_zero (fun i => δ0 _) fun i => ?_).le
            set j := J + (i : ℕ) with hj
            have t1 : ε n ≤ q j + ε n := le_add_self
            have t2 : ((q j + ε n : ℝ≥0) : ℝ) ≤ 2 * q j := by
              have : (ε n : ℝ) ≤ q j := by exact_mod_cast (hn i).1
              push_cast; linarith
            have t3 : ((q j + ε n : ℝ≥0) : ℝ) ≤ T := by linarith [hJ j (by omega)]
            have h2 := hgood ω hω (q j + ε n) t1 t3
            simp only [add_tsub_cancel_right] at h2
            have qp : (0 : ℝ) < q j := hq0 j
            have h3 : D.ballNorm (R * √(q j : ℝ)) ((Xn n).u (q j) ω - F.VH b ((q j + ε n : ℝ≥0) : ℝ))
                ≤ √|C| * (2 * (q j : ℝ)) ^ e := by
              have r1 : R * √(q j : ℝ) ≤ R * √((q j + ε n : ℝ≥0) : ℝ) := by
                have : (0 : ℝ) ≤ ε n := (ε n).2
                gcongr; push_cast; linarith
              refine (D.ballNorm_mono r1 _).trans ?_
              have r2 : (2 * (q j : ℝ)) ^ e = √((2 * (q j : ℝ)) ^ (1 / 2 + 2 * (3 / 2 * lam))) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), he]
                congr 1; ring
              rw [r2, ← Real.sqrt_mul (abs_nonneg _)]
              refine Real.sqrt_le_sqrt (h2.trans ?_)
              have r3 : (0 : ℝ) ≤ ((q j + ε n : ℝ≥0) : ℝ) := (q j + ε n).2
              calc _ ≤ |C| * ((q j + ε n : ℝ≥0) : ℝ) ^ (1 / 2 + 2 * (3 / 2 * lam)) := by
                    gcongr; exact le_abs_self _
                _ ≤ _ := by gcongr
            have h4 := (hℓ2 j _).trans (mul_le_mul_of_nonneg_left h3 (K0 j))
            have h5 := (hn i).2
            have h6 := hℓ j b hb
            rw [inner_sub_right] at h4 h6
            have e1 : inner ℝ (ℓ j) ((Xn n).u (q j) ω) - p j
                = (inner ℝ (ℓ j) ((Xn n).u (q j) ω) - inner ℝ (ℓ j) (F.VH b ((q j + ε n : ℝ≥0) : ℝ)))
                  + (inner ℝ (ℓ j) (F.VH b ((q j + ε n : ℝ≥0) : ℝ)) - inner ℝ (ℓ j) (F.VH b (q j))) := by
              simp only [hp]; linarith
            rw [e1]
            exact (abs_add_le _ _).trans (add_le_add h4 h5)
      refine h1.trans ?_
      rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
      exact ENNReal.toReal_le_of_le_ofReal hη'.le hPS
    have h2 := le_of_tendsto (hlaw m (fun i : Fin m => q (J + i)) (fun i => ℓ (J + i)) f)
      (hφ.tendsto_atTop.eventually bound)
    have mu : ∀ i : Fin m, Measurable fun ω => (inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) : ℝ) :=
      fun i => (continuous_const.inner continuous_id).measurable.comp (X.toWeakSol.measurable_u _)
    have mf : Measurable fun ω => f fun i : Fin m => inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) :=
      f.continuous.measurable.comp (measurable_pi_iff.2 mu)
    set B : Set Ω := {ω | ∃ i : Fin m,
      2 * δ (J + i) ≤ |inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) - p (J + i)|} with hB
    have mB : MeasurableSet B := by
      have : B = ⋃ i : Fin m, {ω | 2 * δ (J + i)
          ≤ |inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) - p (J + i)|} := by ext; simp [hB]
      rw [this]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_le measurable_const (((mu i).sub_const _).abs)
    have h3 : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂X.P ≤ η := by
      refine le_trans (integral_mono ((integrable_const _).indicator mB)
        (Integrable.of_bound mf.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_))
        fun ω => ?_) h2
      · rw [Real.norm_of_nonneg (devTest_nonneg _ _ _)]; exact min_le_left _ _
      · by_cases hω : ω ∈ B
        · simp only [indicator_of_mem hω]
          obtain ⟨i, hi⟩ := hω
          exact (devTest_one (fun i => δ0 _) hi).ge
        · simp only [indicator_of_notMem hω]; exact devTest_nonneg _ _ _
    rw [integral_indicator_const _ mB, smul_eq_mul, mul_one] at h3
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη'.le).2 h3
  -- all times
  have mono : Monotone fun m : ℕ => {ω | ∃ i : Fin m,
      2 * δ (J + i) ≤ |inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) - p (J + i)|} := by
    intro m m' hm ω hω
    obtain ⟨i, hi⟩ := hω
    exact ⟨Fin.castLE hm i, hi⟩
  have all : X.P (⋃ m : ℕ, {ω | ∃ i : Fin m,
      2 * δ (J + i) ≤ |inner ℝ (ℓ (J + i)) (X.u (q (J + i)) ω) - p (J + i)|}) ≤ η := by
    rw [mono.measure_iUnion]
    exact iSup_le fin
  refine (measure_mono fun ω hω => ?_).trans all
  by_contra hno
  refine hω ?_
  have good : ∀ j ≥ J, |inner ℝ (ℓ j) (X.u (q j) ω) - p j| < 2 * δ j := by
    intro j hj
    by_contra hlt
    push Not at hlt
    refine hno (mem_iUnion.2 ⟨j - J + 1, ⟨⟨j - J, by omega⟩, ?_⟩⟩)
    have : J + (j - J) = j := by omega
    simp only [this]; exact hlt
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun j => dist_nonneg) ?_ (by simpa using δlim.const_mul 2)
  filter_upwards [eventually_ge_atTop J] with j hj
  rw [Real.dist_eq, inner_sub_right]
  have h1 := (good j hj).le
  have e1 : inner ℝ (ℓ j) (X.u (q j) ω) - inner ℝ (ℓ j) (F.VH 0 (q j)) - b
      = inner ℝ (ℓ j) (X.u (q j) ω) - p j := by simp only [hp]; ring
  rwa [e1]

end NoFeller
