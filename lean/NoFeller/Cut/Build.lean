-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Trace

@[expose] public section

/-!
# The localized family is a cut family
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

/-- The size of the localized field, for a fixed radius. -/
theorem Vf_size {Q : Profile lam} {C : ℝ} (B : FamB Q C) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ K, 0 < K ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖Vf R (fb Q b) t x‖ ≤ K / (√t + ‖x‖) := by
  obtain ⟨K, hK, h⟩ := Vs_size
  have hC := B.pos
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  refine ⟨3 * (C + 2 * (K * C * R⁻¹)), by positivity, ?_⟩
  intro b hb t ht x
  have hL := loc_fb Q b hR ht.1
  have hst : 0 < √t := Real.sqrt_pos.2 ht.1
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
  have hd : 0 < √t + ‖x‖ := by positivity
  rcases lt_or_ge R ‖x‖ with hx | hx
  · have h0 : Vf R (fb Q b) t x = 0 := hL.vec_off hx
    rw [h0, norm_zero]; positivity
  · have s1 : ∀ i, ContDiff ℝ ∞ (fb Q b i t) := fun i => ((flow_fb Q b).smooth i).slice ht.1
    have key : ∀ i, |Vf R (fb Q b) t x i| ≤ (C + 2 * (K * C * R⁻¹)) * (√t + ‖x‖)⁻¹ := by
      intro i
      have h1 := (h hR hC.le s1 (fun i x hx => (B.flow b hb).size i t ht x hx) i x).1
      have h2 := B.size b hb i t ht x
      have h3 : 1 ≤ 2 * (√t + ‖x‖)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hd]; linarith
      have h4 : K * C * R⁻¹ ≤ K * C * R⁻¹ * (2 * (√t + ‖x‖)⁻¹) :=
        le_mul_of_one_le_right (by positivity) h3
      calc |Vf R (fb Q b) t x i| ≤ |fb Q b i t x| + K * C * R⁻¹ := h1
        _ ≤ C * (√t + ‖x‖)⁻¹ + K * C * R⁻¹ * (2 * (√t + ‖x‖)⁻¹) := add_le_add h2 h4
        _ = _ := by ring
    refine (norm_le_sum _).trans ((Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_))
    simp [div_eq_mul_inv]; ring

/-- The defect tensors for all parameters. -/
theorem defect_all {Q : Profile lam} {C : ℝ} (hlam : 0 < lam) (B : FamB Q C) (D : Dom) {R : ℝ}
    (hR : 0 < R) (hR2 : R < 1 / 2) : ∃ K, 0 < K ∧ ∃ d : ℝ → ℝ → PiLp 2 fun _ : Fin 3 => D.L2,
      ∀ b ∈ Icc (0 : ℝ) 1, StronglyMeasurable (d b) ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ r in Ioc 0 t, ∑ j, ‖d b r j‖ₑ ^ 2
          ≤ ENNReal.ofReal (K * (t + t ^ (1 / 2 + 4 * lam)))) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ φ, D.IsSolTest φ →
          ∫ x, (inner ℝ (deriv (fun r => Vf R (fb Q b) r x) t - lap3 (Vf R (fb Q b) t) x) (φ x)
            - inner ℝ (Vf R (fb Q b) t x) (fderiv ℝ φ x (Vf R (fb Q b) t x))) ∂D.vol
          = -∫ x, ∑ j, inner ℝ (d b t j x) (fderiv ℝ φ x (EuclideanSpace.single j 1)) ∂D.vol := by
  obtain ⟨K, hK, h⟩ := exists_defect D hR hR2
  have hC := B.pos
  have ex : ∀ b : ℝ, ∃ d : ℝ → PiLp 2 fun _ : Fin 3 => D.L2, b ∈ Icc (0 : ℝ) 1 →
      StronglyMeasurable d ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ‖d t‖ ≤ K * (C + C ^ 2
        + C * t ^ (2 * lam - 1 / 4))) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ φ, D.IsSolTest φ →
          ∫ x, (inner ℝ (deriv (fun r => Vf R (fb Q b) r x) t - lap3 (Vf R (fb Q b) t) x) (φ x)
            - inner ℝ (Vf R (fb Q b) t x) (fderiv ℝ φ x (Vf R (fb Q b) t x))) ∂D.vol
          = -∫ x, ∑ j, inner ℝ (d t j x) (fderiv ℝ φ x (EuclideanSpace.single j 1)) ∂D.vol := by
    intro b
    by_cases hb : b ∈ Icc (0 : ℝ) 1
    · obtain ⟨d, h1, h2, h3⟩ := h (B.flow b hb) (E := fun t => C * t ^ (2 * lam - 1 / 4))
        (fun t ht => mul_nonneg hC.le (Real.rpow_nonneg ht.1.le _))
        (fun t ht i l => B.flux b hb i l t ⟨ht.1, ht.2.le⟩)
      exact ⟨d, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' hb⟩
  choose d hd using ex
  set M := K * (C + C ^ 2) with hM
  set N := K * C with hN
  have hM0 : 0 < M := by positivity
  have hN0 : 0 < N := by positivity
  refine ⟨2 * M ^ 2 + 2 * N ^ 2 * (1 / 2 + 4 * lam)⁻¹, by positivity, d, fun b hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hd b hb
  refine ⟨h1, fun t ht => ?_, h3⟩
  have he : -1 < 4 * lam - 1 / 2 := by linarith
  have pt : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ∑ j, ‖d b r j‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * M ^ 2 + 2 * N ^ 2 * r ^ (4 * lam - 1 / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with r hr hr1
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne (hr.2.trans ht.2) hr1⟩
    have h4 := h2 r hr'
    have e1 : ∑ j, ‖d b r j‖ₑ ^ 2 = ENNReal.ofReal (‖d b r‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      exact Finset.sum_congr rfl fun j _ => enorm_sq_ofReal _
    rw [e1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : 0 ≤ r ^ (2 * lam - 1 / 4) := Real.rpow_nonneg hr.1.le _
    have e2 : r ^ (4 * lam - 1 / 2) = (r ^ (2 * lam - 1 / 4)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]; congr 1; push_cast; ring
    have h5 : ‖d b r‖ ≤ M + N * r ^ (2 * lam - 1 / 4) := h4.trans (le_of_eq (by rw [hM, hN]; ring))
    rw [e2]
    calc ‖d b r‖ ^ 2 ≤ (M + N * r ^ (2 * lam - 1 / 4)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ ≤ _ := by nlinarith [sq_nonneg (M - N * r ^ (2 * lam - 1 / 4))]
  have i1 : IntervalIntegrable (fun r : ℝ => r ^ (4 * lam - 1 / 2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' he
  have i2 : IntervalIntegrable (fun r : ℝ => 2 * M ^ 2 + 2 * N ^ 2 * r ^ (4 * lam - 1 / 2))
      volume 0 t := intervalIntegrable_const.add (i1.const_mul _)
  refine (lintegral_mono_ae pt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal i2.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have : 0 ≤ r ^ (4 * lam - 1 / 2) := Real.rpow_nonneg hr.1.le _
    simp only [Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_add
    intervalIntegrable_const (i1.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl he)]
  have e3 : 4 * lam - 1 / 2 + 1 = 1 / 2 + 4 * lam := by ring
  have hpos : 0 < 1 / 2 + 4 * lam := by positivity
  rw [e3, Real.zero_rpow hpos.ne', sub_zero, sub_zero, smul_eq_mul]
  have p1 : 0 ≤ t ^ (1 / 2 + 4 * lam) := Real.rpow_nonneg ht.1.le _
  have p2 := ht.1.le
  have p3 : 0 ≤ (1 / 2 + 4 * lam)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  have q1 : 0 ≤ 2 * M ^ 2 * t ^ (1 / 2 + 4 * lam) := by positivity
  have q2 : 0 ≤ 2 * N ^ 2 * (1 / 2 + 4 * lam)⁻¹ * t := by positivity
  nlinarith

/-- **The cut family.** -/
theorem exists_cutFamily {Q : Profile lam} {C G Kg : ℝ} (hlam : 0 < lam) (B : FamB Q C) (D : Dom)
    {ρ : ℝ} (hR : 0 < ρ / 2) (hR2 : ρ / 2 < 1 / 2) (hG0 : 0 < G) (hKg : 0 < Kg)
    (hg : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      eLpNorm (fderiv ℝ (Vf (ρ / 2) (fb Q b) t)) 2 volume
        ≤ ENNReal.ofReal (Kg * (t ^ (-(1 / 4) : ℝ) + (√(ρ / 2))⁻¹)))
    {ψ : D.H} (hψ : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖VHf Q D hR hR2 b t - ψ‖ ≤ G * t ^ (1 / 4 : ℝ)) :
    ∃ F : CutFamily Q D ρ, F.ψ = ψ ∧ F.VH = VHf Q D hR hR2 := by
  obtain ⟨K1, hK1, h1⟩ := Vf_size B hR (by linarith)
  obtain ⟨K2, hK2, d, h2⟩ := defect_all hlam B D hR hR2
  have hρ : 0 < ρ := by linarith
  have hsi : 0 < (√(ρ / 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hR)
  set A := K1 + K2 + G + Kg * (1 + (√(ρ / 2))⁻¹) with hA
  have hKg' : 0 < Kg * (1 + (√(ρ / 2))⁻¹) := by positivity
  have jV : ∀ b i, JS (Ioi 0) (Vt (ρ / 2) (fb Q b) i) := fun b => js_Vt hR (flow_fb Q b).smooth
  refine ⟨{
    V := fun b t => Vf (ρ / 2) (fb Q b) t
    VH := VHf Q D hR hR2
    ψ := ψ
    defect := fun b r j => d b r j
    C := A
    VH_eq := fun b _ t ht => ?_
    smooth := fun b _ => ?_
    div_free := fun b _ t ht x => ?_
    support := fun b _ t ht => ?_
    core := fun b _ t ht x hx => ?_
    size := fun b hb t ht x => ?_
    gradient := fun b hb t ht => ?_
    trace := fun b hb t ht => ?_
    equation := fun b hb t ht φ hφ => (h2 b hb).2.2 t ht φ hφ
    defect_meas := fun b hb j => ?_
    defect_bound := fun b hb t ht => ?_ }, rfl, rfl⟩
  · rw [VHf_eq Q D hR hR2 b ht.1]
    exact (loc_fb Q b hR ht.1).toH_ae hR2
  · have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × E3 =>
        (WithLp.toLp 2 fun i => uncurry (Vt (ρ / 2) (fb Q b) i) p : E3)) (Ioi 0 ×ˢ univ) :=
      smooth_toLp fun i => jV b i
    exact h3.mono (prod_mono (fun t ht => ht.1) le_rfl)
  · have hL := loc_fb Q b hR ht.1
    exact (div3_eq (smooth_vec fun i => (hL.cc i).smooth) x).trans (hL.div x)
  · have hL := loc_fb Q b hR ht.1
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (show ρ / 2 < ρ by linarith))
    by_contra h'
    exact hx (hL.vec_off (by simpa using h'))
  · have hx' : ‖x‖ < ρ / 2 / 2 := by
      have := mem_ball_zero_iff.1 hx; linarith
    ext i
    have h3 : Vf (ρ / 2) (fb Q b) t x i = fb Q b i t x := Vs_core hR (fun i => fb Q b i t) i hx'
    rw [h3, fb, uS_eq, uX_eq Q i ht.1]
    rfl
  · refine (h1 b hb t ht x).trans ?_
    have hd : 0 < √t + ‖x‖ := by
      have := Real.sqrt_pos.2 ht.1; have := norm_nonneg x; linarith
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · refine (hg b hb t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 1 ≤ t ^ (-(1 / 4) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
    have h4 : (√(ρ / 2))⁻¹ ≤ (√(ρ / 2))⁻¹ * t ^ (-(1 / 4) : ℝ) :=
      le_mul_of_one_le_right hsi.le h3
    calc Kg * (t ^ (-(1 / 4) : ℝ) + (√(ρ / 2))⁻¹)
        ≤ Kg * (t ^ (-(1 / 4) : ℝ) + (√(ρ / 2))⁻¹ * t ^ (-(1 / 4) : ℝ)) := by gcongr
      _ = Kg * (1 + (√(ρ / 2))⁻¹) * t ^ (-(1 / 4) : ℝ) := by ring
      _ ≤ A * t ^ (-(1 / 4) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · refine (hψ b hb t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.1.le _)
  · exact ((PiLp.continuous_apply 2 _ j).comp_stronglyMeasurable (h2 b hb).1).aestronglyMeasurable
  · refine ((h2 b hb).2.1 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 0 ≤ t + t ^ (1 / 2 + 4 * lam) :=
      add_nonneg ht.1.le (Real.rpow_nonneg ht.1.le _)
    exact mul_le_mul_of_nonneg_right (by linarith) h3

/-! ### The Sobolev norms -/

/-- The modulus of the trace, uniformly in the radius. -/
theorem trace_modulus {Q : Profile lam} {G Kg N : ℝ} (hG0 : 0 < G) (hKg : 0 < Kg) (hN : 0 < N)
    {D : Dom} {R : ℝ} (hR : 0 < R) (hR2 : R < 1 / 2) (hR8 : R < 1 / 8)
    (hg : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, eLpNorm (fderiv ℝ (Vf R (fb Q b) t)) 2 volume
      ≤ ENNReal.ofReal (Kg * (t ^ (-(1 / 4) : ℝ) + (√R)⁻¹)))
    (hn : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ‖VHf Q D hR hR2 b t‖ ≤ N * √R)
    {ψ : D.H} (hψ : ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖VHf Q D hR hR2 b t - ψ‖ ≤ G * t ^ (1 / 4 : ℝ)) :
    ‖ψ‖ ^ 2 ≤ N ^ 2 * R ∧ ∀ y ∈ ball (0 : E3) 1, Md D y ψ.1
      ≤ ENNReal.ofReal ((56 * N ^ 2 + 112 * G ^ 2 + 16 * Kg ^ 2) * min R ‖y‖) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  have hψn : ‖ψ‖ ≤ N * √R := by
    have l1 : Tendsto (fun t : ℝ => N * √R + G * t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 (N * √R)) := by
      have h1 := ((Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).const_mul G |>.const_add (N * √R)
      simpa [Real.zero_rpow] using h1
    refine ge_of_tendsto l1 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h1 := hn 0 h0 t ht
    have h2 := hψ 0 h0 t ht
    have h3 : ‖ψ‖ ≤ ‖VHf Q D hR hR2 0 t‖ + ‖VHf Q D hR hR2 0 t - ψ‖ := by
      have := norm_sub_le (VHf Q D hR hR2 0 t) (VHf Q D hR hR2 0 t - ψ)
      rwa [sub_sub_cancel] at this
    linarith
  have hψs : ‖ψ‖ ^ 2 ≤ N ^ 2 * R := by
    calc ‖ψ‖ ^ 2 ≤ (N * √R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψn 2
      _ = N ^ 2 * R := by rw [mul_pow, Real.sq_sqrt hR.le]
  refine ⟨hψs, fun y hy => ?_⟩
  set K := 56 * N ^ 2 + 112 * G ^ 2 + 16 * Kg ^ 2 with hK
  have hψm : Measurable (ψ.1 : E3 → E3) := (Lp.stronglyMeasurable ψ.1).measurable
  rcases lt_or_ge R ‖y‖ with hyR | hyR
  · rw [min_eq_left hyR.le]
    refine (Md_le D hψm hy).trans ?_
    rw [norm_sq_eq]
    have e : ‖ψ.1‖ₑ ^ 2 = ENNReal.ofReal (‖ψ‖ ^ 2) := enorm_sq_ofReal ψ
    rw [e, show (56 : ℝ≥0∞) = ENNReal.ofReal 56 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (112 * G ^ 2 + 16 * Kg ^ 2) * R := by positivity
    nlinarith
  · rw [min_eq_right hyR]
    rcases eq_or_ne y 0 with rfl | hy0
    · have : Md D 0 ψ.1 = 0 := by simp [Md]
      rw [this]; exact zero_le
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    set t := ‖y‖ ^ 2 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, pow_le_one₀ hy'.le (mem_ball_zero_iff.1 hy).le⟩
    have e4 : t ^ (1 / 4 : ℝ) = √‖y‖ := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy'.le, Real.sqrt_eq_rpow]; norm_num
    have e5 : t ^ (-(1 / 4) : ℝ) = (√‖y‖)⁻¹ := by rw [Real.rpow_neg ht0.le, e4]
    have hsy : 0 < √‖y‖ := Real.sqrt_pos.2 hy'
    have hinv : (√R)⁻¹ ≤ (√‖y‖)⁻¹ := inv_anti₀ hsy (Real.sqrt_le_sqrt hyR)
    have g1 : eLpNorm (fderiv ℝ (Vf R (fb Q 0) t)) 2 volume
        ≤ ENNReal.ofReal (Kg * (2 * (√‖y‖)⁻¹)) := by
      refine (hg 0 h0 t ht1).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [e5]
      exact mul_le_mul_of_nonneg_left (by linarith) hKg.le
    have m1 := Md_VHf (D := D) (by positivity) hR hR2 hR8 ht0 g1 (y := y) (by linarith)
    have m2 := Md_H D ψ (VHf Q D hR hR2 0 t) hy
    have d1 : ‖ψ - VHf Q D hR hR2 0 t‖ₑ ^ 2 ≤ ENNReal.ofReal (G ^ 2 * ‖y‖) := by
      rw [enorm_sq_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hψ 0 h0 t ht1
      rw [norm_sub_rev, e4] at this
      calc ‖ψ - VHf Q D hR hR2 0 t‖ ^ 2 ≤ (G * √‖y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = G ^ 2 * ‖y‖ := by rw [mul_pow, Real.sq_sqrt hy'.le]
    have e6 : 2 * (‖y‖ ^ 2 * (Kg * (2 * (√‖y‖)⁻¹)) ^ 2) = 8 * Kg ^ 2 * ‖y‖ := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hy'.le]; field_simp; ring
    rw [e6] at m1
    refine m2.trans ((add_le_add (mul_le_mul_right d1 _) (mul_le_mul_right m1 _)).trans ?_)
    have c1 : ∀ c : ℝ, (112 : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (112 * c) := fun c => by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    have c2 : ∀ c : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (2 * c) := fun c => by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [c1, c2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ N ^ 2 * ‖y‖ := by positivity
    rw [hK]; nlinarith

/-- A bound that tends to zero. -/
theorem bound_tendsto {K e : ℝ} (he : 0 < e) {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => ENNReal.ofReal (K * f r ^ e) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r => K * f r ^ e) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp hf).const_mul K
    simpa [Real.zero_rpow he.ne'] using h2
  have h3 := (ENNReal.tendsto_ofReal h1)
  rw [ENNReal.ofReal_zero] at h3
  have h4 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h3
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4

/-- The family converges to its trace in `H^s`. -/
theorem trace_tendsto {Q : Profile lam} {G Kg Kψ : ℝ} (hG0 : 0 < G) (hKg : 0 < Kg) (hKψ : 0 ≤ Kψ)
    {D : Dom} {R : ℝ} (hR : 0 < R) (hR2 : R < 1 / 2) (hR8 : R < 1 / 8) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s < 1 / 2) {b : ℝ}
    (hg : ∀ t ∈ Ioc (0 : ℝ) 1, eLpNorm (fderiv ℝ (Vf R (fb Q b) t)) 2 volume
      ≤ ENNReal.ofReal (Kg * (t ^ (-(1 / 4) : ℝ) + (√R)⁻¹)))
    {ψ : D.H} (hψ : ∀ t ∈ Ioc (0 : ℝ) 1, ‖VHf Q D hR hR2 b t - ψ‖ ≤ G * t ^ (1 / 4 : ℝ))
    (hm : ∀ y ∈ ball (0 : E3) 1, Md D y ψ.1 ≤ ENNReal.ofReal (Kψ * min R ‖y‖)) :
    Tendsto (fun t => D.sobNorm s (VHf Q D hR hR2 b t - ψ)) (𝓝[>] 0) (𝓝 0) := by
  have hsi : 0 < (√R)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hR)
  set L := Kg * (1 + (√R)⁻¹) with hL
  have hL0 : 0 < L := by positivity
  set K := 224 * G ^ 2 + 8 * L ^ 2 + 4 * Kψ with hK
  have hK0 : 0 ≤ K := by positivity
  have hsq : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (bound_tendsto (K := K * (1 + Zs s)) (e := 1 / 2 - s) (by linarith) hsq)
    (Eventually.of_forall fun t => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hst : 0 < √t := Real.sqrt_pos.2 ht.1
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
  have e4 : (t ^ (1 / 4 : ℝ)) ^ 2 = √t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, Real.sqrt_eq_rpow]; norm_num
  have nw : ‖VHf Q D hR hR2 b t - ψ‖ ^ 2 ≤ G ^ 2 * √t := by
    calc _ ≤ (G * t ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hψ t ht) 2
      _ = G ^ 2 * √t := by rw [mul_pow, e4]
  set w := VHf Q D hR hR2 b t - ψ with hw
  refine sob_small D hs hs' hK0 hst.le hst1 ?_ fun y hy => ?_
  · rw [enorm_sq_ofReal]
    refine ENNReal.ofReal_le_ofReal (nw.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hst.le
    have : 0 ≤ 223 * G ^ 2 + 8 * L ^ 2 + 4 * Kψ := by positivity
    linarith
  · have crude : Md D y w.1 ≤ ENNReal.ofReal (56 * (G ^ 2 * √t)) := by
      refine (Md_le D (Lp.stronglyMeasurable w.1).measurable hy).trans ?_
      rw [norm_sq_eq]
      have e : ‖w.1‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := enorm_sq_ofReal w
      rw [e, show (56 : ℝ≥0∞) = ENNReal.ofReal 56 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have r0 : 0 ≤ 8 * L ^ 2 + 4 * Kψ := by positivity
    rcases le_total √t ‖y‖ with h1 | h1
    · rw [min_eq_left h1]
      refine crude.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hK]; nlinarith [mul_nonneg (sq_nonneg G) hst.le, mul_nonneg r0 hst.le]
    · rw [min_eq_right h1]
      rcases lt_or_ge (1 / 4) ‖y‖ with h2 | h2
      · refine crude.trans (ENNReal.ofReal_le_ofReal ?_)
        have : √t ≤ 4 * ‖y‖ := by linarith
        have h3 : G ^ 2 * √t ≤ G ^ 2 * (4 * ‖y‖) := mul_le_mul_of_nonneg_left this (sq_nonneg G)
        rw [hK]; nlinarith [mul_nonneg r0 (norm_nonneg y)]
      · have ht4 : 1 ≤ t ^ (-(1 / 4) : ℝ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
        have g1 : eLpNorm (fderiv ℝ (Vf R (fb Q b) t)) 2 volume
            ≤ ENNReal.ofReal (L * t ^ (-(1 / 4) : ℝ)) := by
          refine (hg t ht).trans (ENNReal.ofReal_le_ofReal ?_)
          have h4 : (√R)⁻¹ ≤ (√R)⁻¹ * t ^ (-(1 / 4) : ℝ) := le_mul_of_one_le_right hsi.le ht4
          calc Kg * (t ^ (-(1 / 4) : ℝ) + (√R)⁻¹)
              ≤ Kg * (t ^ (-(1 / 4) : ℝ) + (√R)⁻¹ * t ^ (-(1 / 4) : ℝ)) := by gcongr
            _ = _ := by rw [hL]; ring
        have m1 := Md_VHf (D := D) (mul_nonneg hL0.le (by linarith)) hR hR2 hR8 ht.1 g1 h2
        have e7 : (t ^ (-(1 / 4) : ℝ)) ^ 2 = (√t)⁻¹ := by
          rw [Real.rpow_neg ht.1.le, inv_pow, e4]
        have m1' : Md D y (VHf Q D hR hR2 b t).1 ≤ ENNReal.ofReal (2 * (L ^ 2 * ‖y‖)) := by
          refine m1.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [mul_pow, e7]
          have h5 : ‖y‖ * (√t)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hst).2 h1
          have h6 : 0 ≤ L ^ 2 * ‖y‖ := by positivity
          calc 2 * (‖y‖ ^ 2 * (L ^ 2 * (√t)⁻¹)) = 2 * (L ^ 2 * ‖y‖ * (‖y‖ * (√t)⁻¹)) := by ring
            _ ≤ 2 * (L ^ 2 * ‖y‖ * 1) := by gcongr
            _ = _ := by ring
        have m2 : Md D y ψ.1 ≤ ENNReal.ofReal (Kψ * ‖y‖) :=
          (hm y hy).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hKψ))
        refine (Md_sub (VHf Q D hR hR2 b t) ψ hy).trans
          ((add_le_add (mul_le_mul_right m1' _) (mul_le_mul_right m2 _)).trans ?_)
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hK]; nlinarith [mul_nonneg (sq_nonneg G) (norm_nonneg y)]

/-- **Proposition 3.1.** -/
theorem main (hlam : 0 < lam) (Q : Profile lam) (D : Dom) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → ∃ F : CutFamily Q D ρ, D.sobNorm s F.ψ < η ∧
      ∀ b ∈ Icc (0 : ℝ) 1, Tendsto (fun t => D.sobNorm s (F.VH b t - F.ψ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, B⟩ := exists_famB Q hlam
  obtain ⟨G, hG0, hG⟩ := incr_H B
  obtain ⟨N, hN0, hN⟩ := size_H B
  obtain ⟨Kg, hKg, hg⟩ := grad_L2 B
  set Kψ := 56 * N ^ 2 + 112 * G ^ 2 + 16 * Kg ^ 2 with hKψ
  have hKψ0 : 0 ≤ Kψ := by positivity
  have hhalf : Tendsto (fun ρ : ℝ => ρ / 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have small := (bound_tendsto (K := Kψ * (1 + Zs s)) (e := 1 / 2 - s) (by linarith)
    hhalf).eventually_lt_const hη
  obtain ⟨ρ₁, hρ₁, hsm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 small
  refine ⟨min ρ₁ (1 / 8), lt_min hρ₁ (by norm_num), fun ρ hρ hρ0 => ?_⟩
  have h1 : ρ < ρ₁ := hρ0.trans_le (min_le_left _ _)
  have h2 : ρ < 1 / 8 := hρ0.trans_le (min_le_right _ _)
  have hR : 0 < ρ / 2 := by positivity
  have hR2 : ρ / 2 < 1 / 2 := by linarith
  have hR8 : ρ / 2 < 1 / 8 := by linarith
  obtain ⟨ψ, hψ⟩ := exists_trace hR hR2 (hG D hR hR2)
  obtain ⟨F, hF1, hF2⟩ := exists_cutFamily hlam B D hR hR2 hG0 hKg (hg hR) hψ
  obtain ⟨m1, m2⟩ := trace_modulus hG0 hKg hN0 hR hR2 hR8 (hg hR) (hN D hR hR2) hψ
  refine ⟨F, ?_, fun b hb => ?_⟩
  · rw [hF1]
    refine (sob_small D hs hs' hKψ0 hR.le (by linarith) ?_ m2).trans_lt (hsm ⟨hρ, h1⟩)
    rw [enorm_sq_ofReal]
    refine ENNReal.ofReal_le_ofReal (m1.trans (mul_le_mul_of_nonneg_right ?_ hR.le))
    have : 0 ≤ 55 * N ^ 2 + 112 * G ^ 2 + 16 * Kg ^ 2 := by positivity
    linarith
  · rw [hF1, hF2]
    exact trace_tendsto hG0 hKg hKψ0 hR hR2 hR8 hs hs' (hg hR b hb) (hψ b hb) m2

end NoFeller.Cut
