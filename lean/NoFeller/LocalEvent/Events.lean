-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Noise

@[expose] public section

/-!
# The bad events: the driving path, the noise of the energy, the cross noise
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {u : ℝ≥0 → Ω → D.H}
  [Countable ι] [IsProbabilityMeasure P] {J : Set ℕ} {e : J → D.H} {τ : J → testSpace D}
  {ψ : ℕ → testSpace D}

/-! ### The driving path -/

theorem half_rpow_lt {s : ℝ} (hs : 0 < s) : (1 / 2 : ℝ) ^ s < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hs

theorem half_rpow_nonneg (s : ℝ) : 0 ≤ (1 / 2 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _

/-- `|M(t)|² ≤ t^q` for all `0 < t ≤ T`, outside an event of probability `C T^{1-q}`. -/
theorem event_drive (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ≤ (1 : ℝ≥0), mass Φ P u 0 t ≤ t * ENNReal.ofReal C) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ T ∧ (t : ℝ) ^ q < ‖drive h e τ (fun r => u r ω) t‖ ^ 2}
      ≤ ENNReal.ofReal (C * 2 ^ q * T ^ (1 - q) * (1 - (1 / 2 : ℝ) ^ (1 - q))⁻¹) := by
  have hs : 0 < 1 - q := by linarith
  set l : ℕ → ℝ := fun j => T * (1 / 2) ^ (j + 1) with hl
  have hl0 : ∀ j, 0 < l j := fun j => by positivity
  refine (measure_mono (t := ⋃ j, {ω | ∃ t ≤ (T * (1 / 2) ^ j).toNNReal,
      l j ^ q < ‖drive h e τ (fun r => u r ω) t‖ ^ 2}) ?_).trans
    (union_geom (by positivity) (half_rpow_nonneg _) (half_rpow_lt hs) fun j => ?_)
  · rintro ω ⟨t, h0, h1, h2⟩
    have h0' : (0 : ℝ) < t := h0
    obtain ⟨j, h3, h4⟩ := exists_nat_pow_near_of_lt_one (x := (t : ℝ) / T) (y := 1 / 2) (by positivity)
      ((div_le_one hT).2 h1) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ hT, mul_comm] at h3
    rw [div_le_iff₀ hT, mul_comm] at h4
    refine mem_iUnion.2 ⟨j, t, ?_, lt_of_le_of_lt (Real.rpow_le_rpow (hl0 j).le h3.le hq0) h2⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact h4
  · have h5 : (0 : ℝ) < l j ^ q := Real.rpow_pos_of_pos (hl0 j) _
    have h6 : (T * (1 / 2) ^ j).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc T * (1 / 2) ^ j ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    refine (drive_prob S he hτ hψ _ h5).trans ?_
    calc mass Φ P u 0 (T * (1 / 2) ^ j).toNNReal / ENNReal.ofReal (l j ^ q)
        ≤ ((T * (1 / 2) ^ j).toNNReal * ENNReal.ofReal C) / ENNReal.ofReal (l j ^ q) := by
          gcongr; exact hC _ h6
      _ = ENNReal.ofReal (T * (1 / 2) ^ j * C / l j ^ q) := by
          rw [ENNReal.ofReal_div_of_pos h5, ENNReal.ofReal_mul (by positivity)]; rfl
      _ = _ := by
          congr 1
          have h7 : (0 : ℝ) < (1 / 2) ^ j := by positivity
          have h8 : l j ^ q = T ^ q * ((1 / 2 : ℝ) ^ j) ^ q * (1 / 2) ^ q := by
            simp only [hl]
            rw [pow_succ, ← mul_assoc, Real.mul_rpow (by positivity) (by norm_num),
              Real.mul_rpow hT.le h7.le]
          have h9 : (2 : ℝ) ^ q * (1 / 2) ^ q = 1 := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          have h10 : ((1 / 2 : ℝ) ^ (1 - q)) ^ j = (1 / 2 : ℝ) ^ j / ((1 / 2 : ℝ) ^ j) ^ q := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_natCast, Real.rpow_sub h7, Real.rpow_one]
          have h11 : T ^ (1 - q) = T / T ^ q := by rw [Real.rpow_sub hT, Real.rpow_one]
          have a1 : (0 : ℝ) < T ^ q := Real.rpow_pos_of_pos hT _
          have a2 : (0 : ℝ) < ((1 / 2 : ℝ) ^ j) ^ q := Real.rpow_pos_of_pos h7 _
          have a3 : (0 : ℝ) < (1 / 2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
          have a4 : (2 : ℝ) ^ q = ((1 / 2 : ℝ) ^ q)⁻¹ := eq_inv_of_mul_eq_one_left h9
          rw [h8, h10, h11, a4]
          field_simp

/-! ### The noise of the energy inequality -/

theorem cutAt_test (D : Dom) (k : ℕ) : D.IsTest (D.cutAt k) := by
  refine isTest_ext D (chi_contDiff k) ?_
  have h1 : tsupport (chi k) ⊆ Metric.closedBall 0 (rad k) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h2
    exact hx (chi_zero (not_le.1 h2).le)
  exact h1.trans (Metric.closedBall_subset_ball (by linarith [rad_le k]))

theorem cutAt_range (D : Dom) (k : ℕ) (x : E3) : 0 ≤ D.cutAt k x ∧ D.cutAt k x ≤ 1 := by
  unfold Dom.cutAt Dom.ext
  split <;> exact ⟨chi_nonneg k _, chi_le_one k _⟩

theorem cutAt_weight (D : Dom) (k : ℕ) : D.IsWeight (D.cutAt k) :=
  Or.inl ⟨cutAt_test D k, fun x => (cutAt_range D k x).1⟩

/-- The time horizon at the radius `rad k`. -/
noncomputable def hor (T : ℝ) (k : ℕ) : ℝ≥0 := (min T (rad k ^ 2)).toNNReal

theorem hor_coe {T : ℝ} (hT : 0 < T) (k : ℕ) : (hor T k : ℝ) = min T (rad k ^ 2) :=
  Real.coe_toNNReal _ (le_min hT.le (sq_nonneg _))

theorem hor_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < hor T k :=
  Real.toNNReal_pos.2 (lt_min hT (pow_pos (rad_pos k) 2))

theorem le_hor {T : ℝ} (hT : 0 < T) {k : ℕ} {t : ℝ≥0} (h1 : (t : ℝ) ≤ T) (h2 : (t : ℝ) ≤ rad k ^ 2) :
    t ≤ hor T k := by
  rw [← NNReal.coe_le_coe, hor_coe hT]; exact le_min h1 h2

/-- The failure probability in the form in which it is summed over the radii. -/
theorem fail_le {c T a κ : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hp : 0 < 1 - 8 * a - 4 * κ) (k : ℕ) :
    ENNReal.ofReal (c * rad k * hor T k) / ENNReal.ofReal ((rad k ^ (2 * (1 / 2 + 2 * a) + κ)) ^ 2)
      ≤ ENNReal.ofReal (c * T ^ κ * ((1 / 2 : ℝ) ^ (1 - 8 * a - 4 * κ)) ^ k) := by
  have hr := rad_pos k
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hor_coe hT, mul_assoc, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((radius_num hT hr hκ hκ1).trans ?_) hc
  gcongr
  exact rad_rpow_le k hp

/-- The noise of the energy inequality is small at all radii, as long as the weighted energy of `u` is
bounded, outside an event of small probability. -/
theorem event_noise {W : ι → ℝ≥0 → Ω → ℝ} {N : ℕ → ℝ≥0 → Ω → ℝ}
    (I : ∀ k, IsItoIntegral ℱ P W (fun j r ω => ∫ x, D.cutAt k x
      * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) j).1 x) ∂D.vol) (N k)) {C : ℝ} (hC0 : 0 ≤ C) (Λ : ℝ)
    {T a κ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hp : 0 < 1 - 8 * a - 4 * κ) :
    P {ω | (∀ r ≤ (1 : ℝ≥0), ‖Φ.G (u r ω)‖ₑ ^ 2 ≤ ENNReal.ofReal C) ∧ ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
        (t : ℝ) ≤ rad k ^ 2 ∧ (∀ s ≤ t, D.energyOn (D.cutAt k) (u s ω) ≤ Λ * rad k) ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |N k t ω|}
      ≤ ENNReal.ofReal ((2 * |Λ| + 1) * (C + 1) * T ^ κ * (1 - (1 / 2 : ℝ) ^ (1 - 8 * a - 4 * κ))⁻¹) := by
  set c : ℝ := (2 * |Λ| + 1) * (C + 1) with hc
  have hc0 : 0 < c := by positivity
  refine (measure_mono (t := ⋃ k, {ω | ∃ t ≤ hor T k, timeLInt t (fun r => ∑' j, ‖(∫ x, D.cutAt k x
      * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) j).1 x) ∂D.vol : ℝ)‖ₑ ^ 2) < ENNReal.ofReal (c * rad k * hor T k)
      ∧ rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |N k t ω|}) ?_).trans
    (union_geom (by positivity) (half_rpow_nonneg _) (half_rpow_lt hp) fun k => ?_)
  · rintro ω ⟨h1, k, t, h2, h3, h4, h5⟩
    refine mem_iUnion.2 ⟨k, t, le_hor hT h2 h3, ?_, h5⟩
    have hr := rad_pos k
    have h6 : ∀ r ∈ Icc (0 : ℝ) t, ∑' j, ‖(∫ x, D.cutAt k x * inner ℝ ((u r.toNNReal ω).1 x)
        ((Φ.G (u r.toNNReal ω) j).1 x) ∂D.vol : ℝ)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * |Λ| * rad k * C) := by
      intro r hr'
      have h7 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr'.2
      have h8 : r.toNNReal ≤ 1 := h7.trans (by exact_mod_cast h2.trans hT1)
      refine (weighted_le (cutAt_test D k).smooth.continuous (fun x => (cutAt_range D k x).1)
        (fun x => (cutAt_range D k x).2) _).trans ?_
      rw [ENNReal.ofReal_mul (p := 2 * |Λ| * rad k) (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (h1 _ h8)
      have h9 := h4 _ h7
      have h10 : Λ * rad k ≤ |Λ| * rad k := by gcongr; exact le_abs_self _
      linarith
    calc timeLInt t _ ≤ ∫⁻ _ in Icc (0 : ℝ) t, ENNReal.ofReal (2 * |Λ| * rad k * C) :=
          setLIntegral_mono' measurableSet_Icc h6
      _ = ENNReal.ofReal (2 * |Λ| * rad k * C * t) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      _ < ENNReal.ofReal (c * rad k * hor T k) := by
          have h11 : (t : ℝ) ≤ hor T k := by exact_mod_cast le_hor hT h2 h3
          have h12 : (0 : ℝ) < hor T k := hor_pos hT k
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
          calc 2 * |Λ| * rad k * C * t ≤ 2 * |Λ| * rad k * C * hor T k := by gcongr
            _ = 2 * |Λ| * C * rad k * hor T k := by ring
            _ < c * rad k * hor T k := by
                have : 2 * |Λ| * C < c := by
                  rw [hc]; nlinarith [abs_nonneg Λ]
                gcongr
  · have hr := rad_pos k
    have h12 : (0 : ℝ) < hor T k := hor_pos hT k
    exact (ito_maximal (I k) (hor T k) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      (Real.rpow_pos_of_pos hr _)).trans (fail_le hc0.le hT hκ hκ1 hp k)

/-! ### The cross noise -/

theorem drive_zero (hu : ∀ᵐ ω ∂P, u 0 ω = h) : ∀ᵐ ω ∂P, drive h e τ (fun r => u r ω) 0 = 0 := by
  filter_upwards [hu] with ω h1
  unfold drive
  refine (tsum_congr fun i => ?_).trans tsum_zero
  have h2 : noise h (fun r => u r ω) (τ i).1 0 = 0 := by simp [noise, h1, timeInt]
  rw [h2, zero_smul]

variable {lam : ℝ} {Q : Profile lam} {ρ : ℝ}

/-- The constant for the size of `V_b`. -/
noncomputable def vConst (F : CutFamily Q D ρ) : ℝ := F.C ^ 2 * (3 * (volume : Measure E3).real (Metric.ball 0 1))

theorem vConst_nonneg (F : CutFamily Q D ρ) : 0 ≤ vConst F := by unfold vConst; positivity

/-- The cross noise is small at all radii, outside an event of small probability. -/
theorem event_cross (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ≤ (1 : ℝ≥0), mass Φ P u 0 t ≤ t * ENNReal.ofReal C) {ε : ℝ≥0} (hε : 0 < ε)
    {T a κ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hp : 0 < 1 - 8 * a - 4 * κ) :
    P {ω | ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (t : ℝ) ≤ rad k ^ 2 ∧ (ε + t : ℝ) ≤ 1 ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ)
          < |F.crossNoise b ε (drive h e τ fun r => u r ω) k t|}
      ≤ ENNReal.ofReal (vConst F * C * T ^ κ * (1 - (1 / 2 : ℝ) ^ (1 - 8 * a - 4 * κ))⁻¹) := by
  have hv0 := vConst_nonneg F
  have hset : {ω | ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (t : ℝ) ≤ rad k ^ 2 ∧ (ε + t : ℝ) ≤ 1 ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |F.crossNoise b ε (drive h e τ fun r => u r ω) k t|}
      = ⋃ k, {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (t : ℝ) ≤ rad k ^ 2 ∧ (ε + t : ℝ) ≤ 1 ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |F.crossNoise b ε (drive h e τ fun r => u r ω) k t|} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
  rw [hset]
  refine union_geom (by positivity) (half_rpow_nonneg _) (half_rpow_lt hp) fun k => ?_
  have hr := rad_pos k
  have hl : 0 < rad k ^ (2 * (1 / 2 + 2 * a) + κ) := Real.rpow_pos_of_pos hr _
  rcases lt_or_ge (ε : ℝ) 1 with hε1 | hε1
  · -- the curve on `[0, t₁]`
    set t₁ : ℝ≥0 := min (hor T k) (1 - ε : ℝ).toNNReal with ht₁
    have h1 : ((1 - ε : ℝ).toNNReal : ℝ) = 1 - ε := Real.coe_toNNReal _ (by linarith)
    have ht0 : 0 < t₁ := lt_min (hor_pos hT k) (Real.toNNReal_pos.2 (by linarith))
    have ht1 : (ε + t₁ : ℝ) ≤ 1 := by
      have : (t₁ : ℝ) ≤ (1 - ε : ℝ).toNNReal := by exact_mod_cast min_le_right _ _
      linarith
    have hth : t₁ ≤ hor T k := min_le_left _ _
    have hh1 : hor T k ≤ 1 := by
      rw [← NNReal.coe_le_coe, hor_coe hT]; exact (min_le_left _ _).trans hT1
    obtain ⟨K, V⟩ := exists_curve F hρ' hb k hε ht1
    have h2 := cross_prob S he hτ hψ S.initial ht0 V (c := ENNReal.ofReal (vConst F * rad k))
      ENNReal.ofReal_ne_top (fun s hs => ?_) hl
    · refine (measure_mono ?_).trans (h2.trans (le_trans ?_ (fail_le (mul_nonneg hv0 hC0) hT hκ hκ1 hp k)))
      · rintro ω ⟨t, a1, a2, a3, a4⟩
        refine ⟨t, le_min (le_hor hT a1 a2) ?_, ?_⟩
        · rw [← NNReal.coe_le_coe, h1]; linarith
        · rwa [crossNoise_eq F hρ' hb k hε _ a3] at a4
      · gcongr
        calc ENNReal.ofReal (vConst F * rad k) * mass Φ P u 0 t₁
            ≤ ENNReal.ofReal (vConst F * rad k) * (t₁ * ENNReal.ofReal C) := by
              gcongr; exact hC t₁ (hth.trans hh1)
          _ ≤ ENNReal.ofReal (vConst F * rad k) * (hor T k * ENNReal.ofReal C) := by gcongr
          _ = ENNReal.ofReal (vConst F * C * rad k * hor T k) := by
              rw [← ENNReal.ofReal_coe_nnreal (p := hor T k), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    · have h3 : (ε + s : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
        have : (s : ℝ) < t₁ := by exact_mod_cast hs
        linarith⟩
      exact cW_sq_le F hb k h3
  · -- only the time zero is left
    refine le_trans (le_of_eq ?_) zero_le
    refine measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [drive_zero (e := e) (τ := τ) S.initial] with ω h1
    rintro ⟨t, a1, a2, a3, a4⟩
    have h2 : t = 0 := by
      rw [← NNReal.coe_eq_zero]; exact le_antisymm (by linarith) t.coe_nonneg
    rw [crossNoise_eq F hρ' hb k hε _ a3, h2, h1, inner_zero_left] at a4
    simp only [NNReal.coe_zero, Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
      integral_zero_measure, sub_zero, abs_zero] at a4
    exact absurd a4 (not_lt.2 hl.le)

end NoFeller.Evt
