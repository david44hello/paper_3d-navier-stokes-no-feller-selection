-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.CrossMart
public import NoFeller.LocalEvent.CrossV
public import NoFeller.LocalEvent.EnergyBound

@[expose] public section

/-!
# The noise of the local energy inequality, and the numbers
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {u : ℝ≥0 → Ω → D.H}

/-! ### The mean of the coefficient -/

/-- The bound for `E |G(u)|²`. -/
noncomputable def gConst (Φ : Diffusion D ι) (L : ℝ≥0) (A : ℝ) (T : ℝ≥0) : ℝ≥0∞ :=
  2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * (2 * eConst Φ L A T)

theorem gConst_ne (Φ : Diffusion D ι) (L : ℝ≥0) (A : ℝ) (T : ℝ≥0) : gConst Φ L A T ≠ ⊤ := by
  have := (eConst_lt Φ L A T).ne
  unfold gConst
  finiteness

theorem mean_G_le [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℝ} {L : ℝ≥0} (S : EnergySol Φ P ℱ h u N)
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2) {A : ℝ}
    (hA : ‖h‖ ≤ A) {t T : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, timeLInt t (fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ∂P ≤ t * gConst Φ L A T := by
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp (prog_measurable S.prog)
  have hm := meas_swap hgm
  simp only [timeLInt]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ r in Icc (0 : ℝ) t, ∫⁻ ω, ‖Φ.G (u r.toNNReal ω)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ _ in Icc (0 : ℝ) t, gConst Φ L A T := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        refine (lintegral_mono fun ω => hL _).trans ?_
        rw [lintegral_affine _ _ (by finiteness)]
        unfold gConst
        gcongr
        exact energy_moment S hL hA ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht)
    _ = t * gConst Φ L A T := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]

theorem mass_zero_eq (t : ℝ≥0) :
    mass Φ P u 0 t = ∫⁻ ω, timeLInt t (fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ∂P := by
  unfold mass timeLInt
  refine lintegral_congr fun ω => ?_
  rw [NNReal.coe_zero]
  exact setLIntegral_congr Ioc_ae_eq_Icc

/-! ### The Itô integral of the local energy -/

theorem meas_tsum_sq {X : Type*} {_ : MeasurableSpace X} [Countable ι] {f : ι → X → ℝ}
    (hf : ∀ k, Measurable (f k)) : Measurable fun x => ∑' k, ‖f k x‖ₑ ^ 2 :=
  Measurable.ennreal_tsum fun k => (hf k).enorm.pow_const 2

/-- The maximal inequality for an Itô integral, with a bound for the bracket. -/
theorem ito_maximal [IsProbabilityMeasure P] [Countable ι] {W : ι → ℝ≥0 → Ω → ℝ} {f : ι → ℝ≥0 → Ω → ℝ}
    {N : ℝ≥0 → Ω → ℝ} (I : IsItoIntegral ℱ P W f N) (T : ℝ≥0) {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤)
    {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ T, timeLInt t (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) < m ∧ l < |N t ω|}
      ≤ m / ENNReal.ofReal (l ^ 2) := by
  have hprog : IsProgressive ℱ fun (r : ℝ≥0) ω => ∑' k, ‖f k r ω‖ₑ ^ 2 := fun s =>
    meas_tsum_sq fun k => I.progressive k s
  have ham : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ∑' k, ‖f k r ω‖ₑ ^ 2) := prog_measurable hprog
  refine maximal I.localMart I.zero I.bracket ham
    (fun s => adapted_timeLInt hprog (H := fun _ x => x) measurable_snd s) ?_ T hm hm' hl
  refine ae_of_all _ fun ω t ht => ?_
  have hmr : Measurable fun r : ℝ => ∑' k, ‖f k r.toNNReal ω‖ₑ ^ 2 :=
    ham.comp (measurable_real_toNNReal.prodMk measurable_const)
  unfold timeInt timeLInt
  rw [← integral_toReal hmr.aemeasurable (ae_lt_top hmr ht.ne)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only
  rw [ENNReal.tsum_toReal_eq fun k => by finiteness]
  refine tsum_congr fun k => ?_
  rw [enorm_sq, ENNReal.toReal_ofReal (sq_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The integrand of the noise of the local energy inequality. -/
theorem weighted_le {χ : E3 → ℝ} (hc : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1) (v : D.H) :
    ∑' k, ‖(∫ x, χ x * inner ℝ (v.1 x) ((Φ.G v k).1 x) ∂D.vol : ℝ)‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * D.energyOn χ v) * ‖Φ.G v‖ₑ ^ 2 := by
  have hA : MemLp (fun x => χ x • ContinuousLinearMap.id ℝ E3) ⊤ D.vol := by
    refine memLp_top_of_cont (hc.smul continuous_const) (C := 1) fun x => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 x)).trans ContinuousLinearMap.norm_id_le
  set w : D.L2 := mulL2 hA v.1 with hw
  have hwx : ∀ᵐ x ∂D.vol, w x = χ x • v.1 x := by
    filter_upwards [mulL2_ae hA v.1] with x hx
    rw [hw, hx]; rfl
  have h2 : ‖w‖ ^ 2 ≤ 2 * D.energyOn χ v := by
    rw [← integral_norm_sq w, Dom.energyOn, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_ ?_
    · refine Integrable.const_mul ?_ 2
      refine (integrable_norm_sq v.1).mono' ((hc.aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable v.1).norm.aemeasurable.pow_const 2).div_const 2).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (by positivity))]
      have := mul_le_of_le_one_left (show 0 ≤ ‖v.1 x‖ ^ 2 / 2 by positivity) (h1 x)
      linarith [sq_nonneg ‖v.1 x‖]
    · filter_upwards [hwx] with x hx
      rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h3 : χ x ^ 2 ≤ χ x := by nlinarith [h0 x, h1 x]
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v.1 x‖)]
  have h4 : ∀ k, (∫ x, χ x * inner ℝ (v.1 x) ((Φ.G v k).1 x) ∂D.vol : ℝ) = inner ℝ w (Φ.G v k).1 := by
    intro k
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hwx] with x hx
    rw [hx, real_inner_smul_left]
  rw [enormG_sum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hE : 0 ≤ 2 * D.energyOn χ v := (sq_nonneg _).trans h2
  rw [h4, enorm_sq, enorm_sq, ← ENNReal.ofReal_mul hE]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖(inner ℝ w (Φ.G v k).1 : ℝ)‖ ^ 2 ≤ (‖w‖ * ‖(Φ.G v k).1‖) ^ 2 := by
        gcongr; exact norm_inner_le_norm _ _
    _ = ‖w‖ ^ 2 * ‖Φ.G v k‖ ^ 2 := by rw [mul_pow]; rfl
    _ ≤ _ := by gcongr

/-! ### Numbers -/

theorem min_le_rpow {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min x y ≤ x ^ θ * y ^ (1 - θ) := by
  have hm : 0 < min x y := lt_min hx hy
  calc min x y = min x y ^ θ * min x y ^ (1 - θ) := by
        rw [← Real.rpow_add hm]; simp
    _ ≤ x ^ θ * y ^ (1 - θ) := by
        have h2 : 0 ≤ 1 - θ := by linarith
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _

/-- The failure probability at one radius. -/
theorem radius_num {T r a κ : ℝ} (hT : 0 < T) (hr : 0 < r) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    r * min T (r ^ 2) / (r ^ (2 * (1 / 2 + 2 * a) + κ)) ^ 2 ≤ T ^ κ * r ^ (1 - 8 * a - 4 * κ) := by
  have h1 := min_le_rpow hT (show 0 < r ^ 2 by positivity) hκ.le hκ1
  have h2 : (r ^ 2) ^ (1 - κ) = r ^ (2 * (1 - κ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have h3 : (r ^ (2 * (1 / 2 + 2 * a) + κ)) ^ 2 = r ^ (2 * (2 * (1 / 2 + 2 * a) + κ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  rw [h2] at h1
  rw [h3, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
  calc r * min T (r ^ 2) ≤ r * (T ^ κ * r ^ (2 * (1 - κ))) := by gcongr
    _ = T ^ κ * (r ^ (1 : ℝ) * r ^ (2 * (1 - κ))) := by rw [Real.rpow_one]; ring
    _ = T ^ κ * (r ^ (1 - 8 * a - 4 * κ) * r ^ (2 * (2 * (1 / 2 + 2 * a) + κ))) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 2; ring
    _ = _ := by ring

theorem rad_rpow_le (k : ℕ) {p : ℝ} (hp : 0 < p) : rad k ^ p ≤ ((1 / 2 : ℝ) ^ p) ^ k := by
  have h1 : rad k ≤ (1 / 2) ^ k := by
    unfold rad
    have : (0 : ℝ) < (1 / 2) ^ k := by positivity
    linarith
  calc rad k ^ p ≤ ((1 / 2 : ℝ) ^ k) ^ p := Real.rpow_le_rpow (rad_pos k).le h1 hp.le
    _ = ((1 / 2 : ℝ) ^ p) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]

/-- A union with geometric bounds. -/
theorem union_geom {E : ℕ → Set Ω} {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hx1 : x < 1)
    (h : ∀ k, P (E k) ≤ ENNReal.ofReal (c * x ^ k)) : P (⋃ k, E k) ≤ ENNReal.ofReal (c * (1 - x)⁻¹) := by
  refine (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum h).trans ?_)
  have h1 : Summable fun k : ℕ => c * x ^ k := (summable_geometric_of_lt_one hx hx1).mul_left c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h1, tsum_mul_left,
    tsum_geometric_of_lt_one hx hx1]

/-- A small time. -/
theorem exists_small_time {c₁ c₂ c₃ p₁ p₂ δ T₀ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hδ : 0 < δ)
    (hT₀ : 0 < T₀) : ∃ T, 0 < T ∧ T ≤ T₀ ∧ T ≤ 1 ∧ c₁ * T ^ p₁ ≤ δ ∧ c₂ * T ^ p₂ ≤ δ ∧ c₃ * T ^ p₂ ≤ 1 := by
  have key : ∀ c p : ℝ, 0 < p → Tendsto (fun T : ℝ => c * T ^ p) (𝓝[>] 0) (𝓝 0) := by
    intro c p hp
    have h1 : Tendsto (fun T : ℝ => c * T ^ p) (𝓝 0) (𝓝 (c * 0 ^ p)) :=
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).const_mul c
    rw [Real.zero_rpow hp.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h1 := (key c₁ p₁ hp₁).eventually (ge_mem_nhds hδ)
  have h2 := (key c₂ p₂ hp₂).eventually (ge_mem_nhds hδ)
  have h3 := (key c₃ p₂ hp₂).eventually (ge_mem_nhds one_pos)
  have h4 : ∀ᶠ T : ℝ in 𝓝[>] 0, T ≤ T₀ ∧ T ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT₀),
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (one_pos (α := ℝ)))] with T a1 a2 using ⟨a1, a2⟩
  obtain ⟨T, a1, a2, a3, a4, a5⟩ := (h1.and (h2.and (h3.and (h4.and self_mem_nhdsWithin)))).exists
  exact ⟨T, a5, a4.1, a4.2, a1, a2, a3⟩

end NoFeller.Evt
