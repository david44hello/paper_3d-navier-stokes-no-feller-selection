-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Facts
public import NoFeller.Cut.Point

@[expose] public section

/-!
# The decay `1/|y|` of the background and of the mode
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

theorem ai_rpow {s : ℝ} (hs : 0 < s) : ai s = s ^ (-(1 / 2) : ℝ) := by
  rw [ai, Real.sqrt_eq_rpow, Real.rpow_neg hs.le]

theorem one_le_ai {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 1 ≤ ai s :=
  (one_le_inv₀ (Real.sqrt_pos.2 hs.1)).2 (Real.sqrt_le_one.2 hs.2)

theorem ai_one : ai 1 = 1 := by simp [ai]

/-- Change of variables in an integral over a set. -/
theorem scale_int {f : E3 → ℝ} (hf0 : ∀ y, 0 ≤ f y) {S : Set E3} (hS : MeasurableSet S)
    (hi : IntegrableOn f S) {a : ℝ} (ha : 0 < a) (z : E3) {B : Set E3} (hB : MeasurableSet B)
    (h : ∀ x ∈ B, a • (x - z) ∈ S) :
    ∫ x in B, f (a • (x - z)) ≤ (a ^ 3)⁻¹ * ∫ y in S, f y := by
  have hi' : Integrable (S.indicator f) := (integrable_indicator_iff hS).2 hi
  have h0 : ∀ y, 0 ≤ S.indicator f y := fun y => indicator_nonneg (fun y _ => hf0 y) y
  have i1 : Integrable fun x => S.indicator f (a • (x - z)) :=
    (hi'.comp_smul ha.ne').comp_sub_right z
  calc ∫ x in B, f (a • (x - z)) = ∫ x in B, S.indicator f (a • (x - z)) :=
        setIntegral_congr_fun hB fun x hx => (indicator_of_mem (h x hx) f).symm
    _ ≤ ∫ x, S.indicator f (a • (x - z)) :=
        setIntegral_le_integral i1 (Eventually.of_forall fun x => h0 _)
    _ = (a ^ 3)⁻¹ * ∫ y in S, f y := by
        rw [integral_sub_right_eq_self (fun x => S.indicator f (a • x)) z,
          integral_smul_var _ ha, integral_indicator hS]

/-- Points of the ball of radius `|x₀|/2` around `x₀`. -/
theorem ball_far {x₀ x : E3} (hx : x ∈ closedBall (0 : E3) (‖x₀‖ / 2)) : ‖x₀‖ / 2 ≤ ‖x - -x₀‖ := by
  rw [mem_closedBall_zero_iff] at hx
  have := norm_sub_norm_le (x - -x₀) x
  have e : x - -x₀ - x = x₀ := by abel
  have h2 := norm_sub_le (x - -x₀) x
  rw [e] at h2
  linarith

theorem ai_inv_le {a r : ℝ} (ha : 0 < a) {w : E3} (hr : 0 < r) (hw : r ≤ ‖w‖) :
    a * (1 + ‖a • w‖)⁻¹ ≤ r⁻¹ := by
  rw [norm_smul, Real.norm_of_nonneg ha.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ hr]
  nlinarith

theorem continuous_heat {Q : Profile lam} {M : ℝ} (b : BgBounds Q M) (τ : ℝ) :
    Continuous (heatOne (zoom Q.A τ)) :=
  continuous_iff_continuousAt.2 fun y => (heat_hasFDerivAt (b.hom τ) y).continuousAt

theorem continuous_Wr {Q : Profile lam} {M : ℝ} (b : BgBounds Q M) (τ : ℝ) :
    Continuous (Wr Q τ) := (slice_smooth Q.U_smooth τ).continuous.sub (continuous_heat b τ)

theorem continuous_coord {f : E3 → E3} (hf : Continuous f) (k : Fin 3) :
    Continuous fun y => f y k := (smooth_coord k).continuous.comp hf

/-- The data for the background at the point `x₀`. -/
theorem bg_data (Q : Profile lam) {M : ℝ} (b : BgBounds Q M) (θ : ℝ) (x₀ : E3)
    (hr : 0 < ‖x₀‖) {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε)
    (hU : ∀ τ y, ‖x₀‖ / 2 ≤ ‖y‖ → ‖Q.U τ y‖ ≤ m)
    (hW : ∀ τ, eLpNorm (Wr Q τ) 2 (volume.restrict {y : E3 | ‖x₀‖ / 2 ≤ ‖y‖})
      ≤ ENNReal.ofReal (ε ^ 2 / M)) (k : Fin 3) :
    BallData (fun i t x => phys θ (Uc Q i) t (x - -x₀))
      (fun i l t x => physQ θ (fun τ y => Uc Q i τ y * Uc Q l τ y) t (x - -x₀)) k (‖x₀‖ / 2)
      M (M * (‖x₀‖ / 2)⁻¹) M m (M * (‖x₀‖ / 2)⁻¹) ε
      (fun s x => ai s * heatOne (zoom Q.A (θ + Real.log s)) (ai s • (x - -x₀)) k)
      (fun s x => ai s * ‖Wr Q (θ + Real.log s) (ai s • (x - -x₀))‖) := by
  have hM := b.pos
  have hr2 : 0 < ‖x₀‖ / 2 := by positivity
  have hc : ∀ s, Continuous fun x : E3 => ai s • (x - -x₀) := fun s => by fun_prop
  have far : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E3) (‖x₀‖ / 2),
      ‖x₀‖ / 2 ≤ ‖ai s • (x - -x₀)‖ := fun s hs x hx => by
    rw [norm_smul, Real.norm_of_nonneg (ai_pos hs.1).le]
    have h1 := one_le_ai hs
    have h2 := ball_far hx
    nlinarith [norm_nonneg (x - -x₀)]
  have heat : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E3) (‖x₀‖ / 2),
      ai s * ‖heatOne (zoom Q.A (θ + Real.log s)) (ai s • (x - -x₀))‖ ≤ M * (‖x₀‖ / 2)⁻¹ := by
    intro s hs x hx
    have h1 := ai_pos hs.1
    calc ai s * ‖heatOne (zoom Q.A (θ + Real.log s)) (ai s • (x - -x₀))‖
        ≤ ai s * (M * (1 + ‖ai s • (x - -x₀)‖)⁻¹) :=
          mul_le_mul_of_nonneg_left (b.heat _ _) h1.le
      _ = M * (ai s * (1 + ‖ai s • (x - -x₀)‖)⁻¹) := by ring
      _ ≤ M * (‖x₀‖ / 2)⁻¹ := mul_le_mul_of_nonneg_left (ai_inv_le h1 hr2 (ball_far hx)) hM.le
  refine ⟨hM.le, by positivity, hM.le, hm, by positivity, hε.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs x _
    rw [phys, abs_mul, abs_of_pos (ai_pos hs.1), ai_rpow hs.1, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_coord_le _ k).trans (b.sup _ _))
      (Real.rpow_nonneg hs.1.le _)
  · intro s _
    exact continuous_const.mul ((continuous_coord (continuous_heat b _) k).comp (hc s))
  · intro s hs x hx
    rw [abs_mul, abs_of_pos (ai_pos hs.1)]
    exact (mul_le_mul_of_nonneg_left (abs_coord_le _ k) (ai_pos hs.1).le).trans (heat s hs x hx)
  · intro s hs
    have ha := ai_pos hs.1
    have i1 := integrable_sq_of (memLp_of_le (b.rem_L2 (θ + Real.log s)))
    have h1 := scale_int (f := fun y => ‖Wr Q (θ + Real.log s) y‖ ^ 2) (fun y => by positivity)
      MeasurableSet.univ i1.integrableOn ha (-x₀) (B := closedBall 0 (‖x₀‖ / 2))
      isClosed_closedBall.measurableSet fun x _ => mem_univ _
    rw [setIntegral_univ] at h1
    have h2 := integral_sq_le hM.le (b.rem_L2 (θ + Real.log s))
    have ci : Continuous fun x => ‖Wr Q (θ + Real.log s) (ai s • (x - -x₀))‖ ^ 2 :=
      ((continuous_Wr b _).comp (hc s)).norm.pow 2
    calc ∫ x in closedBall (0 : E3) (‖x₀‖ / 2), (phys θ (Uc Q k) s (x - -x₀)
          - ai s * heatOne (zoom Q.A (θ + Real.log s)) (ai s • (x - -x₀)) k) ^ 2
        ≤ ∫ x in closedBall (0 : E3) (‖x₀‖ / 2),
            ai s ^ 2 * ‖Wr Q (θ + Real.log s) (ai s • (x - -x₀))‖ ^ 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            ((intOn_ball ci).const_mul _) (Eventually.of_forall fun x => ?_)
          have e : phys θ (Uc Q k) s (x - -x₀)
              - ai s * heatOne (zoom Q.A (θ + Real.log s)) (ai s • (x - -x₀)) k
              = ai s * Wr Q (θ + Real.log s) (ai s • (x - -x₀)) k := by
            rw [phys, Wr, PiLp.sub_apply, Uc]; ring
          simp only [e, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le _ k) 2
      _ = ai s ^ 2 * ∫ x in closedBall (0 : E3) (‖x₀‖ / 2),
            ‖Wr Q (θ + Real.log s) (ai s • (x - -x₀))‖ ^ 2 := integral_const_mul _ _
      _ ≤ ai s ^ 2 * ((ai s ^ 3)⁻¹ * M ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = M ^ 2 * (ai s)⁻¹ := by field_simp
      _ = M ^ 2 * s ^ (1 / 2 : ℝ) := by rw [ai, inv_inv, Real.sqrt_eq_rpow]
  · intro s _
    exact continuous_const.mul ((continuous_Wr b _).comp (hc s)).norm
  · intro s hs x
    exact mul_nonneg (ai_pos hs.1).le (norm_nonneg _)
  · intro s hs x hx i l
    have ha := ai_pos hs.1
    set τ := θ + Real.log s
    set y := ai s • (x - -x₀) with hy
    have h1 : |Uc Q i τ y| ≤ m := (abs_coord_le _ i).trans (hU τ y (far s hs x hx))
    have h2 : |Uc Q l τ y| ≤ ‖heatOne (zoom Q.A τ) y‖ + ‖Wr Q τ y‖ := by
      refine (abs_coord_le _ l).trans ?_
      have : Q.U τ y = heatOne (zoom Q.A τ) y + Wr Q τ y := by rw [Wr]; abel
      rw [this]; exact norm_add_le _ _
    have h3 := heat s hs x hx
    rw [physQ, abs_mul, abs_mul, abs_of_pos (by positivity), ← ai_rpow hs.1]
    calc ai s ^ 2 * (|Uc Q i τ y| * |Uc Q l τ y|)
        ≤ ai s ^ 2 * (m * (‖heatOne (zoom Q.A τ) y‖ + ‖Wr Q τ y‖)) := by gcongr
      _ = m * ai s * (ai s * ‖heatOne (zoom Q.A τ) y‖ + ai s * ‖Wr Q τ y‖) := by ring
      _ ≤ m * ai s * (M * (‖x₀‖ / 2)⁻¹ + ai s * ‖Wr Q τ y‖) := by gcongr
  · intro s hs
    have ha := ai_pos hs.1
    set τ := θ + Real.log s with hτ
    have hS : MeasurableSet {y : E3 | ‖x₀‖ / 2 ≤ ‖y‖} :=
      measurableSet_le measurable_const measurable_norm
    have hp : 0 ≤ ε ^ 2 / M := by positivity
    have i1 := integrable_sq_of (memLp_of_le (hW τ))
    have h1 := scale_int (f := fun y => ‖Wr Q τ y‖ ^ 2) (fun y => by positivity) hS i1 ha (-x₀)
      (B := closedBall 0 (‖x₀‖ / 2)) isClosed_closedBall.measurableSet (far s hs)
    have h2 := integral_sq_le hp (hW τ)
    have ci : Continuous fun x => ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 :=
      ((continuous_Wr b _).comp (hc s)).norm.pow 2
    calc ∫ x in closedBall (0 : E3) (‖x₀‖ / 2), (ai s * ‖Wr Q τ (ai s • (x - -x₀))‖) ^ 4
        ≤ ∫ x in closedBall (0 : E3) (‖x₀‖ / 2),
            (ai s ^ 4 * M ^ 2) * ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
            ((intOn_ball ci).const_mul _) (Eventually.of_forall fun x => ?_)
          have h3 := b.rem_sup τ (ai s • (x - -x₀))
          have h4 : ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 ≤ M ^ 2 := by gcongr
          have h5 : 0 ≤ ai s ^ 4 * ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 := by positivity
          calc (ai s * ‖Wr Q τ (ai s • (x - -x₀))‖) ^ 4
              = ai s ^ 4 * ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2
                * ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 := by ring
            _ ≤ ai s ^ 4 * ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 * M ^ 2 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = _ := by ring
      _ = (ai s ^ 4 * M ^ 2) * ∫ x in closedBall (0 : E3) (‖x₀‖ / 2),
            ‖Wr Q τ (ai s • (x - -x₀))‖ ^ 2 := integral_const_mul _ _
      _ ≤ (ai s ^ 4 * M ^ 2) * ((ai s ^ 3)⁻¹ * (ε ^ 2 / M) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε ^ 4 * ai s := by field_simp
      _ = ε ^ 4 * s ^ (-(1 / 2) : ℝ) := by rw [ai_rpow hs.1]

/-- One step of the dyadic iteration. -/
theorem bg_step (Q : Profile lam) {M : ℝ} (b : BgBounds Q M) : ∃ K, 0 < K ∧ ∀ ε, 0 < ε →
    ∃ r₀, 4 ≤ r₀ ∧ ∀ θ x₀ m, r₀ ≤ ‖x₀‖ → 0 ≤ m → m ≤ M →
      (∀ τ y, ‖x₀‖ / 2 ≤ ‖y‖ → ‖Q.U τ y‖ ≤ m) → ‖Q.U θ x₀‖ ≤ K * ‖x₀‖⁻¹ + K * (m * ε) := by
  obtain ⟨C, hC, h⟩ := point_zero
  have hM := b.pos
  refine ⟨3 * C * (6 * M + 2 * M ^ 2 + 1), by positivity, fun ε hε => ?_⟩
  obtain ⟨r, hr, ht⟩ := (tail_Wr Q).2 (ε ^ 2 / M) (by positivity)
  refine ⟨max 4 (2 * r), le_max_left _ _, fun θ x₀ m hx hm hmM hU => ?_⟩
  have h4 : 4 ≤ ‖x₀‖ := (le_max_left _ _).trans hx
  have h2r : r ≤ ‖x₀‖ / 2 := by have := (le_max_right 4 (2 * r)).trans hx; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hW : ∀ τ, eLpNorm (Wr Q τ) 2 (volume.restrict {y : E3 | ‖x₀‖ / 2 ≤ ‖y‖})
      ≤ ENNReal.ofReal (ε ^ 2 / M) := fun τ =>
    (eLpNorm_mono_measure _ (Measure.restrict_mono (fun y hy => le_trans h2r hy) le_rfl)).trans
      (ht τ)
  have key : ∀ k, |Q.U θ x₀ k| ≤ C * (6 * M + 2 * M ^ 2 + 1) * (‖x₀‖⁻¹ + m * ε) := by
    intro k
    have h1 := h (((simSol_U Q).flow θ).translate (-x₀)) (by linarith)
      (bg_data Q b θ x₀ hr0 hm hε hU hW k)
    have e : phys θ (Uc Q k) 1 (0 - -x₀) = Q.U θ x₀ k := by
      simp [phys, ai_one, Uc]
    simp only [e] at h1
    refine h1.trans ?_
    have e2 : (‖x₀‖ / 2)⁻¹ = 2 * ‖x₀‖⁻¹ := by rw [inv_div, div_eq_mul_inv]
    rw [e2]
    have hi : 0 < ‖x₀‖⁻¹ := inv_pos.2 hr0
    have p1 : m * (M * (2 * ‖x₀‖⁻¹)) ≤ M * (M * (2 * ‖x₀‖⁻¹)) := by gcongr
    have p2 : 0 ≤ m * ε := by positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc M * (2 * ‖x₀‖⁻¹) + M * (2 * ‖x₀‖⁻¹) + M * (2 * ‖x₀‖⁻¹) + m * (M * (2 * ‖x₀‖⁻¹) + ε)
        ≤ (6 * M + 2 * M ^ 2) * ‖x₀‖⁻¹ + m * ε := by nlinarith
      _ ≤ (6 * M + 2 * M ^ 2 + 1) * (‖x₀‖⁻¹ + m * ε) := by
          have : 0 ≤ (6 * M + 2 * M ^ 2) * (m * ε) := by positivity
          nlinarith
  refine (norm_le_sum _).trans ((Finset.sum_le_sum fun k _ => key k).trans (le_of_eq ?_))
  simp; ring

/-- **Decay of the background.** -/
theorem bg_decay (Q : Profile lam) : ∃ C, 0 < C ∧ ∀ τ y, ‖Q.U τ y‖ ≤ C * (1 + ‖y‖)⁻¹ := by
  obtain ⟨M, b⟩ := exists_bgBounds Q
  have hM := b.pos
  obtain ⟨K, hK, h⟩ := bg_step Q b
  obtain ⟨r₀, hr₀, hs⟩ := h (1 / (4 * K)) (by positivity)
  have hr0 : 0 < r₀ := by linarith
  set L := 2 * K + M with hL
  have hLpos : 0 < L := by positivity
  have step : ∀ n : ℕ, ∀ τ y, 2 ^ n * r₀ ≤ ‖y‖ → ‖Q.U τ y‖ ≤ L / 2 ^ n := by
    intro n
    induction n with
    | zero => intro τ y _; simpa using (b.sup τ y).trans (by linarith : M ≤ L)
    | succ n ih =>
      intro τ y hy
      have hy2 : 2 ^ n * r₀ ≤ ‖y‖ / 2 := by rw [pow_succ] at hy; linarith
      have hy0 : 2 ^ (n + 1) ≤ ‖y‖ := by
        have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
        nlinarith
      have hr : r₀ ≤ ‖y‖ := by
        have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have h1 := hs τ y (min M (L / 2 ^ n)) hr (by positivity) (min_le_left _ _) fun τ' y' hy' =>
        le_min (b.sup τ' y') (ih τ' y' (hy2.trans hy'))
      have h2 : ‖y‖⁻¹ ≤ (2 ^ (n + 1) : ℝ)⁻¹ := inv_anti₀ (by positivity) hy0
      have h3 : K * (min M (L / 2 ^ n) * (1 / (4 * K))) ≤ L / 2 ^ n / 4 := by
        have : min M (L / 2 ^ n) ≤ L / 2 ^ n := min_le_right _ _
        calc K * (min M (L / 2 ^ n) * (1 / (4 * K))) = min M (L / 2 ^ n) / 4 := by field_simp
          _ ≤ L / 2 ^ n / 4 := by linarith
      calc ‖Q.U τ y‖ ≤ K * (2 ^ (n + 1) : ℝ)⁻¹ + L / 2 ^ n / 4 :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hK.le) h3)
        _ = (K + L / 2) / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; ring
        _ ≤ L / 2 ^ (n + 1) := by gcongr; linarith
  refine ⟨4 * L * r₀, by positivity, fun τ y => ?_⟩
  have hy := norm_nonneg y
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases lt_or_ge ‖y‖ r₀ with h1 | h1
  · have h2 : ‖Q.U τ y‖ ≤ L := (b.sup τ y).trans (by linarith)
    nlinarith [norm_nonneg (Q.U τ y)]
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hr0).2 h1) one_lt_two
    rw [le_div_iff₀ hr0] at hn1
    rw [div_lt_iff₀ hr0] at hn2
    have h2 := step n τ y hn1
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    calc ‖Q.U τ y‖ * (1 + ‖y‖) ≤ L / 2 ^ n * (2 * (2 ^ (n + 1) * r₀)) := by gcongr; linarith
      _ = 4 * L * r₀ := by rw [pow_succ]; field_simp; ring

/-! ### The mode -/

/-- The data for the mode at the point `x₀`. -/
theorem mode_data (Q : Profile lam) (hlam : 0 < lam) {M C : ℝ} (b : ModeBounds Q M) (hC : 0 < C)
    (hU : ∀ τ y, ‖Q.U τ y‖ ≤ C * (1 + ‖y‖)⁻¹) (θ : ℝ) (x₀ : E3) (hr : 0 < ‖x₀‖) (k : Fin 3) :
    BallData (fun i t x => phys θ (Bc Q i) t (x - -x₀))
      (fun i l t x => physQ θ (Lc Q i l) t (x - -x₀)) k (‖x₀‖ / 2)
      (Real.exp (lam * θ) * M) 0 (Real.exp (lam * θ) * M) (2 * (Real.exp (lam * θ) * M))
      (C * (‖x₀‖ / 2)⁻¹) 0 (fun _ _ => 0) (fun _ _ => 0) := by
  have hM := b.pos
  have hr2 : 0 < ‖x₀‖ / 2 := by positivity
  have hc : ∀ s, Continuous fun x : E3 => ai s • (x - -x₀) := fun s => by fun_prop
  have hexp : ∀ s ∈ Ioc (0 : ℝ) 1, Real.exp (lam * (θ + Real.log s)) ≤ Real.exp (lam * θ) := by
    intro s hs
    refine Real.exp_le_exp.2 ?_
    have := Real.log_nonpos hs.1.le hs.2
    nlinarith
  have hB : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y i, |Bc Q i (θ + Real.log s) y| ≤ Real.exp (lam * θ) * M := by
    intro s hs y i
    rw [Bc, abs_mul, Real.abs_exp]
    exact mul_le_mul (hexp s hs) ((abs_coord_le _ i).trans (b.sup _ _)) (abs_nonneg _)
      (Real.exp_pos _).le
  refine ⟨by positivity, le_rfl, by positivity, by positivity, by positivity, le_rfl, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs x _
    rw [phys, abs_mul, abs_of_pos (ai_pos hs.1), ai_rpow hs.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB s hs _ k) (Real.rpow_nonneg hs.1.le _)
  · exact fun s _ => continuous_const
  · intro s _ x _; simp
  · intro s hs
    have ha := ai_pos hs.1
    set τ := θ + Real.log s
    have i1 := integrable_sq_of (memLp_of_le (b.L2 τ))
    have h1 := scale_int (f := fun y => ‖Q.B τ y‖ ^ 2) (fun y => by positivity)
      MeasurableSet.univ i1.integrableOn ha (-x₀) (B := closedBall 0 (‖x₀‖ / 2))
      isClosed_closedBall.measurableSet fun x _ => mem_univ _
    rw [setIntegral_univ] at h1
    have h2 := integral_sq_le hM.le (b.L2 τ)
    have ci : Continuous fun x => ‖Q.B τ (ai s • (x - -x₀))‖ ^ 2 :=
      ((slice_smooth Q.B_smooth τ).continuous.comp (hc s)).norm.pow 2
    calc ∫ x in closedBall (0 : E3) (‖x₀‖ / 2), (phys θ (Bc Q k) s (x - -x₀) - 0) ^ 2
        ≤ ∫ x in closedBall (0 : E3) (‖x₀‖ / 2),
            (ai s ^ 2 * Real.exp (lam * θ) ^ 2) * ‖Q.B τ (ai s • (x - -x₀))‖ ^ 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            ((intOn_ball ci).const_mul _) (Eventually.of_forall fun x => ?_)
          simp only [phys, Bc, sub_zero, mul_pow]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sq_nonneg _) (sq_nonneg _))
            (by positivity)
          · exact pow_le_pow_left₀ (Real.exp_pos _).le (hexp s hs) 2
          · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le _ k) 2
      _ = (ai s ^ 2 * Real.exp (lam * θ) ^ 2) * ∫ x in closedBall (0 : E3) (‖x₀‖ / 2),
            ‖Q.B τ (ai s • (x - -x₀))‖ ^ 2 := integral_const_mul _ _
      _ ≤ (ai s ^ 2 * Real.exp (lam * θ) ^ 2) * ((ai s ^ 3)⁻¹ * M ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Real.exp (lam * θ) * M) ^ 2 * (ai s)⁻¹ := by field_simp
      _ = (Real.exp (lam * θ) * M) ^ 2 * s ^ (1 / 2 : ℝ) := by
          rw [ai, inv_inv, Real.sqrt_eq_rpow]
  · exact fun s _ => continuous_const
  · exact fun s _ x => le_rfl
  · intro s hs x hx i l
    have ha := ai_pos hs.1
    set τ := θ + Real.log s with hτ
    set y := ai s • (x - -x₀) with hy
    have h1 : ∀ i, ai s * |Uc Q i τ y| ≤ C * (‖x₀‖ / 2)⁻¹ := fun i => by
      calc ai s * |Uc Q i τ y| ≤ ai s * (C * (1 + ‖y‖)⁻¹) :=
            mul_le_mul_of_nonneg_left ((abs_coord_le _ i).trans (hU τ y)) ha.le
        _ = C * (ai s * (1 + ‖y‖)⁻¹) := by ring
        _ ≤ C * (‖x₀‖ / 2)⁻¹ := mul_le_mul_of_nonneg_left (ai_inv_le ha hr2 (ball_far hx)) hC.le
    have h2 := fun i => hB s hs y i
    have h3 : 0 ≤ C * (‖x₀‖ / 2)⁻¹ := by positivity
    rw [physQ, abs_mul, abs_of_pos (by positivity), ← ai_rpow hs.1, add_zero, Lc]
    have h4 : ∀ i l, ai s * (ai s * |Uc Q i τ y|) * |Bc Q l τ y|
        ≤ ai s * (C * (‖x₀‖ / 2)⁻¹) * (Real.exp (lam * θ) * M) := fun i l =>
      mul_le_mul (mul_le_mul_of_nonneg_left (h1 i) ha.le) (h2 l) (abs_nonneg _) (by positivity)
    calc ai s ^ 2 * |Uc Q i τ y * Bc Q l τ y + Bc Q i τ y * Uc Q l τ y|
        ≤ ai s ^ 2 * (|Uc Q i τ y| * |Bc Q l τ y| + |Bc Q i τ y| * |Uc Q l τ y|) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
          rw [abs_mul, abs_mul]
      _ = ai s * (ai s * |Uc Q i τ y|) * |Bc Q l τ y|
          + ai s * (ai s * |Uc Q l τ y|) * |Bc Q i τ y| := by ring
      _ ≤ _ := add_le_add (h4 i l) (h4 l i)
      _ = _ := by ring
  · intro s _; simp

/-- **Decay of the mode.** -/
theorem mode_decay (Q : Profile lam) (hlam : 0 < lam) :
    ∃ C, 0 < C ∧ ∀ τ y, ‖Q.B τ y‖ ≤ C * (1 + ‖y‖)⁻¹ := by
  obtain ⟨M, b⟩ := exists_modeBounds Q
  obtain ⟨CU, hCU, hU⟩ := bg_decay Q
  obtain ⟨C, hC, h⟩ := point_zero
  have hM := b.pos
  have far : ∀ θ x₀, 4 ≤ ‖x₀‖ → ‖Q.B θ x₀‖ ≤ 3 * C * (4 * M + 4 * M * CU) * ‖x₀‖⁻¹ := by
    intro θ x₀ h4
    have hr0 : 0 < ‖x₀‖ := by linarith
    have he := Real.exp_pos (lam * θ)
    have key : ∀ k, |Q.B θ x₀ k| ≤ C * (4 * M + 4 * M * CU) * ‖x₀‖⁻¹ := by
      intro k
      have h1 := h (((simSol_B Q).flow θ).translate (-x₀)) (by linarith)
        (mode_data Q hlam b hCU hU θ x₀ hr0 k)
      have e : phys θ (Bc Q k) 1 (0 - -x₀) = Real.exp (lam * θ) * Q.B θ x₀ k := by
        simp [phys, ai_one, Bc]
      simp only [e] at h1
      rw [abs_mul, Real.abs_exp] at h1
      have e2 : (‖x₀‖ / 2)⁻¹ = 2 * ‖x₀‖⁻¹ := by rw [inv_div, div_eq_mul_inv]
      rw [e2] at h1
      refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) he
      ring
    refine (norm_le_sum _).trans ((Finset.sum_le_sum fun k _ => key k).trans (le_of_eq ?_))
    simp; ring
  have p : 0 < 3 * C * (4 * M + 4 * M * CU) := by positivity
  refine ⟨5 * M + 2 * (3 * C * (4 * M + 4 * M * CU)), by positivity, fun τ y => ?_⟩
  have hy := norm_nonneg y
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases lt_or_ge ‖y‖ 4 with h1 | h1
  · have h2 := b.sup τ y
    nlinarith [norm_nonneg (Q.B τ y)]
  · have h2 := far τ y h1
    have h3 : 0 < ‖y‖ := by linarith
    calc ‖Q.B τ y‖ * (1 + ‖y‖) ≤ 3 * C * (4 * M + 4 * M * CU) * ‖y‖⁻¹ * (2 * ‖y‖) := by
          gcongr; linarith
      _ = 2 * (3 * C * (4 * M + 4 * M * CU)) := by field_simp
      _ ≤ _ := by linarith

end NoFeller.Cut
