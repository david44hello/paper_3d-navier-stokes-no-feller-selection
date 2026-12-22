-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Core

@[expose] public section

/-!
# The pointwise estimate of a flow at time one, second part
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology

variable {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}

/-- The data of the estimate on the ball of radius `R` around the origin. The field is `v` plus a
part that is small in `L²` for small times. The flux is `S s^{-1/2} (D' + g)` with `g` in `L⁴`. -/
structure BallData (u : Fin 3 → ℝ → E3 → ℝ) (q : Fin 3 → Fin 3 → ℝ → E3 → ℝ) (k : Fin 3)
    (R M D E S D' G : ℝ) (v g : ℝ → E3 → ℝ) : Prop where
  hM0 : 0 ≤ M
  hD0 : 0 ≤ D
  hE0 : 0 ≤ E
  hS0 : 0 ≤ S
  hD'0 : 0 ≤ D'
  hG0 : 0 ≤ G
  hM : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E3) R, |u k s x| ≤ M * s ^ (-(1 / 2) : ℝ)
  hv : ∀ s ∈ Ioc (0 : ℝ) 1, Continuous (v s)
  hD : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E3) R, |v s x| ≤ D
  hE : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ x in closedBall 0 R, (u k s x - v s x) ^ 2 ≤ E ^ 2 * s ^ (1 / 2 : ℝ)
  hg : ∀ s ∈ Ioc (0 : ℝ) 1, Continuous (g s)
  hg0 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, 0 ≤ g s x
  hq : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E3) R, ∀ i l,
    |q i l s x| ≤ S * s ^ (-(1 / 2) : ℝ) * (D' + g s x)
  hG : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ x in closedBall 0 R, g s x ^ 4 ≤ G ^ 4 * s ^ (-(1 / 2) : ℝ)

/-- The number `Iw (8/3)^{3/4}`. -/
noncomputable def PW : ℝ := Iw (8 / 3) ^ (3 / 4 : ℝ)

theorem PW_nonneg : 0 ≤ PW := Real.rpow_nonneg (Iw_nonneg _) _

theorem flux_bound {k : Fin 3} {R M D E S D' G : ℝ} {v g : ℝ → E3 → ℝ}
    (b : BallData u q k R M D E S D' G v g) {C H s : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ z, ∀ i j k, |dd i (dd j (dd k (nk R (bT H s)))) z| ≤ C * wt (bT H s) z ^ 4)
    (hs0 : 0 < s) (hs1 : s < 1) (hH : 1 ≤ H) (i l : Fin 3) :
    |∫ x, q i l s x * dd l (cct k (nk R (bT H s)) i) x|
      ≤ 4 * C * S * (D' * Iw 2 + PW * G) * bet s := by
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs1.le⟩
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hsH : s < H := by linarith
  have := b.hS0; have := b.hD'0; have := b.hG0
  have hm := cc_nk hR (bT H s)
  rw [off_ball (dd_zero_off (R := R) (fun z hz => by
    rw [cct, dd_zero_off (dd_zero_off (nk_off hR _) k) i z hz, lap_zero_off (nk_off hR _) z hz]
    ring) l)]
  have hK : Continuous fun z : E3 => (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ) :=
    (by fun_prop : Continuous fun z : E3 => 1 - s + ‖z‖ ^ 2).rpow_const fun z =>
      Or.inl (by positivity)
  have hgc := b.hg s hs
  have p1 : 0 ≤ s ^ (-(1 / 2) : ℝ) := by positivity
  have pt : ∀ z ∈ closedBall (0 : E3) R, |q i l s z * dd l (cct k (nk R (bT H s)) i) z|
      ≤ S * s ^ (-(1 / 2) : ℝ) * (4 * C) * (D' * (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ)
        + (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ) * g s z) := by
    intro z hz
    have h2 := cct_bound hR hb k i l z
    rw [wt_pow_four, inv_bT hsH] at h2
    have h3 : (H - s + ‖z‖ ^ 2) ^ (-2 : ℝ) ≤ (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h4 := b.hg0 s hs z
    rw [abs_mul]
    calc |q i l s z| * |dd l (cct k (nk R (bT H s)) i) z|
        ≤ (S * s ^ (-(1 / 2) : ℝ) * (D' + g s z)) * (4 * C * (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ)) := by
          refine mul_le_mul (b.hq s hs z hz i l) (h2.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have i1 : IntegrableOn (fun z : E3 => D' * (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ)) (closedBall 0 R) :=
    intOn_ball (continuous_const.mul hK)
  have i2 : IntegrableOn (fun z : E3 => (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ) * g s z) (closedBall 0 R) :=
    intOn_ball (hK.mul hgc)
  have h5 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
    (f := fun z => q i l s z * dd l (cct k (nk R (bT H s)) i) z)
    ((i1.add i2).const_mul (S * s ^ (-(1 / 2) : ℝ) * (4 * C)))
    (by filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz using pt z hz)
  rw [Real.norm_eq_abs, integral_const_mul] at h5
  simp only [Pi.add_apply] at h5
  rw [integral_add i1 i2, integral_const_mul] at h5
  refine h5.trans ?_
  have h6 := weight_L1 (R := R) h1s
  have h7 := weight_L4 (R := R) h1s hgc (b.hg0 s hs) (A := G * s ^ (-(1 / 8) : ℝ)) (by positivity)
    (by
      refine (b.hG s hs).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 8) : ℝ)) 4, ← Real.rpow_mul hs0.le]
      norm_num)
  have h8 : s ^ (-(1 / 2) : ℝ) * (1 - s) ^ (-(1 / 2) : ℝ) ≤ bet s :=
    bet_bound hs0 hs1 (by norm_num) (by norm_num)
  have h9 : s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 8) : ℝ) * (1 - s) ^ (-(7 / 8) : ℝ) = bet s := by
    rw [← Real.rpow_add hs0, bet]; norm_num
  have hPW := PW_nonneg
  have hI := Iw_nonneg 2
  calc S * s ^ (-(1 / 2) : ℝ) * (4 * C) * (D' * (∫ z in closedBall (0 : E3) R,
        (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ)) + ∫ z in closedBall (0 : E3) R,
        (1 - s + ‖z‖ ^ 2) ^ (-2 : ℝ) * g s z)
      ≤ S * s ^ (-(1 / 2) : ℝ) * (4 * C) * (D' * (Iw 2 * (1 - s) ^ (-(1 / 2) : ℝ))
        + PW * (1 - s) ^ (-(7 / 8) : ℝ) * (G * s ^ (-(1 / 8) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ h7) (by positivity)
        exact mul_le_mul_of_nonneg_left h6 b.hD'0
    _ = 4 * C * S * (D' * Iw 2 * (s ^ (-(1 / 2) : ℝ) * (1 - s) ^ (-(1 / 2) : ℝ))
        + PW * G * (s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 8) : ℝ) * (1 - s) ^ (-(7 / 8) : ℝ))) := by ring
    _ ≤ 4 * C * S * (D' * Iw 2 * bet s + PW * G * bet s) := by rw [h9]; gcongr
    _ = 4 * C * S * (D' * Iw 2 + PW * G) * bet s := by ring

theorem heat_bound {k : Fin 3} {R M D E S D' G : ℝ} {v g : ℝ → E3 → ℝ}
    (b : BallData u q k R M D E S D' G v g) {C T s : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ z, |lap (kap R T) z| ≤ C * R⁻¹ ^ 5) (hs0 : 0 < s) (hs1 : s < 1) :
    |∫ x, u k s x * lap (kap R T) x| ≤ C * vB * M * R⁻¹ ^ 2 * bet s := by
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs1.le⟩
  have hM := b.hM0
  have hv := vB_nonneg
  rw [off_ball (lap_zero_off (kap_off hR T))]
  have h1 := ball_bound hR.le (f := fun z => u k s z * lap (kap R T) z)
    (C := M * s ^ (-(1 / 2) : ℝ) * (C * R⁻¹ ^ 5)) fun z hz => by
      rw [abs_mul]
      exact mul_le_mul (b.hM s hs z hz) (hb z) (abs_nonneg _) (by positivity)
  refine h1.trans ?_
  have h2 : s ^ (-(1 / 2) : ℝ) ≤ bet s := by
    simpa using bet_bound hs0 hs1 (a := 1 / 2) (b := 0) (by norm_num) (by norm_num)
  calc M * s ^ (-(1 / 2) : ℝ) * (C * R⁻¹ ^ 5) * (R ^ 3 * vB)
      = C * vB * M * R⁻¹ ^ 2 * s ^ (-(1 / 2) : ℝ) := by field_simp
    _ ≤ C * vB * M * R⁻¹ ^ 2 * bet s := by gcongr

/-- A bound for the pairing with a kernel that is bounded on the ball. -/
theorem pair_bound {k : Fin 3} {R M D E S D' G : ℝ} {v g : ℝ → E3 → ℝ}
    (b : BallData u q k R M D E S D' G v g) (h : Flow u q) {s N : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hR : 0 < R) (hN : 0 ≤ N) {f : E3 → ℝ} (hf : Continuous f) (hoff : ∀ z, R < ‖z‖ → f z = 0)
    (hb : ∀ z, |f z| ≤ N) :
    |∫ x, u k s x * f x| ≤ D * (∫ x in closedBall 0 R, |f x|)
      + N * (E * s ^ (1 / 4 : ℝ) * √(R ^ 3 * vB)) := by
  have hu : Continuous (u k s) := ((h.smooth k).slice hs.1).continuous
  have hv := b.hv s hs
  rw [off_ball hoff]
  have i1 : IntegrableOn (fun x => D * |f x|) (closedBall 0 R) :=
    intOn_ball (continuous_const.mul hf.abs)
  have i2 : IntegrableOn (fun x => N * |u k s x - v s x|) (closedBall 0 R) :=
    intOn_ball (continuous_const.mul (hu.sub hv).abs)
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (closedBall (0 : E3) R))
    (f := fun x => u k s x * f x) (i1.add i2) (by
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
      have h2 : |u k s z| ≤ |v s z| + |u k s z - v s z| := by
        have := abs_add_le (v s z) (u k s z - v s z)
        rwa [add_sub_cancel] at this
      calc |u k s z| * |f z| ≤ (|v s z| + |u k s z - v s z|) * |f z| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = |v s z| * |f z| + |u k s z - v s z| * |f z| := add_mul _ _ _
        _ ≤ D * |f z| + N * |u k s z - v s z| := by
            refine add_le_add (mul_le_mul_of_nonneg_right (b.hD s hs z hz) (abs_nonneg _)) ?_
            rw [mul_comm N]
            exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _))
  simp only [Pi.add_apply] at h1
  rw [Real.norm_eq_abs, integral_add i1 i2, integral_const_mul, integral_const_mul] at h1
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hN))
  refine (abs_ball hR.le (hu.sub hv)).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hE0 := b.hE0
  have hs0 := hs.1
  refine Real.sqrt_le_iff.2 ⟨by positivity, (b.hE s hs).trans (le_of_eq ?_)⟩
  rw [mul_pow, ← Real.rpow_natCast (s ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hs0.le]
  norm_num

/-- The bounds for the third derivatives of the kernel. -/
def NkB (C : ℝ) : Prop := 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T → ∀ z,
    |nk R T z| ≤ C * wt T z ∧ (∀ i, |dd i (nk R T) z| ≤ C * wt T z ^ 2) ∧
      (∀ i j, |dd i (dd j (nk R T)) z| ≤ C * wt T z ^ 3) ∧
      ∀ i j k, |dd i (dd j (dd k (nk R T))) z| ≤ C * wt T z ^ 4

/-- The bounds for the shell part. -/
def KapB (C : ℝ) : Prop := 0 < C ∧ ∀ R T, 0 < R → 0 < T → 1 ≤ R * T → ∀ z,
    |kap R T z| ≤ C * R⁻¹ ^ 3 ∧ (∀ i, |dd i (kap R T) z| ≤ C * R⁻¹ ^ 4) ∧
      |lap (kap R T) z| ≤ C * R⁻¹ ^ 5

/-- The integral of `bet`. -/
noncomputable def LL : ℝ := ∫ s in (0 : ℝ)..1, bet s

theorem LL_nonneg : 0 ≤ LL := intervalIntegral.integral_nonneg zero_le_one fun s hs => by
  have := hs.1; have : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  unfold bet; positivity

theorem kap_L1 {C2 : ℝ} (h2 : KapB C2) {R T : ℝ} (hR0 : 0 < R) (hT : 0 < T) (hRT : 1 ≤ R * T) :
    ∫ x in closedBall (0 : E3) R, |kap R T x| ≤ C2 * vB := by
  obtain ⟨hC2, h2⟩ := h2
  have := ball_bound hR0.le (f := fun x => |kap R T x|) (C := C2 * R⁻¹ ^ 3) fun z _ => by
    rw [abs_abs]; exact (h2 R T hR0 hT hRT z).1
  refine ((le_abs_self _).trans this).trans (le_of_eq ?_)
  field_simp

/-- The coefficient of `bet`. -/
noncomputable def BB (C1 C2 R M S D' G : ℝ) : ℝ :=
  C2 * vB * M * R⁻¹ ^ 2 + 36 * C1 * S * (D' * Iw 2 + PW * G)

theorem deriv_bound {C1 C2 : ℝ} (h1 : NkB C1) (h2 : KapB C2) {k : Fin 3} {R M D E S D' G : ℝ}
    {v g : ℝ → E3 → ℝ} (hR : 2 ≤ R) (b : BallData u q k R M D E S D' G v g)
    {H : ℝ} (hH : H ∈ Ioc (1 : ℝ) 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    |Jd u q k R H s| ≤ BB C1 C2 R M S D' G * bet s := by
  obtain ⟨hC1, h1⟩ := h1
  obtain ⟨hC2, h2⟩ := h2
  have hR0 : 0 < R := by linarith
  have hsH : s < H := hs.2.trans hH.1
  have hT := bT_pos hsH
  have hRT := one_le_mul_bT hR hsH (by linarith [hH.2, hs.1])
  have a1 := heat_bound b hC2.le hR0 (T := bT H s) (fun z => (h2 R _ hR0 hT hRT z).2.2) hs.1 hs.2
  have a2 := fun i l => flux_bound b hC1.le hR0 (H := H) (s := s)
    (fun z => (h1 R _ hR0 hT hRT z).2.2.2) hs.1 hs.2 hH.1.le i l
  rw [Jd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have a3 : |∑ i, ∑ l, ∫ x, q i l s x * dd l (cct k (nk R (bT H s)) i) x|
      ≤ ∑ _i : Fin 3, ∑ _l : Fin 3, 4 * C1 * S * (D' * Iw 2 + PW * G) * bet s :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => a2 i l))
  refine (add_le_add a1 a3).trans (le_of_eq ?_)
  simp [BB]; ring

theorem BB_nonneg {C1 C2 : ℝ} (h1 : NkB C1) (h2 : KapB C2) {k : Fin 3} {R M D E S D' G : ℝ}
    {v g : ℝ → E3 → ℝ} (hR : 2 ≤ R) (b : BallData u q k R M D E S D' G v g) :
    0 ≤ BB C1 C2 R M S D' G := by
  have := h1.1; have := h2.1; have := vB_nonneg; have := Iw_nonneg 2; have := PW_nonneg
  have := b.hM0; have := b.hS0; have := b.hD'0; have := b.hG0
  have : 0 < R := by linarith
  unfold BB; positivity

theorem incr_bound {C1 C2 : ℝ} (h1 : NkB C1) (h2 : KapB C2) {k : Fin 3} {R M D E S D' G : ℝ}
    {v g : ℝ → E3 → ℝ} (h : Flow u q) (hR : 2 ≤ R) (b : BallData u q k R M D E S D' G v g)
    {H : ℝ} (hH : H ∈ Ioc (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    |Jf u k R H 1 - Jf u k R H ε| ≤ BB C1 C2 R M S D' G * LL := by
  have hR0 : 0 < R := by linarith
  have hB0 := BB_nonneg h1 h2 hR b
  set B := BB C1 C2 R M S D' G
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  have hsub : uIcc ε 1 ⊆ Ioo 0 H := by
    rw [uIcc_of_le hε1]
    exact fun s hs => ⟨hε.1.trans_le hs.1, hs.2.trans_lt hH.1⟩
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => h.hasDerivAt_J k hR0 (hsub hs))
    ((h.continuousOn_Jd k hR0).mono hsub).intervalIntegrable
  rw [← e1]
  have i1 : IntervalIntegrable (fun s => B * bet s) volume ε 1 :=
    (intervalIntegrable_bet.const_mul B).mono_set (by
      rw [uIcc_of_le hε1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hε.1.le)
  have e2 := intervalIntegral.norm_integral_le_of_norm_le hε1 (f := Jd u q k R H)
    (g := fun s => B * bet s) (by
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hs
      exact deriv_bound h1 h2 hR b hH ⟨hε.1.trans hs.1, lt_of_le_of_ne hs.2 hs1⟩) i1
  refine e2.trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  rw [LL, intervalIntegral.integral_of_le hε1, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_set intervalIntegrable_bet.1 ?_
    (Eventually.of_forall fun s hs => ⟨hε.1.trans hs.1, hs.2⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have := hs.1; have : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  simp only [bet, Pi.zero_apply]; positivity

theorem small_bound {C2 : ℝ} (h2 : KapB C2) {k : Fin 3} {R M D E S D' G : ℝ}
    {v g : ℝ → E3 → ℝ} (h : Flow u q) (hR : 2 ≤ R) (b : BallData u q k R M D E S D' G v g)
    {H : ℝ} (hH : H ∈ Ioc (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    |Jf u k R H ε| ≤ D * (1 + C2 * vB)
      + (cW / 2 * 3 + C2 * R⁻¹ ^ 3) * (E * ε ^ (1 / 4 : ℝ) * √(R ^ 3 * vB)) := by
  have hR0 : 0 < R := by linarith
  have kap1 := fun {T} hT hRT => kap_L1 h2 (R := R) (T := T) hR0 hT hRT
  obtain ⟨hC2, h2⟩ := h2
  have hv := vB_nonneg
  set N := cW / 2 * 3 + C2 * R⁻¹ ^ 3 with hN
  have hc := cW_pos
  have hN0 : 0 ≤ N := by positivity
  have hεH : ε < H := by linarith [hε.2, hH.1]
  have hT := bT_pos hεH
  have hRT := one_le_mul_bT hR hεH (by linarith [hH.2, hε.1])
  set T := bT H ε with hTd
  have hT2 : T ^ 3 ≤ 3 := by
    have a1 : T ^ 2 ≤ 2 := by
      have a2 : T⁻¹ ^ 2 = H - ε := inv_bT hεH
      have a3 : (1 / 2 : ℝ) ≤ T⁻¹ ^ 2 := by rw [a2]; linarith [hε.2, hH.1]
      have a4 : T ^ 2 = (T⁻¹ ^ 2)⁻¹ := by rw [inv_pow, inv_inv]
      rw [a4]
      calc (T⁻¹ ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) a3
        _ = 2 := by norm_num
    have a5 : T ≤ 3 / 2 := by nlinarith
    nlinarith [sq_nonneg T]
  have hG : ∀ z, 0 ≤ cutR R z * Gk T z := fun z =>
    mul_nonneg (cutR_nonneg R z) (Gk_nonneg hT.le z)
  have hGle : ∀ z, cutR R z * Gk T z ≤ Gk T z := fun z =>
    mul_le_of_le_one_left (Gk_nonneg hT.le z) (cutR_le_one R z)
  have hGc : ∀ z, Gk T z ≤ cW / 2 * 3 := fun z => by
    have : Real.exp (-(T ^ 2 * ‖z‖ ^ 2) / 4) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ T ^ 2 * ‖z‖ ^ 2 := by positivity
      linarith
    calc Gk T z ≤ cW / 2 * T ^ 3 * 1 := by unfold Gk; gcongr
      _ ≤ cW / 2 * 3 := by rw [mul_one]; gcongr
  have hlap : ∀ z, |-lap (nk R T) z| ≤ Gk T z + |kap R T z| := fun z => by
    rw [abs_neg, lap_nk]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hG z), add_comm]
    exact add_le_add (hGle z) le_rfl
  have hlc : Continuous fun z => -lap (nk R T) z := (cc_nk hR0 T).lap.smooth.continuous.neg
  have p := pair_bound b h ⟨hε.1, by linarith [hε.2]⟩ hR0 hN0 hlc
    (fun z hz => by rw [lap_zero_off (nk_off hR0 T) z hz, neg_zero])
    (fun z => (hlap z).trans (add_le_add (hGc z) (h2 R T hR0 hT hRT z).1))
  have i0 : ∫ x in closedBall (0 : E3) R, |-lap (nk R T) x| ≤ 1 + C2 * vB := by
    have i1 : IntegrableOn (Gk T) (closedBall 0 R) := (integrable_Gk hT).integrableOn
    have i2 : IntegrableOn (fun z => |kap R T z|) (closedBall 0 R) :=
      intOn_ball (smooth_kap R T).continuous.abs
    calc ∫ x in closedBall (0 : E3) R, |-lap (nk R T) x|
        ≤ ∫ x in closedBall (0 : E3) R, (Gk T x + |kap R T x|) :=
          integral_mono (intOn_ball hlc.abs) (i1.add i2) hlap
      _ = (∫ x in closedBall (0 : E3) R, Gk T x) + ∫ x in closedBall (0 : E3) R, |kap R T x| :=
          integral_add i1 i2
      _ ≤ 1 + C2 * vB := by
          refine add_le_add ?_ (kap1 hT hRT)
          rw [← integral_Gk hT]
          exact setIntegral_le_integral (integrable_Gk hT)
            (Eventually.of_forall fun z => Gk_nonneg hT.le z)
  exact p.trans (add_le_add (mul_le_mul_of_nonneg_left i0 b.hD0) le_rfl)

theorem one_bound {C1 C2 : ℝ} (h1 : NkB C1) (h2 : KapB C2) {k : Fin 3} {R M D E S D' G : ℝ}
    {v g : ℝ → E3 → ℝ} (h : Flow u q) (hR : 2 ≤ R) (b : BallData u q k R M D E S D' G v g)
    {H : ℝ} (hH : H ∈ Ioc (1 : ℝ) 2) :
    |Jf u k R H 1| ≤ D * (1 + C2 * vB) + BB C1 C2 R M S D' G * LL := by
  set B := BB C1 C2 R M S D' G
  set L := LL
  set N := cW / 2 * 3 + C2 * R⁻¹ ^ 3 with hN
  have lim : Tendsto (fun ε : ℝ => D * (1 + C2 * vB) + B * L
      + N * (E * ε ^ (1 / 4 : ℝ) * √(R ^ 3 * vB))) (𝓝[>] 0) (𝓝 (D * (1 + C2 * vB) + B * L)) := by
    have l1 : Tendsto (fun ε : ℝ => ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 := (((l1.const_mul E).mul_const (√(R ^ 3 * vB))).const_mul N).const_add
      (D * (1 + C2 * vB) + B * L)
    simpa using l2
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have t1 := incr_bound h1 h2 h hR b hH hε
  have t2 := small_bound h2 h hR b hH hε
  have t3 : |Jf u k R H 1| ≤ |Jf u k R H ε| + |Jf u k R H 1 - Jf u k R H ε| := by
    have := abs_add_le (Jf u k R H ε) (Jf u k R H 1 - Jf u k R H ε)
    rwa [add_sub_cancel] at this
  have t4 : |Jf u k R H ε| ≤ D * (1 + C2 * vB) + N * (E * ε ^ (1 / 4 : ℝ) * √(R ^ 3 * vB)) := t2
  have t5 : |Jf u k R H 1 - Jf u k R H ε| ≤ B * L := t1
  linarith

theorem main_bound {C1 C2 : ℝ} (h1 : NkB C1) (h2 : KapB C2) {k : Fin 3} {R M D E S D' G : ℝ}
    {v g : ℝ → E3 → ℝ} (h : Flow u q) (hR : 2 ≤ R) (b : BallData u q k R M D E S D' G v g)
    {T : ℝ} (hT1 : 1 ≤ T) : |∫ z, cutR R z * Gk T z * u k 1 z|
      ≤ D * (1 + C2 * vB) + BB C1 C2 R M S D' G * LL
        + (D * (C2 * vB) + C2 * R⁻¹ ^ 3 * (E * √(R ^ 3 * vB))) := by
  have hR0 : 0 < R := by linarith
  have hu : Continuous (u k 1) := ((h.smooth k).slice (show (1 : ℝ) ∈ Ioi 0 from one_pos)).continuous
  have hC2 := h2.1
  have hT : 0 < T := by linarith
  have hRT : 1 ≤ R * T := by nlinarith
  have hTi : 0 < T⁻¹ ^ 2 := by positivity
  have hTi1 : T⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hT1)
  have hb : bT (1 + T⁻¹ ^ 2) 1 = T := by
    rw [bT, add_sub_cancel_left, Real.sqrt_sq (by positivity), inv_inv]
  have s1 := one_bound h1 h2 h hR b (H := 1 + T⁻¹ ^ 2) ⟨by linarith, by linarith⟩
  have p := pair_bound b h (s := 1) ⟨one_pos, le_rfl⟩ hR0 (N := C2 * R⁻¹ ^ 3) (by positivity)
    (smooth_kap R T).continuous (kap_off hR0 T) (fun z => (h2.2 R T hR0 hT hRT z).1)
  rw [Real.one_rpow, mul_one] at p
  have e : ∫ z, cutR R z * Gk T z * u k 1 z
      = Jf u k R (1 + T⁻¹ ^ 2) 1 + ∫ z, u k 1 z * kap R T z := by
    rw [Jf, hb, ← integral_add (integrable_mul_cc hu (cc_nk hR0 T).lap.neg)
      (integrable_mul_cc hu (cc_kap hR0 T))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [lap_nk]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add s1 (p.trans (add_le_add ?_ le_rfl)))
  exact mul_le_mul_of_nonneg_left (kap_L1 h2 hR0 hT hRT) b.hD0

theorem arith_bound {C1 C2 R M D E S D' G : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hR : 2 ≤ R)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E) (hS : 0 ≤ S) (hD' : 0 ≤ D') (hG : 0 ≤ G) :
    D * (1 + C2 * vB) + BB C1 C2 R M S D' G * LL
        + (D * (C2 * vB) + C2 * R⁻¹ ^ 3 * (E * √(R ^ 3 * vB)))
      ≤ (1 + (1 + 2 * C2 * vB) + C2 * √vB + C2 * vB * LL + 36 * C1 * (Iw 2 + PW) * LL)
        * (D + E * R⁻¹ + M * R⁻¹ + S * (D' + G)) := by
  have hR0 : 0 < R := by linarith
  have hR1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hRi : 0 < R⁻¹ := inv_pos.2 hR0
  have hv := vB_nonneg
  have hI := Iw_nonneg 2
  have hP := PW_nonneg
  have hL0 := LL_nonneg
  set L := LL
  set B := BB C1 C2 R M S D' G with hB
  have r1 : C2 * R⁻¹ ^ 3 * (E * √(R ^ 3 * vB)) ≤ C2 * √vB * (E * R⁻¹) := by
    rw [Real.sqrt_mul (by positivity)]
    have r2 : √(R ^ 3) ≤ R ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (1 : ℝ) ≤ R := by linarith
      calc R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ this (by norm_num)
        _ = (R ^ 2) ^ 2 := by ring
    calc C2 * R⁻¹ ^ 3 * (E * (√(R ^ 3) * √vB)) ≤ C2 * R⁻¹ ^ 3 * (E * (R ^ 2 * √vB)) := by gcongr
      _ = C2 * √vB * (E * R⁻¹) := by field_simp
  have r3 : R⁻¹ ^ 2 ≤ R⁻¹ := by nlinarith
  have r4 : B * L ≤ C2 * vB * L * (M * R⁻¹) + 36 * C1 * (Iw 2 + PW) * L * (S * (D' + G)) := by
    rw [hB, BB, add_mul]
    refine add_le_add ?_ ?_
    · calc C2 * vB * M * R⁻¹ ^ 2 * L ≤ C2 * vB * M * R⁻¹ * L := by gcongr
        _ = C2 * vB * L * (M * R⁻¹) := by ring
    · have r5 : D' * Iw 2 + PW * G ≤ (Iw 2 + PW) * (D' + G) := by
        have : 0 ≤ Iw 2 * G + PW * D' := by positivity
        nlinarith
      calc 36 * C1 * S * (D' * Iw 2 + PW * G) * L ≤ 36 * C1 * S * ((Iw 2 + PW) * (D' + G)) * L := by
            gcongr
        _ = 36 * C1 * (Iw 2 + PW) * L * (S * (D' + G)) := by ring
  have x1 : 0 ≤ E * R⁻¹ := by positivity
  have x2 : 0 ≤ M * R⁻¹ := by positivity
  have x3 : 0 ≤ S * (D' + G) := by positivity
  have y1 : 0 ≤ C2 * √vB := by positivity
  have y2 : 0 ≤ C2 * vB * L := by positivity
  have y3 : 0 ≤ 36 * C1 * (Iw 2 + PW) * L := by positivity
  have y4 : 0 ≤ 2 * C2 * vB := by positivity
  set a := C2 * √vB
  set c := C2 * vB * L
  set d := 36 * C1 * (Iw 2 + PW) * L
  set e := 2 * C2 * vB with he
  calc D * (1 + C2 * vB) + B * L + (D * (C2 * vB) + C2 * R⁻¹ ^ 3 * (E * √(R ^ 3 * vB)))
      ≤ D * (1 + e) + a * (E * R⁻¹) + c * (M * R⁻¹) + d * (S * (D' + G)) := by
        rw [he]; linarith
    _ ≤ (1 + (1 + e) + a + c + d) * (D + E * R⁻¹ + M * R⁻¹ + S * (D' + G)) := by
        have : 0 ≤ D + E * R⁻¹ + M * R⁻¹ + S * (D' + G) := by positivity
        nlinarith [mul_nonneg y1 hD, mul_nonneg y1 x2, mul_nonneg y1 x3, mul_nonneg y2 hD,
          mul_nonneg y2 x1, mul_nonneg y2 x3, mul_nonneg y3 hD, mul_nonneg y3 x1,
          mul_nonneg y3 x2, mul_nonneg y4 x1, mul_nonneg y4 x2, mul_nonneg y4 x3]

/-- **The pointwise estimate.** -/
theorem point_zero : ∃ C, 0 < C ∧ ∀ {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ}
    {k : Fin 3} {R M D E S D' G : ℝ} {v g : ℝ → E3 → ℝ}, Flow u q → 2 ≤ R →
    BallData u q k R M D E S D' G v g →
    |u k 1 0| ≤ C * (D + E * R⁻¹ + M * R⁻¹ + S * (D' + G)) := by
  obtain ⟨C1, h1⟩ := nk_bounds
  obtain ⟨C2, h2⟩ := kap_bounds
  have hC1 := h1.1
  have hC2 := h2.1
  have := vB_nonneg; have := Iw_nonneg 2; have := PW_nonneg; have := LL_nonneg
  refine ⟨1 + (1 + 2 * C2 * vB) + C2 * √vB + C2 * vB * LL + 36 * C1 * (Iw 2 + PW) * LL,
    by positivity, ?_⟩
  intro u q k R M D E S D' G v g h hR b
  have hR0 : 0 < R := by linarith
  have hu : Continuous (u k 1) := ((h.smooth k).slice (show (1 : ℝ) ∈ Ioi 0 from one_pos)).continuous
  have fin := le_of_tendsto (tendsto_cut_Gk hR0 hu).abs
    (by filter_upwards [eventually_ge_atTop 1] with T hT using main_bound h1 h2 h hR b hT)
  exact fin.trans (arith_bound hC1 hC2 hR b.hM0 b.hD0 b.hE0 b.hS0 b.hD'0 b.hG0)

end NoFeller.Cut
