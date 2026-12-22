-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.EnergyMain
import Mathlib

@[expose] public section

/-!
# The deviation of one path, and the induction hypothesis of the continuity argument
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The localized energy. -/
noncomputable def enW (k : ℕ) (w : E3 → E3) : ℝ := ∫ x, cutR (rad k) x * (‖w x‖ ^ 2 / 2)

/-- The localized dissipation. -/
noncomputable def diW (k : ℕ) (g : Fin 3 → E3 → E3) : ℝ := ∫ x, cutR (rad k) x * ∑ j, ‖g j x‖ ^ 2

/-- Everything that is used of the deviation `w(s) = u(s - ε) - V_b(s)` near the center on `[ε, T]`. -/
structure Dev (d d₁ κ C₂ K₀ K B₁ : ℝ) (V : ℝ → E3 → E3) (ε T : ℝ) where
  /-- the deviation -/
  w : ℝ → E3 → E3
  /-- its gradient -/
  g : ℝ → Fin 3 → E3 → E3
  /-- the difference of the pressures -/
  q : ℝ → E3 → ℝ
  /-- the tensor -/
  Df : ℝ → Fin 3 → E3 → E3
  /-- the driving path, tested -/
  mm : ℝ → (E3 → E3) → ℝ
  /-- the noise of the local energy -/
  N : ℕ → ℝ → ℝ
  /-- the other error terms -/
  E : ℕ → ℝ → ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ T
  T_le : √T ≤ 1 / 16
  w_meas : Measurable (Function.uncurry w)
  g_meas : ∀ i, Measurable fun p : ℝ × E3 => g p.1 i p.2
  q_meas : Measurable (Function.uncurry q)
  D_meas : ∀ j, Measurable fun p : ℝ × E3 => Df p.1 j p.2
  V_meas : Measurable (Function.uncurry V)
  w_zero : ∀ s x, 1 / 4 ≤ ‖x‖ → w s x = 0
  slice : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo ε T)), Slice (V s) (w s) (Df s) (q s) ∧
    (∀ i, MemLp (g s i) 2 (volume : Measure E3)) ∧ WG (1 / 4) (w s) (g s)
  w_mem : ∀ s ∈ Icc ε T, MemLp (w s) 2 (volume : Measure E3)
  div : ∀ s ∈ Icc ε T, ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 (1 / 4) →
    ∫ x, fderiv ℝ φ x (w s x) = 0
  tot : ∀ s ∈ Icc ε T, ∫⁻ x, ‖w s x‖ₑ ^ 2 ≤ ENNReal.ofReal B₁
  totg : ∫⁻ s in Ioo ε T, ∑ i, ∫⁻ x, ‖g s i x‖ₑ ^ 2 ≤ ENNReal.ofReal B₁
  V_bd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E3) (1 / 4), ‖V s x‖ ≤ C₂ / (√s + ‖x‖)
  D_bd : ∀ t ∈ Icc ε T, ∫⁻ s in Ioo ε t, ∑ j, ∫⁻ x, ‖Df s j x‖ₑ ^ 2 ≤ ENNReal.ofReal (C₂ * t ^ d₁)
  top_bd : ∀ t ∈ Icc ε T, ∫⁻ s in Ioo ε t, topS (w s) (q s) ≤ ENNReal.ofReal (C₂ * t ^ (1 / 4 : ℝ))
  eqn : ∀ φ, CTest φ → ∀ s ∈ Icc ε T, ∫ x, inner ℝ (w s x) (φ x)
    = (∫ x, inner ℝ (w ε x) (φ x)) + (∫ r in ε..s, fluxT (V r) (w r) (Df r) (q r) φ) + mm s φ
  cont : ∀ φ, CTest φ → ContinuousOn (fun s => ∫ x, (inner ℝ (w s x) (φ x) : ℝ)) (Icc ε T)
  mm_bd : ∀ φ, CTest φ → ∀ s ∈ Icc ε T, |mm s φ| ≤ s ^ ((d + κ) / 2) * √(∫ x, ‖φ x‖ ^ 2)
  init : ∀ R, 0 < R → R ≤ 1 / 4 → mss R (w ε) ≤ ENNReal.ofReal (K₀ * (R + ε) ^ 3)
  dis_int : ∀ k, IntervalIntegrable (fun s => diW k (g s)) volume ε T
  flux_int : ∀ k, IntervalIntegrable (fun s => fluxA (cutR (rad k)) (V s) (w s) (g s) (Df s) (q s)) volume ε T
  energy : ∀ k, ∀ t ∈ Icc ε T, enW k (w t) + (∫ s in ε..t, diW k (g s))
    ≤ enW k (w ε) + (∫ s in ε..t, fluxA (cutR (rad k)) (V s) (w s) (g s) (Df s) (q s)) + N k t + E k t
  N_cont : ∀ k, ContinuousOn (N k) (Icc ε T)
  N_small : ∀ k, ∀ t ∈ Icc ε T, t ≤ rad k ^ 2 → (∀ s ∈ Icc ε t, enW k (w s) ≤ K * rad k) → N k t ≤ rad k ^ (2 * d + κ)
  E_small : ∀ k, ∀ t ∈ Icc ε T, t ≤ rad k ^ 2 → E k t ≤ 2 * rad k ^ (2 * d + κ)

theorem rad_wt (k : ℕ) : Wt (cutR (rad k)) where
  smooth := contDiff_cutR _
  supp := (tsupport_cutR (rad_pos k)).trans (Metric.closedBall_subset_ball ((rad_le k).trans_lt (by norm_num)))

/-- A dyadic radius that fits. -/
theorem exists_rad {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 32) : ∃ k, 2 * R ≤ rad k ∧ rad k ≤ 4 * R := by
  classical
  have h1 : Tendsto rad atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).div_const 16
    rw [zero_div] at this
    exact this
  have hex : ∃ n, rad (n + 1) < 2 * R := by
    obtain ⟨n, hn⟩ := (((tendsto_add_atTop_iff_nat 1).2 h1).eventually_lt_const (show 0 < 2 * R by linarith)).exists
    exact ⟨n, hn⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases h : Nat.find hex with _ | n
    · have : rad 0 = 1 / 16 := by simp [rad]
      rw [this]
      linarith
    · have h2 := Nat.find_min hex (m := n) (by omega)
      exact not_lt.1 h2
  · have h2 := Nat.find_spec hex
    rw [rad_succ] at h2
    linarith

namespace Dev

variable {d d₁ κ C₂ K₀ K B₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : Dev d d₁ κ C₂ K₀ K B₁ V ε T)

/-- **The induction hypothesis** at time `t`. -/
def Hyp (t : ℝ) : Prop :=
  ∀ s ∈ Icc ε t, ∀ k, s ≤ rad k ^ 2 → enW k (P.w s) + (∫ r in ε..s, diW k (P.g r)) ≤ K * rad k ^ (2 * d)

theorem diW_nonneg (k : ℕ) (g : Fin 3 → E3 → E3) : 0 ≤ diW k g :=
  integral_nonneg fun x => mul_nonneg (cutR_nonneg _ _) (by positivity)

theorem enW_nonneg (k : ℕ) (w : E3 → E3) : 0 ≤ enW k w :=
  integral_nonneg fun x => mul_nonneg (cutR_nonneg _ _) (by positivity)

/-- The mass on a ball from the localized energy. -/
theorem mss_le_en {w : E3 → E3} (hw : MemLp w 2 (volume : Measure E3)) {k : ℕ} {R : ℝ} (hR : 2 * R ≤ rad k) :
    mss R w ≤ ENNReal.ofReal (2 * enW k w) := by
  have hr := rad_pos k
  have hi : Integrable fun x => cutR (rad k) x * (‖w x‖ ^ 2 / 2) := by
    refine ((int_inner (cs_smul hw (rad_wt k).smooth.continuous (rad_wt k).compact) hw).const_mul (1 / 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    ring
  rw [enW, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2)
    (Eventually.of_forall fun x => mul_nonneg (by norm_num) (mul_nonneg (cutR_nonneg _ _) (by positivity)))]
  rw [mss, ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.ball (0 : E3) R
  · rw [indicator_of_mem hx, cutR_one hr (by rw [mem_ball_zero_iff] at hx; linarith), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [indicator_of_notMem hx]
    exact zero_le

theorem mss_le_di {g : Fin 3 → E3 → E3} (hg : ∀ j, MemLp (g j) 2 (volume : Measure E3)) {k : ℕ} {R : ℝ} (hR : 2 * R ≤ rad k) :
    ∑ j, mss R (g j) ≤ ENNReal.ofReal (diW k g) := by
  have hr := rad_pos k
  rw [diW, ofReal_integral_eq_lintegral_ofReal (grad_int (rad_wt k) hg)
    (Eventually.of_forall fun x => mul_nonneg (cutR_nonneg _ _) (by positivity))]
  have h1 : ∑ j, mss R (g j) = ∫⁻ x in Metric.ball (0 : E3) R, ∑ j, ‖g j x‖ₑ ^ 2 :=
    (lintegral_finsetSum' _ fun j _ => ((hg j).aestronglyMeasurable.restrict.enorm.pow_const 2)).symm
  rw [h1, ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.ball (0 : E3) R
  · rw [indicator_of_mem hx, cutR_one hr (by rw [mem_ball_zero_iff] at hx; linarith), one_mul, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- The constant of the path. -/
noncomputable def cst (d C₂ K₀ K B₁ : ℝ) : ℝ := 1 + |C₂| + |K₀| + 2 * |K| * 4 ^ (2 * d) + |B₁| * 32 ^ (2 * d)

include P in
theorem big_radius {R : ℝ} (hd : 0 ≤ d) (hR : 1 / 32 < R) : B₁ ≤ cst d C₂ K₀ K B₁ * R ^ (2 * d) := by
  have h32 : (1 : ℝ) ≤ 32 ^ (2 * d) * R ^ (2 * d) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hRp : 0 ≤ R ^ (2 * d) := Real.rpow_nonneg (by linarith) _
  have h4 : (0 : ℝ) ≤ 4 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
  calc B₁ ≤ |B₁| := le_abs_self _
    _ ≤ |B₁| * (32 ^ (2 * d) * R ^ (2 * d)) := le_mul_of_one_le_right (abs_nonneg _) h32
    _ = |B₁| * 32 ^ (2 * d) * R ^ (2 * d) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hRp
        rw [cst]
        have : 0 ≤ 2 * |K| * 4 ^ (2 * d) := by positivity
        linarith [abs_nonneg C₂, abs_nonneg K₀]

theorem small_radius {R : ℝ} (hd : 0 ≤ d) (hR : 0 < R) {k : ℕ} (hk : rad k ≤ 4 * R) {X : ℝ} (hX : X ≤ 2 * (K * rad k ^ (2 * d))) :
    X ≤ cst d C₂ K₀ K B₁ * R ^ (2 * d) := by
  have hr := rad_pos k
  have h1 : rad k ^ (2 * d) ≤ 4 ^ (2 * d) * R ^ (2 * d) := by
    rw [← Real.mul_rpow (by norm_num) hR.le]
    exact Real.rpow_le_rpow hr.le hk (by positivity)
  have h2 : 0 ≤ rad k ^ (2 * d) := Real.rpow_nonneg hr.le _
  have h32 : (0 : ℝ) ≤ 32 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
  calc X ≤ 2 * (|K| * rad k ^ (2 * d)) := hX.trans (by nlinarith [le_abs_self K])
    _ ≤ 2 * (|K| * (4 ^ (2 * d) * R ^ (2 * d))) := by gcongr
    _ = 2 * |K| * 4 ^ (2 * d) * R ^ (2 * d) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
        rw [cst]
        have : 0 ≤ |B₁| * 32 ^ (2 * d) := by positivity
        linarith [abs_nonneg C₂, abs_nonneg K₀]

/-- **The mass on balls from the induction hypothesis.** -/
theorem mass_of (hd : 0 ≤ d) {t : ℝ} (htT : t ≤ T) (H : P.Hyp t) {s : ℝ} (hs : s ∈ Icc ε t) {R : ℝ} (hsR : √s ≤ R) :
    mss R (P.w s) ≤ ENNReal.ofReal (cst d C₂ K₀ K B₁ * R ^ (2 * d)) := by
  have hsT : s ∈ Icc ε T := ⟨hs.1, hs.2.trans htT⟩
  have hs0 : 0 < s := P.ε_pos.trans_le hs.1
  have hR0 : 0 < R := (Real.sqrt_pos.2 hs0).trans_le hsR
  by_cases hR : R ≤ 1 / 32
  · obtain ⟨k, hk1, hk2⟩ := exists_rad hR0 hR
    have hsk : s ≤ rad k ^ 2 := by
      calc s = √s ^ 2 := (Real.sq_sqrt hs0.le).symm
        _ ≤ rad k ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have h1 := H s hs k hsk
    have h2 : 0 ≤ ∫ r in ε..s, diW k (P.g r) := intervalIntegral.integral_nonneg hs.1 fun r _ => diW_nonneg k _
    refine (mss_le_en (P.w_mem s hsT) hk1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact small_radius hd hR0 hk2 (by linarith)
  · refine le_trans (setLIntegral_le_lintegral _ _) ((P.tot s hsT).trans (ENNReal.ofReal_le_ofReal ?_))
    exact P.big_radius hd (not_le.1 hR)

/-- The gradient on balls from the induction hypothesis. -/
theorem dis_of (hd : 0 ≤ d) {t : ℝ} (htT : t ≤ T) (hεt : ε ≤ t) (H : P.Hyp t) {R : ℝ} (hsR : √t ≤ R) :
    ∫⁻ s in Ioo ε t, ∑ i, mss R (P.g s i) ≤ ENNReal.ofReal (cst d C₂ K₀ K B₁ * R ^ (2 * d)) := by
  have hs0 : 0 < t := P.ε_pos.trans_le hεt
  have hR0 : 0 < R := (Real.sqrt_pos.2 hs0).trans_le hsR
  by_cases hR : R ≤ 1 / 32
  · obtain ⟨k, hk1, hk2⟩ := exists_rad hR0 hR
    have hsk : t ≤ rad k ^ 2 := by
      calc t = √t ^ 2 := (Real.sq_sqrt hs0.le).symm
        _ ≤ rad k ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have h1 := H t (right_mem_Icc.2 hεt) k hsk
    have h2 := enW_nonneg k (P.w t)
    have hsl := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) P.slice
    have hi : IntervalIntegrable (fun s => diW k (P.g s)) volume ε t :=
      (P.dis_int k).mono_set (by rw [uIcc_of_le hεt, uIcc_of_le P.ε_le]; exact Icc_subset_Icc_right htT)
    have hi' : Integrable (fun s => diW k (P.g s)) ((volume : Measure ℝ).restrict (Ioo ε t)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hεt).1 hi)
    calc ∫⁻ s in Ioo ε t, ∑ i, mss R (P.g s i) ≤ ∫⁻ s in Ioo ε t, ENNReal.ofReal (diW k (P.g s)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsl] with s hs using mss_le_di hs.2.1 hk1
      _ = ENNReal.ofReal (∫ s in ε..t, diW k (P.g s)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun s => diW_nonneg k _), intervalIntegral.integral_of_le hεt, integral_Ioc_eq_integral_Ioo]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (small_radius hd hR0 hk2 ?_)
          have h3 : 0 ≤ ∫ r in ε..t, diW k (P.g r) := intervalIntegral.integral_nonneg hεt fun r _ => diW_nonneg k _
          linarith
  · refine le_trans ?_ (P.totg.trans (ENNReal.ofReal_le_ofReal (P.big_radius hd (not_le.1 hR))))
    refine le_trans (lintegral_mono fun s => Finset.sum_le_sum fun i _ => setLIntegral_le_lintegral _ _) (lintegral_mono_set (Ioo_subset_Ioo_right htT))

/-- **The path of the class** on which the compactness argument acts. -/
noncomputable def toC (hd : 0 ≤ d) (hdκ : 0 ≤ d + κ) {t : ℝ} (htT : t ≤ T) (hεt : ε < t) (H : P.Hyp t) : CPath d d₁ κ (cst d C₂ K₀ K B₁) V ε t where
  w := P.w
  g := P.g
  q := P.q
  Df := P.Df
  mm := P.mm
  C₁_ge := by
    have h4 : (0 : ℝ) ≤ 4 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h32 : (0 : ℝ) ≤ 32 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h1 : 0 ≤ 2 * |K| * 4 ^ (2 * d) := by positivity
    have h2 : 0 ≤ |B₁| * 32 ^ (2 * d) := by positivity
    rw [cst]
    linarith [abs_nonneg C₂, abs_nonneg K₀]
  ε_pos := P.ε_pos
  ε_lt := hεt
  T_le := (Real.sqrt_le_sqrt htT).trans P.T_le
  w_meas := P.w_meas
  g_meas := P.g_meas
  q_meas := P.q_meas
  D_meas := P.D_meas
  V_meas := P.V_meas
  w_zero := P.w_zero
  slice := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) P.slice
  w_mem := fun s hs => P.w_mem s ⟨hs.1, hs.2.trans htT⟩
  div := fun s hs => P.div s ⟨hs.1, hs.2.trans htT⟩
  mass := fun s hs R h1 _ => P.mass_of hd htT H hs h1
  dis := fun R h1 _ => P.dis_of hd htT hεt.le H h1
  V_bd := fun s hs x hx => (P.V_bd s hs x hx).trans (div_le_div_of_nonneg_right (by
    have h4 : (0 : ℝ) ≤ 4 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h32 : (0 : ℝ) ≤ 32 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h1 : 0 ≤ 2 * |K| * 4 ^ (2 * d) := by positivity
    have h2 : 0 ≤ |B₁| * 32 ^ (2 * d) := by positivity
    rw [cst]
    linarith [le_abs_self C₂, abs_nonneg K₀]) (by positivity))
  D_bd := (P.D_bd t ⟨hεt.le, htT⟩).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
    have h4 : (0 : ℝ) ≤ 4 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h32 : (0 : ℝ) ≤ 32 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h1 : 0 ≤ 2 * |K| * 4 ^ (2 * d) := by positivity
    have h2 : 0 ≤ |B₁| * 32 ^ (2 * d) := by positivity
    rw [cst]
    linarith [le_abs_self C₂, abs_nonneg K₀]) (Real.rpow_nonneg (P.ε_pos.trans hεt).le _)))
  top_bd := (P.top_bd t ⟨hεt.le, htT⟩).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
    have h4 : (0 : ℝ) ≤ 4 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h32 : (0 : ℝ) ≤ 32 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h1 : 0 ≤ 2 * |K| * 4 ^ (2 * d) := by positivity
    have h2 : 0 ≤ |B₁| * 32 ^ (2 * d) := by positivity
    rw [cst]
    linarith [le_abs_self C₂, abs_nonneg K₀]) (Real.rpow_nonneg (P.ε_pos.trans hεt).le _)))
  eqn := fun φ hφ s hs => P.eqn φ hφ s ⟨hs.1, hs.2.trans htT⟩
  cont := fun φ hφ => (P.cont φ hφ).mono (Icc_subset_Icc_right htT)
  mm_bd := fun φ hφ s hs => (P.mm_bd φ hφ s ⟨hs.1, hs.2.trans htT⟩).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (P.ε_pos.trans_le hs.1).le hs.2 (by positivity)) (Real.sqrt_nonneg _))
  init := fun R h1 h2 => (P.init R h1 h2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
    have h4 : (0 : ℝ) ≤ 4 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h32 : (0 : ℝ) ≤ 32 ^ (2 * d) := Real.rpow_nonneg (by norm_num) _
    have h3 : 0 ≤ 2 * |K| * 4 ^ (2 * d) := by positivity
    have h5 : 0 ≤ |B₁| * 32 ^ (2 * d) := by positivity
    rw [cst]
    linarith [le_abs_self K₀, abs_nonneg C₂]) (by
    have := P.ε_pos
    positivity)))

end Dev

end NoFeller.Pth
