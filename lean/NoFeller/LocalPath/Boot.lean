-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.Dev
public import NoFeller.LocalPath.FluxTime
public import NoFeller.LocalPath.Extract
import Mathlib

@[expose] public section

/-!
# The continuity argument
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A bound for all shorter intervals holds for the whole interval. -/
theorem lint_left {a b : ℝ} (hab : a < b) (f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (h : ∀ t ∈ Ioo a b, ∫⁻ s in Ioo a t, f s ≤ c) : ∫⁻ s in Ioo a b, f s ≤ c := by
  set t : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 2) with ht
  have hba : 0 < b - a := sub_pos.2 hab
  have hmem : ∀ n, t n ∈ Ioo a b := fun n => by
    have h1 : 0 < (b - a) / ((n : ℝ) + 2) := by positivity
    have h2 : (b - a) / ((n : ℝ) + 2) < b - a := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [ht]
    constructor <;> linarith
  have hmono : Monotone t := fun m n hmn => by
    simp only [ht]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 : (b - a) / ((n : ℝ) + 2) ≤ (b - a) / ((m : ℝ) + 2) := div_le_div_of_nonneg_left hba.le (by positivity) (by linarith)
    linarith
  have hU : Ioo a b = ⋃ n, Ioo a (t n) := by
    ext s
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (b - s))
      refine ⟨n, h1, ?_⟩
      have h3 : 0 < b - s := sub_pos.2 h2
      rw [div_lt_iff₀ h3] at hn
      have h4 : (b - a) / ((n : ℝ) + 2) < b - s := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      simp only [ht]
      linarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, h2.trans (hmem n).2⟩
  rw [hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn => Ioo_subset_Ioo_right (hmono hmn))]
  exact iSup_le fun n => h _ (hmem n)

theorem rad_le_one (k : ℕ) : rad k ≤ 1 := (rad_le k).trans (by norm_num)

theorem rad_small (x : ℝ) (hx : 0 < x) : {k | x ≤ rad k ^ 2}.Finite := by
  have h1 : Tendsto (fun k => rad k ^ 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).div_const 16
    rw [zero_div] at this
    have h2 := this.pow 2
    rwa [zero_pow two_ne_zero] at h2
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h1.eventually_lt_const hx)
  refine (finite_lt_nat n).subset fun k hk => ?_
  by_contra h3
  exact absurd (hn k (not_lt.1 h3)) (not_lt.2 hk)

namespace Dev

variable {d d₁ κ C₂ K₀ K B₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : Dev d d₁ κ C₂ K₀ K B₁ V ε T)

/-- The flux at one time. -/
noncomputable def fx (k : ℕ) (s : ℝ) : ℝ := fluxA (cutR (rad k)) (V s) (P.w s) (P.g s) (P.Df s) (P.q s)

/-- The right side of the energy inequality. -/
noncomputable def Rk (k : ℕ) (t : ℝ) : ℝ := enW k (P.w ε) + (∫ s in ε..t, P.fx k s) + P.N k t + 2 * rad k ^ (2 * d + κ)

theorem Hyp.mono {P : Dev d d₁ κ C₂ K₀ K B₁ V ε T} {t t' : ℝ} (H : P.Hyp t) (h : t' ≤ t) : P.Hyp t' := fun s hs => H s ⟨hs.1, hs.2.trans h⟩

theorem en_init (hd1 : d < 1) (hK₀ : 0 ≤ K₀) {k : ℕ} (hk : ε ≤ rad k ^ 2) : enW k (P.w ε) ≤ 4 * K₀ * rad k ^ (2 * d) := by
  have hr := rad_pos k
  have hr1 := rad_le_one k
  have hε := P.ε_pos
  have h1 := P.init (rad k) hr ((rad_le k).trans (by norm_num))
  have hεr : ε ≤ rad k := by nlinarith
  have h3 : rad k ^ (3 : ℕ) ≤ rad k ^ (2 * d) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by push_cast; linarith)
  have h4 : (rad k + ε) ^ 3 ≤ (2 * rad k) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h5 : enW k (P.w ε) ≤ K₀ * (rad k + ε) ^ 3 / 2 := by
    refine real_le_of_lint (fun x => mul_nonneg (cutR_nonneg _ _) (by positivity)) (by positivity) ?_
    calc ∫⁻ x, ENNReal.ofReal (cutR (rad k) x * (‖P.w ε x‖ ^ 2 / 2)) ≤ ∫⁻ x in Metric.ball (0 : E3) (rad k), ENNReal.ofReal (1 / 2) * ‖P.w ε x‖ₑ ^ 2 := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.ball (0 : E3) (rad k)
          · rw [indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_right (cutR_le_one (rad k) x) (show 0 ≤ ‖P.w ε x‖ ^ 2 / 2 by positivity)
            linarith
          · rw [indicator_of_notMem hx, cutR_zero hr (by simpa using hx)]
            simp
      _ = ENNReal.ofReal (1 / 2) * mss (rad k) (P.w ε) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  calc enW k (P.w ε) ≤ K₀ * (2 * rad k) ^ 3 / 2 := h5.trans (by gcongr)
    _ = 4 * K₀ * rad k ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem en_hyp (hd : 1 / 2 < d) (hK : 0 ≤ K) {t : ℝ} (H : P.Hyp t) {k : ℕ} (hk : t ≤ rad k ^ 2) {s : ℝ} (hs : s ∈ Icc ε t) : enW k (P.w s) ≤ K * rad k := by
  have hr := rad_pos k
  have h1 := H s hs k (hs.2.trans hk)
  have h2 : 0 ≤ ∫ r in ε..s, diW k (P.g r) := intervalIntegral.integral_nonneg hs.1 fun r _ => diW_nonneg k _
  have h3 : rad k ^ (2 * d) ≤ rad k := by
    calc rad k ^ (2 * d) ≤ rad k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr (rad_le_one k) (by linarith)
      _ = rad k := Real.rpow_one _
  have := mul_le_mul_of_nonneg_left h3 hK
  linarith

/-- **The improvement**, in the form of a bound for the right side. -/
theorem improve (hd : 1 / 2 < d) (hd1 : d < 1) (hκ : 0 < κ) (hK₀ : 0 ≤ K₀) (hK : 4 * K₀ + 5 = K)
    (hfl : ∀ t, ε < t → t ≤ T → P.Hyp t → ∀ k, √t ≤ rad k → ∫⁻ s in Ioo ε t, ‖P.fx k s‖ₑ ≤ ENNReal.ofReal (rad k ^ (2 * d)))
    {t : ℝ} (ht : t ∈ Icc ε T) (H : ∀ t' ∈ Ico ε t, P.Hyp t') {k : ℕ} (hk : t ≤ rad k ^ 2) : P.Rk k t ≤ (4 * K₀ + 4) * rad k ^ (2 * d) := by
  have hr := rad_pos k
  have hε := P.ε_pos
  have hK0 : 0 ≤ K := by linarith
  have h0 := P.en_init hd1 hK₀ (ht.1.trans hk)
  have hp : rad k ^ (2 * d + κ) ≤ rad k ^ (2 * d) := Real.rpow_le_rpow_of_exponent_ge hr (rad_le_one k) (by linarith)
  have hp0 : 0 ≤ rad k ^ (2 * d) := Real.rpow_nonneg hr.le _
  have hsq : ∀ t', t' ≤ t → √t' ≤ rad k := fun t' h => by
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt (h.trans hk)
  rcases ht.1.eq_or_lt with h1 | h1
  · -- the initial time
    subst h1
    have h2 := P.N_small k ε ht hk fun s hs => by
      have : s = ε := le_antisymm hs.2 hs.1
      rw [this]
      have h3 : rad k ^ (2 * d) ≤ rad k := by
        calc rad k ^ (2 * d) ≤ rad k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr (rad_le_one k) (by linarith)
          _ = rad k := Real.rpow_one _
      have h4 : 4 * K₀ * rad k ^ (2 * d) ≤ 4 * K₀ * rad k := by gcongr
      nlinarith
    rw [Rk, intervalIntegral.integral_same]
    linarith
  · have h2 : ∫⁻ s in Ioo ε t, ‖P.fx k s‖ₑ ≤ ENNReal.ofReal (rad k ^ (2 * d)) := lint_left h1 _ fun t' ht' =>
      hfl t' ht'.1 (ht'.2.le.trans ht.2) (H t' ⟨ht'.1.le, ht'.2⟩) k (hsq t' ht'.2.le)
    have h3 := (abs_le.1 (abs_int_le ht.1 (P.fx k) hp0 h2)).2
    have h4 : P.N k t ≤ rad k ^ (2 * d + κ) := by
      have hc : Tendsto (P.N k) (𝓝[Ico ε t] t) (𝓝 (P.N k t)) :=
        ((P.N_cont k) t ht).mono_left (nhdsWithin_mono _ fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩)
      have hne : (𝓝[Ico ε t] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h1.ne]
        exact right_mem_Icc.2 h1.le
      refine le_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with t' ht'
      exact P.N_small k t' ⟨ht'.1, ht'.2.le.trans ht.2⟩ (ht'.2.le.trans hk) fun s hs => P.en_hyp hd hK0 (H t' ht') (ht'.2.le.trans hk) hs
    rw [Rk]
    linarith

theorem le_Rk {t : ℝ} (ht : t ∈ Icc ε T) {k : ℕ} (hk : t ≤ rad k ^ 2) : enW k (P.w t) + (∫ s in ε..t, diW k (P.g s)) ≤ P.Rk k t := by
  have h1 := P.energy k t ht
  have h2 := P.E_small k t ht hk
  rw [Rk]
  change _ ≤ _ + (∫ s in ε..t, P.fx k s) + _ + _ at h1
  linarith

theorem Rk_cont (k : ℕ) : ContinuousOn (P.Rk k) (Icc ε T) := by
  have h1 : ContinuousOn (fun t => ∫ s in ε..t, P.fx k s) (Icc ε T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (P.flux_int k) (left_mem_uIcc (a := ε) (b := T))
    rwa [uIcc_of_le P.ε_le] at this
  exact ((continuousOn_const.add h1).add (P.N_cont k)).add continuousOn_const

/-- **The continuity argument for one path.** -/
theorem hyp_all (hd : 1 / 2 < d) (hd1 : d < 1) (hκ : 0 < κ) (hK₀ : 0 ≤ K₀) (hK : 4 * K₀ + 5 = K)
    (hfl : ∀ t, ε < t → t ≤ T → P.Hyp t → ∀ k, √t ≤ rad k → ∫⁻ s in Ioo ε t, ‖P.fx k s‖ₑ ≤ ENNReal.ofReal (rad k ^ (2 * d))) : P.Hyp T := by
  have hp : ∀ k, 0 < rad k ^ (2 * d) := fun k => Real.rpow_pos_of_pos (rad_pos k) _
  -- the step at one time
  have step : ∀ t ∈ Icc ε T, (∀ t' ∈ Ico ε t, P.Hyp t') → P.Hyp t := fun t ht H s hs k hk => by
    rcases hs.2.eq_or_lt with h1 | h1
    · subst h1
      have h2 := P.improve hd hd1 hκ hK₀ hK hfl ht H hk
      have h3 := P.le_Rk ht hk
      have := hp k
      nlinarith
    · exact H s ⟨hs.1, h1⟩ s ⟨hs.1, le_rfl⟩ k hk
  have hcl : IsClosed ({t | P.Hyp t} ∩ Icc ε T) := by
    refine isSeqClosed_iff_isClosed.1 fun x t hx hxt => ?_
    have htI : t ∈ Icc ε T := isClosed_Icc.isSeqClosed (fun n => (hx n).2) hxt
    refine ⟨step t htI fun t' ht' => ?_, htI⟩
    obtain ⟨n, hn⟩ := (hxt.eventually_const_lt ht'.2).exists
    exact Hyp.mono (hx n).1 hn.le
  have h0 : ε ∈ {t | P.Hyp t} := step ε (left_mem_Icc.2 P.ε_le) fun t' ht' => absurd ht'.2 (not_lt.2 ht'.1)
  refine hcl.Icc_subset_of_forall_exists_gt h0 ?_ (right_mem_Icc.2 P.ε_le)
  rintro x ⟨hx, hxI⟩ y hy
  have hxT : x ∈ Icc ε T := Ico_subset_Icc_self hxI
  have hx0 : 0 < x := P.ε_pos.trans_le hxI.1
  have hev : ∀ᶠ s in 𝓝[Icc ε T] x, ∀ k ∈ {k | x ≤ rad k ^ 2}, P.Rk k s < K * rad k ^ (2 * d) := by
    refine (rad_small x hx0).eventually_all.2 fun k hk => ?_
    refine ((P.Rk_cont k) x hxT).eventually_lt_const ?_
    have h1 := P.improve hd hd1 hκ hK₀ hK hfl hxT (fun t' ht' => Hyp.mono hx ht'.2.le) hk
    have := hp k
    nlinarith
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t := min (x + δ / 2) (min y T) with ht
  have hxt : x < t := lt_min (by linarith) (lt_min hy hxI.2)
  have htT : t ≤ T := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, fun s hs k hk => ?_, hxt, (min_le_right _ _).trans (min_le_left _ _)⟩
  rcases le_or_gt s x with h3 | h3
  · exact hx s ⟨hs.1, h3⟩ k hk
  · have hsI : s ∈ Icc ε T := ⟨hs.1, hs.2.trans htT⟩
    have h4 : s ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h3)]
      have : s ≤ x + δ / 2 := hs.2.trans (min_le_left _ _)
      linarith
    have h5 := h2 ⟨h4, hsI⟩ k (h3.le.trans hk)
    exact (P.le_Rk hsI hk).trans h5.le

end Dev

/-- **The continuity argument.** -/
theorem boot {d d₁ κ C₂ K₀ B₁ : ℝ} {Vs : Set (ℝ → E3 → E3)} (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d < d₁) (hκ : 0 < κ) (hK₀ : 0 ≤ K₀)
    (hSM : ∀ C₁, SmallMass d d₁ κ C₁ Vs) : ∃ T₀ > (0 : ℝ), ∀ V ∈ Vs, ∀ (ε T : ℝ) (P : Dev d d₁ κ C₂ K₀ (4 * K₀ + 5) B₁ V ε T), T ≤ T₀ → P.Hyp T := by
  obtain ⟨T₀, hT₀, h⟩ := flux_small hd hd1 hdd (hSM (Dev.cst d C₂ K₀ (4 * K₀ + 5) B₁)) 1 one_pos
  refine ⟨T₀, hT₀, fun V hV ε T P hT => P.hyp_all hd hd1 hκ hK₀ rfl fun t h1 h2 H k hk => ?_⟩
  have := h V hV ε t (P.toC (by linarith) (by linarith) h2 h1 H) (h2.trans hT) k hk
  exact this.trans (ENNReal.ofReal_le_ofReal (one_mul _).le)

end NoFeller.Pth
