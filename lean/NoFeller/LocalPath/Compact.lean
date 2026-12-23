-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.LimEq
import Mathlib

@[expose] public section

/-!
# The mass on small balls is small in the mean

The proof is by contradiction and compactness: a sequence of paths with too much mass has, after
rescaling, a limit that is not zero but satisfies the hypotheses of `limit_zero`.
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem rad_anti {k N : ℕ} (h : k ≤ N) : rad N ≤ rad k := by
  rw [rad, rad]
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by norm_num)

theorem k_lim_of_rad {k : ℕ → ℕ} (h : Tendsto (fun n => rad (k n)) atTop (𝓝 0)) : Tendsto k atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [h.eventually_lt_const (rad_pos N)] with n hn
  by_contra h1
  push Not at h1
  exact absurd (rad_anti h1.le) (not_le.2 hn)

/-- The mass in time, in rescaled variables. -/
theorem CPath.zR_time {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T) (k : ℕ) :
    ∫⁻ s in Ioo (ε / rad k ^ 2) (T / rad k ^ 2), mss 1 (P.zR (rad k) s)
      = ENNReal.ofReal (rad k ^ (-(2 * d + 2))) * ∫⁻ t in Ioo ε T, mss (rad k) (P.w t) := by
  have hr := rad_pos k
  have h1 : ∀ t, mss (rad k) (P.W t) = mss (rad k) (P.w t) := fun t => by
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx' : ‖x‖ ≤ 1 / 8 / 2 := (mem_ball_zero_iff.1 hx).le.trans ((rad_le k).trans (by norm_num))
    simp only [CPath.W]
    rw [cutR_one (by norm_num) hx', one_smul]
  simp only [P.zR_mss hr, mul_one, h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time_scale (pow_pos hr 2) ε T fun t => mss (rad k) (P.w t), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- A path with too much mass lives long in rescaled time. -/
theorem CPath.gap {d d₁ κ C₁ : ℝ} {V : ℝ → E3 → E3} {ε T : ℝ} (P : CPath d d₁ κ C₁ V ε T) {k : ℕ} (hk : √T ≤ rad k) {η : ℝ}
    (h : ENNReal.ofReal (η * rad k ^ (2 * d + 2)) < ∫⁻ t in Ioo ε T, mss (rad k) (P.w t)) : η * rad k ^ 2 < C₁ * (T - ε) := by
  have hr := rad_pos k
  have hC := P.C₁_pos
  have hr4 : rad k ≤ 1 / 4 := (rad_le k).trans (by norm_num)
  have h1 : ∫⁻ t in Ioo ε T, mss (rad k) (P.w t) ≤ ENNReal.ofReal (C₁ * rad k ^ (2 * d) * (T - ε)) := by
    calc ∫⁻ t in Ioo ε T, mss (rad k) (P.w t) ≤ ∫⁻ _t in Ioo ε T, ENNReal.ofReal (C₁ * rad k ^ (2 * d)) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht =>
            P.mass t (Ioo_subset_Icc_self ht) _ ((Real.sqrt_le_sqrt ht.2.le).trans hk) hr4
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  have hT : 0 < T - ε := sub_pos.2 P.ε_lt
  have h2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (h.trans_le h1)
  have h3 : rad k ^ (2 * d + 2) = rad k ^ (2 * d) * rad k ^ 2 := by
    rw [Real.rpow_add hr]
    norm_num
  have h4 : 0 < rad k ^ (2 * d) := Real.rpow_pos_of_pos hr _
  rw [h3] at h2
  have h5 : rad k ^ (2 * d) * (η * rad k ^ 2) < rad k ^ (2 * d) * (C₁ * (T - ε)) := by linarith
  exact lt_of_mul_lt_mul_left h5 h4.le

/-- If the limit is zero then the mass of the rescaled paths tends to zero. -/
theorem Ext.mass_zero {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} {X : PSeq d d₁ κ C₁ Vv} {σ0 S0 : ℝ} {z : ℝ → E3 → E3} (E : Ext X σ0 S0 z)
    (hd : 0 ≤ d) (hz : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo σ0 S0)), z s =ᵐ[volume] 0) :
    Tendsto (fun n => ∫⁻ s in Ioo (X.σ n) (X.S n), mss 1 (X.z n s)) atTop (𝓝 0) := by
  have h1 := E.strong_lint hd one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
  have hz' : ∀ᵐ s : ℝ, s ∈ Icc σ0 S0 → z s =ᵐ[volume] 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hz, measure_eq_zero_iff_ae_notMem.1 (measure_singleton σ0 : volume ({σ0} : Set ℝ) = 0),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton S0 : volume ({S0} : Set ℝ) = 0)] with s h2 h3 h4 hs
    exact h2 ⟨lt_of_le_of_ne hs.1 (Ne.symm h3), lt_of_le_of_ne hs.2 h4⟩
  have ht := X.times n
  calc ∫⁻ s in Ioo (X.σ n) (X.S n), mss 1 (X.z n s)
      ≤ ∫⁻ s in Ioo (X.σ n) (X.S n), ∫⁻ y in Metric.ball (0 : E3) 1,
          ‖(if s ∈ Icc (X.σ n) (X.S n) then X.z n s y else 0) - (if s ∈ Icc σ0 S0 then z s y else 0)‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hz', ae_restrict_mem measurableSet_Ioo] with s h2 h3
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        rw [show (∀ᵐ y : E3, ‖X.z n s y‖ₑ ^ 2 ≤ ‖(if s ∈ Icc (X.σ n) (X.S n) then X.z n s y else 0) - (if s ∈ Icc σ0 S0 then z s y else 0)‖ₑ ^ 2)
          ↔ ∀ᵐ y : E3, ‖X.z n s y‖ₑ ^ 2 ≤ ‖X.z n s y - (if s ∈ Icc σ0 S0 then z s y else 0)‖ₑ ^ 2 by
            simp only [ite_eq_left (Ioo_subset_Icc_self h3)]]
        by_cases h4 : s ∈ Icc σ0 S0
        · filter_upwards [h2 h4] with y hy
          rw [ite_eq_left h4, hy]
          simp
        · refine Eventually.of_forall fun y => ?_
          rw [ite_eq_right h4, sub_zero]
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo ht.1 ht.2.2)

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

theorem ust_cont (Q : Profile lam) (θ : ℝ) (s : ℝ) : Continuous (ust Q.U θ s) := by
  have h1 : Continuous fun y : E3 => (θ + Real.log s, (√s)⁻¹ • y) := by fun_prop
  have h2 : Continuous fun y : E3 => Function.uncurry Q.U (θ + Real.log s, (√s)⁻¹ • y) := Q.U_smooth.continuous.comp h1
  exact h2.const_smul (√s)⁻¹

/-- The rescaled backgrounds of a sequence with convergent phases converge. -/
theorem bconv_of_phase (h0 : 0 < lam) (hρ : 0 < ρ) (F : CutFamily Q D ρ) {d d₁ κ C₁ : ℝ} (X : PSeq d d₁ κ C₁ (Vs F)) {θ0 : ℝ}
    (hθ : Tendsto (fun n => toIcoMod Q.per_pos 0 (Real.log (X.r n ^ 2))) atTop (𝓝 θ0)) : BConv X (ust Q.U θ0) := by
  intro R κ₀ hκ₀ δ hδ
  obtain ⟨r₀, hr₀, h1⟩ := VR_conv h0 hρ F R hκ₀ (half_pos hδ)
  filter_upwards [X.r_lim.eventually_lt_const hr₀, ust_tendsto Q.U_smooth.continuous hκ₀ hθ R (half_pos hδ)] with n h2 h3 s hs y hy
  have h4 := h1 _ (X.V_mem n) _ (X.r_pos n) h2.le s hs y hy
  have h5 := h3 s hs y hy
  rw [ust_mod Q.per_pos Q.U_periodic] at h5
  calc ‖VR (X.V n) (X.r n) s y - ust Q.U θ0 s y‖
      = ‖(VR (X.V n) (X.r n) s y - ust Q.U (Real.log (X.r n ^ 2)) s y) + (ust Q.U (Real.log (X.r n ^ 2)) s y - ust Q.U θ0 s y)‖ := by congr 1; abel
    _ ≤ δ / 2 + δ / 2 := (norm_add_le _ _).trans (add_le_add h4 h5)
    _ = δ := by ring

/-- No sequence of paths with radii that tend to zero has too much mass. -/
theorem no_seq (h0 : 0 < lam) (hρ : 0 < ρ) (F : CutFamily Q D ρ) {a d₁ κ C₁ : ℝ} (ha0 : 0 < a) (ha : lam < a) (ha1 : 1 / 2 + 2 * a < 1)
    (hdd : 1 / 2 + 2 * a < d₁) (hκ : 0 < κ) (X : PSeq (1 / 2 + 2 * a) d₁ κ C₁ (Vs F)) {η : ℝ} (hη : 0 < η)
    (h : ∀ n, ENNReal.ofReal (η * rad (X.k n) ^ (2 * (1 / 2 + 2 * a) + 2)) < ∫⁻ t in Ioo (X.ε n) (X.T n), mss (rad (X.k n)) ((X.P n).w t)) :
    False := by
  have hd : 1 / 2 < 1 / 2 + 2 * a := by linarith
  have hC := (X.P 0).C₁_pos
  -- convergent times and phases
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 Q.per) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨σ0, S0, θ0⟩, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun n => (X.σ n, X.S n, toIcoMod Q.per_pos 0 (Real.log (X.r n ^ 2)))) fun n => by
    have ht := X.times n
    have hm := toIcoMod_mem_Ico Q.per_pos 0 (Real.log (X.r n ^ 2))
    rw [zero_add] at hm
    exact ⟨⟨ht.1, ht.2.1.trans ht.2.2⟩, ⟨ht.1.trans ht.2.1, ht.2.2⟩, Ico_subset_Icc_self hm⟩
  have l1 : Tendsto (X.comp φ hφ).σ atTop (𝓝 σ0) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (X.comp φ hφ).S atTop (𝓝 S0) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have l3 : Tendsto (fun n => toIcoMod Q.per_pos 0 (Real.log ((X.comp φ hφ).r n ^ 2))) atTop (𝓝 θ0) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  obtain ⟨sub, hsub, z, e1, e2, e3, e4⟩ := (X.comp φ hφ).extract hd ha1 hdd.le hκ l1 l2
  set Y := (X.comp φ hφ).comp sub hsub with hY
  have E : Ext Y σ0 S0 z := ⟨l1.comp hsub.tendsto_atTop, l2.comp hsub.tendsto_atTop, e1, e2, fun η hη => (e3 η hη).1, fun η hη => (e3 η hη).2, e4⟩
  have hB : BConv Y (ust Q.U θ0) := bconv_of_phase h0 hρ F Y (l3.comp hsub.tendsto_atTop)
  have hY1 : ∀ n, ENNReal.ofReal (η * rad (Y.k n) ^ (2 * (1 / 2 + 2 * a) + 2)) < ∫⁻ t in Ioo (Y.ε n) (Y.T n), mss (rad (Y.k n)) ((Y.P n).w t) :=
    fun n => h (φ (sub n))
  -- the limit interval is not trivial
  have hgap : ∀ n, η / C₁ ≤ Y.S n - Y.σ n := fun n => by
    have h1 := (Y.P n).gap (Y.T_le n) (hY1 n)
    have h2 : 0 < Y.r n ^ 2 := pow_pos (Y.r_pos n) 2
    rw [PSeq.S, PSeq.σ, ← sub_div, div_le_div_iff₀ hC h2]
    rw [PSeq.r]
    linarith
  have hlt : σ0 < S0 := by
    have h1 := ge_of_tendsto' (E.S_lim.sub E.σ_lim) hgap
    have h2 : 0 < η / C₁ := by positivity
    linarith
  have hL := E.limD hd ha1 hdd hκ hB (measurable_ust Q.U_smooth.continuous θ0) (fun s _ => ust_cont Q θ0 s) hlt
  have h1 := E.mass_zero (by linarith) (limit_zero Q ha0 ha ha1 hL)
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal η by simpa using hη)).exists
  refine absurd hn (not_lt.2 ?_)
  have h2 := (Y.P n).zR_time (Y.k n)
  change _ ≤ ∫⁻ s in Ioo (Y.ε n / rad (Y.k n) ^ 2) (Y.T n / rad (Y.k n) ^ 2), mss 1 ((Y.P n).zR (rad (Y.k n)) s)
  rw [h2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (hY1 n).le _)
  have hr := rad_pos (Y.k n)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : rad (Y.k n) ^ (-(2 * (1 / 2 + 2 * a) + 2)) * rad (Y.k n) ^ (2 * (1 / 2 + 2 * a) + 2) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc η = η * (rad (Y.k n) ^ (-(2 * (1 / 2 + 2 * a) + 2)) * rad (Y.k n) ^ (2 * (1 / 2 + 2 * a) + 2)) := by rw [h3, mul_one]
    _ = _ := by ring

/-- **The mass on small balls is small in the mean.** -/
theorem smallMass (h0 : 0 < lam) (hρ : 0 < ρ) (F : CutFamily Q D ρ) {a d₁ κ : ℝ} (ha0 : 0 < a) (ha : lam < a) (ha1 : 1 / 2 + 2 * a < 1)
    (hdd : 1 / 2 + 2 * a < d₁) (hκ : 0 < κ) (C₁ : ℝ) : SmallMass (1 / 2 + 2 * a) d₁ κ C₁ (Vs F) := by
  intro η hη
  by_contra hcon
  push Not at hcon
  choose V hV ε T P hT k hk hm using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hC := (P 0).C₁_pos
  have h1 : ∀ n, rad (k n) ^ 2 ≤ C₁ / η * (1 / ((n : ℝ) + 1)) := fun n => by
    have h2 := (P n).gap (hk n) (hm n)
    have h3 := (P n).ε_pos
    have h4 := hT n
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    nlinarith
  have h2 : Tendsto (fun n => rad (k n) ^ 2) atTop (𝓝 0) := by
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C₁ / η)
    rw [mul_zero] at h3
    exact squeeze_zero (fun n => by positivity) h1 h3
  have h3 : Tendsto (fun n => rad (k n)) atTop (𝓝 0) := by
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun n => Real.sqrt_sq (rad_pos _).le
  exact no_seq h0 hρ F ha0 ha ha1 hdd hκ ⟨V, ε, T, P, k, hV, hk, k_lim_of_rad h3⟩ hη hm

end NoFeller.Pth
