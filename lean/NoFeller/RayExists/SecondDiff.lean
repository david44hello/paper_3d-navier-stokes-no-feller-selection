-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Chart

@[expose] public section

/-!
# Bounded second differences give a Lipschitz derivative
-/

namespace NoFeller.Ray

open Set Filter
open scoped Topology

variable {VV : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-- The difference quotient. -/
noncomputable def dq (gg : ℝ → VV) (hh xx : ℝ) : VV := hh⁻¹ • (gg (xx + hh) - gg xx)

section
variable {gg : ℝ → VV} {al be CC : ℝ}

theorem dq_shift (h2 : ∀ x ∈ Ioo al be, ∀ h k, 0 < h → 0 < k → x + h + k < be →
      ‖gg (x + h + k) - gg (x + h) - gg (x + k) + gg x‖ ≤ CC * h * k)
    {xx hh kk : ℝ} (hx : xx ∈ Ioo al be) (h0 : 0 < hh) (k0 : 0 < kk) (hb : xx + hh + kk < be) :
    ‖dq gg hh (xx + kk) - dq gg hh xx‖ ≤ CC * kk := by
  have e : dq gg hh (xx + kk) - dq gg hh xx
      = hh⁻¹ • (gg (xx + hh + kk) - gg (xx + hh) - gg (xx + kk) + gg xx) := by
    rw [dq, dq, ← smul_sub]; congr 1
    rw [show xx + kk + hh = xx + hh + kk by ring]; abel
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
  refine (h2 xx hx hh kk h0 k0 hb).trans (le_of_eq (by ring))

theorem dq_mul_sub (h2 : ∀ x ∈ Ioo al be, ∀ h k, 0 < h → 0 < k → x + h + k < be →
      ‖gg (x + h + k) - gg (x + h) - gg (x + k) + gg x‖ ≤ CC * h * k) (hC : 0 ≤ CC)
    {xx cc : ℝ} (hx : xx ∈ Ioo al be) (c0 : 0 < cc) (nn : ℕ) (hn : 0 < nn)
    (hb : xx + nn * cc < be) :
    ‖dq gg (nn * cc) xx - dq gg cc xx‖ ≤ CC * (nn * cc) := by
  have hn' : (0 : ℝ) < nn := by exact_mod_cast hn
  have tel : ∑ i ∈ Finset.range nn, (gg (xx + (i + 1 : ℕ) * cc) - gg (xx + (i : ℕ) * cc))
      = gg (xx + nn * cc) - gg xx := by
    rw [Finset.sum_range_sub (fun i : ℕ => gg (xx + (i : ℝ) * cc))]; simp
  have e : dq gg (nn * cc) xx - dq gg cc xx
      = (nn : ℝ)⁻¹ • ∑ i ∈ Finset.range nn, (dq gg cc (xx + (i : ℕ) * cc) - dq gg cc xx) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    congr 1
    · rw [dq, ← tel]
      simp only [dq, ← Finset.smul_sum]
      rw [smul_smul, mul_inv]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [show xx + ((i : ℝ) + 1) * cc = xx + i * cc + cc by ring]
    · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hn'.le, inv_mul_le_iff₀ hn']
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range nn, ‖dq gg cc (xx + (i : ℕ) * cc) - dq gg cc xx‖
      ≤ CC * (nn * cc) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ nn := by exact_mod_cast Finset.mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp; positivity
    · have hi1 : (0 : ℝ) < i := by exact_mod_cast hi0
      refine (dq_shift h2 hx c0 (by positivity) (by nlinarith)).trans ?_
      have hile : (i : ℝ) ≤ nn := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hile c0.le) hC
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem dq_sub_le (hc : ContinuousOn gg (Ioo al be))
    (h2 : ∀ x ∈ Ioo al be, ∀ h k, 0 < h → 0 < k → x + h + k < be →
      ‖gg (x + h + k) - gg (x + h) - gg (x + k) + gg x‖ ≤ CC * h * k) (hC : 0 ≤ CC)
    {xx hh kk : ℝ} (hx : xx ∈ Ioo al be) (h0 : 0 < hh) (k0 : 0 < kk) (hb : xx + hh < be)
    (kb : xx + kk < be) : ‖dq gg hh xx - dq gg kk xx‖ ≤ CC * (hh + kk) := by
  let mm : ℕ → ℕ := fun nn => ⌊kk / hh * nn⌋₊
  let kn : ℕ → ℝ := fun nn => mm nn * (hh / nn)
  have lim : Tendsto kn atTop (𝓝 kk) := by
    have t := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := kk / hh) (by positivity)).comp
      tendsto_natCast_atTop_atTop
    have t2 := t.mul_const hh
    rw [div_mul_cancel₀ _ h0.ne'] at t2
    refine t2.congr fun nn => ?_
    simp only [Function.comp, kn, mm]; ring
  have cont : Tendsto (fun nn => dq gg (kn nn) xx) atTop (𝓝 (dq gg kk xx)) := by
    have c1 : ContinuousAt gg (xx + kk) :=
      hc.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], kb⟩)
    have t1 : Tendsto (fun nn => gg (xx + kn nn)) atTop (𝓝 (gg (xx + kk))) :=
      c1.tendsto.comp (tendsto_const_nhds.add lim)
    exact (lim.inv₀ k0.ne').smul (t1.sub tendsto_const_nhds)
  have bd : ∀ᶠ nn : ℕ in atTop, ‖dq gg hh xx - dq gg (kn nn) xx‖ ≤ CC * (hh + kn nn) := by
    have pos : ∀ᶠ nn : ℕ in atTop, 0 < kn nn := lim.eventually (lt_mem_nhds k0)
    filter_upwards [pos, eventually_gt_atTop 0] with nn hp hn
    have hn' : (0 : ℝ) < nn := by exact_mod_cast hn
    have c0 : 0 < hh / nn := by positivity
    have m0 : 0 < mm nn := by
      by_contra h
      have : mm nn = 0 := by omega
      simp [kn, this] at hp
    have kle : kn nn ≤ kk := by
      have : (mm nn : ℝ) ≤ kk / hh * nn := Nat.floor_le (by positivity)
      calc kn nn ≤ kk / hh * nn * (hh / nn) := by simp only [kn]; gcongr
        _ = kk := by field_simp
    have a1 := dq_mul_sub h2 hC hx c0 nn hn (by rw [mul_div_cancel₀ _ hn'.ne']; exact hb)
    have a2 := dq_mul_sub h2 hC hx c0 (mm nn) m0 (by change xx + kn nn < be; linarith)
    rw [mul_div_cancel₀ _ hn'.ne'] at a1
    calc ‖dq gg hh xx - dq gg (kn nn) xx‖
        = ‖(dq gg hh xx - dq gg (hh / nn) xx) - (dq gg (kn nn) xx - dq gg (hh / nn) xx)‖ := by
          congr 1; abel
      _ ≤ CC * hh + CC * kn nn := (norm_sub_le _ _).trans (add_le_add a1 a2)
      _ = _ := by ring
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub cont).norm
    (tendsto_const_nhds.mul (tendsto_const_nhds.add lim)) bd

/-- Bounded second differences give a derivative, with a rate for the difference quotients. -/
theorem hasDerivAt_of_second_diff [CompleteSpace VV] (hc : ContinuousOn gg (Ioo al be))
    (h2 : ∀ x ∈ Ioo al be, ∀ h k, 0 < h → 0 < k → x + h + k < be →
      ‖gg (x + h + k) - gg (x + h) - gg (x + k) + gg x‖ ≤ CC * h * k) (hC : 0 ≤ CC)
    {xx : ℝ} (hx : xx ∈ Ioo al be) : ∃ LL : VV, HasDerivAt gg LL xx ∧
      ∀ hh, 0 < hh → xx + hh < be → ‖dq gg hh xx - LL‖ ≤ CC * hh := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ xx + h < be := by
    refine (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds ?_)
    have : Tendsto (fun h : ℝ => xx + h) (𝓝 0) (𝓝 (xx + 0)) := (continuous_const_add xx).tendsto 0
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds hx.2)
  have cau : Cauchy (map (fun h => dq gg h xx) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map _, fun rr hr => ?_⟩
    have s2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < rr / (2 * (CC + 1)) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    refine ⟨_, image_mem_map (small.and s2), ?_⟩
    rintro _ ⟨h, ⟨⟨h0, hb⟩, hs⟩, rfl⟩ _ ⟨k, ⟨⟨k0, kb⟩, ks⟩, rfl⟩
    rw [dist_eq_norm]
    refine (dq_sub_le hc h2 hC hx h0 k0 hb kb).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hs ks
    nlinarith
  obtain ⟨LL, hL⟩ := CompleteSpace.complete cau
  have hL' : Tendsto (fun h => dq gg h xx) (𝓝[>] (0 : ℝ)) (𝓝 LL) := hL
  have rate : ∀ hh, 0 < hh → xx + hh < be → ‖dq gg hh xx - LL‖ ≤ CC * hh := by
    intro hh h0 hb
    have t1 : Tendsto (fun k => ‖dq gg hh xx - dq gg k xx‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖dq gg hh xx - LL‖) :=
      (tendsto_const_nhds.sub hL').norm
    have t2 : Tendsto (fun k : ℝ => CC * (hh + k)) (𝓝[>] (0 : ℝ)) (𝓝 (CC * (hh + 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).mono_left nhdsWithin_le_nhds
    rw [add_zero] at t2
    exact le_of_tendsto_of_tendsto t1 t2
      (small.mono fun k hk => dq_sub_le hc h2 hC hx h0 hk.1 hb hk.2)
  refine ⟨LL, ?_, rate⟩
  -- the quadratic remainder
  have quad : ∀ᶠ y in 𝓝 xx, ‖gg y - gg xx - (y - xx) • LL‖ ≤ 2 * CC * ‖(y - xx) ^ 2‖ := by
    have o1 : ∀ᶠ y in 𝓝 xx, y ∈ Ioo al be := isOpen_Ioo.mem_nhds hx
    have o2 : ∀ᶠ y in 𝓝 xx, 2 * xx - y ∈ Ioo al be := by
      have : Tendsto (fun y : ℝ => 2 * xx - y) (𝓝 xx) (𝓝 (2 * xx - xx)) :=
        (continuous_const.sub continuous_id).tendsto xx
      rw [show 2 * xx - xx = xx by ring] at this
      exact this.eventually (isOpen_Ioo.mem_nhds hx)
    filter_upwards [o1, o2] with y hy hy'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases lt_trichotomy y xx with h | h | h
    · -- to the left
      set hh := xx - y with hhd
      have h0 : 0 < hh := by linarith
      have b1 := dq_shift h2 hy h0 h0 (by have := hy'.2; linarith)
      have b2 := rate hh h0 (by have := hy'.2; linarith)
      rw [show y + hh = xx by ring] at b1
      have e : gg y - gg xx - (y - xx) • LL
          = -hh • ((dq gg hh y - dq gg hh xx) + (dq gg hh xx - LL)) := by
        have e1 : hh • dq gg hh y = gg xx - gg y := by
          rw [dq, smul_inv_smul₀ h0.ne', show y + hh = xx by ring]
        have e2 : (dq gg hh y - dq gg hh xx) + (dq gg hh xx - LL) = dq gg hh y - LL := by abel
        rw [e2, neg_smul, smul_sub, e1, show y - xx = -hh by ring, neg_smul]; abel
      rw [e, norm_smul, norm_neg, Real.norm_of_nonneg h0.le]
      have b3 : ‖dq gg hh y - dq gg hh xx‖ ≤ CC * hh := by rw [norm_sub_rev]; exact b1
      calc hh * ‖(dq gg hh y - dq gg hh xx) + (dq gg hh xx - LL)‖
          ≤ hh * (CC * hh + CC * hh) := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add b3 b2)
        _ = _ := by rw [show y - xx = -hh by ring]; ring
    · simp [h]
    · set hh := y - xx with hhd
      have h0 : 0 < hh := by linarith
      have b2 := rate hh h0 (by have := hy.2; linarith)
      have e : gg y - gg xx - hh • LL = hh • (dq gg hh xx - LL) := by
        rw [smul_sub, dq, smul_inv_smul₀ h0.ne', show xx + hh = y by ring]
      rw [e, norm_smul, Real.norm_of_nonneg h0.le]
      calc hh * ‖dq gg hh xx - LL‖ ≤ hh * (CC * hh) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hC (sq_nonneg hh)]
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound _ quad).trans_isLittleO ?_
  exact (Asymptotics.isLittleO_pow_sub_sub xx (m := 2) (by norm_num)).congr_left fun x => by
    rw [Real.norm_eq_abs, sq_abs]

end

/-- A continuous function with bounded first and second differences is differentiable, with a quadratic
remainder. -/
theorem hasFDerivAt_of_second_diff [CompleteSpace VV] {EE : Type*} [NormedAddCommGroup EE]
    [NormedSpace ℝ EE] {ff : EE → VV} {CC C1 : ℝ} (hC : 0 ≤ CC) (hc : Continuous ff)
    (h1 : ∀ x y, ‖ff (x + y) - ff x‖ ≤ C1 * ‖y‖)
    (h2 : ∀ x y z, ‖ff (x + z + y) - ff (x + z) - (ff (x + y) - ff x)‖ ≤ CC * (‖y‖ * ‖z‖)) (xx : EE) :
    ∃ DD : EE →L[ℝ] VV, HasFDerivAt ff DD xx ∧ (∀ y, ‖DD y‖ ≤ C1 * ‖y‖) ∧
      ∀ y, ‖ff (xx + y) - ff xx - DD y‖ ≤ CC * ‖y‖ ^ 2 := by
  have line : ∀ y : EE, ∃ LL : VV, HasDerivAt (fun t : ℝ => ff (xx + t • y)) LL 0 ∧
      ∀ hh : ℝ, 0 < hh → 0 + hh < 2 →
        ‖dq (fun t : ℝ => ff (xx + t • y)) hh 0 - LL‖ ≤ CC * ‖y‖ ^ 2 * hh := by
    intro y
    refine hasDerivAt_of_second_diff (al := -1) (be := 2)
      (hc.comp (by fun_prop)).continuousOn ?_ (by positivity) (by norm_num)
    intro t _ h k h0 k0 _
    have := h2 (xx + t • y) (h • y) (k • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg k0.le] at this
    calc ‖ff (xx + (t + h + k) • y) - ff (xx + (t + h) • y) - ff (xx + (t + k) • y) + ff (xx + t • y)‖
        = ‖ff (xx + t • y + k • y + h • y) - ff (xx + t • y + k • y)
            - (ff (xx + t • y + h • y) - ff (xx + t • y))‖ := by
          have e1 : xx + (t + h + k) • y = xx + t • y + k • y + h • y := by module
          have e2 : xx + (t + h) • y = xx + t • y + h • y := by module
          have e3 : xx + (t + k) • y = xx + t • y + k • y := by module
          rw [e1, e2, e3]; congr 1; abel
      _ ≤ CC * (h * ‖y‖ * (k * ‖y‖)) := this
      _ = _ := by ring
  choose LL hLd hLr using line
  have lim : ∀ y, Tendsto (fun h : ℝ => h⁻¹ • (ff (xx + h • y) - ff xx)) (𝓝[>] 0) (𝓝 (LL y)) := by
    intro y
    have := (hLd y).tendsto_slope_zero_right
    simpa using this
  have bd : ∀ y, ‖LL y‖ ≤ C1 * ‖y‖ := by
    intro y
    refine le_of_tendsto (lim y).norm ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h0 : 0 < h := hh
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
    refine (h1 _ _).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg h0.le]; ring
  have add : ∀ y z, LL (y + z) = LL y + LL z := by
    intro y z
    have t1 := ((lim (y + z)).sub (lim z)).sub (lim y)
    have t2 : Tendsto (fun h : ℝ => CC * (‖y‖ * ‖z‖) * h) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => CC * (‖y‖ * ‖z‖) * h) (𝓝 0) (𝓝 (CC * (‖y‖ * ‖z‖) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t3 : ‖LL (y + z) - LL z - LL y‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto t1.norm t2 ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have h0 : 0 < h := hh
      have := h2 xx (h • y) (h • z)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le] at this
      have e : h⁻¹ • (ff (xx + h • (y + z)) - ff xx) - h⁻¹ • (ff (xx + h • z) - ff xx)
          - h⁻¹ • (ff (xx + h • y) - ff xx)
          = h⁻¹ • (ff (xx + h • z + h • y) - ff (xx + h • z) - (ff (xx + h • y) - ff xx)) := by
        rw [show xx + h • (y + z) = xx + h • z + h • y by module]
        module
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
      exact this.trans (le_of_eq (by ring))
    have := norm_le_zero_iff.1 t3
    rw [sub_sub, sub_eq_zero] at this
    rw [this, add_comm]
  let F0 : EE →+ VV := AddMonoidHom.mk' LL add
  have hF : Continuous F0 := AddMonoidHomClass.continuous_of_bound F0 C1 bd
  refine ⟨F0.toRealLinearMap hF, ?_, bd, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : EE => ‖y‖ ^ 2) ?_
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound CC (Eventually.of_forall fun y => ?_)
    have := hLr y 1 one_pos (by norm_num)
    simp only [dq, inv_one, one_smul, zero_add, zero_smul, add_zero, mul_one] at this
    rw [Real.norm_of_nonneg (by positivity)]
    exact this
  · intro y
    have := hLr y 1 one_pos (by norm_num)
    simp only [dq, inv_one, one_smul, zero_add, zero_smul, add_zero, mul_one] at this
    exact this

end NoFeller.Ray
