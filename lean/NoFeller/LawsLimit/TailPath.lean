-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.PathMain

@[expose] public section

/-!
# The mass at infinity along one path

`Δ(S)` is the limit of `∫₀ˢ |u_n - u|²`. The energy inequality with a weight that vanishes near the origin
bounds it by the integral of `Δ`, the noise and terms that vanish when the weight moves to infinity.
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {U : Ultrafilter ℕ} {ι : Type}

theorem timeInt_toReal {g : ℝ≥0 → ℝ} (h0 : ∀ r, 0 ≤ g r) (hm : Measurable g) (t : ℝ≥0) :
    timeInt t g = (timeLInt t fun r => ENNReal.ofReal (g r)).toReal := by
  have := timeInt_eq_toReal (Ω := Unit) (mΩ := ⊤) (f := fun r _ => g r) (fun r _ => h0 r)
    (hm.comp (@measurable_fst _ _ _ ⊤)) t ()
  exact this

theorem timeInt_sq {w : ℝ≥0 → D.H} (hw : Measurable w) (t : ℝ≥0) :
    timeInt t (fun r => ‖w r‖ ^ 2) = (timeLInt t fun r => ‖w r‖ₑ ^ 2).toReal := by
  rw [timeInt_toReal (fun r => sq_nonneg _) (hw.norm.pow_const 2)]
  simp only [ofReal_sq_norm]

theorem timeInt_mono {f g : ℝ≥0 → ℝ} {t : ℝ≥0} (hf : IntegrableOn (fun r : ℝ => f r.toNNReal) (Icc 0 t))
    (hg : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 t)) (h : ∀ r ≤ t, f r ≤ g r) : timeInt t f ≤ timeInt t g :=
  setIntegral_mono_on hf hg measurableSet_Icc fun r hr => h _ (toNN_le hr)

theorem integrable_cont {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 t) :=
  (hg.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc

theorem integrable_bdd {g : ℝ≥0 → ℝ} (hg : Measurable g) {t : ℝ≥0} {M : ℝ} (hM : ∀ r ≤ t, |g r| ≤ M) :
    IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc 0 t) := by
  refine Measure.integrableOn_of_bounded (M := M) (by simp) (hg.comp measurable_real_toNNReal).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Icc).mono fun r hr => hM _ (toNN_le hr)

variable {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H}

/-- **The defect.** -/
theorem exists_defect (hU : (U : Filter ℕ) ≤ atTop) (h : PRaw U un vn bn) (hu : WLim U un u) :
    ∃ Δ : ℝ≥0 → ℝ, Continuous Δ ∧ UnifTo U (fun n S => timeInt S fun r => ‖un n r - u r‖ ^ 2) Δ := by
  refine exists_unifTo ⟨0, Eventually.of_forall fun n => by simp [timeInt]⟩ fun T ε hε => ?_
  obtain ⟨M, hM⟩ := h.bdd T
  obtain ⟨M', hM', -⟩ := ubdd hU h hu T
  set K : ℝ≥0 := (M + M') ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hε' : 0 < ε.toNNReal := Real.toNNReal_pos.2 hε
  refine ⟨ε.toNNReal / K, by positivity, hM.mono fun n hn s t hst ht hts => ?_⟩
  have hm : Measurable fun r => un n r - u r := (h.mun n).sub hu.meas
  have hb : ∀ r ≤ T, ‖un n r - u r‖ₑ ^ 2 ≤ K := fun r hr => by
    calc _ ≤ ((M : ℝ≥0∞) + M') ^ 2 := by
          gcongr; exact enorm_sub_le.trans (add_le_add (hn.1 r hr) (hM' r hr))
      _ ≤ _ := by rw [hK]; push_cast; exact le_self_add
  have hfin : ∀ r ≤ T, timeLInt r (fun r => ‖un n r - u r‖ₑ ^ 2) ≤ K * r := fun r hr => by
    rw [← timeLInt_const]; exact timeLInt_mono_fun fun q hq => hb q (hq.trans hr)
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
  have hd : d ≤ ε.toNNReal / K := by simpa using hts
  rw [timeInt_sq hm, timeInt_sq hm, timeLInt_add s d (hm.enorm.pow_const 2)]
  have h1 : timeLInt d (fun r => ‖un n (s + r) - u (s + r)‖ₑ ^ 2) ≤ K * d := by
    rw [← timeLInt_const]
    exact timeLInt_mono_fun fun q hq => hb _ ((by gcongr : s + q ≤ s + d).trans ht)
  have h2 : timeLInt s (fun r => ‖un n r - u r‖ₑ ^ 2) ≠ ⊤ :=
    ((hfin s (hst.trans ht)).trans_lt (by finiteness)).ne
  have h3 : timeLInt d (fun r => ‖un n (s + r) - u (s + r)‖ₑ ^ 2) ≠ ⊤ := (h1.trans_lt (by finiteness)).ne
  rw [ENNReal.toReal_add h2 h3, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (by finiteness) h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have h4 : (K : ℝ≥0) * d ≤ ε.toNNReal := by
    calc K * d ≤ K * (ε.toNNReal / K) := by gcongr
      _ = _ := by field_simp
  have h5 : ((K * d : ℝ≥0) : ℝ) ≤ ε := by
    refine (NNReal.coe_le_coe.2 h4).trans ?_
    rw [Real.coe_toNNReal _ hε.le]
  exact_mod_cast h5

/-! ### The weighted mass -/

variable {χ : E3 → ℝ} {c : ℝ≥0}

theorem wsq_sub_le (hχ : Wt χ 1) (g k : D.L2) : wsq D χ (g - k) ≤ 2 * wsq D χ g + 2 * wsq D χ k := by
  rw [wsq, wsq, wsq, ← integral_const_mul, ← integral_const_mul, ← integral_add ((hχ.integrable g).const_mul 2)
    ((hχ.integrable k).const_mul 2)]
  refine integral_mono_ae (hχ.integrable _) (((hχ.integrable g).const_mul 2).add ((hχ.integrable k).const_mul 2)) ?_
  filter_upwards [Lp.coeFn_sub g k] with x hx
  rw [hx, Pi.sub_apply]
  have h1 : ‖g x - k x‖ ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖k x‖ ^ 2 := by
    have := norm_sub_le (g x) (k x)
    nlinarith [norm_nonneg (g x - k x), norm_nonneg (g x), norm_nonneg (k x), sq_nonneg (‖g x‖ - ‖k x‖)]
  nlinarith [hχ.nonneg x]

theorem continuous_wsq (hχ : Wt χ c) : Continuous fun v : D.H => wsq D χ v.1 := by
  have h : (fun v : D.H => wsq D χ v.1) = fun v => 2 * D.energyOn χ v := by
    funext v; rw [energyOn_eq]; ring
  rw [h]; exact hχ.continuous_energyOn.const_mul 2

/-- The mass is the mass near the origin and the weighted mass. -/
theorem sq_le_split (hχ : Wt χ 1) {R : ℝ} (hR : ∀ x : E3, R ≤ ‖x‖ → χ x = 1) (w : D.H) :
    ‖w‖ₑ ^ 2 ≤ bsq D R w.1 + ENNReal.ofReal (wsq D χ w.1) := by
  have h1 : ‖w‖ₑ ^ 2 = ∫⁻ x, ‖w.1 x‖ₑ ^ 2 ∂D.vol := Stp.enorm_sq_Lp w.1
  have hm : AEMeasurable (fun x => ‖w.1 x‖ₑ ^ 2) D.vol := (aesm w.1).enorm.pow_const 2
  rw [h1, wsq, ofReal_integral_eq_lintegral_ofReal (hχ.integrable w.1)
    (Eventually.of_forall fun x => mul_nonneg (hχ.nonneg x) (sq_nonneg _)), bsq,
    ← lintegral_indicator measurableSet_ball, ← lintegral_add_left' (hm.indicator measurableSet_ball)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.ball (0 : E3) R
  · rw [indicator_of_mem hx]; exact le_self_add
  · rw [indicator_of_notMem hx, hR x (by simpa using hx), one_mul, zero_add, ofReal_sq_norm]

variable [Countable ι]

/-- The Itô correction compared with the limit. -/
theorem gsum_compare (hχ : Wt χ 1) (F : Set ι) (g g' : lp (fun _ : ι => D.H) 2) :
    ‖gsum F χ g‖ₑ ≤ 2 * ENNReal.ofReal (gsum univ χ g') + ‖g - g'‖ₑ ^ 2 := by
  have hχ1 : Wt χ ((1 : ℝ≥0) : ℝ) := by simpa using hχ
  have hsum : ∀ g : lp (fun _ : ι => D.H) 2, ENNReal.ofReal (gsum univ χ g)
      = ∑' k, ENNReal.ofReal (D.energyOn χ (g k)) := fun g => by
    have h1 := gsum_summable hχ1 univ g
    rw [indicator_univ] at h1
    rw [gsum, indicator_univ, ENNReal.ofReal_tsum_of_nonneg (fun k => energyOn_nonneg hχ.nonneg _) h1]
  rw [enorm_eq_ofReal (gsum_nonneg hχ.nonneg F g)]
  refine (ENNReal.ofReal_le_ofReal (gsum_mono hχ1 F g)).trans ?_
  rw [hsum, hsum, lp_sq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have h2 : (g - g') k = g k - g' k := rfl
  rw [h2, two_mul_ofReal, ofReal_sq_norm, ← ENNReal.ofReal_add (mul_nonneg (by norm_num)
    (energyOn_nonneg hχ.nonneg _)) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [energyOn_eq, energyOn_eq]
  have h3 := wsq_sub_le hχ (g k - g' k).1 (-(g' k)).1
  have h4 : (g k - g' k).1 - (-(g' k)).1 = (g k).1 := by
    have : (g k - g' k) - (-(g' k)) = g k := by abel
    exact congrArg Subtype.val this
  have h5 : wsq D χ (-(g' k)).1 = wsq D χ (g' k).1 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (g' k).1] with x hx
    have hx' : (-(g' k)).1 x = -(g' k).1 x := hx
    rw [hx', norm_neg]
  have h6 := hχ.wsq_le (g k - g' k).1
  have h7 : ‖(g k - g' k).1‖ = ‖g k - g' k‖ := rfl
  rw [h4, h5] at h3
  rw [h7] at h6
  linarith

/-- **The inequality for the defect.** -/
theorem tail_ineq (hU : (U : Filter ℕ) ≤ atTop) (h : PRaw U un vn bn) (hu : WLim U un u) (Φ : Diffusion D ι)
    {L : ℝ≥0} (hL : ∀ v w : D.H, ‖Φ.G v - Φ.G w‖ₑ ≤ L * ‖v - w‖ₑ) {F : ℕ → Set ι} (hχ : Wt χ 1)
    {R : ℝ} (hR : ∀ x : E3, R ≤ ‖x‖ → χ x = 1) {pn : ℕ → ℝ≥0 → E3 → ℝ} {hn : ℕ → D.H} {h₀ : D.H}
    (hun0 : ∀ᶠ n in U, un n 0 = hn n) (hh : Tendsto hn atTop (𝓝 h₀)) {Nn : ℕ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ}
    (hN : UnifTo U Nn N) (hNc : Continuous N) (hN0 : N 0 = 0) {e : ℕ → ℝ≥0∞} (he : Tendsto e U (𝓝 0)) {T : ℝ≥0}
    {Ψ : ℝ≥0} (hΨ : ∀ᶠ n in U, timeLInt T (fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r)‖ₑ) ≤ Ψ)
    (hE : ∀ᶠ n in U, ∀ t ≤ T, EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n) 0 t)
    {Δ : ℝ≥0 → ℝ} (hΔc : Continuous Δ) (hΔ : UnifTo U (fun n S => timeInt S fun r => ‖un n r - u r‖ ^ 2) Δ) :
    ∀ S ≤ T, Δ S ≤ 2 * (timeLInt T fun r => ENNReal.ofReal (wsq D χ (u r).1)).toReal
      + 2 * T * (2 * D.energyOn χ h₀ + 2 * Ψ
        + 4 * (timeLInt T fun r => ENNReal.ofReal (gsum univ χ (Φ.G (u r)))).toReal)
      + 8 * L ^ 2 * timeInt S Δ + 4 * timeInt S N := by
  have hχ1 : Wt χ ((1 : ℝ≥0) : ℝ) := by simpa using hχ
  obtain ⟨M, hM⟩ := h.bdd T
  obtain ⟨M', hM', -⟩ := ubdd hU h hu T
  obtain ⟨B, hB⟩ := G_sq_le Φ
  set W : ℝ≥0∞ := timeLInt T fun r => ENNReal.ofReal (wsq D χ (u r).1) with hW
  set Gu : ℝ≥0∞ := timeLInt T fun r => ENNReal.ofReal (gsum univ χ (Φ.G (u r))) with hGu
  have hWt : W < ⊤ := by
    have h1 : W ≤ (M' : ℝ≥0∞) ^ 2 * T := by
      rw [← timeLInt_const]
      refine timeLInt_mono_fun fun r hr => ?_
      have h2 := hχ.wsq_le (u r).1
      rw [one_mul] at h2
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      have h3 : ENNReal.ofReal (‖(u r).1‖ ^ 2) = ‖u r‖ₑ ^ 2 := (ofReal_sq_norm (u r)).symm
      rw [h3]; exact pow_le_pow_left₀ zero_le' (hM' r hr) 2
    exact h1.trans_lt (by finiteness)
  have hGut : Gu < ⊤ := by
    have h1 : Gu ≤ (B * (1 + (M' : ℝ≥0∞) ^ 2)) * T := by
      rw [← timeLInt_const]
      refine timeLInt_mono_fun fun r hr => ?_
      rw [← enorm_eq_ofReal (gsum_nonneg hχ.nonneg _ _)]
      refine (gsum_le hχ1 _ _).trans ?_
      rw [ENNReal.coe_one, one_mul]
      refine (hB _).trans ?_
      gcongr; exact hM' r hr
    exact h1.trans_lt (by finiteness)
  set κ : ℝ := 2 * D.energyOn χ h₀ + 2 * Ψ + 4 * Gu.toReal with hκ
  have hcu : ∀ n, Measurable fun r => un n r - u r := fun n => (h.mun n).sub hu.meas
  -- the pointwise bound with the limits
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ t ≤ T, wsq D χ (un n t).1 ≤ κ + 4 * L ^ 2 * Δ t + 2 * N t + ε := by
    intro ε hε
    -- the quantities that converge
    have hEn : Tendsto (fun n => 2 * D.energyOn χ (hn n)) U (𝓝 (2 * D.energyOn χ h₀)) :=
      (((hχ.continuous_energyOn.tendsto _).comp hh).const_mul 2).mono_left hU
    have he' : Tendsto (fun n => 2 * (e n).toReal) U (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he).const_mul 2
    have hv' : Tendsto (fun n => 4 * (L : ℝ) ^ 2 * (timeLInt T fun r => ‖vn n r - un n r‖ₑ ^ 2).toReal) U (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.cv T)).const_mul (4 * (L : ℝ) ^ 2)
    have hN0' : Tendsto (fun n => 2 * Nn n 0) U (𝓝 0) := by
      have := (hN.tendsto 0).const_mul 2
      rwa [hN0, mul_zero] at this
    filter_upwards [hM, hΨ, hE, hun0, (tendsto_order.1 he).2 ⊤ (by simp), (tendsto_order.1 (h.cv T)).2 ⊤ (by simp),
      (tendsto_order.1 hEn).2 _ (lt_add_of_pos_right _ (by positivity : 0 < ε / 6)),
      (tendsto_order.1 he').2 (ε / 6) (by positivity), (tendsto_order.1 hv').2 (ε / 6) (by positivity),
      (tendsto_order.1 hN0').1 (-(ε / 6)) (by linarith), hN T (ε / 12) (by positivity),
      hΔ T (ε / (6 * (4 * L ^ 2 + 1))) (by positivity)]
      with n n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 t ht
    have m1 := (ENNReal.ofReal_le_iff_le_toReal n5.ne).1 (n3 t ht)
    have m2 : 0 ≤ timeIntFrom 0 t (fun r => D.dissipOn χ (un n r)) :=
      integral_nonneg fun r => Wt.dissipOn_nonneg hχ.nonneg _
    set d : ℝ≥0∞ := timeLInt t fun r => ‖un n r - u r‖ₑ ^ 2 with hd
    have hdt : d < ⊤ := by
      have : d ≤ ((M : ℝ≥0∞) + M') ^ 2 * t := by
        rw [← timeLInt_const]
        refine timeLInt_mono_fun fun r hr => ?_
        gcongr
        exact enorm_sub_le.trans (add_le_add (n1.1 r (hr.trans ht)) (hM' r (hr.trans ht)))
      exact this.trans_lt (by finiteness)
    set v' : ℝ≥0∞ := timeLInt T fun r => ‖vn n r - un n r‖ₑ ^ 2 with hv'd
    -- the time integral
    have m3 : timeIntFrom 0 t (fun r => D.fluxOn₂ χ (un n r) (bn n r) (pn n r)
        + ∑' k, (F n).indicator (fun k => D.energyOn χ (Φ.G (vn n r) k)) k)
        ≤ Ψ + (2 * Gu.toReal + L ^ 2 * (2 * v'.toReal + 2 * d.toReal)) := by
      have q1 : ‖timeIntFrom 0 t (fun r => D.fluxOn₂ χ (un n r) (bn n r) (pn n r)
          + ∑' k, (F n).indicator (fun k => D.energyOn χ (Φ.G (vn n r) k)) k)‖ₑ
          ≤ Ψ + (2 * Gu + (L : ℝ≥0∞) ^ 2 * (2 * v' + 2 * d)) := by
        refine (enorm_integral_le_lintegral_enorm _).trans ((setLInt_le_time (s := 0) (t := t)
          (fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r)
            + ∑' k, (F n).indicator (fun k => D.energyOn χ (Φ.G (vn n r) k)) k‖ₑ)).trans ?_)
        have mg1 : Measurable fun r => 2 * ENNReal.ofReal (gsum univ χ (Φ.G (u r))) :=
          (((measurable_gsum Φ univ hχ1).comp hu.meas).ennreal_ofReal).const_mul 2
        have mg2 : Measurable fun r => 2 * ‖vn n r - un n r‖ₑ ^ 2 :=
          ((((h.mvn n).sub (h.mun n)).enorm).pow_const 2).const_mul 2
        have mg3 : Measurable fun r => (L : ℝ≥0∞) ^ 2 * (2 * ‖vn n r - un n r‖ₑ ^ 2 + 2 * ‖un n r - u r‖ₑ ^ 2) :=
          (mg2.add (((hcu n).enorm.pow_const 2).const_mul 2)).const_mul _
        have mg : Measurable fun r => 2 * ENNReal.ofReal (gsum univ χ (Φ.G (u r)))
            + (L : ℝ≥0∞) ^ 2 * (2 * ‖vn n r - un n r‖ₑ ^ 2 + 2 * ‖un n r - u r‖ₑ ^ 2) := mg1.add mg3
        calc _ ≤ timeLInt t fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r)‖ₑ
              + (2 * ENNReal.ofReal (gsum univ χ (Φ.G (u r)))
                + (L : ℝ≥0∞) ^ 2 * (2 * ‖vn n r - un n r‖ₑ ^ 2 + 2 * ‖un n r - u r‖ₑ ^ 2)) := by
              refine timeLInt_mono_fun fun r _ => (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
              refine (gsum_compare hχ (F n) (Φ.G (vn n r)) (Φ.G (u r))).trans (add_le_add le_rfl ?_)
              calc ‖Φ.G (vn n r) - Φ.G (u r)‖ₑ ^ 2 ≤ (L * ‖vn n r - u r‖ₑ) ^ 2 := by gcongr; exact hL _ _
                _ = (L : ℝ≥0∞) ^ 2 * ‖vn n r - u r‖ₑ ^ 2 := by ring
                _ ≤ _ := by
                    gcongr
                    have := enorm_add_sq_le (vn n r - un n r) (un n r - u r)
                    rwa [sub_add_sub_cancel] at this
          _ = (timeLInt t fun r => ‖D.fluxOn₂ χ (un n r) (bn n r) (pn n r)‖ₑ)
              + (2 * (timeLInt t fun r => ENNReal.ofReal (gsum univ χ (Φ.G (u r))))
                + (L : ℝ≥0∞) ^ 2 * (2 * (timeLInt t fun r => ‖vn n r - un n r‖ₑ ^ 2) + 2 * d)) := by
              rw [timeLInt_add_fun' mg, timeLInt_add_fun mg1, timeLInt_const_mul (by norm_num),
                timeLInt_const_mul (by finiteness), timeLInt_add_fun mg2, timeLInt_const_mul (by norm_num),
                timeLInt_const_mul (by norm_num)]
          _ ≤ _ := by
              gcongr
              · exact (timeLInt_mono_time ht).trans n2
              · exact timeLInt_mono_time ht
              · exact timeLInt_mono_time ht
      have q2 := ENNReal.toReal_mono (by finiteness) q1
      rw [toReal_enorm] at q2
      refine (Real.le_norm_self _).trans (q2.trans (le_of_eq ?_))
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]
      simp
    have m4 : timeInt t (fun r => ‖un n r - u r‖ ^ 2) = d.toReal := timeInt_sq (hcu n) t
    have m5 := n12 t ht
    rw [m4] at m5
    have m6 := n11 t ht
    rw [n4] at m1
    have m7 : wsq D χ (un n t).1 = 2 * D.energyOn χ (un n t) := by rw [energyOn_eq]; ring
    have m8 : 4 * (L : ℝ) ^ 2 * d.toReal ≤ 4 * L ^ 2 * Δ t + ε / 6 := by
      have a1 : d.toReal ≤ Δ t + ε / (6 * (4 * L ^ 2 + 1)) := by linarith [(abs_le.1 m5).2]
      have a2 : 4 * (L : ℝ) ^ 2 * (ε / (6 * (4 * L ^ 2 + 1))) ≤ ε / 6 := by
        have a3 : 4 * (L : ℝ) ^ 2 * (ε / (6 * (4 * L ^ 2 + 1))) = ε / 6 * (4 * L ^ 2 / (4 * L ^ 2 + 1)) := by
          field_simp
        rw [a3]
        have a4 : 4 * (L : ℝ) ^ 2 / (4 * L ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        nlinarith
      nlinarith [sq_nonneg (L : ℝ)]
    have m9 := (abs_le.1 m6).2
    rw [m7, hκ]
    nlinarith
  -- integration in time
  intro S hS
  have hβ : Tendsto (fun n => (timeLInt T fun r => bsq D R (un n r - u r).1).toReal) U (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ultra_local hU h hu T R)
    rwa [ENNReal.toReal_zero] at this
  have hJ : Continuous fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t :=
    (continuous_const.add (hΔc.const_mul _)).add (hNc.const_mul 2)
  have hfinal : ∀ ε : ℝ, 0 < ε → Δ S ≤ 2 * W.toReal + 2 * timeInt S (fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t)
      + 2 * S * ε := by
    intro ε hε
    refine le_of_tendsto_of_tendsto (hΔ.tendsto S) (((hβ.add_const (2 * W.toReal
      + 2 * timeInt S (fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t) + 2 * S * ε))).trans (by rw [zero_add])) ?_
    filter_upwards [hM, key ε hε, (tendsto_order.1 (ultra_local hU h hu T R)).2 ⊤ (by simp)] with n n1 n2 n3
    have mw : Measurable fun r => wsq D χ (un n r).1 := (continuous_wsq hχ1).measurable.comp (h.mun n)
    have mwu : Measurable fun r => wsq D χ (u r).1 := (continuous_wsq hχ1).measurable.comp hu.meas
    have p1 : timeLInt S (fun r => ‖un n r - u r‖ₑ ^ 2) ≤ (timeLInt T fun r => bsq D R (un n r - u r).1)
        + (2 * (timeLInt S fun r => ENNReal.ofReal (wsq D χ (un n r).1)) + 2 * W) := by
      have mb : Measurable fun r => bsq D R (un n r - u r).1 :=
        ((continuous_bsq R).comp continuous_subtype_val).measurable.comp (hcu n)
      calc _ ≤ timeLInt S fun r => bsq D R (un n r - u r).1
            + (2 * ENNReal.ofReal (wsq D χ (un n r).1) + 2 * ENNReal.ofReal (wsq D χ (u r).1)) := by
            refine timeLInt_mono_fun fun r _ => (sq_le_split hχ hR _).trans (add_le_add le_rfl ?_)
            rw [two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add (mul_nonneg (by norm_num)
              (wsq_nonneg hχ.nonneg _)) (mul_nonneg (by norm_num) (wsq_nonneg hχ.nonneg _))]
            exact ENNReal.ofReal_le_ofReal (wsq_sub_le hχ (un n r).1 (u r).1)
        _ = (timeLInt S fun r => bsq D R (un n r - u r).1)
            + (2 * (timeLInt S fun r => ENNReal.ofReal (wsq D χ (un n r).1))
              + 2 * timeLInt S fun r => ENNReal.ofReal (wsq D χ (u r).1)) := by
            rw [timeLInt_add_fun mb, timeLInt_add_fun (mw.ennreal_ofReal.const_mul 2),
              timeLInt_const_mul (by norm_num), timeLInt_const_mul (by norm_num)]
        _ ≤ _ := by
            gcongr
            · exact timeLInt_mono_time hS
            · exact timeLInt_mono_time hS
    have hwb : ∀ r ≤ S, |wsq D χ (un n r).1| ≤ (M : ℝ) ^ 2 := fun r hr => by
      rw [abs_of_nonneg (wsq_nonneg hχ.nonneg _)]
      have h2 := hχ.wsq_le (un n r).1
      rw [one_mul] at h2
      have h3 : ‖(un n r).1‖ ≤ M := enorm_iff.1 (n1.1 r (hr.trans hS))
      exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) h3 2)
    have p2 : (timeLInt S fun r => ENNReal.ofReal (wsq D χ (un n r).1)).toReal
        ≤ timeInt S (fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t) + S * ε := by
      rw [← timeInt_toReal (fun r => wsq_nonneg hχ.nonneg _) mw]
      have h1 : timeInt S (fun t => (κ + 4 * L ^ 2 * Δ t + 2 * N t) + ε)
          = timeInt S (fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t) + S * ε := by
        rw [timeInt, timeInt, integral_add (integrable_cont hJ S) (integrable_const _)]
        simp
      rw [← h1]
      exact timeInt_mono (integrable_bdd mw hwb) (integrable_cont (hJ.add continuous_const) S)
        fun r hr => n2 r (hr.trans hS)
    have p3 : (timeLInt S fun r => ENNReal.ofReal (wsq D χ (un n r).1)) < ⊤ := by
      refine lt_of_le_of_lt (b := ENNReal.ofReal ((M : ℝ) ^ 2) * S) ?_ (by finiteness)
      rw [← timeLInt_const]
      exact timeLInt_mono_fun fun r hr => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hwb r hr))
    have p4 := ENNReal.toReal_mono (by finiteness) p1
    rw [ENNReal.toReal_add n3.ne (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← timeInt_sq (hcu n)] at p4
    simp only [ENNReal.toReal_ofNat] at p4
    linarith
  have h1 : Δ S ≤ 2 * W.toReal + 2 * timeInt S (fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h2 := hfinal (ε / (2 * S + 1)) (by positivity)
    have h3 : 2 * (S : ℝ) * (ε / (2 * S + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [S.coe_nonneg]
    linarith
  have h2 : timeInt S (fun t => κ + 4 * L ^ 2 * Δ t + 2 * N t) = S * κ + 4 * L ^ 2 * timeInt S Δ + 2 * timeInt S N := by
    have i1 : IntegrableOn (fun r : ℝ => κ + 4 * (L : ℝ) ^ 2 * Δ r.toNNReal) (Icc 0 S) :=
      integrable_cont (continuous_const.add (hΔc.const_mul _)) S
    have i2 : IntegrableOn (fun r : ℝ => 4 * (L : ℝ) ^ 2 * Δ r.toNNReal) (Icc 0 S) :=
      integrable_cont (hΔc.const_mul _) S
    have i3 : IntegrableOn (fun r : ℝ => 2 * N r.toNNReal) (Icc 0 S) := integrable_cont (hNc.const_mul 2) S
    rw [timeInt, integral_add i1 i3, integral_add (integrable_const _) i2, integral_const_mul, integral_const_mul]
    simp [timeInt]
  have hκ0 : 0 ≤ κ := by
    have := energyOn_nonneg (D := D) hχ.nonneg h₀
    have h3 := Ψ.coe_nonneg
    have h4 : 0 ≤ Gu.toReal := ENNReal.toReal_nonneg
    rw [hκ]; linarith
  rw [h2] at h1
  have h3 : (S : ℝ) * κ ≤ T * κ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hκ0
  linarith

end NoFeller.Lim
