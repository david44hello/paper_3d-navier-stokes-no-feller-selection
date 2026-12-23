-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Tail

@[expose] public section

/-!
# Strong convergence of the velocities in space-time, almost surely on the Loeb space
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth NoFeller.Loeb
open scoped ENNReal NNReal Topology

variable {ι : Type} {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}
  {ℱn : ∀ n, Filtration ℝ≥0 (mn n)} {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {F : ℕ → Set ι}

/-- The means of weighted quantities that tend to zero with the weight. -/
theorem mean_tendsto {D : Dom} [IsProbabilityMeasure P] {u : ℝ≥0 → Om Ωn → D.H}
    (hum : Measurable (Function.uncurry u)) {a : ℕ → D.H → ℝ} (ham : ∀ m, Measurable (a m))
    (hal : ∀ v, Tendsto (fun m => a m v) atTop (𝓝 0)) {B : ℝ≥0}
    (hab : ∀ m v, ENNReal.ofReal (a m v) ≤ B * (1 + ‖v‖ₑ ^ 2)) {T : ℝ≥0} {Y : Om Ωn → ℝ≥0∞} (hYm : Measurable Y)
    (hY : ∫⁻ ω, Y ω ^ 2 ∂P < ⊤) (huY : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖u t ω‖ₑ ≤ Y ω) :
    (∀ m, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (a m (u r ω))) ∂P < ⊤) ∧
    Tendsto (fun m => ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (a m (u r ω))) ∂P) atTop (𝓝 0) := by
  have hjm : ∀ m, Measurable fun ω => timeLInt T fun r => ENNReal.ofReal (a m (u r ω)) := fun m =>
    (measurable_timeLInt_joint (f := fun r ω => ENNReal.ofReal (a m (u r ω))) ((ham m).comp hum).ennreal_ofReal).comp
      (measurable_const.prodMk measurable_id)
  have hbd : ∀ m, ∀ᵐ ω ∂P, timeLInt T (fun r => ENNReal.ofReal (a m (u r ω))) ≤ B * (1 + Y ω ^ 2) * T := fun m => by
    filter_upwards [huY] with ω hω
    rw [← timeLInt_const]
    refine timeLInt_mono_fun fun r hr => (hab m _).trans ?_
    gcongr; exact hω r hr
  have hbf : ∫⁻ ω, B * (1 + Y ω ^ 2) * T ∂P < ⊤ := by
    rw [lintegral_mul_const' _ _ (by simp), lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨by simp, hY⟩)) (by simp)
  refine ⟨fun m => (lintegral_mono_ae (hbd m)).trans_lt hbf, ?_⟩
  have h0 : ∫⁻ _ : Om Ωn, (0 : ℝ≥0∞) ∂P = 0 := by simp
  rw [← h0]
  refine tendsto_lintegral_of_dominated_convergence _ hjm hbd hbf.ne ?_
  have hYfin : ∀ᵐ ω ∂P, Y ω ^ 2 < ⊤ := ae_lt_top (hYm.pow_const 2) hY.ne
  filter_upwards [huY, hYfin] with ω h1 h2
  have h3 : ∫⁻ _ in Icc (0 : ℝ) T, (0 : ℝ≥0∞) = 0 := by simp
  rw [← h3]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => B * (1 + Y ω ^ 2)) (fun m => ?_) (fun m => ?_) ?_ ?_
  · exact (((ham m).comp ((hum.comp (measurable_id.prodMk measurable_const)).comp
      measurable_real_toNNReal)).ennreal_ofReal).aemeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun r hr => (hab m _).trans ?_
    exact mul_le_mul_right (add_le_add le_rfl (pow_le_pow_left₀ zero_le' (h1 _ (toNN_le hr)) 2)) _
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨by simp, h2⟩)) (by simp)).ne
  · refine Eventually.of_forall fun r => ?_
    have := ENNReal.tendsto_ofReal (hal (u r.toNNReal ω))
    rwa [ENNReal.ofReal_zero] at this

section Space

variable {Φ : Diffusion .space ι} {h : Dom.space.H} {hn : ℕ → Dom.space.H}
  {un vn bn : ∀ n, ℝ≥0 → Ωn n → Dom.space.H} {pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ} [Countable ι]

/-- **On `ℝ³` the velocities converge strongly on `[0, T]`.** -/
theorem ASeq.ae_strong_space (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P)
    {u : ℝ≥0 → Om Ωn → Dom.space.H} (hup : IsProgressive (L.fil ℱn) u)
    (hu : ∀ᵐ ω ∂P, WLim U (fun n t => un n t (ω n)) fun t => u t ω) (T : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => timeLInt (T : ℝ≥0) fun r => ‖un n r (ω n) - u r ω‖ₑ ^ 2) U (𝓝 0) := by
  have hP := L.prob
  have hPc := L.complete
  have hum : Measurable (Function.uncurry u) := prog_measurable hup
  obtain ⟨Y, hYm, hY4, hY⟩ := A.exists_max L T
  obtain ⟨Z, hZm, hZ1, hZ⟩ := A.exists_flux L T
  obtain ⟨L₀, hL₀⟩ := G_sub_le Φ
  obtain ⟨B, hB⟩ := G_sq_le Φ
  obtain ⟨K, hK⟩ := chiT_wd
  have hY2 : ∫⁻ ω, Y ω ^ 2 ∂P < ⊤ := (lintegral_sq_le_of_four le_rfl).trans_lt (ENNReal.add_lt_top.2 ⟨by simp, hY4⟩)
  have hYf : ∀ᵐ ω ∂P, Y ω < ⊤ := by
    filter_upwards [ae_lt_top (hYm.pow_const 2) hY2.ne] with ω h1
    exact (ENNReal.pow_lt_top_iff.1 h1).resolve_right two_ne_zero
  have huY : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), ‖u t ω‖ₑ ≤ Y ω := by
    filter_upwards [hY, hu, hYf] with ω h1 h2 h3 t ht
    refine le_of_forall_gt_imp_ge_of_dense fun M hM => ?_
    rcases eq_or_ne M ⊤ with rfl | hMt
    · exact le_top
    · lift M to ℝ≥0 using hMt
      exact h2.bdd T M (h1 M hM) t ht
  -- the defect
  have hD := (A.ae_raw L).and hu
  have hex : ∀ᵐ ω ∂P, ∃ G : ℝ≥0 → ℝ, Continuous G ∧
      UnifTo U (fun n S => timeInt S fun r => ‖un n r (ω n) - u r ω‖ ^ 2) G :=
    hD.mono fun ω hω => exists_defect L.le_atTop hω.1 hω.2
  classical
  let Δ₀ : ℝ≥0 → Om Ωn → ℝ := fun t ω => if hω : ∃ G : ℝ≥0 → ℝ, Continuous G ∧
      UnifTo U (fun n S => timeInt S fun r => ‖un n r (ω n) - u r ω‖ ^ 2) G then hω.choose t else 0
  have hΔ₀ : ∀ᵐ ω ∂P, (Continuous fun t => Δ₀ t ω) ∧
      UnifTo U (fun n S => timeInt S fun r => ‖un n r (ω n) - u r ω‖ ^ 2) fun t => Δ₀ t ω := by
    filter_upwards [hex] with ω hω
    simp only [Δ₀, hω, ↓reduceDIte]
    exact hω.choose_spec
  have husq : ∀ t, Measurable fun ω => timeInt t fun r => ‖u r ω‖ ^ 2 := fun t =>
    (measurable_timeInt (f := fun r ω => ‖u r ω‖ ^ 2) (hum.norm.pow_const 2)).comp
      (measurable_const.prodMk measurable_id)
  have hΔ₀m : ∀ t, Measurable (Δ₀ t) := fun t => by
    have h1 : Measurable fun ω => Δ₀ t ω + timeInt t fun r => ‖u r ω‖ ^ 2 := by
      refine L.measurable_lim' (X := fun n ω => timeInt t fun r => ‖un n r ω‖ ^ 2) (fun n => ?_) ?_
      · exact (measurable_timeInt (f := fun r ω => ‖un n r ω‖ ^ 2)
          ((prog_measurable (A.uprog n)).norm.pow_const 2)).comp (measurable_const.prodMk measurable_id)
      · filter_upwards [hD, hΔ₀] with ω h1 h2
        exact sq_path_tendsto L.le_atTop h1.1 h1.2 h2.2 t
    have h2 : Δ₀ t = fun ω => (Δ₀ t ω + timeInt t fun r => ‖u r ω‖ ^ 2) - timeInt t fun r => ‖u r ω‖ ^ 2 := by
      funext ω; ring
    rw [h2]; exact h1.sub (husq t)
  obtain ⟨Δ, hΔc, hΔm, hΔe⟩ := exists_cont hΔ₀m (hΔ₀.mono fun ω h => h.1)
  have hΔ : ∀ᵐ ω ∂P, UnifTo U (fun n S => timeInt S fun r => ‖un n r (ω n) - u r ω‖ ^ 2) fun t => Δ t ω := by
    filter_upwards [hΔ₀, hΔe] with ω h1 h2
    simp only [h2]; exact h1.2
  have hΔ0 : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), 0 ≤ Δ t ω := by
    filter_upwards [hΔ] with ω h1 t _
    exact ge_of_tendsto' (h1.tendsto t) fun n => setIntegral_nonneg measurableSet_Icc fun r _ => sq_nonneg _
  -- a dominating function
  set Q : Om Ωn → ℝ := fun ω => 4 * (T : ℝ) * (Y ω ^ 2).toReal with hQ
  have hQi : Integrable Q P :=
    (integrable_toReal_of_lintegral_ne_top (hYm.pow_const 2).aemeasurable hY2.ne).const_mul _
  have hΔQ : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), Δ t ω ≤ Q ω := by
    filter_upwards [hΔ, hY, hYf, huY, hD] with ω h1 h2 h3 h4 h5 t ht
    have hb : ∀ M : ℝ≥0, Y ω < M → Δ t ω ≤ 4 * (T : ℝ) * (M : ℝ) ^ 2 := fun M hM => by
      refine le_of_tendsto (h1.tendsto t) ?_
      filter_upwards [h2 M hM] with n h6
      have h7 : ∀ r ≤ t, ‖un n r (ω n) - u r ω‖ ^ 2 ≤ 4 * (M : ℝ) ^ 2 := fun r hr => by
        have e1 := enorm_iff.1 (h6 r (hr.trans ht))
        have e2 := enorm_iff.1 ((h4 r (hr.trans ht)).trans (le_of_lt hM))
        have e3 := (norm_sub_le (un n r (ω n)) (u r ω)).trans (add_le_add e1 e2)
        calc _ ≤ ((M : ℝ) + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e3 2
          _ = _ := by ring
      have h8 := timeInt_mono (t := t) (f := fun r => ‖un n r (ω n) - u r ω‖ ^ 2) (g := fun _ => 4 * (M : ℝ) ^ 2)
        (integrable_bdd (((h5.1.mun n).sub h5.2.meas).norm.pow_const 2) (M := 4 * (M : ℝ) ^ 2) fun r hr => by
          rw [abs_of_nonneg (sq_nonneg _)]; exact h7 r hr) (integrable_bdd measurable_const (M := 4 * (M : ℝ) ^ 2) fun r _ => by
          rw [abs_of_nonneg (by positivity)]) h7
      refine h8.trans ?_
      have h9 : timeInt t (fun _ => 4 * (M : ℝ) ^ 2) = t * (4 * (M : ℝ) ^ 2) := by simp [timeInt]
      rw [h9]
      have h10 : (t : ℝ) ≤ T := by exact_mod_cast ht
      nlinarith [sq_nonneg (M : ℝ)]
    -- let `M` decrease to `Y`
    set y : ℝ≥0 := (Y ω).toNNReal with hy
    have hy' : Y ω = y := (ENNReal.coe_toNNReal h3.ne).symm
    have h6 : Tendsto (fun j : ℕ => 4 * (T : ℝ) * ((y + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ) ^ 2) atTop
        (𝓝 (4 * (T : ℝ) * ((y + 0 : ℝ≥0) : ℝ) ^ 2)) := by
      refine Tendsto.const_mul _ (Tendsto.pow ?_ 2)
      exact (NNReal.continuous_coe.tendsto _).comp
        (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))
    have h7 := ge_of_tendsto' h6 fun j => hb _ (by
      rw [hy']; exact_mod_cast lt_add_of_pos_right y (by positivity : (0 : ℝ≥0) < 1 / ((j : ℝ≥0) + 1)))
    rw [add_zero] at h7
    refine h7.trans (le_of_eq ?_)
    simp only [hQ]
    rw [hy', ENNReal.toReal_pow, ENNReal.coe_toReal]
  -- the weights
  set b : ℝ≥0 := 8 * L₀ ^ 2 with hb
  let w1 : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, timeLInt (T : ℝ≥0) (fun r => ENNReal.ofReal (wsq .space (chiT m) (u r ω).1)) ∂P
  let w2 : ℕ → ℝ≥0∞ := fun m =>
    ∫⁻ ω, timeLInt (T : ℝ≥0) (fun r => ENNReal.ofReal (gsum univ (chiT m) (Φ.G (u r ω)))) ∂P
  obtain ⟨hw1, hw1'⟩ := mean_tendsto (P := P) hum (a := fun m v => wsq .space (chiT m) v.1) (B := 1)
    (fun m => (continuous_wsq (chiT_wt' m)).measurable) wsq_chiT (fun m v => by
      have h2 := (chiT_wt m).wsq_le v.1
      rw [one_mul] at h2
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      have h3 : ENNReal.ofReal (‖v.1‖ ^ 2) = ‖v‖ₑ ^ 2 := (ofReal_sq_norm v).symm
      rw [h3, ENNReal.coe_one, one_mul]; exact le_add_self) hYm hY2 huY
  obtain ⟨hw2, hw2'⟩ := mean_tendsto (P := P) hum (a := fun m v => gsum univ (chiT m) (Φ.G v)) (B := B)
    (fun m => measurable_gsum Φ univ (chiT_wt' m)) (fun v => gsum_chiT (Φ.G v)) (fun m v => by
      rw [← enorm_eq_ofReal (gsum_nonneg (chiT_wt m).nonneg _ _)]
      refine (gsum_le (chiT_wt' m) _ _).trans ?_
      rw [ENNReal.coe_one, one_mul]; exact hB v) hYm hY2 huY
  -- the rest term
  have main : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (Δ T ω) ∂P
      ≤ ENNReal.ofReal (Real.exp (2 * ((b + 1 : ℝ≥0) : ℝ) * (T : ℝ≥0))) * (2 * (2 * w1 m
        + 2 * T * (2 * ENNReal.ofReal (Dom.space.energyOn (chiT m) h)
          + 2 * (((K / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * ((∫⁻ ω, Z ω ∂P) + 1)) + 4 * w2 m))) := by
    intro m
    obtain ⟨N, err, hI, herr, hen⟩ := A.ener _ (chiT_bdd m)
    obtain ⟨M₀, hM₀mart, hM₀2, hM₀⟩ := noise_mart L hI (A.mom_en (chiT_wt' m))
    have hM₀m : ∀ t, Measurable (M₀ t) := fun t => (hM₀mart.1 t).measurable.mono ((L.fil ℱn).le t) le_rfl
    obtain ⟨M, hMc, hMm, hMe⟩ := exists_cont hM₀m (hM₀.mono fun ω h => h.1)
    obtain ⟨CM, hCM⟩ := hM₀2 T
    have hMe' : ∀ t, M t =ᵐ[P] M₀ t := fun t => hMe.mono fun ω h => h t
    have hMzero : ∀ t ≤ (T : ℝ≥0), ∫ ω, M t ω ∂P = 0 := fun t _ => by
      rw [integral_congr_ae (hMe' t)]
      have h1 := hM₀mart.setIntegral_eq (zero_le (a := t)) (s := univ) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h1
      rw [← h1]
      exact integral_eq_zero_of_ae (hM₀.mono fun ω h => h.2.2)
    have hM2 : ∀ t ≤ (T : ℝ≥0), ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P ≤ CM := fun t ht => by
      refine le_of_eq_of_le (lintegral_congr_ae ((hMe' t).mono fun ω h => ?_)) (hCM t ht)
      simp only [h]
    set c : ℝ≥0 := K / ((m : ℝ≥0) + 1) with hc
    set E₀ : ℝ := Dom.space.energyOn (chiT m) h with hE₀
    have hE₀0 : 0 ≤ E₀ := energyOn_nonneg (chiT_wt m).nonneg h
    set f1 : Om Ωn → ℝ≥0∞ := fun ω => timeLInt (T : ℝ≥0) fun r => ENNReal.ofReal (wsq .space (chiT m) (u r ω).1) with hf1
    set f2 : Om Ωn → ℝ≥0∞ := fun ω => timeLInt (T : ℝ≥0) fun r => ENNReal.ofReal (gsum univ (chiT m) (Φ.G (u r ω)))
      with hf2
    have mf1 : Measurable f1 := (measurable_timeLInt_joint (f := fun r ω => ENNReal.ofReal (wsq .space (chiT m) (u r ω).1))
      (((continuous_wsq (chiT_wt' m)).measurable.comp hum).ennreal_ofReal)).comp (measurable_const.prodMk measurable_id)
    have mf2 : Measurable f2 := (measurable_timeLInt_joint
      (f := fun r ω => ENNReal.ofReal (gsum univ (chiT m) (Φ.G (u r ω))))
      (((measurable_gsum Φ univ (chiT_wt' m)).comp hum).ennreal_ofReal)).comp (measurable_const.prodMk measurable_id)
    set g : Om Ωn → ℝ≥0∞ := fun ω => 2 * f1 ω + 2 * T * (2 * ENNReal.ofReal E₀ + 2 * (c * (Z ω + 1)) + 4 * f2 ω) with hg
    have mg : Measurable g := (mf1.const_mul 2).add (((measurable_const.add (((hZm.add measurable_const).const_mul
      _).const_mul 2)).add (mf2.const_mul 4)).const_mul _)
    have hgint : ∫⁻ ω, g ω ∂P = 2 * w1 m + 2 * T * (2 * ENNReal.ofReal E₀ + 2 * (c * ((∫⁻ ω, Z ω ∂P) + 1)) + 4 * w2 m) := by
      have m1 : Measurable fun ω => 2 * f1 ω := mf1.const_mul 2
      have m2 : Measurable fun ω => 2 * ENNReal.ofReal E₀ + 2 * (c * (Z ω + 1)) :=
        measurable_const.add (((hZm.add measurable_const).const_mul _).const_mul 2)
      have k0 : ∫⁻ ω, 2 * f1 ω ∂P = 2 * w1 m := lintegral_const_mul' _ _ (by norm_num)
      have k1 : ∫⁻ _ : Om Ωn, 2 * ENNReal.ofReal E₀ ∂P = 2 * ENNReal.ofReal E₀ := by simp
      have k2 : ∫⁻ ω, 2 * (c * (Z ω + 1)) ∂P = 2 * (c * ((∫⁻ ω, Z ω ∂P) + 1)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by simp), lintegral_add_left hZm]
        simp
      have k3 : ∫⁻ ω, 4 * f2 ω ∂P = 4 * w2 m := lintegral_const_mul' _ _ (by norm_num)
      simp only [hg]
      rw [lintegral_add_left m1, k0, lintegral_const_mul' _ _ (by finiteness), lintegral_add_left m2,
        lintegral_add_left measurable_const, k1, k2, k3]
    have hgt : ∫⁻ ω, g ω ∂P < ⊤ := by
      have e1 := hw1 m
      have e2 := hw2 m
      rw [hgint]
      finiteness
    have hZf : ∀ᵐ ω ∂P, Z ω < ⊤ := ae_lt_top hZm hZ1.ne
    have hf1f : ∀ᵐ ω ∂P, f1 ω < ⊤ := ae_lt_top mf1 (hw1 m).ne
    have hf2f : ∀ᵐ ω ∂P, f2 ω < ⊤ := ae_lt_top mf2 (hw2 m).ne
    have hgr := mean_gronwall (P := P) (Δ := Δ) (N := M) hΔc hΔm hMc hMm (T := T) hQi hΔ0 hΔQ hMzero hM2
      (ρ := fun ω => (g ω).toReal) (integrable_toReal_of_lintegral_ne_top mg.aemeasurable hgt.ne)
      (Eventually.of_forall fun ω => ENNReal.toReal_nonneg) (b := b) ?_
    · refine hgr.trans ?_
      gcongr
      refine (lintegral_mono fun ω => ENNReal.ofReal_toReal_le).trans ?_
      rw [hgint]
    · filter_upwards [hD, hΔ, hM₀, hMe, hZ, hZf, hf1f, hf2f, ae_small_all L herr, L.ae_box (Eventually.of_forall hen),
        L.ae_box (Eventually.of_forall A.init)] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      have h12 := tail_ineq (D := .space) L.le_atTop h1.1 h1.2 Φ hL₀ (F := F) (chiT_wt m) (R := (m : ℝ) + 1)
        (fun x hx => chiT_one m x hx) (pn := fun n r => pn n r (ω n)) (hn := hn) (h₀ := h) h11 A.data
        (Nn := fun n r => N n r (ω n)) (N := fun t => M t ω) (by simp only [h4]; exact h3.2.1)
        (hMc ω) (by simp only [h4]; exact h3.2.2) (e := fun n => err n T (ω n)) (h9 T) (T := T)
        (Ψ := (c * (Z ω + 1)).toNNReal) (by
          filter_upwards [h5 _ _ (hK m)] with n hn'
          rwa [ENNReal.coe_toNNReal (by finiteness)])
        (h10.mono fun n hn' => (hn' T).1) (hΔc ω) h2
      intro S hS
      refine (h12 S hS).trans (le_of_eq ?_)
      have e3 : (g ω).toReal = 2 * (f1 ω).toReal + 2 * T * (2 * E₀ + 2 * ((c * (Z ω + 1)).toNNReal : ℝ)
          + 4 * (f2 ω).toReal) := by
        have p1 : (2 * ENNReal.ofReal E₀).toReal = 2 * E₀ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hE₀0]; simp
        have p2 : (2 * (c * (Z ω + 1))).toReal = 2 * ((c * (Z ω + 1)).toNNReal : ℝ) := by
          rw [ENNReal.toReal_mul]; simp only [ENNReal.toReal_ofNat]; rfl
        have p3 : (4 * f2 ω).toReal = 4 * (f2 ω).toReal := by rw [ENNReal.toReal_mul]; simp
        have p4 : (2 * f1 ω).toReal = 2 * (f1 ω).toReal := by rw [ENNReal.toReal_mul]; simp
        have p5 : (2 * (T : ℝ≥0∞)).toReal = 2 * T := by rw [ENNReal.toReal_mul]; simp
        simp only [hg]
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), p4, ENNReal.toReal_mul, p5,
          ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
          p1, p2, p3]
      rw [e3, hb]
      push_cast
      ring
  -- the weight moves to infinity
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp (2 * ((b + 1 : ℝ≥0) : ℝ) * (T : ℝ≥0))) * (2 * (2 * w1 m
        + 2 * T * (2 * ENNReal.ofReal (Dom.space.energyOn (chiT m) h)
          + 2 * (((K / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * ((∫⁻ ω, Z ω ∂P) + 1)) + 4 * w2 m)))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun m : ℕ => ENNReal.ofReal (Dom.space.energyOn (chiT m) h)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (energyOn_chiT h)
      rwa [ENNReal.ofReal_zero] at this
    have t2 : Tendsto (fun m : ℕ => ((K / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * ((∫⁻ ω, Z ω ∂P) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => K / ((m : ℝ≥0) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul K
        simpa [div_eq_mul_inv] using this
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 h1) (b := (∫⁻ ω, Z ω ∂P) + 1)
        (Or.inr (by finiteness))
      simpa using h2
    refine tendsto_const_mul_zero (tendsto_const_mul_zero (tendsto_add_zero (tendsto_const_mul_zero hw1' (by norm_num))
      (tendsto_const_mul_zero (tendsto_add_zero (tendsto_add_zero (tendsto_const_mul_zero t1 (by norm_num))
        (tendsto_const_mul_zero t2 (by norm_num))) (tendsto_const_mul_zero hw2' (by norm_num))) (by finiteness)))
      (by norm_num)) (by finiteness)
  have hzero : ∫⁻ ω, ENNReal.ofReal (Δ T ω) ∂P = 0 := le_antisymm (ge_of_tendsto' hlim main) zero_le'
  have hΔT : ∀ᵐ ω ∂P, Δ T ω = 0 := by
    have h1 := (lintegral_eq_zero_iff ((hΔm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)).1 hzero
    filter_upwards [h1, hΔ0] with ω h2 h3
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 h2) (h3 T le_rfl)
  filter_upwards [hΔT, hΔ, hD, hY, hYf, huY] with ω h1 h2 h3 h4 h5 h6
  have h7 := h2.tendsto (T : ℝ≥0)
  simp only [h1] at h7
  have h8 := ENNReal.tendsto_ofReal h7
  rw [ENNReal.ofReal_zero] at h8
  obtain ⟨M, hM1, hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h5
  refine h8.congr' ?_
  filter_upwards [h4 M hM1] with n hn'
  have hm : Measurable fun r => un n r (ω n) - u r ω := (h3.1.mun n).sub h3.2.meas
  rw [timeInt_sq hm, ENNReal.ofReal_toReal]
  refine (lt_of_le_of_lt (b := ((M : ℝ≥0∞) + M) ^ 2 * (T : ℝ≥0)) ?_ (by finiteness)).ne
  rw [← timeLInt_const]
  refine timeLInt_mono_fun fun r hr => ?_
  gcongr
  exact enorm_sub_le.trans (add_le_add (hn' r hr) ((h6 r hr).trans (le_of_lt hM1)))

end Space

variable {D : Dom} {Φ : Diffusion D ι} {h : D.H} {hn : ℕ → D.H}
  {un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H} {pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ} [Countable ι]

/-- **Strong convergence in space-time**, on every domain. -/
theorem ASeq.ae_strong (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P)
    {u : ℝ≥0 → Om Ωn → D.H} (hup : IsProgressive (L.fil ℱn) u)
    (hu : ∀ᵐ ω ∂P, WLim U (fun n t => un n t (ω n)) fun t => u t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖un n r (ω n) - u r ω‖ₑ ^ 2) U (𝓝 0) := by
  by_cases hD : D = .space
  · subst hD
    filter_upwards [ae_all_iff.2 fun T : ℕ => A.ae_strong_space L hup hu T] with ω hω T
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    exact tendsto_zero_of_le (hω T') (Eventually.of_forall fun n => timeLInt_mono_time hT')
  · filter_upwards [A.ae_raw L, hu] with ω h1 h2 T
    exact ultra_torus L.le_atTop hD h1 h2 T

end NoFeller.Lim
