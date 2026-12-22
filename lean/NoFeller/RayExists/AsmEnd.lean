-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.AsmParts
public import NoFeller.RayExists.FixExists
public import NoFeller.RayExists.Remainder

@[expose] public section

/-!
# The ray of exact backgrounds
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} {Z : FlatInverse D E} {W : RawLift D Y}
  {m nu e0 K C0 Ki Kd Cs Cr Cv : ℝ} {zz : ℝ → Src nu × V2}

/-- The inlets do not cancel the train at age zero. -/
theorem FixNu.stream_small (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∑ l, |(zz e).2 l| * |Z.stream nu l (0, 0)| < 2 := by
  obtain ⟨Ct, h1, h2⟩ := h.small
  have hS := Z.Sig_pos m h.hm
  have hn := h.hn
  have h3 : ∀ l, |Z.stream nu l (0, 0)| ≤ Ct := fun l => by
    have h4 := h1 l ((0 : ℝ), (0 : ℝ), Z.Sig m / (4 * nu)) (show 0 < Z.Sig m / (4 * nu) by positivity)
    have h5 : Z.inlet m nu l ((0 : ℝ), (0 : ℝ), Z.Sig m / (4 * nu)) = Z.stream nu l (0, 0) := by
      have h6 : nu / Z.Sig m * (Z.Sig m / (4 * nu)) = 1 / 4 := by field_simp
      simp only [FlatInverse.inlet, inletOf, h6, Z.cut_young (1 / 4) le_rfl, one_mul]
    rwa [h5] at h4
  have c0 : 0 ≤ Ct := (abs_nonneg _).trans (h3 0)
  have h7 : ∀ l, |(zz e).2 l| * |Z.stream nu l (0, 0)| ≤ K * e0 * Ct := fun l =>
    mul_le_mul ((h.al_le he l).trans (mul_le_mul_of_nonneg_left he.2 h.hK)) (h3 l) (abs_nonneg _)
      (mul_nonneg h.hK h.he0.le)
  rw [Fin.sum_univ_two]
  linarith [h7 0, h7 1]

theorem pX_eq : (11 / 4 : ℝ≥0∞) = pX := by
  rw [pX, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Almost every slice of an `L^{11/4}` field on one period is in `L^{11/4}`. -/
theorem slice_memLp {P : ℝ} {F : ℝ → E3 → E3} (mF : Measurable (Function.uncurry F))
    (h : MemLp (Function.uncurry F) pX (perMeas P)) :
    ∀ᵐ tau ∂volume.restrict (Ioc 0 P), MemLp (F tau) pX (volume : Measure E3) := by
  have h2 := (h.integrable_norm_rpow pX_ne_zero pX_ne_top).prod_right_ae
  filter_upwards [h2] with tau h3
  have m1 : Measurable (F tau) := mF.comp (measurable_const.prodMk measurable_id)
  exact (integrable_norm_rpow_iff m1.aestronglyMeasurable pX_ne_zero pX_ne_top).1 h3

/-- At almost every time the corrector is in `L^{11/4}`. -/
theorem FixNu.cor_slice (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ tau ∂volume.restrict (Ioc 0 (period nu e)), MemLp (lift nu e (wv E zz e) tau) pX (volume : Measure E3) := by
  have mb : Measurable (wv E zz e) := (Lp.stronglyMeasurable (wv E zz e)).measurable
  exact slice_memLp (measurable_lift mb) (memLp_lift h.hn he.1 (wv E zz e))

theorem FixNu.smV_cont (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) (tau : ℝ) :
    Continuous fun y => smV Z W m nu e (zz e).2 tau y := by
  have e1 : (fun y => smV Z W m nu e (zz e).2 tau y)
      = fun y => (WithLp.toLp 2 fun i => Sfd Z W m nu e (zz e).2 i (tau, y) : E3) := by
    funext y
    ext i
    simp only [smV_apply, Sfd]
  rw [e1]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  exact (h.Sfd_sp he.1 (he.2.trans h.heh) (zz e).2 i).smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem smV_periodic (hn : 0 < nu) (hR : nu < W.νR) {e : ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2) (al : V2) (y : E3) :
    Function.Periodic (fun tau => smV Z W m nu e al tau y) (period nu e) := fun tau => by
  simp only [smV, W.raw_periodic nu e hn hR he he2, lift_period hn he]

theorem times_tendsto {P : ℝ} (hP : 0 < P) (tau1 : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (tau1 - n * P)) atTop (𝓝[>] 0) := by
  refine Real.tendsto_exp_atBot_nhdsGT.comp ?_
  simp only [sub_eq_add_neg]
  exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hP))

/-- **The datum and the remainder at one radius.** -/
theorem FixNu.dat (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) {A : E3 → E3} {C : ℝ}
    (hA : ∀ x, A (Real.exp (cell nu / e⁻¹) • x) = Real.exp (-cell nu / e⁻¹) • A x)
    (hC : ∀ tau y, ‖smV Z W m nu e (zz e).2 tau y‖ ≤ C / (1 + ‖y‖))
    (hl : ∀ r > 0, TendstoUniformlyOn (fun (t : ℝ) x => (√t)⁻¹ • smV Z W m nu e (zz e).2 (Real.log t) ((√t)⁻¹ • x)) A (𝓝[>] 0)
      {x | r ≤ ‖x‖})
    {Us : ℝ → E3 → E3} {M' : ℝ} (s1 : ContDiff ℝ ∞ (Function.uncurry Us)) (s2 : ∀ tau, Us (tau + 2 * e * cell nu) = Us tau)
    (s3 : SimWeak nu (2 * e * cell nu) M' (fun i t y => Us t y i))
    (s4 : ∀ᵐ p ∂stM, Us p.1 p.2 = W.raw nu e p.1 p.2 + gg Z m nu zz e p.1 p.2) :
    (∀ x, A (Real.exp (e * cell nu) • x) = Real.exp (-(e * cell nu)) • A x) ∧
    ∀ k ≤ 2, (∀ tau, MemLp (iteratedFDeriv ℝ k fun y => Us tau y - heatVisc nu (zoom A tau) y) 2 (volume : Measure E3)) ∧
      ∀ tau0, Tendsto (fun tau => eLpNorm (fun y =>
        iteratedFDeriv ℝ k (fun z => Us tau z - heatVisc nu (zoom A tau) z) y
          - iteratedFDeriv ℝ k (fun z => Us tau0 z - heatVisc nu (zoom A tau0) z) y) 2 (volume : Measure E3)) (𝓝 tau0) (𝓝 0) := by
  have hP : 0 < 2 * e * cell nu := period_pos h.hn he.1
  have hA' : ∀ x, A (Real.exp (e * cell nu) • x) = Real.exp (-(e * cell nu)) • A x := fun x => by
    have := hA x
    rwa [div_inv_eq_mul, div_inv_eq_mul, mul_comm (cell nu) e, neg_mul, mul_comm (cell nu) e] at this
  refine ⟨hA', ?_⟩
  -- one good time
  have hb : NeBot (ae ((volume : Measure ℝ).restrict (Ioc 0 (period nu e)))) :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.2 hP).ne')
  have h4 : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 (period nu e)), ∀ᵐ y : E3, Us t y = W.raw nu e t y + gg Z m nu zz e t y :=
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod s4)
  obtain ⟨tau1, t1, t2⟩ := ((h.cor_slice he).and h4).exists
  refine remainder_of_simWeak (tau1 := tau1) (V1 := fun y => smV Z W m nu e (zz e).2 tau1 y) (CA := C) h.hn hP
    (h.eok he).2 s1 s2 s3 (fun x => ?_) (h.smV_cont he tau1).aestronglyMeasurable (fun y => ?_) ?_ ?_
  · rw [show 2 * e * cell nu / 2 = e * cell nu by ring]
    exact hA' x
  · have c1 := hC tau1 y
    have c2 : cylRad y ≤ ‖y‖ := by
      rw [cylRad, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      linarith [sq_nonneg (y 2)]
    have c3 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC tau1 0)
      simpa using this
    calc ‖smV Z W m nu e (zz e).2 tau1 y‖ * cylRad y ≤ C / (1 + ‖y‖) * ‖y‖ :=
          mul_le_mul c1 c2 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ C := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg y]
  · rw [pX_eq]
    refine t1.ae_eq ?_
    filter_upwards [t2] with y hy
    rw [hy, gg_eq W, add_sub_cancel_left]
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have d1 := ((hl ‖x‖ hx0).tendsto_at (show x ∈ {y : E3 | ‖x‖ ≤ ‖y‖} from le_refl ‖x‖)).comp (times_tendsto hP tau1)
    refine d1.congr fun n => ?_
    have d2 : (√(Real.exp (tau1 - n * (2 * e * cell nu))))⁻¹ = Real.exp (-((tau1 - n * (2 * e * cell nu)) / 2)) := by
      rw [← Real.exp_half, ← Real.exp_neg]
    have d3 : ∀ y, smV Z W m nu e (zz e).2 (tau1 - n * (2 * e * cell nu)) y = smV Z W m nu e (zz e).2 tau1 y := fun y =>
      (smV_periodic h.hn h.hR he.1 (he.2.trans h.heh) (zz e).2 y).sub_nat_mul_eq n
    simp only [Function.comp, d2, Real.log_exp, d3]

end

/-- **The ray of exact backgrounds** that starts at the one of BCL Section 18. -/
theorem ray_exists {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D) (W : RawLift D Y)
    (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) : Nonempty BackgroundRay := by
  obtain ⟨m, hm, F⟩ := exists_fix Z W H G
  obtain ⟨n1, a1, R1⟩ := raw_continuous W
  obtain ⟨n2, a2, R2⟩ := inlet_continuous Z hm
  obtain ⟨n3, a3, R3⟩ := raw_rings W
  obtain ⟨n4, a4, R4⟩ := exists_datum Z W hm
  obtain ⟨nu, e0, K, zz, C0, Ki, Kd, Cs, Cr, Cv, hlt, h, sg, hs, hs', b, hb⟩ :=
    F (min n1 (min n2 (min n3 n4))) (lt_min a1 (lt_min a2 (lt_min a3 a4)))
  simp only [lt_min_iff] at hlt
  obtain ⟨g1, g2, g3, g4⟩ := hlt
  have hn := h.hn
  have heh : ∀ e ∈ Ioc 0 e0, e ≤ 1 / 2 := fun e he => he.2.trans h.heh
  have hm0 : e0 ∈ Ioc 0 e0 := ⟨h.he0, le_rfl⟩
  obtain ⟨M2, hM2⟩ := W.raw_bounded_fixed nu hn h.hR 2
  have P : Parts nu (cell nu) e0 (Cr + 4 * K * Ki + Cs * K) M2 (W.raw nu) (gg Z m nu zz) :=
    { hn := hn
      hc := cell_pos hn
      he0 := h.he0
      heh := h.heh
      hper := h.hper
      hM := (abs_nonneg _).trans ((h.sim H hm0).bd 0 0 0)
      sol := fun e he => ⟨_, h.sim H he, h.ufd_ae he⟩
      raw_s := fun e he => W.raw_smooth nu e hn h.hR he.1 (heh e he)
      raw_2 := fun e he => hM2 e he.1 (heh e he)
      raw_c := fun e he r hr => by
        obtain ⟨d, hd, D1⟩ := R1 nu hn g1 e he.1 (heh e he) r hr
        exact ⟨d, hd, fun e' he' hdd => D1 e' he'.1 (heh e' he') hdd⟩
      raw_r := fun r hr => by
        obtain ⟨L, hL, e1, he1, D1⟩ := R3 nu hn g3 r hr
        exact ⟨L, hL, e1, he1, fun e he hle => D1 e he.1 hle⟩
      small := fun r hr => h.gg_small hr
      g_c := fun e he r hr => h.gg_cont H (fun ε h1 h2 r hr => R2 nu hn g2 ε h1 h2 r hr) he hr
      dat := fun e he Us M' s1 s2 s3 s4 => by
        obtain ⟨A, q1, q2, q3, q4, ⟨C, q5⟩, q6, -⟩ :=
          R4 nu hn g4 e e⁻¹ he.1 (heh e he) (mul_inv_cancel₀ he.1.ne') (zz e).2 (h.stream_small he)
        obtain ⟨p1, p2⟩ := h.dat he q3 q5 q6 s1 s2 s3 s4
        exact ⟨A, q1, q2, p1, q4, p2⟩
      mode := ⟨sg, hs, hs', b, mode_congr hb (h.bg_ae hm0)⟩ }
  exact P.ray

end NoFeller.Ray
