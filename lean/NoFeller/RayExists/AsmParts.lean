-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.AsmRay
public import NoFeller.RayExists.FieldSim
public import NoFeller.RayExists.Datum
public import NoFeller.RawCont

@[expose] public section

/-!
# The rest of the background: size, continuity in the radius, and the weak equation
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-! ### Periodic properties -/

/-- A periodic property that holds almost everywhere in one period holds almost everywhere. -/
theorem ae_of_per {P : ℝ} (hP : 0 < P) {Q : ℝ × E3 → Prop} (hQ : ∀ t y, Q (t + P, y) ↔ Q (t, y))
    (h : ∀ᵐ q ∂perMeas P, Q q) : ∀ᵐ q ∂stM, Q q := by
  have h1 : ∀ᵐ q ∂stM, q.1 ∈ Ioc 0 P → Q q := by
    have e1 : perMeas P = stM.restrict (Ioc 0 P ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e1, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)] at h
    filter_upwards [h] with q h2 h3 using h2 ⟨h3, mem_univ _⟩
  have h2 : ∀ n : ℤ, ∀ᵐ q ∂stM, q.1 + n • P ∈ Ioc 0 P → Q (q.1 + n • P, q.2) := fun n =>
    ((measurePreserving_add_right (volume : Measure ℝ) (n • P)).prod
      (MeasurePreserving.id (volume : Measure E3))).quasiMeasurePreserving.ae h1
  have h3 : ∀ y (n : ℤ) t, Q (t + n • P, y) = Q (t, y) := fun y n t =>
    (Function.Periodic.zsmul (f := fun t => Q (t, y)) (fun t => propext (hQ t y)) n) t
  filter_upwards [ae_all_iff.2 h2] with q hq
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc hP q.1 0
  rw [zero_add] at hn
  have := hq n hn
  rwa [h3] at this

theorem ae_off : ∀ᵐ q ∂stM, q ∈ OffAx :=
  ae_of_per one_pos (Q := fun q => q ∈ OffAx) (fun _ _ => Iff.rfl) (ae_offAx 1)

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} {Z : FlatInverse D E} {W : RawLift D Y}
  {m nu e0 K C0 Ki Kd Cs Cr Cv : ℝ} {zz : ℝ → Src nu × V2}

/-- The lift of one inlet velocity. -/
noncomputable def inl (Z : FlatInverse D E) (m nu e : ℝ) (l : Fin 2) : ℝ → E3 → E3 := lift nu e (pr (vel e (Z.inlet m nu l)))

/-- The rest of the background: inlets and corrector. -/
noncomputable def gg (Z : FlatInverse D E) (m nu : ℝ) (zz : ℝ → Src nu × V2) (e tau : ℝ) (y : E3) : E3 :=
  ∑ l, (zz e).2 l • inl Z m nu e l tau y + lift nu e (wv E zz e) tau y

theorem gg_eq (W : RawLift D Y) (e tau : ℝ) (y : E3) : W.raw nu e tau y + gg Z m nu zz e tau y
    = smV Z W m nu e (zz e).2 tau y + lift nu e (wv E zz e) tau y := by
  rw [gg, smV, ← add_assoc]; rfl

theorem inl_per (hn : 0 < nu) {e : ℝ} (he : 0 < e) (l : Fin 2) (tau : ℝ) (y : E3) :
    inl Z m nu e l (tau + period nu e) y = inl Z m nu e l tau y := by
  unfold inl; rw [lift_period hn he]

theorem gg_per (hn : 0 < nu) {e : ℝ} (he : 0 < e) (tau : ℝ) (y : E3) :
    gg Z m nu zz e (tau + period nu e) y = gg Z m nu zz e tau y := by
  simp only [gg, inl_per hn he, lift_period hn he]

/-- The norm of a lifted inlet. -/
theorem FixNu.inl_le (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (l : Fin 2) (tau : ℝ) (y : E3) :
    ‖inl Z m nu e l tau y‖ ≤ 2 * Ki := by
  refine lift_abs_le he (by linarith [h.okI.nonneg]) (fun x hx => ?_) (tau, y)
  have b0 := h.okI.vb e he.le he1 l 0 x hx
  have b1 := h.okI.vb e he.le he1 l 1 x hx
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at b0 b1
  refine (mul_le_mul_of_nonneg_left (norm_pr_le _ x) (Real.sqrt_nonneg _)).trans ?_
  linarith

theorem FixNu.al_le (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) (l : Fin 2) :
    |(zz e).2 l| ≤ K * e := (abs_coord_le (zz e) l).trans (h.fam e he).1

/-- The bound of the corrector on the whole space-time. -/
theorem FixNu.cor_le (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ q ∂stM, ‖lift nu e (wv E zz e) q.1 q.2‖ ≤ Cs * K * e ^ (3 / 11 : ℝ) := by
  have hB : 0 ≤ Cs * K * e ^ (3 / 11 : ℝ) := mul_nonneg (mul_nonneg h.hCs h.hK) (Real.rpow_nonneg he.1.le _)
  refine ae_of_per (period_pos h.hn he.1) (Q := fun q => ‖lift nu e (wv E zz e) q.1 q.2‖ ≤ Cs * K * e ^ (3 / 11 : ℝ))
    (fun t y => by simp only [lift_period h.hn he.1]) ?_
  filter_upwards [lift_congr h.hn he.1 (wrp_ae (h.sup_w he))] with q hq
  have h1 : lift nu e (wv E zz e) q.1 q.2 = _ := hq.symm
  rw [h1]
  exact lift_abs_le he.1 hB (fun x _ => wrp_le hB _ x) q

/-- **The rest is small for large radii.** -/
theorem FixNu.gg_small (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {r : ℝ} (hr : 0 < r) :
    ∃ e1 > 0, ∀ e ∈ Ioc 0 e0, e ≤ e1 → ∀ᵐ p ∂stM, ‖gg Z m nu zz e p.1 p.2‖ ≤ r := by
  have hlim : Tendsto (fun e : ℝ => 4 * K * Ki * e + Cs * K * e ^ (3 / 11 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h1 := (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul (4 * K * Ki)
    have h2 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 11)).tendsto 0).const_mul (Cs * K)
    have h3 := h1.add h2
    simpa [Real.zero_rpow (by norm_num : (3 / 11 : ℝ) ≠ 0)] using h3
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hr))
  refine ⟨d / 2, half_pos hd, fun e he hle => ?_⟩
  have h4 := (H (y := e) (by rw [Real.dist_eq, sub_zero, abs_of_pos he.1]; linarith)).le
  filter_upwards [h.cor_le he] with q hq
  have he1 := h.e1 he
  have b : ∀ l, ‖(zz e).2 l • inl Z m nu e l q.1 q.2‖ ≤ K * e * (2 * Ki) := fun l => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (h.al_le he l) (h.inl_le he.1 he1 l _ _) (norm_nonneg _) (mul_nonneg h.hK he.1.le)
  rw [gg, Fin.sum_univ_two]
  calc _ ≤ (K * e * (2 * Ki) + K * e * (2 * Ki)) + Cs * K * e ^ (3 / 11 : ℝ) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (b 0) (b 1))) hq)
    _ = 4 * K * Ki * e + Cs * K * e ^ (3 / 11 : ℝ) := by ring
    _ ≤ r := h4

/-- The corrector is uniformly continuous in the radius. -/
theorem FixNu.cor_cont (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) (H : FreeEquation E) {e : ℝ} (he : e ∈ Ioc 0 e0) {r : ℝ}
    (hr : 0 < r) : ∃ d > 0, ∀ e' ∈ Ioc 0 e0, |e' - e| < d → ∀ᵐ p ∂stM,
      ‖lift nu e' (wv E zz e') (period nu e' * p.1) p.2 - lift nu e (wv E zz e) (period nu e * p.1) p.2‖ ≤ r := by
  obtain ⟨d1, h1, D1⟩ := RayC.lift_val_uniform H h.hn h.hn1 (h.eok he) (zz e).1 hr
  obtain ⟨d2, h2, D2⟩ := Metric.mem_nhdsWithin_iff.1 ((Metric.tendsto_nhds.1 (h.cont e he)) d1 h1)
  refine ⟨min d1 d2, lt_min h1 h2, fun e' he' hd => ?_⟩
  have h3 : ‖zz e' - zz e‖ < d1 := by
    have : e' ∈ Metric.ball e d2 ∩ Ioc 0 e0 := ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hd.trans_le (min_le_right _ _), he'⟩
    have h4 := D2 this
    simpa [dist_eq_norm] using h4
  have h5 := D1 e' (h.eok he') (hd.trans_le (min_le_left _ _)) (zz e').1 (lt_of_le_of_lt (norm_fst_le (zz e' - zz e)) h3)
  refine ae_of_per one_pos (Q := fun p => ‖lift nu e' (wv E zz e') (period nu e' * p.1) p.2
    - lift nu e (wv E zz e) (period nu e * p.1) p.2‖ ≤ r) (fun t y => ?_) h5
  simp only [mul_add, mul_one, lift_period h.hn he'.1, lift_period h.hn he.1]

/-- **The rest is uniformly continuous in the radius.** -/
theorem FixNu.gg_cont (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) (H : FreeEquation E)
    (hI : ∀ ε, 0 < ε → ε ≤ 1 / 2 → ∀ r > 0, ∃ δ > 0, ∀ ε', 0 < ε' → ε' ≤ 1 / 2 → |ε' - ε| < δ →
      ∀ l θ y, cylRad y ≠ 0 → ‖inl Z m nu ε' l (period nu ε' * θ) y - inl Z m nu ε l (period nu ε * θ) y‖ ≤ r)
    {e : ℝ} (he : e ∈ Ioc 0 e0) {r : ℝ} (hr : 0 < r) : ∃ d > 0, ∀ e' ∈ Ioc 0 e0, |e' - e| < d → ∀ᵐ p ∂stM,
      ‖gg Z m nu zz e' (period nu e' * p.1) p.2 - gg Z m nu zz e (period nu e * p.1) p.2‖ ≤ r := by
  have hKi := h.okI.nonneg
  have hK := h.hK
  obtain ⟨d1, h1, D1⟩ := h.cor_cont H he (r := r / 2) (half_pos hr)
  obtain ⟨d2, h2, D2⟩ := hI e he.1 (he.2.trans h.heh) (r / (8 * (K + 1))) (by positivity)
  obtain ⟨d3, h3, D3⟩ := Metric.mem_nhdsWithin_iff.1 ((Metric.tendsto_nhds.1 (h.cont e he)) (r / (16 * (Ki + 1))) (by positivity))
  refine ⟨min d1 (min d2 d3), lt_min h1 (lt_min h2 h3), fun e' he' hd => ?_⟩
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : ‖zz e' - zz e‖ < r / (16 * (Ki + 1)) := by
    have : e' ∈ Metric.ball e d3 ∩ Ioc 0 e0 := ⟨by rwa [Metric.mem_ball, Real.dist_eq], he'⟩
    have h5 := D3 this
    simpa [dist_eq_norm] using h5
  have h6 : ∀ l, |(zz e').2 l - (zz e).2 l| ≤ r / (16 * (Ki + 1)) := fun l =>
    (abs_coord_le (zz e' - zz e) l).trans h4.le
  filter_upwards [D1 e' he' hd1, ae_off] with p a1 a2
  have b : ∀ l, ‖(zz e').2 l • inl Z m nu e' l (period nu e' * p.1) p.2 - (zz e).2 l • inl Z m nu e l (period nu e * p.1) p.2‖
      ≤ r / 4 := fun l => by
    have e1 : (zz e').2 l • inl Z m nu e' l (period nu e' * p.1) p.2 - (zz e).2 l • inl Z m nu e l (period nu e * p.1) p.2
        = ((zz e').2 l - (zz e).2 l) • inl Z m nu e' l (period nu e' * p.1) p.2
          + (zz e).2 l • (inl Z m nu e' l (period nu e' * p.1) p.2 - inl Z m nu e l (period nu e * p.1) p.2) := by
      rw [sub_smul, smul_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have c1 : |(zz e').2 l - (zz e).2 l| * ‖inl Z m nu e' l (period nu e' * p.1) p.2‖ ≤ r / (16 * (Ki + 1)) * (2 * Ki) :=
      mul_le_mul (h6 l) (h.inl_le he'.1 (h.e1 he') l _ _) (norm_nonneg _) (by positivity)
    have c2 : |(zz e).2 l| * ‖inl Z m nu e' l (period nu e' * p.1) p.2 - inl Z m nu e l (period nu e * p.1) p.2‖
        ≤ K * (r / (8 * (K + 1))) :=
      mul_le_mul ((h.al_le he l).trans (mul_le_of_le_one_right hK (h.e1 he)))
        (D2 e' he'.1 (he'.2.trans h.heh) hd2 l p.1 p.2 a2) (norm_nonneg _) hK
    have c3 : r / (16 * (Ki + 1)) * (2 * Ki) ≤ r / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have c4 : K * (r / (8 * (K + 1))) ≤ r / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have e2 : gg Z m nu zz e' (period nu e' * p.1) p.2 - gg Z m nu zz e (period nu e * p.1) p.2
      = (((zz e').2 0 • inl Z m nu e' 0 (period nu e' * p.1) p.2 - (zz e).2 0 • inl Z m nu e 0 (period nu e * p.1) p.2)
        + ((zz e').2 1 • inl Z m nu e' 1 (period nu e' * p.1) p.2 - (zz e).2 1 • inl Z m nu e 1 (period nu e * p.1) p.2))
        + (lift nu e' (wv E zz e') (period nu e' * p.1) p.2 - lift nu e (wv E zz e) (period nu e * p.1) p.2) := by
    simp only [gg, Fin.sum_univ_two]; abel
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (b 0) (b 1))) a1).trans ?_)
  linarith

/-- The weak solution agrees with the raw field plus the rest. -/
theorem FixNu.ufd_ae (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ p ∂stM, ∀ i, Ufd E Z W m nu (Cs * K) zz e i p.1 p.2 = (W.raw nu e p.1 p.2 + gg Z m nu zz e p.1 p.2) i := by
  have hS := fun i => (h.Sfd_sp he.1 (he.2.trans h.heh) (zz e).2 i).periodic
  have h1 : ∀ᵐ p ∂stM, ∀ i, Wfd nu e (Cs * K) (wv E zz e) i p = lift nu e (wv E zz e) p.1 p.2 i :=
    ae_of_per (period_pos h.hn he.1) (Q := fun p => ∀ i, Wfd nu e (Cs * K) (wv E zz e) i p = lift nu e (wv E zz e) p.1 p.2 i)
      (fun t y => by simp only [Wfd_per h.hn he.1, lift_period h.hn he.1]) (h.Wfd_ae he)
  filter_upwards [h1] with p hp i
  rw [gg_eq W, PiLp.add_apply, smV_apply, ← hp i]
  rfl

/-- The mode of the background, for the raw field plus the rest. -/
theorem FixNu.bg_ae (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ p ∂stM, Z.background m nu e (zz e) p.1 p.2 = W.raw nu e p.1 p.2 + gg Z m nu zz e p.1 p.2 := by
  filter_upwards [ae_off] with p hp
  rw [gg_eq W, smV_eq_lift Z W h.hn h.hR he.1 (he.2.trans h.heh) (zz e).2 p.1 hp]
  ext i
  fin_cases i <;>
  simp [FlatInverse.background, corrVal, lift, pr, wv, Fin.sum_univ_two] <;> ring

end

end NoFeller.Ray
