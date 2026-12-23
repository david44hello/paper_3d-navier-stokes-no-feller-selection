-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.FieldEq

@[expose] public section

/-!
# The background field is a bounded weak solution with a bound independent of the lifting radius
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} {Z : FlatInverse D E} {W : RawLift D Y}
  {m nu e0 K C0 Ki Kd Cs Cr Cv : ℝ} {zz : ℝ → Src nu × V2}

theorem norm_le_cyl (y : E3) : ‖y‖ ≤ cylRad y + |y 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _), ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have := cylRad_sq y
  have h0 : 0 ≤ cylRad y := Real.sqrt_nonneg _
  nlinarith [abs_nonneg (y 2), sq_abs (y 2), mul_nonneg h0 (abs_nonneg (y 2))]

/-- The smooth part decays like `1/|y|`, for each `ε`. -/
theorem FixNu.vSm_bd (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) (i : Fin 2) {x : Pt} (hx : x ∈ ages) :
    |vSm Z m nu e (zz e).2 i x| ≤ Cv + 2 * K * Cv ∧ |x.2.1 * vSm Z m nu e (zz e).2 i x| ≤ Cv + 2 * K * Cv := by
  have he1 := h.e1 he
  have a0 := h.veld e he.1.le he1 i x hx
  have a1 := fun l => h.ind e he.1.le he1 l i x hx
  have a2 : ∀ l, |(zz e).2 l| ≤ K := fun l => (abs_coord_le (zz e) l).trans ((h.fam e he).1.trans (mul_le_of_le_one_right h.hK he1))
  have b1 : ∀ l, |(zz e).2 l * vel e (Z.inlet m nu l) i x| ≤ K * Cv := fun l => by
    rw [abs_mul]; exact mul_le_mul (a2 l) (a1 l).1 (abs_nonneg _) h.hK
  have b2 : ∀ l, |(zz e).2 l * (x.2.1 * vel e (Z.inlet m nu l) i x)| ≤ K * Cv := fun l => by
    rw [abs_mul]; exact mul_le_mul (a2 l) (a1 l).2 (abs_nonneg _) h.hK
  constructor
  · rw [vSm, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ((add_le_add a0.1 ((abs_add_le _ _).trans (add_le_add (b1 0) (b1 1)))).trans (le_of_eq (by ring)))
  · have e1 : x.2.1 * vSm Z m nu e (zz e).2 i x = x.2.1 * vel e (D.ψ nu) i x + ((zz e).2 0 * (x.2.1 * vel e (Z.inlet m nu 0) i x)
        + (zz e).2 1 * (x.2.1 * vel e (Z.inlet m nu 1) i x)) := by
      rw [vSm, Fin.sum_univ_two]; ring
    rw [e1]
    exact (abs_add_le _ _).trans ((add_le_add a0.2 ((abs_add_le _ _).trans (add_le_add (b2 0) (b2 1)))).trans (le_of_eq (by ring)))

theorem FixNu.Sfd_dec (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) (i : Fin 3) {q : ℝ × E3} (hq : q ∈ OffAx) :
    ‖q.2‖ * |Sfd Z W m nu e (zz e).2 i q| ≤ (e⁻¹ + 1) * (Cv + 2 * K * Cv) := by
  have hr := cylRad_pos hq
  have hx := chU_age he.1 hq
  rw [h.Sfd_lcp he.1 (he.2.trans h.heh) _ i hq, lcp_fac]
  obtain ⟨b1, b2⟩ := h.vSm_bd he (ci i) hx
  set v := vSm Z m nu e (zz e).2 (ci i) (chU e q)
  have s0 : 0 ≤ √(chU e q).2.2 := Real.sqrt_nonneg _
  have c1 := cyl_coord he.1 hq
  have c2 := ax_coord he.1 hq
  have c3 : cylRad q.2 * √(chU e q).2.2 = e⁻¹ := by
    have := he.1
    field_simp; linarith
  have B0 : 0 ≤ Cv + 2 * K * Cv := (abs_nonneg _).trans b1
  have c4 : |q.2 2| * √(chU e q).2.2 = |(chU e q).2.1| := by rw [← c2, abs_mul, abs_of_nonneg s0]
  calc ‖q.2‖ * |fk q i * (√(chU e q).2.2 * v)| ≤ (cylRad q.2 + |q.2 2|) * (√(chU e q).2.2 * |v|) := by
        refine mul_le_mul (norm_le_cyl q.2) ?_ (abs_nonneg _) (by positivity)
        rw [abs_mul, abs_mul, abs_of_nonneg s0]
        exact mul_le_of_le_one_left (by positivity) (abs_fk_le q i)
    _ = (cylRad q.2 * √(chU e q).2.2) * |v| + (|q.2 2| * √(chU e q).2.2) * |v| := by ring
    _ = e⁻¹ * |v| + |(chU e q).2.1 * v| := by rw [c3, c4, abs_mul]
    _ ≤ e⁻¹ * (Cv + 2 * K * Cv) + (Cv + 2 * K * Cv) := by
        have := inv_pos.2 he.1
        gcongr
    _ = _ := by ring

/-- `(1 + |y|)^{-1}` is in `L⁴` of `ℝ³`. -/
theorem inv_four : ∫⁻ y : E3, ENNReal.ofReal ((1 + ‖y‖)⁻¹) ^ (4 : ℝ) < ⊤ := by
  have h := integrable_one_add_norm (E := E3) (μ := volume) (r := 4) (by simp; norm_num)
  have e : ∀ y : E3, ENNReal.ofReal ((1 + ‖y‖)⁻¹) ^ (4 : ℝ) = ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := fun y => by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  simp only [e]
  exact h.lintegral_lt_top

/-- The fourth powers are integrable over a period. -/
theorem FixNu.four (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) (i : Fin 3) :
    ∫⁻ t in Ioc 0 (period nu e), ∫⁻ y, ‖Ufd E Z W m nu (Cs * K) zz e i t y‖ₑ ^ (4 : ℝ) < ⊤ := by
  have he2 : e ≤ 1 / 2 := he.2.trans h.heh
  have mS : Measurable (Sfd Z W m nu e (zz e).2 i) := (h.Sfd_sp he.1 he2 _ i).smooth.continuous.measurable
  have mW := Wfd_meas nu e (Cs * K) (wv E zz e) i
  set B := Cs * K
  have hB : 0 ≤ B := mul_nonneg h.hCs h.hK
  set CC := (Cr + 4 * K * Ki) + (e⁻¹ + 1) * (Cv + 2 * K * Cv)
  -- the smooth part
  have fS : ∫⁻ q, ‖Sfd Z W m nu e (zz e).2 i q‖ₑ ^ (4 : ℝ) ∂perMeas (period nu e) < ⊤ := by
    have hb : ∀ᵐ q ∂perMeas (period nu e), ‖Sfd Z W m nu e (zz e).2 i q‖ₑ ^ (4 : ℝ)
        ≤ ENNReal.ofReal CC ^ (4 : ℝ) * ENNReal.ofReal ((1 + ‖q.2‖)⁻¹) ^ (4 : ℝ) := by
      filter_upwards [ae_offAx (period nu e)] with q hq
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have b1 := h.Sfd_bd he i q
      have b2 := h.Sfd_dec he i hq
      have hC : 0 ≤ CC := by
        have := abs_nonneg (Sfd Z W m nu e (zz e).2 i q)
        have : 0 ≤ ‖q.2‖ * |Sfd Z W m nu e (zz e).2 i q| := by positivity
        simp only [CC]; linarith
      rw [← ENNReal.ofReal_mul hC, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.norm_eq_abs]
      simp only [CC]; linarith
    refine (lintegral_mono_ae hb).trans_lt ?_
    have m1 : Measurable fun q : ℝ × E3 => ENNReal.ofReal ((1 + ‖q.2‖)⁻¹) ^ (4 : ℝ) := by fun_prop
    rw [lintegral_const_mul _ m1, lintegral_prod _ m1.aemeasurable]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ?_
    simp only [setLIntegral_const]
    exact ENNReal.mul_lt_top inv_four (by simp)
  -- the corrector
  have fW : ∫⁻ q, ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (4 : ℝ) ∂perMeas (period nu e) < ⊤ := by
    have hb : ∀ q, ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (4 : ℝ) ≤ ENNReal.ofReal B ^ (5 / 4 : ℝ) * ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (11 / 4 : ℝ) := by
      intro q
      have b1 := Wfd_bd he.1 hB (wv E zz e) i q
      have b2 : ‖Wfd nu e B (wv E zz e) i q‖ₑ ≤ ENNReal.ofReal B := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal b1
      have e4 : ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (4 : ℝ)
          = ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (5 / 4 : ℝ) * ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (11 / 4 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
      rw [e4]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow b2 (by norm_num)) _
    refine (lintegral_mono hb).trans_lt ?_
    rw [lintegral_const_mul _ (mW.enorm.pow_const _)]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ?_
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top pX_ne_zero pX_ne_top (Wfd_lp h.hn he.1 (h.sup_w1 he) i).eLpNorm_lt_top
    rwa [pX_toReal] at this
  have mU : Measurable fun q : ℝ × E3 => Ufd E Z W m nu B zz e i q.1 q.2 := mS.add mW
  have e1 := lintegral_prod (μ := volume.restrict (Ioc 0 (period nu e))) (ν := (volume : Measure E3))
    (fun q : ℝ × E3 => ‖Ufd E Z W m nu B zz e i q.1 q.2‖ₑ ^ (4 : ℝ)) (mU.enorm.pow_const _).aemeasurable
  change ∫⁻ t in Ioc 0 (period nu e), ∫⁻ y, ‖Ufd E Z W m nu B zz e i (t, y).1 (t, y).2‖ₑ ^ (4 : ℝ) < ⊤
  rw [← e1]
  have hb : ∀ q : ℝ × E3, ‖Ufd E Z W m nu B zz e i q.1 q.2‖ₑ ^ (4 : ℝ)
      ≤ 2 ^ ((4 : ℝ) - 1) * (‖Sfd Z W m nu e (zz e).2 i q‖ₑ ^ (4 : ℝ) + ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (4 : ℝ)) := fun q =>
    (ENNReal.rpow_le_rpow (enorm_add_le _ _) (by norm_num)).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num))
  refine (lintegral_mono hb).trans_lt ?_
  have m4 : Measurable fun q => ‖Sfd Z W m nu e (zz e).2 i q‖ₑ ^ (4 : ℝ) + ‖Wfd nu e B (wv E zz e) i q‖ₑ ^ (4 : ℝ) :=
    (mS.enorm.pow_const _).add (mW.enorm.pow_const _)
  rw [lintegral_const_mul _ m4, lintegral_add_left (mS.enorm.pow_const _)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)) (ENNReal.add_lt_top.2 ⟨fS, fW⟩)

/-- **The background is a bounded weak solution.** The bound does not depend on `ε`. -/
theorem FixNu.sim (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) (H : FreeEquation E) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    SimWeak nu (period nu e) (Cr + 4 * K * Ki + Cs * K) (Ufd E Z W m nu (Cs * K) zz e) := by
  have hP := period_pos h.hn he.1
  have he2 : e ≤ 1 / 2 := he.2.trans h.heh
  have hD : nu < D.νT := h.hR.trans_le W.νR_le
  have hB : 0 ≤ Cs * K := mul_nonneg h.hCs h.hK
  set MM := Cr + 4 * K * Ki + Cs * K
  have sS := fun i => h.Sfd_sp he.1 he2 (zz e).2 i
  have bS := fun i q => h.Sfd_bd he i q
  have dS := fun q => h.Sfd_div he.1 he2 (zz e).2 q
  have mW := fun i => Wfd_meas nu e (Cs * K) (wv E zz e) i
  have bW := fun i q => Wfd_bd he.1 hB (wv E zz e) i q
  have pW := fun i t y => Wfd_per h.hn he.1 (Cs * K) (wv E zz e) i t y
  have lW := fun i => Wfd_lp h.hn he.1 (h.sup_w1 he) i
  have wae := h.Wfd_ae he
  have M0 : 0 ≤ Cr + 4 * K * Ki := (abs_nonneg _).trans (bS 0 (0, 0))
  obtain ⟨Gk, hGk⟩ := phys_grads H h.hn h.hn1 (h.eok he) (zz e).1
  obtain ⟨cw1, cw2⟩ := corr_weak (E := E) h.hn h.hn1 (h.eok he) (zz e).1
  have lw := fun i => memLp_comp (memLp_lift h.hn he.1 (wv E zz e)) i
  have hG : ∀ k j, WD (period nu e) k (Wfd nu e (Cs * K) (wv E zz e) j) (Gk k j) := fun k j => by
    refine WD.congr hP (hGk k j).2.2.2.2 (lw j) (lW j) (hGk k j).2.2.2.1 ?_
    filter_upwards [wae] with q hq using (hq j).symm
  have dW : ∀ th, PT (period nu e) th → ZI (period nu e) fun q => ∑ i, Wfd nu e (Cs * K) (wv E zz e) i q * dX i th q := by
    intro th ht
    have i1 : Integrable (fun q => ∑ i, Wfd nu e (Cs * K) (wv E zz e) i q * dX i th q) (perMeas (period nu e)) :=
      integrable_finsetSum _ fun i _ => (ht.dX i).int_lp hP (lW i)
    unfold ZI
    rw [← integral_prod _ i1]
    refine Eq.trans ?_ (cw1 th ht)
    refine integral_congr_ae ?_
    filter_upwards [wae] with q hq
    exact Finset.sum_congr rfl fun i _ => by rw [hq i]; rfl
  have mU : ∀ i, Measurable fun q : ℝ × E3 => Sfd Z W m nu e (zz e).2 i q + Wfd nu e (Cs * K) (wv E zz e) i q := fun i =>
    (sS i).smooth.continuous.measurable.add (mW i)
  have bU : ∀ i q, |Sfd Z W m nu e (zz e).2 i q + Wfd nu e (Cs * K) (wv E zz e) i q| ≤ MM := fun i q =>
    (abs_add_le _ _).trans (add_le_add (bS i q) (bW i q))
  have iU : ∀ i {th : ℝ × E3 → ℝ}, PT (period nu e) th →
      Integrable (fun q => (Sfd Z W m nu e (zz e).2 i q + Wfd nu e (Cs * K) (wv E zz e) i q) * th q) (perMeas (period nu e)) := fun i th ht =>
    (ht.integrable hP).bdd_mul (c := MM) (mU i).aestronglyMeasurable (Eventually.of_forall fun q => bU i q)
  refine ⟨fun i => mU i, fun i t y => ?_, fun i t y => bU i (t, y), fun i => h.four he i, fun th ht => ?_, fun et ht hd => ?_⟩
  · have h1 := (sS i).periodic (t, y)
    have h2 := pW i t y
    simp only [Ufd]
    rw [h2]; simp only at h1; rw [h1]
  · -- the divergence
    have a1 : ZI (period nu e) fun q => ∑ k, Sfd Z W m nu e (zz e).2 k q * dX k th q := by
      have i1 : ∀ k, Integrable (fun q => Sfd Z W m nu e (zz e).2 k q * dX k th q) (perMeas (period nu e)) := fun k =>
        ((ht.dX k).smul_sp (sS k)).integrable hP
      have i2 : ∀ k, Integrable (fun q => dX k (Sfd Z W m nu e (zz e).2 k) q * th q) (perMeas (period nu e)) := fun k =>
        (ht.smul_sp ((sS k).dX k)).integrable hP
      unfold ZI
      rw [← integral_prod _ (integrable_finsetSum _ fun k _ => i1 k), integral_finset_sum _ fun k _ => i1 k]
      have w : ∀ k, ∫ q, Sfd Z W m nu e (zz e).2 k q * dX k th q ∂perMeas (period nu e)
          = -∫ q, dX k (Sfd Z W m nu e (zz e).2 k) q * th q ∂perMeas (period nu e) := fun k => by
        have := (sS k).wd hP k th ht
        rw [← integral_prod _ (i1 k), ← integral_prod _ (i2 k)] at this
        linarith
      simp only [w, Finset.sum_neg_distrib]
      rw [← integral_finset_sum _ fun k _ => i2 k]
      simp only [← Finset.sum_mul, dS, zero_mul, integral_zero, neg_zero]
    have a2 := ZI.add a1 (dW th ht) (integrable_finsetSum _ fun k _ => ((ht.dX k).smul_sp (sS k)).integrable hP)
      (integrable_finsetSum _ fun i _ => (ht.dX i).int_lp hP (lW i))
    refine Eq.trans ?_ a2
    refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp only [Ufd]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · -- the equation
    have CM : 0 ≤ MM := by simp only [MM]; linarith
    have key := weak_eq hP (nu := nu) (C := MM) CM (Sf := Sfd Z W m nu e (zz e).2) (Wk := Wfd nu e (Cs * K) (wv E zz e))
      (Fs := fun j q => lift nu e (zz e).1 q.1 q.2 j)
      (Pg := lcp e fun i x => x.2.2 * ![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] i)
      (Gk := Gk) sS (fun i q => (bS i q).trans (by simp only [MM]; linarith)) dS mW pW
      (fun i q => (bW i q).trans (by simp only [MM]; linarith)) dW (fun k j => (hGk k j).1) (fun k j => (hGk k j).2.1)
      (fun k j => (hGk k j).2.2.1) hG (fun j th ht => ht.int_lp hP (memLp_comp (memLp_lift h.hn he.1 (zz e).1) j))
      (fun et ht hd => ?_) (fun et ht hd => press_zero Y h.hn hD he.1 (h.e1 he) ht hd)
      (h.eqn_ae he (fun k j => (hGk k j).2.2.2.1) (fun k j => (hGk k j).2.2.2.2)) et ht hd
    · have i1 : Integrable (fun q => ∑ i, (Sfd Z W m nu e (zz e).2 i q + Wfd nu e (Cs * K) (wv E zz e) i q) * Lst nu (et i) q)
          (perMeas (period nu e)) := integrable_finsetSum _ fun i _ => iU i ((ht i).lst nu)
      have i2 : Integrable (fun q => ∑ j, ∑ k, (Sfd Z W m nu e (zz e).2 j q + Wfd nu e (Cs * K) (wv E zz e) j q)
          * (Sfd Z W m nu e (zz e).2 k q + Wfd nu e (Cs * K) (wv E zz e) k q) * dX k (et j) q) (perMeas (period nu e)) := by
        refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
        have := (iU k ((ht j).dX k)).bdd_mul (c := MM) (mU j).aestronglyMeasurable (Eventually.of_forall fun q => bU j q)
        exact this.congr (Eventually.of_forall fun q => by ring)
      rw [integral_prod _ i1, integral_prod _ i2] at key
      exact key
    · rw [← cw2 et ht hd]
      refine integral_congr_ae ?_
      filter_upwards [wae] with q hq
      exact Finset.sum_congr rfl fun i _ => by rw [hq i]; rfl

end

end NoFeller.Ray
