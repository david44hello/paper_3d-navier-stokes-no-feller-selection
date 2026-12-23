-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Periodize

@[expose] public section

/-!
# From similarity variables to physical variables
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The adjoint of `∂_τ - y·∇/2 - 1/2 - ν Δ` on scalar tests. -/
noncomputable def Lst (nu : ℝ) (th : ℝ × E3 → ℝ) (pp : ℝ × E3) : ℝ :=
  -dT th pp + 1 / 2 * ∑ k, pp.2 k * dX k th pp + th pp - nu * ∑ k, dX k (dX k th) pp

/-- A bounded periodic weak solution in similarity variables, by its components. -/
structure SimWeak (nu per MM : ℝ) (UU : Fin 3 → ℝ → E3 → ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (UU i))
  periodic : ∀ i t y, UU i (t + per) y = UU i t y
  bd : ∀ i t y, |UU i t y| ≤ MM
  four : ∀ i, ∫⁻ t in Ioc 0 per, ∫⁻ y, ‖UU i t y‖ₑ ^ (4 : ℝ) < ⊤
  div_free : ∀ th, PT per th → ∫ t in Ioc 0 per, ∫ y, ∑ i, UU i t y * dX i th (t, y) = 0
  equation : ∀ et : Fin 3 → ℝ × E3 → ℝ, (∀ i, PT per (et i)) → (∀ p, ∑ i, dX i (et i) p = 0) →
    ∫ t in Ioc 0 per, ∫ y, ∑ i, UU i t y * Lst nu (et i) (t, y)
      = ∫ t in Ioc 0 per, ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * dX k (et j) (t, y)

theorem Cc.coord_mul {th : ℝ × E3 → ℝ} (h : Cc th) (k : Fin 3) : Cc fun p : ℝ × E3 => p.2 k * th p :=
  ⟨((contDiff_coord3 k).comp contDiff_snd).mul h.smooth, h.compact.mul_left⟩

theorem Cc.cmul {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {th : EE → ℝ} (h : Cc th) (c : ℝ) :
    Cc fun p => c * th p := ⟨contDiff_const.mul h.smooth, h.compact.mul_left⟩

theorem Cc.lst {th : ℝ × E3 → ℝ} (h : Cc th) (nu : ℝ) : Cc (Lst nu th) := by
  have h1 := (((h.dT.cmul (-1)).add ((Cc.sum fun k => (h.dX k).coord_mul k).cmul (1 / 2))).add h).add
    ((Cc.sum fun k => (h.dX k).dX k).cmul (-nu))
  refine cast (congrArg Cc (funext fun p => ?_)) h1
  simp only [Lst]; ring

theorem Cc.integrable_st {th : ℝ × E3 → ℝ} (h : Cc th) :
    Integrable th ((volume : Measure ℝ).prod (volume : Measure E3)) :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

/-- Unfolding of a space-time integral. -/
theorem unfold_st {per : ℝ} (hP : 0 < per) {FF GG : ℝ × E3 → ℝ}
    (hF : Integrable FF ((volume : Measure ℝ).prod (volume : Measure E3))) {TT : ℝ}
    (hT : ∀ p : ℝ × E3, FF p ≠ 0 → |p.1| < TT) {M : ℤ} (hM : TT + per ≤ M * per)
    (hG : ∀ p : ℝ × E3, p.1 ∈ Ioc 0 per → GG p = ∑ n ∈ Finset.Icc (-M) M, FF (p.1 + n * per, p.2)) :
    ∫ t in Ioc 0 per, ∫ y, GG (t, y) = ∫ t, ∫ y, FF (t, y) := by
  have m1 : Integrable fun t => ∫ y, FF (t, y) := hF.integral_prod_left
  have ae1 : ∀ᵐ t : ℝ, ∀ n : ℤ, Integrable fun y => FF (t + n * per, y) := by
    refine ae_all_iff.2 fun n => ?_
    exact (measurePreserving_add_right (volume : Measure ℝ) (n * per)).quasiMeasurePreserving.ae hF.prod_right_ae
  have e1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 per)), ∫ y, GG (t, y)
      = ∑ n ∈ Finset.Icc (-M) M, ∫ y, FF (t + n * per, y) := by
    filter_upwards [ae_restrict_of_ae ae1, ae_restrict_mem measurableSet_Ioc] with t h1 h2
    rw [← integral_finset_sum _ fun n _ => h1 n]
    exact integral_congr_ae (Eventually.of_forall fun y => hG (t, y) h2)
  rw [integral_congr_ae e1, integral_finset_sum _ fun (n : ℤ) _ => (m1.comp_add_right ((n : ℝ) * per)).integrableOn]
  refine unfold_period hP m1 (TT := TT) (fun t ht => ?_) hM
  by_contra hc
  refine ht ((integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero E3 ℝ))
  by_contra h2
  exact hc (hT (t, y) h2)

section
variable {nu per MM : ℝ} {UU : Fin 3 → ℝ → E3 → ℝ}

theorem SimWeak.periodic_int (h : SimWeak nu per MM UU) (i : Fin 3) (n : ℤ) (t : ℝ) (y : E3) :
    UU i (t + n * per) y = UU i t y := by
  have := Function.Periodic.int_mul (f := fun t => UU i t y) (c := per) (fun t => h.periodic i t y) n t
  exact this

theorem SimWeak.int_mul (h : SimWeak nu per MM UU) (i : Fin 3) {th : ℝ × E3 → ℝ} (hh : Cc th) :
    Integrable (fun p : ℝ × E3 => UU i p.1 p.2 * th p) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
  hh.integrable_st.bdd_mul (c := MM) (h.meas i).aestronglyMeasurable (Eventually.of_forall fun p => h.bd i _ _)

theorem SimWeak.int_mul2 (h : SimWeak nu per MM UU) (j k : Fin 3) {th : ℝ × E3 → ℝ} (hh : Cc th) :
    Integrable (fun p : ℝ × E3 => UU j p.1 p.2 * UU k p.1 p.2 * th p)
      ((volume : Measure ℝ).prod (volume : Measure E3)) := by
  have := (h.int_mul k hh).bdd_mul (c := MM) (h.meas j).aestronglyMeasurable
    (Eventually.of_forall fun p => h.bd j _ _)
  exact this.congr (Eventually.of_forall fun p => (mul_assoc _ _ _).symm)

/-- The divergence condition with compactly supported tests. -/
theorem SimWeak.div_free' (h : SimWeak nu per MM UU) (hP : 0 < per) {th : ℝ × E3 → ℝ} (hh : Cc th) :
    ∫ t, ∫ y, ∑ i, UU i t y * dX i th (t, y) = 0 := by
  obtain ⟨NN, hN⟩ := dX_pz hP hh
  choose TT hT0 hT using fun i => (hh.dX i).time_bound
  obtain ⟨M0, hM0⟩ := exists_int_gt ((∑ i, TT i + per) / per)
  rw [div_lt_iff₀ hP] at hM0
  set M := max NN M0
  have hMM : (M0 : ℝ) * per ≤ M * per := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hP.le
  rw [← h.div_free _ (pz_pt hP hh)]
  refine (unfold_st hP (FF := fun p => ∑ i, UU i p.1 p.2 * dX i th p)
    (GG := fun p => ∑ i, UU i p.1 p.2 * dX i (pz per th) p) (integrable_finsetSum _ fun i _ =>
      h.int_mul i (hh.dX i)) (TT := ∑ i, TT i) (fun p hp => ?_) (M := M) (by linarith) fun p hp => ?_).symm
  · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact ((hT i p (right_ne_zero_of_mul hi)).1).trans_le
      (Finset.single_le_sum (fun i _ => (hT0 i).le) (Finset.mem_univ i))
  · have h1 := (hN M (le_max_left _ _) p (Ioc_subset_Icc_self hp)).2.2.1
    simp only [h1, h.periodic_int, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- The equation with compactly supported tests. -/
theorem SimWeak.equation' (h : SimWeak nu per MM UU) (hP : 0 < per) {et : Fin 3 → ℝ × E3 → ℝ}
    (he : ∀ i, Cc (et i)) (hd : ∀ p, ∑ i, dX i (et i) p = 0) :
    ∫ t, ∫ y, ∑ i, UU i t y * Lst nu (et i) (t, y)
      = ∫ t, ∫ y, ∑ j, ∑ k, UU j t y * UU k t y * dX k (et j) (t, y) := by
  choose NN hN using fun i => dX_pz hP (he i)
  choose T1 hT10 hT1 using fun i => ((he i).lst nu).time_bound
  choose T2 hT20 hT2 using fun j k => ((he j).dX k).time_bound
  obtain ⟨M0, hM0⟩ := exists_int_gt ((∑ i, T1 i + ∑ j, ∑ k, T2 j k + per) / per)
  rw [div_lt_iff₀ hP] at hM0
  set M := max (∑ i, |NN i|) M0
  have hMN : ∀ i, NN i ≤ M := fun i => (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |NN i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_left _ _))
  have hMM : (M0 : ℝ) * per ≤ M * per := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hP.le
  have s1 : 0 ≤ ∑ i, T1 i := Finset.sum_nonneg fun i _ => (hT10 i).le
  have s2 : 0 ≤ ∑ j, ∑ k, T2 j k := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (hT20 j k).le
  have hdz : ∀ p, ∑ i, dX i (pz per (et i)) p = 0 := by
    intro p
    obtain ⟨m, hm⟩ := exists_shift hP p.1
    have sh : ∀ i, dX i (pz per (et i)) p = dX i (pz per (et i)) (p.1 + m * per, p.2) := by
      intro i
      have e : pz per (et i) = tsh (-(m * per)) (pz per (et i)) := funext fun q => by
        rw [tsh, sub_neg_eq_add, pz_shift]
      conv_lhs => rw [e, dX_tsh, tsh, sub_neg_eq_add]
    simp only [sh, fun i => (hN i M (hMN i) (p.1 + m * per, p.2) hm).2.2.1 i]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun n _ => hd _
  have key := h.equation _ (fun i => pz_pt hP (he i)) hdz
  have u1 := unfold_st hP (FF := fun p => ∑ i, UU i p.1 p.2 * Lst nu (et i) p)
    (GG := fun p => ∑ i, UU i p.1 p.2 * Lst nu (pz per (et i)) p) (integrable_finsetSum _ fun i _ =>
      h.int_mul i ((he i).lst nu)) (TT := ∑ i, T1 i) (fun p hp => by
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        exact ((hT1 i p (right_ne_zero_of_mul hi)).1).trans_le
          (Finset.single_le_sum (fun i _ => (hT10 i).le) (Finset.mem_univ i))) (M := M) (by linarith)
    fun p hp => by
      have h1 := fun i => hN i M (hMN i) p (Ioc_subset_Icc_self hp)
      have e : ∀ i, Lst nu (pz per (et i)) p = ∑ n ∈ Finset.Icc (-M) M, Lst nu (et i) (p.1 + n * per, p.2) := by
        intro i
        simp only [Lst]
        rw [(h1 i).1, (h1 i).2.1]
        simp only [(h1 i).2.2.1, (h1 i).2.2.2]
        have s3 : ∑ k, p.2 k * ∑ n ∈ Finset.Icc (-M) M, dX k (et i) (p.1 + n * per, p.2)
            = ∑ n ∈ Finset.Icc (-M) M, ∑ k, p.2 k * dX k (et i) (p.1 + n * per, p.2) := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
        have s4 : ∑ k, ∑ n ∈ Finset.Icc (-M) M, dX k (dX k (et i)) (p.1 + n * per, p.2)
            = ∑ n ∈ Finset.Icc (-M) M, ∑ k, dX k (dX k (et i)) (p.1 + n * per, p.2) := Finset.sum_comm
        rw [s3, s4]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      simp only [e, h.periodic_int, Finset.mul_sum]
      rw [Finset.sum_comm]
  have u2 := unfold_st hP (FF := fun p => ∑ j, ∑ k, UU j p.1 p.2 * UU k p.1 p.2 * dX k (et j) p)
    (GG := fun p => ∑ j, ∑ k, UU j p.1 p.2 * UU k p.1 p.2 * dX k (pz per (et j)) p)
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h.int_mul2 j k ((he j).dX k))
    (TT := ∑ j, ∑ k, T2 j k) (fun p hp => by
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
        exact ((hT2 j k p (right_ne_zero_of_mul hk)).1).trans_le
          ((Finset.single_le_sum (fun k _ => (hT20 j k).le) (Finset.mem_univ k)).trans
            (Finset.single_le_sum (f := fun j => ∑ k, T2 j k)
              (fun j _ => Finset.sum_nonneg fun k _ => (hT20 j k).le) (Finset.mem_univ j))))
    (M := M) (by linarith)
    fun p hp => by
      have h1 := fun j => (hN j M (hMN j) p (Ioc_subset_Icc_self hp)).2.2.1
      simp only [h1, h.periodic_int, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  exact u1.symm.trans (key.trans u2)

end

end NoFeller.Ray
