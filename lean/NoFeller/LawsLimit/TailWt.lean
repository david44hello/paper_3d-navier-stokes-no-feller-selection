-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.TailPath

@[expose] public section

/-!
# Weights that vanish near the origin, and the convergence of the squares of a path
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

/-- One minus the cutoff at radius `m + 1`. -/
noncomputable def chiT (m : ℕ) (x : E3) : ℝ := 1 - cutR ((m : ℝ) + 1) x

theorem chiT_smooth (m : ℕ) : ContDiff ℝ ∞ (chiT m) := contDiff_const.sub (contDiff_cutR _)

theorem chiT_wt (m : ℕ) : Wt (chiT m) 1 :=
  ⟨(chiT_smooth m).continuous, fun x => sub_nonneg.2 (cutR_le_one _ x), fun x => by
    have := cutR_nonneg ((m : ℝ) + 1) x; simp only [chiT]; linarith⟩

theorem chiT_wt' (m : ℕ) : Wt (chiT m) ((1 : ℝ≥0) : ℝ) := by simpa using chiT_wt m

theorem chiT_one (m : ℕ) (x : E3) (hx : (m : ℝ) + 1 ≤ ‖x‖) : chiT m x = 1 := by
  rw [chiT, cutR_zero (by positivity) hx, sub_zero]

theorem chiT_tendsto (x : E3) : Tendsto (fun m => chiT m x) atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (2 * ‖x‖)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have h1 : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  rw [chiT, cutR_one (by positivity) (by linarith), sub_self]

theorem chiT_bdd (m : ℕ) : Dom.space.IsBddWeight (chiT m) where
  smooth := chiT_smooth m
  nonneg := (chiT_wt m).nonneg
  bounded k := by
    have hc : HasCompactSupport (iteratedFDeriv ℝ k (cutR ((m : ℝ) + 1))) :=
      (compact_cutR (by positivity)).iteratedFDeriv k
    have hcont : Continuous (iteratedFDeriv ℝ k (cutR ((m : ℝ) + 1))) :=
      (contDiff_cutR _).continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
    refine ⟨1 + C, fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ k (chiT m) x
        = iteratedFDeriv ℝ k (fun _ : E3 => (1 : ℝ)) x - iteratedFDeriv ℝ k (cutR ((m : ℝ) + 1)) x := by
      have h2 : chiT m = (fun _ : E3 => (1 : ℝ)) - cutR ((m : ℝ) + 1) := rfl
      rw [h2]
      exact iteratedFDeriv_sub_apply (contDiff_const.contDiffAt) (((contDiff_cutR _).of_le
        (by exact_mod_cast le_top)).contDiffAt)
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hC x))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp
  periodic h := absurd rfl h

theorem chiT_wd : ∃ K : ℝ≥0, ∀ m : ℕ, WD (chiT m) (K / ((m : ℝ≥0) + 1)) := by
  obtain ⟨K, hK1, hK⟩ := exists_cutR_bound
  refine ⟨⟨K, by linarith⟩, fun m => ⟨chiT_smooth m, fun x => ?_, fun x => ?_⟩⟩
  · have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : fderiv ℝ (chiT m) x = -fderiv ℝ (cutR ((m : ℝ) + 1)) x := by
      have : chiT m = fun y => 1 - cutR ((m : ℝ) + 1) y := rfl
      rw [this, fderiv_const_sub]
    rw [h1, norm_neg]
    change _ ≤ K / ((m : ℝ) + 1)
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (hK _ hr x).1 v
  · have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : lapS (chiT m) x = -lapS (cutR ((m : ℝ) + 1)) x := by
      unfold lapS
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (fun z => fderiv ℝ (chiT m) z (EuclideanSpace.single i 1))
          = fun z => -fderiv ℝ (cutR ((m : ℝ) + 1)) z (EuclideanSpace.single i 1) := by
        funext z
        have : chiT m = fun y => 1 - cutR ((m : ℝ) + 1) y := rfl
        rw [this, fderiv_const_sub]; rfl
      rw [h2, fderiv_fun_neg]; rfl
    rw [h1, abs_neg]
    change _ ≤ K / ((m : ℝ) + 1)
    refine (hK _ hr x).2.trans ?_
    have h2 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_le_div_of_nonneg_left (by linarith) hr h2

variable {D : Dom} {ι : Type}

/-- The weighted masses of a fixed field tend to zero. -/
theorem wsq_chiT (w : D.H) : Tendsto (fun m => wsq D (chiT m) w.1) atTop (𝓝 0) := by
  have h0 : ∫ _ : E3, (0 : ℝ) ∂D.vol = 0 := by simp
  rw [← h0]
  unfold wsq
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w.1 x‖ ^ 2)
    (fun m => ((chiT_wt m).integrable w.1).1) (integrable_norm_sq w.1) (fun m => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg ((chiT_wt m).nonneg x) (sq_nonneg _))]
    nlinarith [(chiT_wt m).le x, sq_nonneg ‖w.1 x‖]
  · simpa using (chiT_tendsto x).mul_const (‖w.1 x‖ ^ 2)

theorem energyOn_chiT (w : D.H) : Tendsto (fun m => D.energyOn (chiT m) w) atTop (𝓝 0) := by
  simp only [energyOn_eq]
  simpa using (wsq_chiT w).div_const 2

theorem gsum_chiT (g : lp (fun _ : ι => D.H) 2) : Tendsto (fun m => gsum univ (chiT m) g) atTop (𝓝 0) := by
  have h1 : Summable fun k => ‖g k‖ ^ 2 := by
    have := lp.hasSum_norm (p := 2) (by simp) g
    have h2 : HasSum (fun k => ‖g k‖ ^ 2) (‖g‖ ^ 2) := by simpa using this
    exact h2.summable
  have h2 := tendsto_tsum_of_dominated_convergence (f := fun m k => D.energyOn (chiT m) (g k)) (g := fun _ => 0)
    (𝓕 := atTop) h1 (fun k => energyOn_chiT (g k)) (Eventually.of_forall fun m k => by
      rw [Real.norm_of_nonneg (energyOn_nonneg (chiT_wt m).nonneg _)]
      have := (chiT_wt m).energyOn_le (g k)
      rwa [one_mul] at this)
  simpa [gsum] using h2

/-! ### Squares along the path -/

variable {U : Ultrafilter ℕ} {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H}

theorem inner_path_tendsto (hU : (U : Filter ℕ) ≤ atTop) (h : PRaw U un vn bn) (hu : WLim U un u) (t : ℝ≥0) :
    Tendsto (fun n => timeInt t fun r => (inner ℝ (un n r) (u r) : ℝ)) U (𝓝 (timeInt t fun r => ‖u r‖ ^ 2)) := by
  choose M hM using fun T : ℕ => h.bdd T
  obtain ⟨T', hT'⟩ := exists_nat_ge t
  have hub : ∀ T : ℕ, ∀ t ≤ (T : ℝ≥0), ‖u t‖ₑ ≤ M T := fun T => hu.bdd T (M T) ((hM T).mono fun n hn => hn.1)
  obtain ⟨e, he⟩ := exists_dense_seq_H D
  refine ultra_of_seq hU (Q := fun i n => PQ un u M e i n ∧ ∀ s ≤ t, ‖un n s‖ₑ ≤ M T')
    (fun i => (pq_eventually hM hu e i).and ((hM T').mono fun n hn s hs => hn.1 s (hs.trans hT'))) ?_
  intro φ _ hφ
  have hw := pq_weak hub he fun i => (hφ i).1
  have e1 : (timeInt t fun r => ‖u r‖ ^ 2) = timeInt t fun r => (inner ℝ (u r) (u r) : ℝ) := by
    simp only [real_inner_self_eq_norm_sq]
  rw [e1]
  unfold timeInt
  refine tendsto_integral_of_dominated_convergence (fun _ => (M T' : ℝ) * M T') (fun i => ?_) (integrable_const _)
    (fun i => ?_) (Eventually.of_forall fun r => hw _ _)
  · exact (((h.mun _).inner hu.meas).comp measurable_real_toNNReal).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun r hr => (norm_inner_le_norm _ _).trans ?_
    have h1 := enorm_iff.1 ((hφ i).2 _ (toNN_le hr))
    have h2 := enorm_iff.1 (hub T' _ ((toNN_le hr).trans hT'))
    gcongr

/-- The limit of the squares. -/
theorem sq_path_tendsto (hU : (U : Filter ℕ) ≤ atTop) (h : PRaw U un vn bn) (hu : WLim U un u) {Δ : ℝ≥0 → ℝ}
    (hΔ : UnifTo U (fun n S => timeInt S fun r => ‖un n r - u r‖ ^ 2) Δ) (t : ℝ≥0) :
    Tendsto (fun n => timeInt t fun r => ‖un n r‖ ^ 2) U (𝓝 (Δ t + timeInt t fun r => ‖u r‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := h.bdd t
  obtain ⟨M', hM', -⟩ := ubdd hU h hu t
  have h1 := ((hΔ.tendsto t).add ((inner_path_tendsto hU h hu t).const_mul 2)).sub_const (timeInt t fun r => ‖u r‖ ^ 2)
  have h2 : Δ t + 2 * (timeInt t fun r => ‖u r‖ ^ 2) - (timeInt t fun r => ‖u r‖ ^ 2)
      = Δ t + timeInt t fun r => ‖u r‖ ^ 2 := by ring
  rw [h2] at h1
  refine h1.congr' (hM.mono fun n hn => ?_)
  have b1 : ∀ r ≤ t, ‖un n r‖ ≤ M := fun r hr => enorm_iff.1 (hn.1 r hr)
  have b2 : ∀ r ≤ t, ‖u r‖ ≤ M' := fun r hr => enorm_iff.1 (hM' r hr)
  have m1 := h.mun n
  have m2 := hu.meas
  have i1 : IntegrableOn (fun r : ℝ => ‖un n r.toNNReal - u r.toNNReal‖ ^ 2) (Icc 0 t) :=
    integrable_bdd (g := fun r => ‖un n r - u r‖ ^ 2) ((m1.sub m2).norm.pow_const 2) (M := ((M : ℝ) + M') ^ 2)
      fun r hr => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (b1 r hr) (b2 r hr))) 2
  have i2 : IntegrableOn (fun r : ℝ => (inner ℝ (un n r.toNNReal) (u r.toNNReal) : ℝ)) (Icc 0 t) :=
    integrable_bdd (g := fun r => (inner ℝ (un n r) (u r) : ℝ)) (m1.inner m2) (M := (M : ℝ) * M') fun r hr =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (b1 r hr) (b2 r hr) (norm_nonneg _) M.coe_nonneg)
  have i3 : IntegrableOn (fun r : ℝ => ‖u r.toNNReal‖ ^ 2) (Icc 0 t) :=
    integrable_bdd (g := fun r => ‖u r‖ ^ 2) (m2.norm.pow_const 2) (M := (M' : ℝ) ^ 2) fun r hr => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (b2 r hr) 2
  have i12 : IntegrableOn (fun r : ℝ => ‖un n r.toNNReal - u r.toNNReal‖ ^ 2
      + 2 * (inner ℝ (un n r.toNNReal) (u r.toNNReal) : ℝ)) (Icc 0 t) := i1.add (i2.const_mul 2)
  unfold timeInt
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2), ← integral_sub i12 i3]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  rw [norm_sub_sq_real]; ring

end NoFeller.Lim
