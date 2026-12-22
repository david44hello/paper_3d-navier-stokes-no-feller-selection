-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.ConvV
import Mathlib

@[expose] public section

/-!
# Extraction of a limit from a sequence of rescaled paths
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A sequence of paths with radii that tend to zero. -/
structure PSeq (d d₁ κ C₁ : ℝ) (Vv : Set (ℝ → E3 → E3)) where
  /-- the backgrounds -/
  V : ℕ → ℝ → E3 → E3
  /-- the starting times -/
  ε : ℕ → ℝ
  /-- the end times -/
  T : ℕ → ℝ
  /-- the paths -/
  P : ∀ n, CPath d d₁ κ C₁ (V n) (ε n) (T n)
  /-- the numbers of the radii -/
  k : ℕ → ℕ
  V_mem : ∀ n, V n ∈ Vv
  T_le : ∀ n, √(T n) ≤ rad (k n)
  k_lim : Tendsto k atTop atTop

namespace PSeq

variable {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} (X : PSeq d d₁ κ C₁ Vv)

/-- The radius. -/
noncomputable def r (n : ℕ) : ℝ := rad (X.k n)
/-- The starting time in rescaled time. -/
noncomputable def σ (n : ℕ) : ℝ := X.ε n / X.r n ^ 2
/-- The end time in rescaled time. -/
noncomputable def S (n : ℕ) : ℝ := X.T n / X.r n ^ 2
/-- The rescaled path. -/
noncomputable def z (n : ℕ) : ℝ → E3 → E3 := (X.P n).zR (X.r n)
/-- The rescaled gradient. -/
noncomputable def g (n : ℕ) : ℝ → E3 → Fin 3 → E3 := (X.P n).gR (X.r n)

/-- A subsequence. -/
def comp (φ : ℕ → ℕ) (hφ : StrictMono φ) : PSeq d d₁ κ C₁ Vv where
  V := fun n => X.V (φ n)
  ε := fun n => X.ε (φ n)
  T := fun n => X.T (φ n)
  P := fun n => X.P (φ n)
  k := fun n => X.k (φ n)
  V_mem := fun n => X.V_mem _
  T_le := fun n => X.T_le _
  k_lim := X.k_lim.comp hφ.tendsto_atTop

theorem r_pos (n : ℕ) : 0 < X.r n := rad_pos _

theorem r_lim : Tendsto X.r atTop (𝓝 0) := by
  have h1 : Tendsto rad atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).div_const 16
    rw [zero_div] at this
    exact this
  exact h1.comp X.k_lim

theorem T_sq (n : ℕ) : X.T n ≤ X.r n ^ 2 := by
  calc X.T n = √(X.T n) ^ 2 := (Real.sq_sqrt (X.P n).T_pos.le).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (X.T_le n) 2

theorem times (n : ℕ) : 0 ≤ X.σ n ∧ X.σ n ≤ X.S n ∧ X.S n ≤ 1 := by
  have h2 : 0 < X.r n ^ 2 := pow_pos (X.r_pos n) 2
  refine ⟨div_nonneg (X.P n).ε_pos.le h2.le, div_le_div_of_nonneg_right (X.P n).ε_lt.le h2.le, ?_⟩
  rw [S, div_le_one h2]
  exact X.T_sq n

theorem σ_pos (n : ℕ) : 0 < X.σ n := div_pos (X.P n).ε_pos (pow_pos (X.r_pos n) 2)

end PSeq

theorem real_le_of_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal K) : ∫ x, f x ∂μ ≤ K := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm]
    exact ENNReal.toReal_le_of_le_ofReal hK h
  · rw [integral_non_aestronglyMeasurable hm]
    exact hK

theorem ofReal_int_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_non_aestronglyMeasurable hm, ENNReal.ofReal_zero]
    exact zero_le

theorem mss_real {f : E3 → E3} {R K : ℝ} (hK : 0 ≤ K) (h : mss R f ≤ ENNReal.ofReal K) : ∫ y in Metric.ball (0 : E3) R, ‖f y‖ ^ 2 ≤ K := by
  refine real_le_of_lint (fun y => by positivity) hK (le_trans (le_of_eq (lintegral_congr fun y => ?_)) h)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

namespace PSeq

variable {d d₁ κ C₁ : ℝ} {Vv : Set (ℝ → E3 → E3)} (X : PSeq d d₁ κ C₁ Vv)

theorem mass_one (hd : 0 ≤ d) (n : ℕ) {s : ℝ} (hs : s ∈ Icc (X.σ n) (X.S n)) {R : ℝ} (hR : 0 ≤ R) :
    mss R (X.z n s) ≤ ENNReal.ofReal (C₁ * max R 1 ^ (2 * d)) := by
  have h1 := (X.P n).zR_mass (X.r_pos n) hd hs hR
  have hC := (X.P n).C₁_pos
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
  refine Real.rpow_le_rpow (le_max_of_le_left hR) (max_le_max le_rfl ?_) (by positivity)
  exact Real.sqrt_le_one.2 (hs.2.trans (X.times n).2.2)

/-- **The hypotheses of the compactness theorem hold.** -/
theorem extract (hd : 1 / 2 < d) (hd1 : d < 1) (hdd : d ≤ d₁) (hκ : 0 < κ) {σ0 S0 : ℝ} (hσ : Tendsto X.σ atTop (𝓝 σ0))
    (hS : Tendsto X.S atTop (𝓝 S0)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ z : ℝ → E3 → E3,
      (∀ s ∈ Icc σ0 S0, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : E3) R))) ∧
      (∀ R : ℝ, 0 < R → MemLp (fun p : ℝ × E3 => z p.1 p.2) 2 ((volume.restrict (Ioo σ0 S0)).prod (volume.restrict (Metric.ball (0 : E3) R)))) ∧
      (∀ η : E3 → E3, IsSmoothCompactVec η → ContinuousOn (fun s : ℝ => ∫ y, inner ℝ (z s y) (η y)) (Icc σ0 S0) ∧
        ∀ (s_seq : ℕ → ℝ) (s : ℝ), (∀ j, s_seq j ∈ Icc (X.σ (sub j)) (X.S (sub j))) → Tendsto s_seq atTop (𝓝 s) →
          Tendsto (fun j => ∫ y, inner ℝ (X.z (sub j) (s_seq j) y) (η y)) atTop (𝓝 (∫ y, inner ℝ (z s y) (η y)))) ∧
      ∀ R : ℝ, 0 < R → Tendsto (fun j => ∫ s in Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : E3) R,
        ‖(if s ∈ Icc (X.σ (sub j)) (X.S (sub j)) then X.z (sub j) s y else 0) - (if s ∈ Icc σ0 S0 then z s y else 0)‖ ^ 2) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C₂, hC₂, hG⟩ := CPath.gR_bound (d₁ := d₁) (κ := κ) (C₁ := C₁) hd0
  have hgr : ∀ n R, 0 ≤ R → ∫⁻ s in Ioo (X.σ n) (X.S n), ∑ i, mss R (fun y => X.g n s y i) ≤ ENNReal.ofReal (C₂ * max R 1 ^ (2 * d)) :=
    fun n R hR => hG _ _ _ (X.P n) (X.r n) (X.r_pos n) (X.T_le n) R hR
  have hmax : ∀ R : ℝ, 0 ≤ R → 0 ≤ max R 1 ^ (2 * d) := fun R hR => Real.rpow_nonneg (le_max_of_le_left hR) _
  have mz : ∀ n, Measurable fun p : ℝ × E3 => X.z n p.1 p.2 := fun n => (X.P n).zR_meas _
  have mg : ∀ n i, Measurable fun p : ℝ × E3 => X.g n p.1 p.2 i := fun n i => (X.P n).gR_meas _ i
  have H4 : ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ n, (∀ s ∈ Icc (X.σ n) (X.S n), MemLp (X.z n s) 2 (volume.restrict (Metric.ball (0 : E3) R)) ∧
      ∫ y in Metric.ball (0 : E3) R, ‖X.z n s y‖ ^ 2 ≤ M) ∧
      ∫ s in Ioo (X.σ n) (X.S n), ∫ y in Metric.ball (0 : E3) R, gradNormSq (X.g n) s y ≤ M := by
    intro R hR
    refine ⟨|C₁| * max R 1 ^ (2 * d) + C₂ * max R 1 ^ (2 * d), fun n => ⟨fun s hs => ⟨((X.P n).zR_mem (X.r_pos n) hs).restrict _, ?_⟩, ?_⟩⟩
    · have hC := (X.P n).C₁_pos
      have hm := hmax R hR.le
      have h6 : 0 ≤ C₂ * max R 1 ^ (2 * d) := by positivity
      rw [abs_of_pos hC]
      refine (mss_real (by positivity) (X.mass_one hd0.le n hs hR.le)).trans ?_
      linarith
    · have hm := hmax R hR.le
      have h6 : 0 ≤ |C₁| * max R 1 ^ (2 * d) := by positivity
      have h7 : ∫ s in Ioo (X.σ n) (X.S n), ∫ y in Metric.ball (0 : E3) R, gradNormSq (X.g n) s y ≤ C₂ * max R 1 ^ (2 * d) := by
        have hn : ∀ s y, 0 ≤ gradNormSq (X.g n) s y := fun s y => Finset.sum_nonneg fun i _ => sq_nonneg _
        refine real_le_of_lint (fun s => integral_nonneg fun y => hn s y) (by positivity) (le_trans (lintegral_mono fun s => ?_) (hgr n R hR.le))
        refine (ofReal_int_le fun y => hn s y).trans (le_of_eq ?_)
        have e1 : ∀ y, ENNReal.ofReal (gradNormSq (X.g n) s y) = ∑ i, ‖X.g n s y i‖ₑ ^ 2 := fun y => by
          rw [gradNormSq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        simp only [e1]
        exact lintegral_finsetSum _ fun i _ => (((mg n i).comp measurable_prodMk_left).enorm.pow_const 2)
      linarith
  have H5 : ∀ η : E3 → E3, IsSmoothCompactVec η → ∀ e > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n, ∀ s ∈ Icc (X.σ n) (X.S n), ∀ t ∈ Icc (X.σ n) (X.S n),
      |s - t| < δ → |(∫ y, inner ℝ (X.z n s y) (η y)) - ∫ y, inner ℝ (X.z n t y) (η y)| < e := by
    intro η hη
    refine equi_all (fun n => (X.P n).zR_cont (X.r_pos n) hη) fun e he => ?_
    obtain ⟨m, L, hB⟩ := exists_testB hη
    obtain ⟨C, hC, hE⟩ := equi (d₁ := d₁) (κ := κ) (C₁ := C₁) hd hd1 hdd hκ.le hB
    -- the terms that tend to zero with the radius
    have hr := X.r_lim
    have l1 : Tendsto (fun n => X.r n ^ (d - 1 / 2)) atTop (𝓝 0) := by
      have := hr.rpow_const (p := d - 1 / 2) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    have l2 : Tendsto (fun n => X.r n ^ (1 - d)) atTop (𝓝 0) := by
      have := hr.rpow_const (p := 1 - d) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    have l3 : Tendsto (fun n => X.r n ^ κ) atTop (𝓝 0) := by
      have := hr.rpow_const (p := κ) (Or.inr hκ.le)
      rwa [Real.zero_rpow hκ.ne'] at this
    have l4 : Tendsto (fun n => C * (X.r n ^ (d - 1 / 2) + X.r n ^ (1 - d) + X.r n ^ κ)) atTop (𝓝 0) := by
      have := ((l1.add l2).add l3).const_mul C
      simpa using this
    have l5 : ∀ᶠ n in atTop, C * (X.r n ^ (d - 1 / 2) + X.r n ^ (1 - d) + X.r n ^ κ) < e / 2 := l4.eventually_lt_const (by linarith)
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (l5.and (X.k_lim.eventually_ge_atTop m))
    refine ⟨(e / (2 * C)) ^ 2, by positivity, J, fun n hn s hs t ht hst => ?_⟩
    obtain ⟨g1, g2⟩ := hJ n hn
    obtain ⟨k', hk'⟩ : ∃ k', X.k n = k' + m := ⟨X.k n - m, by omega⟩
    have hkey : ∀ s ∈ Icc (X.σ n) (X.S n), ∀ t ∈ Icc (X.σ n) (X.S n), s ≤ t → t - s < (e / (2 * C)) ^ 2 →
        |(∫ y, inner ℝ (X.z n t y) (η y)) - ∫ y, inner ℝ (X.z n s y) (η y)| < e := by
      intro s hs t ht hst hlt
      have hTk := X.T_le n
      rw [hk'] at hTk
      have hrk : X.r n = rad (k' + m) := by rw [r, hk']
      have h6 := hE _ _ _ (X.P n) k' hTk s (by rw [← hrk]; exact hs) t (by rw [← hrk]; exact ht) hst
      rw [← hrk] at h6
      have h7 : √(t - s) < e / (2 * C) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hlt
      have h8 : C * √(t - s) < e / 2 := by
        have := mul_lt_mul_of_pos_left h7 hC
        have e2 : C * (e / (2 * C)) = e / 2 := by field_simp
        linarith
      refine h6.trans_lt ?_
      nlinarith
    rcases le_total s t with h | h
    · rw [abs_sub_comm]
      refine hkey s hs t ht h ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hst
      exact hst
    · refine hkey t ht s hs h ?_
      rw [abs_of_nonneg (by linarith)] at hst
      exact hst
  obtain ⟨sub, h1, z, gZ, h2, h3, -, -, h4, h5, -⟩ := local_aubin_lions_compactness_proved X.σ X.S σ0 S0 X.z X.g X.times hσ hS
    (fun n R hR => ⟨(mz n).stronglyMeasurable.aestronglyMeasurable, fun i => by
      rw [memLp_two_iff_lintegral (mg n i).stronglyMeasurable.aestronglyMeasurable,
        lintegral_prod _ ((mg n i).enorm.pow_const 2).aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono fun s => ?_) ((hgr n R hR.le).trans_lt ENNReal.ofReal_lt_top)
      exact Finset.single_le_sum (f := fun i => mss R (fun y => X.g n s y i)) (fun _ _ => zero_le) (Finset.mem_univ i)⟩)
    (fun n => by
      filter_upwards [(X.P n).zR_grad (X.r_pos n)] with s hs using hs.2)
    H4 (fun η hη => ⟨fun n => (X.P n).zR_cont (X.r_pos n) hη, H5 η hη⟩)
  exact ⟨sub, h1, z, h2, h3, h4, h5⟩

end PSeq

end NoFeller.Pth
