-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Path
public import NoFeller.LocalEvent.DriveProb

@[expose] public section

/-!
# The partial sums of the energy on one path

With `u = v + z` one has `u z - z² / 2 = (u² - v²) / 2` and `-2 u z + z² = v² - u²` in every coordinate. So the
one-coordinate identities turn the balance of `v` into a bound for the partial sums of the energy of `u`.
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}

/-- The one-coordinate term whose mean is known. -/
noncomputable def dq (e : J → Dom.torusZero.H) (τ : J → testSpace Dom.torusZero) (μ : J → ℝ)
    (u z : ℝ≥0 → Dom.torusZero.H) (i : J) (s : ℝ≥0) : ℝ :=
  inner ℝ (e i) (u s) * inner ℝ (e i) (z s) - inner ℝ (e i) (z s) ^ 2 / 2
    - timeInt s fun r => Dom.torusZero.drift (u r) (τ i).1 * inner ℝ (e i) (z r)
        - μ i * (inner ℝ (e i) (u r) * inner ℝ (e i) (z r)) + μ i * inner ℝ (e i) (z r) ^ 2

/-- The energy of one coordinate. -/
noncomputable def lam (e : J → Dom.torusZero.H) (μ : J → ℝ) (u : ℝ≥0 → Dom.torusZero.H) (i : J) (s : ℝ≥0) : ℝ :=
  inner ℝ (e i) (u s) ^ 2 / 2 + timeInt s fun r => μ i * inner ℝ (e i) (u r) ^ 2

theorem intOn_cont {g : ℝ≥0 → ℝ} (hg : Continuous g) (s : ℝ≥0) :
    IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc (0 : ℝ) s) :=
  (hg.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc

theorem timeInt_add {f g : ℝ≥0 → ℝ} {s : ℝ≥0} (hf : IntegrableOn (fun r : ℝ => f r.toNNReal) (Icc (0 : ℝ) s))
    (hg : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc (0 : ℝ) s)) :
    timeInt s (fun r => f r + g r) = timeInt s f + timeInt s g := integral_add hf hg

theorem timeInt_sub {f g : ℝ≥0 → ℝ} {s : ℝ≥0} (hf : IntegrableOn (fun r : ℝ => f r.toNNReal) (Icc (0 : ℝ) s))
    (hg : IntegrableOn (fun r : ℝ => g r.toNNReal) (Icc (0 : ℝ) s)) :
    timeInt s (fun r => f r - g r) = timeInt s f - timeInt s g := integral_sub hf hg

variable {h : Dom.torusZero.H} {u z : ℝ≥0 → Dom.torusZero.H}

namespace SubPath

variable (S : SubPath h u z)
include S

theorem ci (w : Dom.torusZero.H) : Continuous fun r => inner ℝ w (u r) := by
  simp only [real_inner_comm _ w]; exact S.uw w

theorem ciz (w : Dom.torusZero.H) : Continuous fun r => inner ℝ w (z r) := by
  simp only [real_inner_comm _ w]; exact S.zw w

theorem part_int (b : Basis e τ μ) (F : Finset J) (s : ℝ≥0) :
    IntegrableOn (fun r : ℝ => part e τ F (u r.toNNReal) (z r.toNNReal)) (Icc (0 : ℝ) s) :=
  integrableOn_of_timeLInt (g := fun r => part e τ F (u r) (z r)) (b.measurable_part F S.um S.zm) (S.part_fin b F s)

theorem wk_int (b : Basis e τ μ) (s : ℝ≥0) :
    IntegrableOn (fun r : ℝ => wk e τ (u r.toNNReal) (z r.toNNReal)) (Icc (0 : ℝ) s) :=
  integrableOn_of_timeLInt (g := fun r => wk e τ (u r) (z r)) (S.wk_meas b) (S.wk_fin b s)

/-- One coordinate. -/
theorem one (b : Basis e τ μ) (i : J) (s : ℝ≥0) : lam e μ u i s = dq e τ μ u z i s
    + inner ℝ (e i) (u s - z s) ^ 2 / 2 + timeInt s (fun r => μ i * inner ℝ (e i) (u r - z r) ^ 2)
      + timeInt s (fun r => inner ℝ (e i) (z r) * flux (u r) (τ i).1) := by
  have c1 := S.ci (e i)
  have c2 := S.ciz (e i)
  have i1 : IntegrableOn (fun r : ℝ => μ i * inner ℝ (e i) (u r.toNNReal - z r.toNNReal) ^ 2) (Icc (0 : ℝ) s) := by
    simp only [inner_sub_right]
    exact intOn_cont (g := fun r => μ i * (inner ℝ (e i) (u r) - inner ℝ (e i) (z r)) ^ 2) (by fun_prop) s
  have i2 : IntegrableOn (fun r : ℝ => μ i * inner ℝ (e i) (u r.toNNReal) ^ 2) (Icc (0 : ℝ) s) :=
    intOn_cont (g := fun r => μ i * inner ℝ (e i) (u r) ^ 2) (by fun_prop) s
  have i3 : IntegrableOn (fun r : ℝ => inner ℝ (e i) (z r.toNNReal) * flux (u r.toNNReal) (τ i).1) (Icc (0 : ℝ) s) := by
    have := S.part_int b {i} s
    simpa only [part, Finset.sum_singleton] using this
  have h1 : timeInt s (fun r => Dom.torusZero.drift (u r) (τ i).1 * inner ℝ (e i) (z r)
        - μ i * (inner ℝ (e i) (u r) * inner ℝ (e i) (z r)) + μ i * inner ℝ (e i) (z r) ^ 2)
      = timeInt s (fun r => μ i * inner ℝ (e i) (u r - z r) ^ 2) - timeInt s (fun r => μ i * inner ℝ (e i) (u r) ^ 2)
        + timeInt s (fun r => inner ℝ (e i) (z r) * flux (u r) (τ i).1) := by
    rw [← timeInt_sub i1 i2, ← timeInt_add (i1.sub i2) i3]
    unfold timeInt
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [b.flux_eq, inner_sub_right]
    ring
  rw [lam, dq, h1, inner_sub_right]
  ring

/-- **The partial sums of the energy.** -/
theorem partial_le (b : Basis e τ μ) (F : Finset J) (s : ℝ≥0) : ∑ i ∈ F, lam e μ u i s
    ≤ ∑ i ∈ F, dq e τ μ u z i s + ‖h‖ ^ 2 / 2
      + timeInt s (fun r => part e τ F (u r) (z r) - wk e τ (u r) (z r)) := by
  have h1 := S.energy b s
  have h2 : ∑ i ∈ F, inner ℝ (e i) (u s - z s) ^ 2 / 2 ≤ ‖u s - z s‖ ^ 2 / 2 := by
    rw [← Finset.sum_div]
    have := b.orth.sum_inner_products_le (u s - z s) (s := F)
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have i1 : ∀ i ∈ F, IntegrableOn (fun r : ℝ => μ i * inner ℝ (e i) (u r.toNNReal - z r.toNNReal) ^ 2) (Icc (0 : ℝ) s) :=
    fun i _ => by
      have c1 := S.ci (e i)
      have c2 := S.ciz (e i)
      simp only [inner_sub_right]
      exact intOn_cont (g := fun r => μ i * (inner ℝ (e i) (u r) - inner ℝ (e i) (z r)) ^ 2) (by fun_prop) s
  have h3 : ∑ i ∈ F, timeInt s (fun r => μ i * inner ℝ (e i) (u r - z r) ^ 2)
      ≤ timeInt s fun r => (Dom.torusZero.dissip (u r - z r)).toReal := by
    unfold timeInt
    rw [← integral_finsetSum _ i1]
    refine integral_mono_ae (integrable_finsetSum _ i1) (integrableOn_of_timeLInt S.vd_meas (S.vd_fin s)) ?_
    have hm : Measurable fun r => Dom.torusZero.dissip (u r - z r) := (measurable_dissip _).comp S.vm
    filter_upwards [ae_of_timeLInt hm (S.vg s)] with r hr
    refine (ENNReal.ofReal_le_iff_le_toReal hr.ne).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (b.pos i).le (sq_nonneg _), b.dissip_eq]
    exact ENNReal.sum_le_tsum F
  have h4 : ∑ i ∈ F, timeInt s (fun r => inner ℝ (e i) (z r) * flux (u r) (τ i).1)
      = timeInt s fun r => part e τ F (u r) (z r) := by
    unfold timeInt part
    rw [← integral_finsetSum]
    intro i _
    have := S.part_int b {i} s
    simp only [part, Finset.sum_singleton] at this
    exact this
  rw [timeInt_sub (S.part_int b F s) (S.wk_int b s), Finset.sum_congr rfl fun i _ => S.one b i s]
  simp only [Finset.sum_add_distrib]
  rw [h4]
  linarith

end SubPath

/-! ### The sum of the energies of the coordinates -/

theorem lam_nonneg (b : Basis e τ μ) (u : ℝ≥0 → Dom.torusZero.H) (i : J) (s : ℝ≥0) : 0 ≤ lam e μ u i s :=
  add_nonneg (by positivity) (integral_nonneg fun _ => mul_nonneg (b.pos i).le (sq_nonneg _))

theorem lam_sum (b : Basis e τ μ) {u : ℝ≥0 → Dom.torusZero.H} (hu : ∀ w, Continuous fun t => inner ℝ (u t) w) (s : ℝ≥0) :
    ∑' i, ENNReal.ofReal (lam e μ u i s)
      = ‖u s‖ₑ ^ 2 / 2 + timeLInt s fun r => Dom.torusZero.dissip (u r) := by
  have hc : ∀ i, Continuous fun r => μ i * inner ℝ (e i) (u r) ^ 2 := fun i => by
    have : Continuous fun r => inner ℝ (e i) (u r) := by simp only [real_inner_comm _ (e i)]; exact hu _
    fun_prop
  have h1 : ∀ i, ENNReal.ofReal (lam e μ u i s) = ENNReal.ofReal (inner ℝ (e i) (u s) ^ 2) / 2
      + timeLInt s fun r => ENNReal.ofReal (μ i * inner ℝ (e i) (u r) ^ 2) := fun i => by
    have h2 : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) s)] fun r : ℝ => μ i * inner ℝ (e i) (u r.toNNReal) ^ 2 :=
      ae_of_all _ fun r => mul_nonneg (b.pos i).le (sq_nonneg _)
    have h3 : 0 ≤ timeInt s fun r => μ i * inner ℝ (e i) (u r) ^ 2 := integral_nonneg_of_ae h2
    have h4 : ENNReal.ofReal (timeInt s fun r => μ i * inner ℝ (e i) (u r) ^ 2)
        = timeLInt s fun r => ENNReal.ofReal (μ i * inner ℝ (e i) (u r) ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal (intOn_cont (hc i) s) h2
    rw [lam, ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, h4]
  simp only [h1]
  rw [ENNReal.tsum_add]
  congr 1
  · simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    congr 1
    rw [enorm_sq', ← (b.hasSum_norm (u s)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (b.hasSum_norm (u s)).summable]
  · unfold timeLInt
    have hm : ∀ i, AEMeasurable (fun r : ℝ => ENNReal.ofReal (μ i * inner ℝ (e i) (u r.toNNReal) ^ 2))
        (volume.restrict (Icc (0 : ℝ) s)) := fun i =>
      ((hc i).comp continuous_real_toNNReal).measurable.ennreal_ofReal.aemeasurable
    rw [← lintegral_tsum hm]
    exact lintegral_congr fun r => (b.dissip_eq _).symm

end NoFeller.Rom
