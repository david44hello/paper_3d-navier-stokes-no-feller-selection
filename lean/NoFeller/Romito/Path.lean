-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Romito.Spec
public import NoFeller.Romito.Coord
public import NoFeller.LocalEvent.EnergyPath

@[expose] public section

/-!
# One path of a heat-subtracted solution

The energy balance of `v = u - z` holds at all times, and it bounds the partial sums of the energy of `u` by the
one-coordinate terms, half the square of the datum, and an error that tends to zero.
-/

namespace NoFeller.Rom

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Lim
open scoped ENNReal NNReal Topology

variable {J : Set ℕ} {e : J → Dom.torusZero.H} {τ : J → testSpace Dom.torusZero} {μ : J → ℝ}

/-! ### The transport term as a measurable function -/

/-- The partial sums of the transport term. -/
noncomputable def part (e : J → Dom.torusZero.H) (τ : J → testSpace Dom.torusZero) (F : Finset J)
    (u z : Dom.torusZero.H) : ℝ := ∑ i ∈ F, inner ℝ (e i) z * flux u (τ i).1

theorem exists_seqF (J : Set ℕ) : ∃ f : ℕ → Finset J, Tendsto f atTop atTop := exists_seq_tendsto _

/-- A sequence of finite sets that exhausts the basis. -/
noncomputable def seqF (J : Set ℕ) : ℕ → Finset J := (exists_seqF J).choose

theorem seqF_tendsto (J : Set ℕ) : Tendsto (seqF J) atTop atTop := (exists_seqF J).choose_spec

/-- The transport term `∫ u ((u·∇) z)`, as a measurable function. -/
noncomputable def wk (e : J → Dom.torusZero.H) (τ : J → testSpace Dom.torusZero) (u z : Dom.torusZero.H) : ℝ :=
  limsup (fun n => part e τ (seqF J n) u z) atTop

theorem Basis.flux_eq (b : Basis e τ μ) (u : Dom.torusZero.H) (i : J) :
    flux u (τ i).1 = Dom.torusZero.drift u (τ i).1 + μ i * inner ℝ (e i) u := by
  rw [b.drift_eq]; ring

theorem Basis.continuous_flux (b : Basis e τ μ) (i : J) : Continuous fun u => flux u (τ i).1 := by
  simp only [b.flux_eq]
  exact (path_drift_continuous (τ i).2.1).add (continuous_const.mul (continuous_const.inner continuous_id))

theorem Basis.measurable_part (b : Basis e τ μ) (F : Finset J) {α : Type*} [MeasurableSpace α]
    {u z : α → Dom.torusZero.H} (hu : Measurable u) (hz : Measurable z) :
    Measurable fun r => part e τ F (u r) (z r) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h1 : Continuous fun w : Dom.torusZero.H => inner ℝ (e i) w := continuous_const.inner continuous_id
  exact (h1.measurable.comp hz).mul ((b.continuous_flux i).measurable.comp hu)

theorem Basis.measurable_wk (b : Basis e τ μ) {α : Type*} [MeasurableSpace α]
    {u z : α → Dom.torusZero.H} (hu : Measurable u) (hz : Measurable z) :
    Measurable fun r => wk e τ (u r) (z r) :=
  Measurable.limsup fun n => b.measurable_part (seqF J n) hu hz

theorem Basis.wk_eq (b : Basis e τ μ) {u z : Dom.torusZero.H} (hu : Dom.torusZero.dissip u < ⊤) (hz : Dom.torusZero.dissip z < ⊤) :
    wk e τ u z = Dom.torusZero.work u u z := ((b.flux_tendsto hu hz).comp (seqF_tendsto J)).limsup_eq

theorem young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ (3 / 4 : ℝ) * y ^ (1 / 2 : ℝ) ≤ x + y ^ 2 := by
  have h1 : y ^ (1 / 2 : ℝ) = (y ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hm : 0 ≤ x + y ^ 2 := by positivity
  rw [h1]
  calc x ^ (3 / 4 : ℝ) * (y ^ 2) ^ (1 / 4 : ℝ) ≤ (x + y ^ 2) ^ (3 / 4 : ℝ) * (x + y ^ 2) ^ (1 / 4 : ℝ) := by
        gcongr
        · exact le_add_of_nonneg_right (sq_nonneg y)
        · exact le_add_of_nonneg_left hx
    _ = x + y ^ 2 := by rw [← Real.rpow_add_of_nonneg hm (by norm_num) (by norm_num)]; norm_num

/-- The dominating function. -/
noncomputable def domi (C : ℝ) (u z : Dom.torusZero.H) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (1 + ‖u‖)) * (Dom.torusZero.dissip u + Dom.torusZero.dissip z ^ 2)

theorem Basis.bounds (b : Basis e τ μ) : ∃ C : ℝ, 0 < C ∧ ∀ u z : Dom.torusZero.H,
    (∀ F, ‖part e τ F u z‖ₑ ≤ domi C u z) ∧ ‖wk e τ u z‖ₑ ≤ domi C u z := by
  obtain ⟨C, hC, h⟩ := b.flux_bound
  refine ⟨C + 1, by positivity, fun u z => ?_⟩
  have hK : ENNReal.ofReal ((C + 1) * (1 + ‖u‖)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  by_cases hu : Dom.torusZero.dissip u = ⊤
  · have : domi (C + 1) u z = ⊤ := by rw [domi, hu, top_add, ENNReal.mul_top hK]
    simp [this]
  by_cases hz : Dom.torusZero.dissip z = ⊤
  · have : domi (C + 1) u z = ⊤ := by
      rw [domi, hz, ENNReal.top_pow two_ne_zero, add_top, ENNReal.mul_top hK]
    simp [this]
  have h0 : ∀ F, |part e τ F u z| ≤ (C + 1) * (1 + ‖u‖) * ((Dom.torusZero.dissip u).toReal + (Dom.torusZero.dissip z).toReal ^ 2) := fun F => by
    refine (h u z (lt_top_iff_ne_top.2 hu) (lt_top_iff_ne_top.2 hz) F).trans ?_
    have h1 := young (ENNReal.toReal_nonneg (a := Dom.torusZero.dissip u)) (ENNReal.toReal_nonneg (a := Dom.torusZero.dissip z))
    have h2 : ‖u‖ ^ (1 / 2 : ℝ) ≤ 1 + ‖u‖ := by
      calc ‖u‖ ^ (1 / 2 : ℝ) ≤ (1 + ‖u‖) ^ (1 / 2 : ℝ) := by gcongr; linarith
        _ ≤ (1 + ‖u‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by norm_num)
        _ = _ := Real.rpow_one _
    calc C * (‖u‖ ^ (1 / 2 : ℝ) * (Dom.torusZero.dissip u).toReal ^ (3 / 4 : ℝ)) * (Dom.torusZero.dissip z).toReal ^ (1 / 2 : ℝ)
        = C * ‖u‖ ^ (1 / 2 : ℝ) * ((Dom.torusZero.dissip u).toReal ^ (3 / 4 : ℝ) * (Dom.torusZero.dissip z).toReal ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (C + 1) * (1 + ‖u‖) * ((Dom.torusZero.dissip u).toReal + (Dom.torusZero.dissip z).toReal ^ 2) := by
          gcongr
          linarith
  have e : domi (C + 1) u z
      = ENNReal.ofReal ((C + 1) * (1 + ‖u‖) * ((Dom.torusZero.dissip u).toReal + (Dom.torusZero.dissip z).toReal ^ 2)) := by
    rw [domi, ENNReal.ofReal_mul (p := (C + 1) * (1 + ‖u‖)) (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu, ENNReal.ofReal_toReal hz]
  have e' : ∀ x : ℝ, |x| ≤ (C + 1) * (1 + ‖u‖) * ((Dom.torusZero.dissip u).toReal + (Dom.torusZero.dissip z).toReal ^ 2) →
      ‖x‖ₑ ≤ domi (C + 1) u z := fun x hx => by
    rw [e, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx
  refine ⟨fun F => e' _ (h0 F), e' _ ?_⟩
  rw [b.wk_eq (lt_top_iff_ne_top.2 hu) (lt_top_iff_ne_top.2 hz)]
  exact le_of_tendsto (b.flux_tendsto (lt_top_iff_ne_top.2 hu) (lt_top_iff_ne_top.2 hz)).abs
    (Eventually.of_forall h0)

/-! ### Paths -/

/-- What is used of one path. -/
structure SubPath (h : Dom.torusZero.H) (u z : ℝ≥0 → Dom.torusZero.H) : Prop where
  uw : ∀ w, Continuous fun t => inner ℝ (u t) w
  zw : ∀ w, Continuous fun t => inner ℝ (z t) w
  u0 : u 0 = h
  z0 : z 0 = 0
  ug : ∀ T, timeLInt T (fun r => Dom.torusZero.dissip (u r)) < ⊤
  zg : ∀ T, timeLInt T (fun r => Dom.torusZero.dissip (z r) ^ 2) < ⊤
  vg : ∀ T, timeLInt T (fun r => Dom.torusZero.dissip (u r - z r)) < ⊤
  bal : ∀ n, Dom.torusZero.balance (fun r => u r - z r) z (TopologicalSpace.denseSeq ℝ≥0 n)
    ≤ Dom.torusZero.balance (fun r => u r - z r) z 0

variable {h : Dom.torusZero.H} {u z : ℝ≥0 → Dom.torusZero.H}

theorem measurable_wp {u : ℝ≥0 → Dom.torusZero.H} (hw : ∀ w, Continuous fun t => inner ℝ (u t) w) : Measurable u := by
  have h1 := (measurable_path hw).comp NNReal.continuous_coe.measurable
  have h2 : (fun r : ℝ => u r.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) = u := by funext t; simp
  rwa [h2] at h1

theorem timeInt_zero (f : ℝ≥0 → ℝ) : timeInt 0 f = 0 := by simp [timeInt]

theorem ae_of_timeLInt {T : ℝ≥0} {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (h : timeLInt T g < ⊤) :
    ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), g r.toNNReal < ⊤ :=
  ae_lt_top (hg.comp measurable_real_toNNReal) h.ne

namespace SubPath

variable (S : SubPath h u z)
include S

theorem um : Measurable u := measurable_wp S.uw

theorem zm : Measurable z := measurable_wp S.zw

theorem vw (w : Dom.torusZero.H) : Continuous fun t => inner ℝ (u t - z t) w := by
  simp only [inner_sub_left]
  exact (S.uw w).sub (S.zw w)

theorem vm : Measurable fun t => u t - z t := measurable_wp S.vw

theorem u_bdd (T : ℝ≥0) : ∃ R, 0 ≤ R ∧ ∀ t ≤ T, ‖u t‖ ≤ R := by
  haveI := completeSpace_H Dom.torusZero
  obtain ⟨R, h0, h1⟩ := weakCurve_bounded S.uw (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))
  exact ⟨R, h0, fun t ht => h1 t ⟨zero_le, ht⟩⟩

theorem domi_fin (C : ℝ) (hC : 0 < C) (T : ℝ≥0) : timeLInt T (fun r => domi C (u r) (z r)) < ⊤ := by
  obtain ⟨R, h0, h1⟩ := S.u_bdd T
  have h2 : timeLInt T (fun r => domi C (u r) (z r)) ≤ timeLInt T fun r =>
      ENNReal.ofReal (C * (1 + R)) * (Dom.torusZero.dissip (u r) + Dom.torusZero.dissip (z r) ^ 2) := timeLInt_mono_fun fun r hr => by
    unfold domi
    gcongr
    exact h1 r hr
  refine h2.trans_lt ?_
  have hm : Measurable fun r => Dom.torusZero.dissip (u r) := (measurable_dissip Dom.torusZero).comp S.um
  have hm' : Measurable fun r : ℝ => Dom.torusZero.dissip (u r.toNNReal) := hm.comp measurable_real_toNNReal
  simp only [timeLInt] at *
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm']
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨S.ug T, S.zg T⟩)

theorem wk_meas (b : Basis e τ μ) : Measurable fun r => wk e τ (u r) (z r) := b.measurable_wk S.um S.zm

theorem wk_fin (b : Basis e τ μ) (T : ℝ≥0) : timeLInt T (fun r => ‖wk e τ (u r) (z r)‖ₑ) < ⊤ := by
  obtain ⟨C, hC, h1⟩ := b.bounds
  exact (timeLInt_mono_fun fun r _ => (h1 (u r) (z r)).2).trans_lt (S.domi_fin C hC T)

theorem part_fin (b : Basis e τ μ) (F : Finset J) (T : ℝ≥0) : timeLInt T (fun r => ‖part e τ F (u r) (z r)‖ₑ) < ⊤ := by
  obtain ⟨C, hC, h1⟩ := b.bounds
  exact (timeLInt_mono_fun fun r _ => (h1 (u r) (z r)).1 F).trans_lt (S.domi_fin C hC T)

theorem vd_meas : Measurable fun r => (Dom.torusZero.dissip (u r - z r)).toReal := ((measurable_dissip Dom.torusZero).comp S.vm).ennreal_toReal

theorem vd_fin (T : ℝ≥0) : timeLInt T (fun r => ‖(Dom.torusZero.dissip (u r - z r)).toReal‖ₑ) < ⊤ := by
  refine (timeLInt_mono_fun fun r _ => ?_).trans_lt (S.vg T)
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem ae_fin (T : ℝ≥0) : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T),
    Dom.torusZero.dissip (u r.toNNReal) < ⊤ ∧ Dom.torusZero.dissip (z r.toNNReal) < ⊤ := by
  have hm : Measurable fun r => Dom.torusZero.dissip (u r) := (measurable_dissip Dom.torusZero).comp S.um
  have hm' : Measurable fun r => Dom.torusZero.dissip (z r) ^ 2 := ((measurable_dissip Dom.torusZero).comp S.zm).pow_const 2
  filter_upwards [ae_of_timeLInt hm (S.ug T), ae_of_timeLInt hm' (S.zg T)] with r h1 h2
  exact ⟨h1, (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero⟩

/-- **The energy balance at all times.** -/
theorem energy (b : Basis e τ μ) (t : ℝ≥0) :
    ‖u t - z t‖ ^ 2 / 2 + timeInt t (fun r => (Dom.torusZero.dissip (u r - z r)).toReal)
      + timeInt t (fun r => wk e τ (u r) (z r)) ≤ ‖h‖ ^ 2 / 2 := by
  have hb0 : Dom.torusZero.balance (fun r => u r - z r) z 0 = ‖h‖ ^ 2 / 2 := by
    simp [Dom.balance, timeInt_zero, S.u0, S.z0]
  have h1 : ∀ s, Dom.torusZero.balance (fun r => u r - z r) z s = ‖u s - z s‖ ^ 2 / 2
      + timeInt s (fun r => (Dom.torusZero.dissip (u r - z r)).toReal) + timeInt s (fun r => wk e τ (u r) (z r)) := fun s => by
    have h2 : timeInt s (fun r => Dom.torusZero.work (z r) (u r - z r + z r) (u r - z r))
        = -timeInt s fun r => wk e τ (u r) (z r) := by
      unfold timeInt
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [S.ae_fin s] with r hr
      rw [sub_add_cancel, work_cancel hr.1 hr.2, b.wk_eq hr.1 hr.2]
    rw [Dom.balance, h2, sub_neg_eq_add]
  have c1 := continuous_timeInt S.vd_meas S.vd_fin
  have c2 := continuous_timeInt (S.wk_meas b) (S.wk_fin b)
  set f : ℝ≥0 → ℝ := fun s => inner ℝ (u s - z s) (u t - z t) - ‖u t - z t‖ ^ 2 / 2
    + timeInt s (fun r => (Dom.torusZero.dissip (u r - z r)).toReal) + timeInt s (fun r => wk e τ (u r) (z r)) with hf
  have hfc : Continuous f := (((S.vw _).sub continuous_const).add c1).add c2
  have hft : f t = ‖u t - z t‖ ^ 2 / 2 + timeInt t (fun r => (Dom.torusZero.dissip (u r - z r)).toReal)
      + timeInt t (fun r => wk e τ (u r) (z r)) := by
    simp only [hf, real_inner_self_eq_norm_sq]
    ring
  rw [← hft]
  by_contra h3
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    (isOpen_lt continuous_const hfc) ⟨t, not_le.1 h3⟩
  have h4 := S.bal n
  rw [h1, hb0] at h4
  set s := TopologicalSpace.denseSeq ℝ≥0 n with hs
  have h5 : ‖h‖ ^ 2 / 2 < f s := hn
  have h6 : inner ℝ (u s - z s) (u t - z t) ≤ ‖u s - z s‖ ^ 2 / 2 + ‖u t - z t‖ ^ 2 / 2 := by
    have := real_inner_le_norm (u s - z s) (u t - z t)
    nlinarith [sq_nonneg (‖u s - z s‖ - ‖u t - z t‖)]
  simp only [hf] at h5
  linarith

end SubPath

end NoFeller.Rom
