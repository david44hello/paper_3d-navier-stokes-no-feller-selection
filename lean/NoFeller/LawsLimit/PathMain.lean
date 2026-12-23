-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Extract

@[expose] public section

/-!
# One path along the ultrafilter
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {U : Ultrafilter ℕ} {ι : Type}

/-- What is known of one path of the sequence before the limit is identified. -/
structure PRaw (l : Filter ℕ) (un vn bn : ℕ → ℝ≥0 → D.H) : Prop where
  mun : ∀ n, Measurable (un n)
  mvn : ∀ n, Measurable (vn n)
  mbn : ∀ n, Measurable (bn n)
  bdd : ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ᶠ n in l, (∀ t ≤ T, ‖un n t‖ₑ ≤ M) ∧ timeLInt T (fun r => D.dissip (un n r)) ≤ M
  b_le : ∀ᶠ n in l, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖bn n r.toNNReal‖ₑ ≤ ‖un n r.toNNReal‖ₑ ∧
    D.dissip (bn n r.toNNReal) ≤ D.dissip (un n r.toNNReal)
  cv : ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖vn n r - un n r‖ₑ ^ 2) l (𝓝 0)
  cb : ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖bn n r - un n r‖ₑ ^ 2) l (𝓝 0)

/-- The limit path. -/
structure WLim (l : Filter ℕ) (un : ℕ → ℝ≥0 → D.H) (u : ℝ≥0 → D.H) : Prop where
  bdd : ∀ T M : ℝ≥0, (∀ᶠ n in l, ∀ t ≤ T, ‖un n t‖ₑ ≤ M) → ∀ t ≤ T, ‖u t‖ₑ ≤ M
  cont : ∀ w : D.H, Continuous fun t => (inner ℝ (u t) w : ℝ)
  unif : ∀ w : D.H, UnifTo l (fun n t => (inner ℝ (un n t) w : ℝ)) fun t => inner ℝ (u t) w

theorem WLim.meas {l : Filter ℕ} {un : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H} (h : WLim l un u) : Measurable u :=
  measurable_weak h.cont

variable {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H}

/-- The properties used for the choice of a sequence. -/
def PQ (un : ℕ → ℝ≥0 → D.H) (u : ℝ≥0 → D.H) (M : ℕ → ℝ≥0) (e : ℕ → D.H) (i n : ℕ) : Prop :=
  (∀ T ≤ i, (∀ t ≤ (T : ℝ≥0), ‖un n t‖ₑ ≤ M T) ∧ timeLInt (T : ℝ≥0) (fun r => D.dissip (un n r)) ≤ M T) ∧
    ∀ j ≤ i, ∀ t ≤ (i : ℝ≥0), |(inner ℝ (un n t) (e j) : ℝ) - inner ℝ (u t) (e j)| ≤ 1 / ((i : ℝ) + 1)

theorem pq_eventually {M : ℕ → ℝ≥0} (hM : ∀ T : ℕ, ∀ᶠ n in U, (∀ t ≤ (T : ℝ≥0), ‖un n t‖ₑ ≤ M T) ∧
    timeLInt (T : ℝ≥0) (fun r => D.dissip (un n r)) ≤ M T) (hu : WLim U un u) (e : ℕ → D.H) (i : ℕ) :
    ∀ᶠ n in U, PQ un u M e i n := by
  have h1 := (eventually_all_finite (finite_Iic i)).2 fun T (_ : T ∈ Iic i) => hM T
  have h2 := (eventually_all_finite (finite_Iic i)).2 fun j (_ : j ∈ Iic i) =>
    hu.unif (e j) i (1 / ((i : ℝ) + 1)) (by positivity)
  filter_upwards [h1, h2] with n h3 h4 using ⟨h3, h4⟩

theorem pq_bdd {M : ℕ → ℝ≥0} {e : ℕ → D.H} {φ : ℕ → ℕ} (h : ∀ i, PQ un u M e i (φ i)) (T : ℕ) :
    ∀ᶠ i in atTop, (∀ t ≤ (T : ℝ≥0), ‖un (φ i) t‖ₑ ≤ M T) ∧
      timeLInt (T : ℝ≥0) (fun r => D.dissip (un (φ i) r)) ≤ M T := by
  filter_upwards [eventually_ge_atTop T] with i hi using (h i).1 T hi

theorem enorm_iff {x : D.H} {M : ℝ≥0} : ‖x‖ₑ ≤ M ↔ ‖x‖ ≤ M := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal_iff M.coe_nonneg

theorem pq_weak {M : ℕ → ℝ≥0} (hu : ∀ T : ℕ, ∀ t ≤ (T : ℝ≥0), ‖u t‖ₑ ≤ M T) {e : ℕ → D.H} (he : DenseRange e)
    {φ : ℕ → ℕ} (h : ∀ i, PQ un u M e i (φ i)) (t : ℝ≥0) (w : D.H) :
    Tendsto (fun i => (inner ℝ (un (φ i) t) w : ℝ)) atTop (𝓝 (inner ℝ (u t) w)) := by
  obtain ⟨T, hT⟩ := exists_nat_ge t
  refine weak_of_dense (M := M T) ((pq_bdd h T).mono fun i hi => enorm_iff.1 (hi.1 t hT))
    (enorm_iff.1 (hu T t hT)) he (fun j => ?_) w
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop j] with i hi hj
  rw [Real.dist_eq]
  exact (h i).2 j hj t (hT.trans (by exact_mod_cast hi))

theorem exists_dense_seq_H (D : Dom) : ∃ e : ℕ → D.H, DenseRange e := TopologicalSpace.exists_dense_seq D.H

/-! ### Lower semicontinuity of the dissipation -/

theorem eD_one (u : D.H) : eD D (fun _ => 1) u = D.dissip u := by
  have h1 : Wt (fun _ : E3 => (1 : ℝ)) 1 := ⟨continuous_const, fun _ => zero_le_one, fun _ => le_rfl⟩
  by_cases hu : D.dissip u < ⊤
  · obtain ⟨g, hg, hgd⟩ := exists_weakGrad hu
    rw [eD, ite_eq_left hu, h1.dissipOn_eq hg, hgd, sum_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wsq, ← integral_norm_sq]
    simp
  · rw [eD, ite_eq_right hu, not_lt_top_iff.1 hu]

theorem dissip_lsc {x : ℕ → D.H} {v : D.H}
    (hw : ∀ w : D.H, Tendsto (fun n => (inner ℝ (x n) w : ℝ)) atTop (𝓝 (inner ℝ v w))) :
    D.dissip v ≤ liminf (fun n => D.dissip (x n)) atTop := by
  have h1 : Wt (fun _ : E3 => (1 : ℝ)) 1 := ⟨continuous_const, fun _ => zero_le_one, fun _ => le_rfl⟩
  simpa only [eD_one] using h1.eD_lsc one_pos (fun _ => le_rfl) hw

variable (hU : (U : Filter ℕ) ≤ atTop)
include hU

/-- The bounds of the limit path. -/
theorem ubdd (h : PRaw U un vn bn) (hu : WLim U un u) (T : ℝ≥0) :
    ∃ M : ℝ≥0, (∀ t ≤ T, ‖u t‖ₑ ≤ M) ∧ timeLInt T (fun r => D.dissip (u r)) ≤ M := by
  choose M hM using fun T : ℕ => h.bdd T
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  have hub : ∀ T : ℕ, ∀ t ≤ (T : ℝ≥0), ‖u t‖ₑ ≤ M T := fun T => hu.bdd T (M T) ((hM T).mono fun n hn => hn.1)
  refine ⟨M T', fun t ht => hub T' t (ht.trans hT'), (timeLInt_mono_time hT').trans ?_⟩
  obtain ⟨e, he⟩ := exists_dense_seq_H D
  obtain ⟨φ, -, hφ⟩ := exists_extract hU (pq_eventually hM hu e)
  have hw := pq_weak hub he hφ
  calc timeLInt (T' : ℝ≥0) (fun r => D.dissip (u r))
      ≤ ∫⁻ r in Icc (0 : ℝ) (T' : ℝ≥0), liminf (fun i => D.dissip (un (φ i) r.toNNReal)) atTop :=
        lintegral_mono fun r => dissip_lsc (hw r.toNNReal)
    _ ≤ liminf (fun i => timeLInt (T' : ℝ≥0) fun r => D.dissip (un (φ i) r)) atTop :=
        lintegral_liminf_le fun i => (measurable_dissip D).comp ((h.mun _).comp measurable_real_toNNReal)
    _ ≤ liminf (fun _ => (M T' : ℝ≥0∞)) atTop :=
        liminf_le_liminf ((pq_bdd hφ T').mono fun i hi => hi.2)
    _ = M T' := liminf_const _

/-- **Strong convergence on balls.** -/
theorem ultra_local (h : PRaw U un vn bn) (hu : WLim U un u) (T : ℝ≥0) (R : ℝ) :
    Tendsto (fun n => timeLInt T fun r => bsq D R (un n r - u r).1) U (𝓝 0) := by
  choose M hM using fun T : ℕ => h.bdd T
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  have hub : ∀ T : ℕ, ∀ t ≤ (T : ℝ≥0), ‖u t‖ₑ ≤ M T := fun T => hu.bdd T (M T) ((hM T).mono fun n hn => hn.1)
  obtain ⟨K, -, hK⟩ := ubdd hU h hu T
  obtain ⟨e, he⟩ := exists_dense_seq_H D
  refine ultra_of_seq hU (Q := fun i n => PQ un u M e i n ∧ (∀ t ≤ T, ‖un n t‖ₑ ≤ M T') ∧
    timeLInt T (fun r => D.dissip (un n r)) ≤ M T') (fun i => (pq_eventually hM hu e i).and
      ((hM T').mono fun n hn => ⟨fun t ht => hn.1 t (ht.trans hT'), (timeLInt_mono_time hT').trans hn.2⟩)) ?_
  intro φ _ hφ
  have hw := pq_weak hub he fun i => (hφ i).1
  refine local_strong (fun i => (h.mun _).sub hu.meas) (M := 2 * M T') (K := 2 * M T' + 2 * K) (fun i r hr => ?_)
    (fun i => ?_) (fun r _ w => ?_) R
  · have h1 := enorm_iff.1 ((hφ i).2.1 r hr)
    have h2 := enorm_iff.1 (hub T' r (hr.trans hT'))
    refine (norm_sub_le _ _).trans ?_
    push_cast; linarith
  · have m1 : Measurable fun r => 2 * D.dissip (un (φ i) r) := ((measurable_dissip D).comp (h.mun _)).const_mul _
    calc _ ≤ timeLInt T fun r => 2 * D.dissip (un (φ i) r) + 2 * D.dissip (u r) :=
          timeLInt_mono_fun fun r _ => dissip_sub_le _ _
      _ = 2 * (timeLInt T fun r => D.dissip (un (φ i) r)) + 2 * timeLInt T fun r => D.dissip (u r) := by
          rw [timeLInt_add_fun m1, timeLInt_const_mul (by norm_num), timeLInt_const_mul (by norm_num)]
      _ ≤ _ := by
          push_cast
          gcongr
          exact (hφ i).2.2
  · have h1 := (hw r w).sub_const (inner ℝ (u r) w)
    rw [sub_self] at h1
    refine h1.congr fun i => ?_
    exact (inner_sub_left _ _ _).symm

/-- On the torus this is strong convergence. -/
theorem ultra_torus (hD : D ≠ .space) (h : PRaw U un vn bn) (hu : WLim U un u) (T : ℝ≥0) :
    Tendsto (fun n => timeLInt T fun r => ‖un n r - u r‖ₑ ^ 2) U (𝓝 0) := by
  have h1 : ∀ w : D.H, bsq D 2 w.1 = ‖w‖ₑ ^ 2 := fun w => by
    have h2 : ‖w‖ₑ ^ 2 = ∫⁻ x, ‖w.1 x‖ₑ ^ 2 ∂D.vol := Stp.enorm_sq_Lp w.1
    rw [h2, bsq]
    have h3 : ∀ᵐ x ∂D.vol, x ∈ Metric.ball (0 : E3) 2 := by
      filter_upwards [ae_mem_cell D] with x hx
      have hx' : x ∈ cube := by cases D <;> first | exact absurd rfl hD | exact hx
      rw [mem_ball_zero_iff]
      exact (cube_norm_le hx').trans_lt (by norm_num)
    rw [Measure.restrict_eq_self_of_ae_mem h3]
  simpa only [h1] using ultra_local hU h hu T 2

/-- The path data with the limit. -/
theorem pconv_of (h : PRaw U un vn bn) (hu : WLim U un u)
    (hs : ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ‖un n r - u r‖ₑ ^ 2) U (𝓝 0)) :
    PConv U un vn bn u :=
  ⟨h.mun, h.mvn, h.mbn, hu.meas, h.bdd, h.b_le, ubdd hU h hu, hs, h.cv, h.cb⟩

variable [Countable ι]

/-- **The energy inequality of the limit path.** -/
theorem energy_ultra (h : PConv U un vn bn u) (hu : WLim U un u) (Φ : Diffusion D ι) {F : ℕ → Set ι}
    (hF : ∀ k, ∀ᶠ n in atTop, k ∈ F n) {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c) (hχ' : WD χ c)
    {pn : ℕ → ℝ≥0 → E3 → ℝ} {p : ℝ≥0 → E3 → ℝ} (hpnm : ∀ n, Measurable fun z : ℝ≥0 × E3 => pn n z.1 z.2)
    (hpm : Measurable fun z : ℝ≥0 × E3 => p z.1 z.2)
    (hpn : ∀ᶠ n in U, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      D.IsPressure₂ (un n r.toNNReal) (bn n r.toNNReal) (pn n r.toNNReal))
    (hp : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal))
    (hzero : Tendsto (fun n => un n 0) U (𝓝 (u 0))) {Nn : ℕ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ} (hN : UnifTo U Nn N)
    {e : ℕ → ℝ≥0 → ℝ≥0∞} (he : ∀ T : ℕ, Tendsto (fun n => e n T) U (𝓝 0))
    (hE : ∀ᶠ n in U, ∀ T : ℕ, (∀ t ≤ (T : ℝ≥0),
        EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) 0 t) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t, s.toNNReal ≤ t → t ≤ (T : ℝ≥0) →
        EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) s.toNNReal t) :
    (∀ t, EnergyIneq Φ χ u p N 0 t) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ≥ s.toNNReal, EnergyIneq Φ χ u p N s.toNNReal t := by
  choose M hM using fun T : ℕ => h.bdd T
  have hub : ∀ T : ℕ, ∀ t ≤ (T : ℝ≥0), ‖u t‖ₑ ≤ M T := fun T => hu.bdd T (M T) ((hM T).mono fun n hn => hn.1)
  obtain ⟨d, hd⟩ := exists_dense_seq_H D
  -- the small quantities
  have small : ∀ {x : ℕ → ℝ≥0∞}, Tendsto x U (𝓝 0) → ∀ i : ℕ, ∀ᶠ n in U, x n ≤ ((i : ℝ≥0∞) + 1)⁻¹ :=
    fun hx i => (ENNReal.tendsto_nhds_zero.1 hx) _ (by simp)
  have back : ∀ {x : ℕ → ℝ≥0∞}, (∀ᶠ i : ℕ in atTop, x i ≤ ((i : ℝ≥0∞) + 1)⁻¹) → Tendsto x atTop (𝓝 0) := fun hx => by
    refine tendsto_zero_of_le ?_ hx
    have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun i => ?_
    simp
  have hz : Tendsto (fun n => ‖un n 0 - u 0‖ₑ) U (𝓝 0) := tendsto_iff_enorm_sub_tendsto_zero.1 hzero
  let Q : ℕ → ℕ → Prop := fun i n => (PQ un u M d i n ∧ (∀ t ≤ (i : ℝ≥0), |Nn n t - N t| ≤ 1 / ((i : ℝ) + 1))) ∧
    ((timeLInt (i : ℝ≥0) (fun r => ‖un n r - u r‖ₑ ^ 2) ≤ ((i : ℝ≥0∞) + 1)⁻¹ ∧
      timeLInt (i : ℝ≥0) (fun r => ‖vn n r - un n r‖ₑ ^ 2) ≤ ((i : ℝ≥0∞) + 1)⁻¹ ∧
      timeLInt (i : ℝ≥0) (fun r => ‖bn n r - un n r‖ₑ ^ 2) ≤ ((i : ℝ≥0∞) + 1)⁻¹ ∧
      ‖un n 0 - u 0‖ₑ ≤ ((i : ℝ≥0∞) + 1)⁻¹) ∧ ∀ T ≤ i, e n T ≤ ((i : ℝ≥0∞) + 1)⁻¹) ∧
    ((∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖bn n r.toNNReal‖ₑ ≤ ‖un n r.toNNReal‖ₑ ∧
      D.dissip (bn n r.toNNReal) ≤ D.dissip (un n r.toNNReal)) ∧
      (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        D.IsPressure₂ (un n r.toNNReal) (bn n r.toNNReal) (pn n r.toNNReal)) ∧
      ∀ T : ℕ, (∀ t ≤ (T : ℝ≥0), EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) 0 t) ∧
        ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t, s.toNNReal ≤ t → t ≤ (T : ℝ≥0) →
          EnergyIneq₂ Φ (F n) χ (un n) (vn n) (bn n) (pn n) (Nn n) (e n T) s.toNNReal t)
  have hQ : ∀ i, ∀ᶠ n in U, Q i n := fun i => by
    refine ((pq_eventually hM hu d i).and (hN i _ (by positivity))).and (((small (h.cu i) i).and
      ((small (h.cv i) i).and ((small (h.cb i) i).and (small hz i)))).and ?_ |>.and (h.b_le.and (hpn.and hE)))
    exact (eventually_all_finite (finite_Iic i)).2 fun T _ => small (he T) i
  obtain ⟨φ, hφ, hφ'⟩ := exists_extract hU hQ
  have hφt := hφ.tendsto_atTop
  have hT : ∀ {x : ℕ → ℝ≥0 → ℝ≥0∞}, (∀ i : ℕ, timeLInt (i : ℝ≥0) (x i) ≤ ((i : ℝ≥0∞) + 1)⁻¹) → ∀ T : ℝ≥0,
      Tendsto (fun i => timeLInt T (x i)) atTop (𝓝 0) := fun {x} hx T => by
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    refine back ?_
    filter_upwards [eventually_ge_atTop T'] with i hi
    exact (timeLInt_mono_time (hT'.trans (by exact_mod_cast hi))).trans (hx i)
  have hconv : PConv atTop (fun i => un (φ i)) (fun i => vn (φ i)) (fun i => bn (φ i)) u :=
    { mun := fun i => h.mun _
      mvn := fun i => h.mvn _
      mbn := fun i => h.mbn _
      mu := h.mu
      bdd := fun T => by
        obtain ⟨T', hT'⟩ := exists_nat_ge T
        exact ⟨M T', (pq_bdd (fun i => (hφ' i).1.1) T').mono fun i hi =>
          ⟨fun t ht => hi.1 t (ht.trans hT'), (timeLInt_mono_time hT').trans hi.2⟩⟩
      b_le := Eventually.of_forall fun i => (hφ' i).2.2.1
      ubdd := h.ubdd
      cu := hT fun i => (hφ' i).2.1.1.1
      cv := hT fun i => (hφ' i).2.1.1.2.1
      cb := hT fun i => (hφ' i).2.1.1.2.2.1 }
  refine energy_limit hconv Φ (F := fun i => F (φ i)) (fun k => hφt.eventually (hF k)) hχ hχ'
    (pn := fun i => pn (φ i)) (fun i => hpnm _) hpm (Eventually.of_forall fun i => (hφ' i).2.2.2.1) hp
    (pq_weak hub hd fun i => (hφ' i).1.1) ?_ (Nn := fun i => Nn (φ i)) (N := N) (fun t => ?_)
    (e := fun i => e (φ i)) (fun T => ?_) (Eventually.of_forall fun i => (hφ' i).2.2.2.2)
  · exact tendsto_iff_enorm_sub_tendsto_zero.2 (back (Eventually.of_forall fun i => (hφ' i).2.1.1.2.2.2))
  · obtain ⟨T', hT'⟩ := exists_nat_ge t
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop T'] with i hi
    rw [Real.dist_eq]
    exact (hφ' i).1.2 t (hT'.trans (by exact_mod_cast hi))
  · refine back ?_
    filter_upwards [eventually_ge_atTop T] with i hi using (hφ' i).2.1.2 T hi

end NoFeller.Lim
