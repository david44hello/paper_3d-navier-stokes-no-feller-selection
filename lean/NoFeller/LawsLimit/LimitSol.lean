-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.Strong

@[expose] public section

/-!
# The limit solution along an ultrafilter
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth NoFeller.Loeb
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {D : Dom} {ι : Type} {Φ : Diffusion D ι}

/-! ### The weights of the energy inequality -/

theorem test_iter_bdd (k : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E3 → G}, D.IsTest φ →
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ C := by
  induction k with
  | zero =>
    intro G _ _ φ hφ
    obtain ⟨C, -, hC⟩ := hφ.bdd
    exact ⟨C, fun x => by rw [norm_iteratedFDeriv_zero]; exact hC x⟩
  | succ k ih =>
    intro G _ _ φ hφ
    obtain ⟨C, hC⟩ := ih (isTest_fd hφ)
    exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_fderiv]; exact hC x⟩

theorem weight_bdd {χ : E3 → ℝ} (hχ : D.IsWeight χ) : D.IsBddWeight χ := by
  rcases hχ with ⟨h1, h2⟩ | rfl
  · exact ⟨h1.smooth, h2, fun k => test_iter_bdd k h1, h1.periodic⟩
  · refine ⟨contDiff_const, fun _ => zero_le_one, fun k => ⟨1, fun x => ?_⟩, fun _ _ _ => rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp

theorem timeInt_eq_from (t : ℝ≥0) (g : ℝ≥0 → ℝ) : timeInt t g = timeIntFrom 0 t g := by
  rw [timeInt, timeIntFrom, integral_Icc_eq_integral_Ioc]; rfl

/-- Convergence of the integrals from time zero, along any filter. -/
theorem timeInt_tendsto {l : Filter ℕ} {fn : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (hfn : ∀ n, Measurable (fn n))
    (hf : Measurable f) {t : ℝ≥0} (hfi : timeLInt t (fun r => ‖f r‖ₑ) < ⊤)
    (h : Tendsto (fun n => timeLInt t fun r => ‖fn n r - f r‖ₑ) l (𝓝 0)) :
    Tendsto (fun n => timeInt t (fn n)) l (𝓝 (timeInt t f)) := by
  refine tendsto_of_ofReal_abs ?_ h
  filter_upwards [(tendsto_order.1 h).2 ⊤ (by simp)] with n hn
  refine abs_timeInt_sub_le (hfn n) hf ?_ hfi
  have h1 : timeLInt t (fun r => ‖fn n r‖ₑ) ≤ timeLInt t fun r => ‖fn n r - f r‖ₑ + ‖f r‖ₑ :=
    timeLInt_mono_fun fun r _ => by
      have := enorm_add_le (fn n r - f r) (f r)
      rwa [sub_add_cancel] at this
  refine h1.trans_lt ?_
  rw [timeLInt_add_fun' hf.enorm]
  exact ENNReal.add_lt_top.2 ⟨hn, hfi⟩

variable {h : D.H} {hn : ℕ → D.H} {Ωn : ℕ → Type} [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}
  {ℱn : ∀ n, Filtration ℝ≥0 (mn n)} {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {F : ℕ → Set ι}
  {un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H} {pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ} [Countable ι]

theorem ASeq.ae_v8 (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ N : ℝ≥0, ∀ᶠ n in U, timeLInt (T : ℝ≥0) (fun r => ‖vn n r (ω n)‖ₑ ^ 8) ≤ N :=
  ae_all_iff.2 fun T => by
    obtain ⟨C, hC⟩ := A.mean_v T
    refine L.ae_lt_top (X := fun n ω => timeLInt (T : ℝ≥0) fun r => ‖vn n r ω‖ₑ ^ 8) (fun n => ?_) (c := C) (by simp)
      (Eventually.of_forall hC)
    exact (measurable_timeLInt_joint (f := fun r ω => ‖vn n r ω‖ₑ ^ 8)
      ((prog_measurable (A.vprog n)).enorm.pow_const 8)).comp (measurable_const.prodMk measurable_id)

theorem prog_comp {Ω : Type} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → D.H}
    (hu : IsProgressive ℱ u) {g : D.H → ℝ} (hg : Continuous g) : IsProgressive ℱ fun r ω => g (u r ω) :=
  fun i => hg.measurable.comp (hu i)

/-- Integrands that are bounded by the energy are square integrable in time. -/
theorem fin_of_bound {u : ℝ≥0 → D.H} (hu : ∀ T : ℝ≥0, ∃ M : ℝ≥0, (∀ t ≤ T, ‖u t‖ₑ ≤ M) ∧
    timeLInt T (fun r => D.dissip (u r)) ≤ M) {a : D.H → ℝ≥0∞} {q : ℝ≥0 → ℝ≥0}
    (ha : ∀ v (M : ℝ≥0), ‖v‖ₑ ≤ M → a v ≤ q M) (T : ℝ≥0) : timeLInt T (fun r => a (u r)) < ⊤ := by
  obtain ⟨M, hM, -⟩ := hu T
  refine lt_of_le_of_lt (b := (q M : ℝ≥0∞) * T) ?_ (by finiteness)
  rw [← timeLInt_const]
  exact timeLInt_mono_fun fun r hr => ha _ M (hM r hr)

/-- What is known of the limit velocity and of the limit noise. -/
structure LData (L : IsLoeb U Pn P) (h : D.H) (W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ) (ℱn : ∀ n, Filtration ℝ≥0 (mn n))
    (un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H) (u : ℝ≥0 → Om Ωn → D.H) (B : ι → ℝ≥0 → Om Ωn → ℝ) : Prop where
  cont : ∀ ω, ∀ w : D.H, Continuous fun t => (inner ℝ (u t ω) w : ℝ)
  prog : IsProgressive (L.fil ℱn) u
  wlim : ∀ᵐ ω ∂P, WLim U (fun n t => un n t (ω n)) fun t => u t ω
  brown : IsCylBrownian (L.fil ℱn) P B
  unif : ∀ᵐ ω ∂P, ∀ k, (Continuous fun t => B k t ω) ∧ UnifTo U (fun n t => W n k t (ω n)) fun t => B k t ω
  conv : ∀ᵐ ω ∂P, PConv U (fun n r => un n r (ω n)) (fun n r => vn n r (ω n)) (fun n r => bn n r (ω n)) fun r => u r ω
  init : ∀ᵐ ω ∂P, u 0 ω = h

theorem ASeq.exists_data (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∃ u B, LData L h W ℱn un vn bn u B := by
  obtain ⟨u, huc, hup, huw⟩ := A.exists_u L
  obtain ⟨B, hBcyl, hB⟩ := exists_brownian L A.brown
  refine ⟨u, B, huc, hup, huw, hBcyl, hB, ?_, ?_⟩
  · filter_upwards [A.ae_raw L, huw, A.ae_strong L hup huw] with ω h1 h2 h3
    exact pconv_of L.le_atTop h1 h2 h3
  · filter_upwards [huw, L.ae_box (Eventually.of_forall A.init)] with ω h1 h2
    refine ext_inner_right ℝ fun w => tendsto_nhds_unique ((h1.unif w).tendsto 0) ?_
    have h3 : Tendsto (fun n => (inner ℝ (hn n) w : ℝ)) U (𝓝 (inner ℝ h w)) :=
      (A.data.mono_left L.le_atTop).inner tendsto_const_nhds
    refine h3.congr' ?_
    filter_upwards [h2] with n hn'
    simp only [hn']

variable {L : IsLoeb U Pn P} {u : ℝ≥0 → Om Ωn → D.H} {B : ι → ℝ≥0 → Om Ωn → ℝ}

/-- The noise of the limit equation. -/
theorem LData.noise (H : LData L h W ℱn un vn bn u B) (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) {φ : E3 → E3}
    (hφ : D.IsSolTest φ) {N : ∀ n, ℝ≥0 → Ωn n → ℝ} (hI : ∀ n, IsItoIntegral (ℱn n) (Pn n) (W n)
      (fun k r ω => (F n).indicator (fun k => D.pair (Φ.G (vn n r ω) k) φ) k) (N n)) :
    ∃ M : ℝ≥0 → Om Ωn → ℝ, IsItoIntegral (L.fil ℱn) P B (fun k r ω => D.pair (Φ.G (u r ω) k) φ) M ∧
      ∀ᵐ ω ∂P, UnifTo U (fun n t => N n t (ω n)) fun t => M t ω := by
  have hpe : ∀ g : D.H, D.pair g φ = inner ℝ g (toH D φ) := fun g => pair_toH (isTest_memLp hφ.1 2) g
  obtain ⟨Bg, hBg⟩ := G_sq_le Φ
  have hf : ∀ k, IsProgressive (L.fil ℱn) fun r ω => D.pair (Φ.G (u r ω) k) φ := fun k =>
    prog_comp H.prog (g := fun v => D.pair (Φ.G v k) φ) ((continuous_pair hφ.1).comp (continuous_Gk Φ k))
  have hfin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, timeLInt T (fun r => ∑' k, ‖D.pair (Φ.G (u r ω) k) φ‖ₑ ^ 2) < ⊤ := by
    filter_upwards [H.conv] with ω h1 T
    refine fin_of_bound h1.ubdd (a := fun v => ∑' k, ‖D.pair (Φ.G v k) φ‖ₑ ^ 2)
      (q := fun M => ‖toH D φ‖₊ ^ 2 * (Bg * (1 + M ^ 2))) (fun v M hv => ?_) T
    simp only [hpe]
    have := fun_sq_le univ (Φ.G v) (toH D φ)
    simp only [indicator_univ] at this
    refine this.trans ?_
    push_cast
    rw [← enorm_eq_nnnorm]
    gcongr
    exact (hBg v).trans (by gcongr)
  have hconv : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ∑' k,
      ‖(F n).indicator (fun k => D.pair (Φ.G (vn n r (ω n)) k) φ) k - D.pair (Φ.G (u r ω) k) φ‖ₑ ^ 2) U (𝓝 0) := by
    filter_upwards [H.conv] with ω h1 T
    have := h1.noise L.le_atTop Φ A.dirs (toH D φ) T
    simpa only [hpe] using this
  obtain ⟨M, hMI, -, -, hMu⟩ := ito_limit L A.brown H.unif hI (A.mom_eq hφ.1) hf hfin hconv
  exact ⟨M, hMI, hMu.mono fun ω h => h.2⟩

/-- The drift converges along one path. -/
theorem PConv.drift_int {un vn bn : ℕ → ℝ≥0 → D.H} {u : ℝ≥0 → D.H} {l : Filter ℕ} (h1 : PConv l un vn bn u)
    {φ : E3 → E3} (hφ : D.IsTest φ) (t : ℝ≥0) : Tendsto (fun n => timeInt t fun r => D.drift₂ (un n r) (bn n r) φ) l
      (𝓝 (timeInt t fun r => D.drift (u r) φ)) := by
  refine timeInt_tendsto (fun n => measurable_drift₂ (h1.mun n) (h1.mbn n) hφ)
    ((continuous_drift hφ).measurable.comp h1.mu) ?_ (h1.drift hφ t)
  obtain ⟨K, hK0, hK⟩ := drift_abs_le hφ
  refine fin_of_bound h1.ubdd (a := fun v => ‖D.drift v φ‖ₑ) (q := fun M => ⟨K, hK0⟩ * (1 + M ^ 2))
    (fun v M hv => ?_) t
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((hK v).trans ?_)
  have := enorm_iff.1 hv
  change K * (1 + ‖v‖ ^ 2) ≤ K * (1 + (M : ℝ) ^ 2)
  gcongr

/-- **The equation of the limit.** -/
theorem LData.equation (H : LData L h W ℱn un vn bn u B) (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) {φ : E3 → E3}
    (hφ : D.IsSolTest φ) : ∃ N : ℝ≥0 → Om Ωn → ℝ,
      IsItoIntegral (L.fil ℱn) P B (fun k r ω => D.pair (Φ.G (u r ω) k) φ) N ∧
      ∀ᵐ ω ∂P, ∀ t, D.pair (u t ω) φ = D.pair h φ + timeInt t (fun r => D.drift (u r ω) φ) + N t ω := by
  obtain ⟨N, err, hI, herr, hen⟩ := A.eqn φ hφ
  obtain ⟨M, hMI, hMu⟩ := H.noise A hφ hI
  refine ⟨M, hMI, ?_⟩
  filter_upwards [H.conv, H.wlim, hMu, ae_small_all L herr, L.ae_box (Eventually.of_forall hen)] with ω h1 h2 h3 h4 h5 t
  obtain ⟨T, hT⟩ := exists_nat_ge t
  have e1 : Tendsto (fun n => D.pair (un n t (ω n)) φ) U (𝓝 (D.pair (u t ω) φ)) := by
    simp only [pair_toH (isTest_memLp hφ.1 2)]; exact (h2.unif _).tendsto t
  have e2 : Tendsto (fun n => D.pair (hn n) φ) U (𝓝 (D.pair h φ)) :=
    (((continuous_pair hφ.1).tendsto h).comp A.data).mono_left L.le_atTop
  have e4 := ((e2.add (h1.drift_int hφ.1 t)).add (h3.tendsto t))
  have e5 : Tendsto (fun n => D.pair (un n t (ω n)) φ - (D.pair (hn n) φ
      + timeInt t (fun r => D.drift₂ (un n r (ω n)) (bn n r (ω n)) φ) + N n t (ω n))) U (𝓝 0) := by
    refine tendsto_of_ofReal_abs (b := fun n => err n T (ω n)) (h5.mono fun n hn' => ?_) (h4 T)
    rw [sub_zero]; exact hn' T t hT
  have e6 := tendsto_nhds_unique (e1.sub e4) e5
  linarith

/-- The dissipation is finite at almost every time. -/
theorem ae_dissip_lt {w : ℝ≥0 → D.H} (hw : Measurable w) (hb : ∀ T : ℝ≥0, ∃ M : ℝ≥0, (∀ t ≤ T, ‖w t‖ₑ ≤ M) ∧
    timeLInt T (fun r => D.dissip (w r)) ≤ M) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.dissip (w r.toNNReal) < ⊤ := by
  have h2 : ∀ T : ℕ, ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) ((T : ℝ≥0) : ℝ) → D.dissip (w r.toNNReal) < ⊤ := fun T => by
    obtain ⟨M, -, hM⟩ := hb T
    exact (ae_restrict_iff' measurableSet_Icc).1 (ae_fin hw hM)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 h2] with r hr hr0
  obtain ⟨T, hT⟩ := exists_nat_ge r
  exact hr T ⟨le_of_lt hr0, by rw [NNReal.coe_natCast]; exact hT⟩

/-- The pressure of the limit. -/
theorem LData.pressure (H : LData L h W ℱn un vn bn u B) : ∃ p : ℝ≥0 × Om Ωn → E3 → ℝ,
    (Measurable fun z : (ℝ≥0 × Om Ωn) × E3 => p z.1 z.2) ∧
    ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal ω) (p (r.toNNReal, ω)) := by
  have hm : Measurable fun z : ℝ≥0 × Om Ωn => u z.1 z.2 := prog_measurable H.prog
  obtain ⟨p, hpm, hp⟩ := exists_pressure hm
  refine ⟨p, hpm, H.conv.mono fun ω h1 => (ae_dissip_lt h1.mu h1.ubdd).mono fun r hr => ?_⟩
  exact hp (r.toNNReal, ω) hr

/-- The noise of the limit energy inequality. -/
theorem LData.enoise (H : LData L h W ℱn un vn bn u B) (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) {χ : E3 → ℝ} {c : ℝ≥0}
    (hw : Wt χ c) {N : ∀ n, ℝ≥0 → Ωn n → ℝ} (hI : ∀ n, IsItoIntegral (ℱn n) (Pn n) (W n)
      (fun k r ω => (F n).indicator (fun k => ∫ x, χ x * inner ℝ ((vn n r ω).1 x) ((Φ.G (vn n r ω) k).1 x) ∂D.vol) k)
      (N n)) :
    ∃ M : ℝ≥0 → Om Ωn → ℝ, IsItoIntegral (L.fil ℱn) P B
        (fun k r ω => ∫ x, χ x * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) k).1 x) ∂D.vol) M ∧
      ∀ᵐ ω ∂P, UnifTo U (fun n t => N n t (ω n)) fun t => M t ω := by
  have hpe : ∀ v g : D.H, (∫ x, χ x * inner ℝ (v.1 x) (g.1 x) ∂D.vol) = inner ℝ g (wK hw v) :=
    fun v g => (inner_wK hw v g).symm
  obtain ⟨Bg, hBg⟩ := G_sq_le Φ
  have hf : ∀ k, IsProgressive (L.fil ℱn) fun r ω =>
      ∫ x, χ x * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) k).1 x) ∂D.vol := fun k => by
    have h1 : Continuous fun v : D.H => ∫ x, χ x * inner ℝ (v.1 x) ((Φ.G v k).1 x) ∂D.vol := by
      simp only [hpe]; exact (continuous_Gk Φ k).inner (continuous_wK hw)
    exact prog_comp H.prog h1
  have hfin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, timeLInt T (fun r => ∑' k,
      ‖∫ x, χ x * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) k).1 x) ∂D.vol‖ₑ ^ 2) < ⊤ := by
    filter_upwards [H.conv] with ω h1 T
    refine fin_of_bound h1.ubdd (a := fun v => ∑' k, ‖∫ x, χ x * inner ℝ (v.1 x) ((Φ.G v k).1 x) ∂D.vol‖ₑ ^ 2)
      (q := fun M => (c * M) ^ 2 * (Bg * (1 + M ^ 2))) (fun v M hv => ?_) T
    simp only [hpe]
    have := fun_sq_le univ (Φ.G v) (wK hw v)
    simp only [indicator_univ] at this
    refine this.trans ?_
    push_cast
    gcongr
    · exact (wK_le hw v).trans (by gcongr)
    · exact (hBg v).trans (by gcongr)
  have hconv : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T fun r => ∑' k,
      ‖(F n).indicator (fun k => ∫ x, χ x * inner ℝ ((vn n r (ω n)).1 x) ((Φ.G (vn n r (ω n)) k).1 x) ∂D.vol) k
        - ∫ x, χ x * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) k).1 x) ∂D.vol‖ₑ ^ 2) U (𝓝 0) := by
    filter_upwards [H.conv, A.ae_v8 L] with ω h1 h2 T
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    obtain ⟨N₈, hN₈⟩ := h2 T'
    have h3 := h1.enoise L.le_atTop Φ A.dirs hw hN₈
    simp only [hpe]
    exact tendsto_zero_of_le h3 (Eventually.of_forall fun n => timeLInt_mono_time hT')
  obtain ⟨M, hMI, -, -, hMu⟩ := ito_limit L A.brown H.unif hI (A.mom_en hw) hf hfin hconv
  exact ⟨M, hMI, hMu.mono fun ω h => h.2⟩

/-- **The energy inequality of the limit.** -/
theorem LData.energy (H : LData L h W ℱn un vn bn u B) (A : ASeq Φ h hn Pn ℱn W F un vn bn pn)
    {p : ℝ≥0 × Om Ωn → E3 → ℝ} (hpm : Measurable fun z : (ℝ≥0 × Om Ωn) × E3 => p z.1 z.2)
    (hp : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal ω) (p (r.toNNReal, ω)))
    {χ : E3 → ℝ} (hχ : D.IsWeight χ) : ∃ N : ℝ≥0 → Om Ωn → ℝ, IsItoIntegral (L.fil ℱn) P B
        (fun k r ω => ∫ x, χ x * inner ℝ ((u r ω).1 x) ((Φ.G (u r ω) k).1 x) ∂D.vol) N ∧
      ∀ᵐ ω ∂P, (∀ t, EnergyIneq Φ χ (fun r => u r ω) (fun r => p (r, ω)) (fun r => N r ω) 0 t) ∧
        ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ≥ s.toNNReal,
          EnergyIneq Φ χ (fun r => u r ω) (fun r => p (r, ω)) (fun r => N r ω) s.toNNReal t := by
  have hχb := weight_bdd hχ
  obtain ⟨c, hw, hd⟩ := bddWeight_bounds hχb
  obtain ⟨N, err, hI, herr, hen⟩ := A.ener χ hχb
  obtain ⟨M, hMI, hMu⟩ := H.enoise A hw hI
  refine ⟨M, hMI, ?_⟩
  filter_upwards [H.conv, H.wlim, hMu, ae_small_all L herr, L.ae_box (Eventually.of_forall hen),
    L.ae_box (Eventually.of_forall A.press), L.ae_box (Eventually.of_forall A.init), H.init, hp]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hpn : ∀ n, Measurable fun z : ℝ≥0 × E3 => pn n z.1 (ω n) z.2 := fun n =>
    (A.pmeas n).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpω : Measurable fun z : ℝ≥0 × E3 => p (z.1, ω) z.2 :=
    hpm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hz : Tendsto (fun n => un n 0 (ω n)) U (𝓝 (u 0 ω)) := by
    rw [h8]
    refine (A.data.mono_left L.le_atTop).congr' ?_
    filter_upwards [h7] with n hn' using hn'.symm
  exact energy_ultra L.le_atTop h1 h2 Φ A.dirs hw hd (pn := fun n r => pn n r (ω n)) (p := fun r => p (r, ω))
    hpn hpω h6 h9 hz (Nn := fun n r => N n r (ω n)) h3 (e := fun n T => err n T (ω n)) h4
    (h5.mono fun n hn' T => hn' T)

/-- Means of bounded continuous functions of countably many observations. -/
theorem LData.means (H : LData L h W ℱn un vn bn u B) (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (t : ℕ → ℝ≥0)
    (ℓ : ℕ → D.H) (f : (ℕ → ℝ) →ᵇ ℝ) : Tendsto (fun n => ∫ ω, f (fun j => inner ℝ (ℓ j) (un n (t j) ω)) ∂Pn n) U
      (𝓝 (∫ ω, f (fun j => inner ℝ (ℓ j) (u (t j) ω)) ∂P)) := by
  refine L.tendsto_bcf f (X := fun n ω j => (inner ℝ (ℓ j) (un n (t j) ω) : ℝ)) (fun n => ?_) ?_
  · refine f.continuous.measurable.comp (measurable_pi_iff.2 fun j => ?_)
    have h1 : Continuous fun v : D.H => (inner ℝ (ℓ j) v : ℝ) := continuous_const.inner continuous_id
    exact h1.measurable.comp (((A.uprog n).adapted (t j)).mono ((ℱn n).le _) le_rfl)
  · filter_upwards [H.wlim] with ω h1
    refine tendsto_pi_nhds.2 fun j => ?_
    have h2 := (h1.unif (ℓ j)).tendsto (t j)
    simpa only [real_inner_comm] using h2

/-- **The limit solution along an ultrafilter.** -/
theorem ASeq.limit (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∃ Y : MartSol Φ h (Om Ωn), Y.IsSuitable ∧ ∀ (t : ℕ → ℝ≥0) (ℓ : ℕ → D.H) (f : (ℕ → ℝ) →ᵇ ℝ),
      Tendsto (fun n => ∫ ω, f (fun j => inner ℝ (ℓ j) (un n (t j) ω)) ∂Pn n) U
        (𝓝 (@integral _ _ _ _ Y.mΩ Y.P fun ω => f fun j => inner ℝ (ℓ j) (Y.u (t j) ω))) := by
  obtain ⟨u, B, H⟩ := A.exists_data L
  obtain ⟨p, hpm, hp⟩ := H.pressure
  have hgr : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => D.dissip (u r ω)) < ⊤ := by
    filter_upwards [H.conv] with ω h1 T
    obtain ⟨M, -, hM⟩ := h1.ubdd T
    exact hM.trans_lt ENNReal.coe_lt_top
  have heq : ∀ φ, D.IsSolTest φ → ∃ N : ℝ≥0 → Om Ωn → ℝ, (∀ᵐ ω ∂P, N 0 ω = 0) ∧ IsContLocalMart (L.fil ℱn) P N ∧
      IsContLocalMart (L.fil ℱn) P (fun t ω => N t ω ^ 2 - timeInt t fun r => ∑' k, D.pair (Φ.G (u r ω) k) φ ^ 2) ∧
      ∀ᵐ ω ∂P, ∀ t, D.pair (u t ω) φ = D.pair h φ + timeInt t (fun r => D.drift (u r ω) φ) + N t ω := fun φ hφ => by
    obtain ⟨N, hN, hN'⟩ := H.equation A hφ
    exact ⟨N, hN.zero, hN.localMart, hN.bracket, hN'⟩
  let X : WeakSol Φ h (Om Ωn) := ⟨mΩ, P, L.prob, L.fil ℱn, u, H.prog, Eventually.of_forall H.cont, H.init, hgr, heq⟩
  let Y : MartSol Φ h (Om Ωn) := ⟨X, B, H.brown, fun φ hφ => H.equation A hφ⟩
  have hpm' : Measurable fun z : ℝ≥0 × Om Ωn × E3 => p (z.1, z.2.1) z.2.2 :=
    hpm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  exact ⟨Y, ⟨fun r ω x => p (r, ω) x, hpm', hp, fun χ hχ => H.energy A hpm hp hχ⟩, fun t ℓ f => H.means A t ℓ f⟩

end NoFeller.Lim
