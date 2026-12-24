-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.EnergyLim
public import NoFeller.LawsLimit.Unif
public import NoFeller.LawsLimit.Moll
public import NoFeller.LocalEvent.EnergyPath

@[expose] public section

/-!
# From the ultrafilter to sequences, for one path
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {U : Ultrafilter ℕ}

/-- Countably many properties that hold along the ultrafilter hold along a sequence. -/
theorem exists_extract (hU : (U : Filter ℕ) ≤ atTop) {Q : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ n in U, Q i n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Q i (φ i) :=
  extraction_forall_of_frequently fun i => (h i).frequently.filter_mono hU

/-- Convergence along the ultrafilter can be tested on sequences. -/
theorem ultra_of_seq (hU : (U : Filter ℕ) ≤ atTop) {Q : ℕ → ℕ → Prop} (hQ : ∀ i, ∀ᶠ n in U, Q i n) {X : Type*}
    [TopologicalSpace X] {x : ℕ → X} {a : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ i, Q i (φ i)) → Tendsto (fun i => x (φ i)) atTop (𝓝 a)) :
    Tendsto x U (𝓝 a) := by
  by_contra hne
  rw [tendsto_def] at hne
  push Not at hne
  obtain ⟨V, hV, hV'⟩ := hne
  have h1 : ∀ᶠ n in U, x n ∉ V := Ultrafilter.eventually_not.2 hV'
  obtain ⟨φ, hφ, hφ'⟩ := exists_extract hU (Q := fun i n => Q i n ∧ x n ∉ V) fun i => (hQ i).and h1
  obtain ⟨i, hi⟩ := ((h φ hφ fun i => (hφ' i).1).eventually hV).exists
  exact (hφ' i).2 hi

/-! ### Weak limits -/

/-- A bounded sequence in a Hilbert space converges weakly along an ultrafilter. -/
theorem exists_wlim {x : ℕ → D.H} {M : ℝ} (hM : ∀ᶠ n in U, ‖x n‖ ≤ M) :
    ∃ v : D.H, (∀ w : D.H, Tendsto (fun n => (inner ℝ (x n) w : ℝ)) U (𝓝 (inner ℝ v w))) ∧ ‖v‖ ≤ M := by
  have h1 : ∀ w : D.H, ∃ a, Tendsto (fun n => (inner ℝ (x n) w : ℝ)) U (𝓝 a) := fun w =>
    exists_lim (C := M * ‖w‖) (hM.mono fun n hn => (abs_real_inner_le_norm _ _).trans (by gcongr))
  choose a ha using h1
  have hM0 : 0 ≤ M := by obtain ⟨n, hn⟩ := hM.exists; exact (norm_nonneg _).trans hn
  let L : D.H →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun w w' => tendsto_nhds_unique (ha (w + w')) (((ha w).add (ha w')).congr fun n => by
        rw [inner_add_right])
      map_smul' := fun c w => tendsto_nhds_unique (ha (c • w)) (((ha w).const_mul c).congr fun n =>
        (real_inner_smul_right (x n) w c).symm) }
  have hL : ∀ w, ‖L w‖ ≤ M * ‖w‖ := fun w =>
    le_of_tendsto (ha w).abs (hM.mono fun n hn => (abs_real_inner_le_norm _ _).trans (by gcongr))
  let L' : D.H →L[ℝ] ℝ := L.mkContinuous M hL
  refine ⟨(InnerProductSpace.toDual ℝ D.H).symm L', fun w => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]; exact ha w
  · rw [LinearIsometryEquiv.norm_map]; exact L.mkContinuous_norm_le hM0 hL

open Classical in
/-- The weak limit along the ultrafilter, `0` when there is none. -/
noncomputable def wlim (U : Ultrafilter ℕ) (x : ℕ → D.H) : D.H :=
  if h : ∃ v : D.H, ∀ w : D.H, Tendsto (fun n => (inner ℝ (x n) w : ℝ)) U (𝓝 (inner ℝ v w)) then h.choose else 0

theorem wlim_spec {x : ℕ → D.H} {M : ℝ} (hM : ∀ᶠ n in U, ‖x n‖ ≤ M) :
    (∀ w : D.H, Tendsto (fun n => (inner ℝ (x n) w : ℝ)) U (𝓝 (inner ℝ (wlim U x) w))) ∧ ‖wlim U x‖ ≤ M := by
  obtain ⟨v, hv, hvM⟩ := exists_wlim hM
  have hex : ∃ v : D.H, ∀ w : D.H, Tendsto (fun n => (inner ℝ (x n) w : ℝ)) U (𝓝 (inner ℝ v w)) := ⟨v, hv⟩
  have h1 : wlim U x = hex.choose := dite_eq_left hex
  have h2 : hex.choose = v := ext_inner_right ℝ fun w => tendsto_nhds_unique (hex.choose_spec w) (hv w)
  rw [h1, h2]; exact ⟨hv, hvM⟩

/-- **Countably many solenoidal tests that are dense in `H`.** -/
theorem exists_tests (D : Dom) : ∃ ψ : ℕ → E3 → E3, (∀ i, D.IsSolTest (ψ i)) ∧ DenseRange fun i => toH D (ψ i) := by
  obtain ⟨ψ, hψ, hd⟩ := exists_dense_tests D
  refine ⟨ψ, hψ, ?_⟩
  -- solenoidal tests are dense
  let V : Submodule ℝ D.H := Submodule.span ℝ {v | ∃ φ, D.IsSolTest φ ∧ v = toH D φ}
  have hV : V.topologicalClosure = ⊤ := by
    haveI : CompleteSpace D.H := (NoFeller.Sch.isClosed_sol D).completeSpace_coe
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    have h1 : ∀ φ, D.IsSolTest φ → D.pair v φ = 0 := fun φ hφ => by
      rw [pair_toH (isTest_memLp hφ.1 2), real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)
    have h2 : v.1 = 0 := by
      refine helmholtz D v.1 (fun q hq => ?_) fun φ hφ => ?_
      · have hf := (gradient_memLp hq).coeFn_toLp
        rw [← inner_grad _ hf]
        exact (Submodule.mem_orthogonal _ _).1 v.2 _ (Submodule.subset_span (Or.inl ⟨q, hq, hf⟩))
      · have h3 : D.IsSolTest (lap3 φ) := ⟨isTest_lap3 hφ.1, fun x => by
          rw [div3_lap3 hφ.1.smooth]
          have : div3 φ = fun _ => 0 := funext hφ.2
          rw [this]; simp [lapS]⟩
        exact (h1 _ h3).trans (h1 φ hφ).symm
    exact Subtype.ext h2
  have hspan : ∀ v ∈ V, ∃ φ, D.IsSolTest φ ∧ v = toH D φ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨fun _ => 0, isSolTest_zero, by
        refine (ext_inner_left ℝ fun w => ?_)
        rw [← pair_toH (isTest_memLp isSolTest_zero.1 2), inner_zero_right]; simp [Dom.pair]⟩
    | add x y _ _ hx hy =>
      obtain ⟨φ, hφ, rfl⟩ := hx
      obtain ⟨φ', hφ', rfl⟩ := hy
      refine ⟨fun x => φ x + φ' x, (testSpace D).add_mem hφ hφ', ext_inner_left ℝ fun w => ?_⟩
      have hm : MemLp (fun x => φ x + φ' x) 2 D.vol := (isTest_memLp hφ.1 2).add (isTest_memLp hφ'.1 2)
      rw [inner_add_right, ← pair_toH (isTest_memLp hφ.1 2), ← pair_toH (isTest_memLp hφ'.1 2),
        ← pair_toH hm, Dom.pair, Dom.pair, Dom.pair,
        ← integral_add (integrable_inner_test w.1 hφ.1) (integrable_inner_test w.1 hφ'.1)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [inner_add_right])
    | smul a x _ hx =>
      obtain ⟨φ, hφ, rfl⟩ := hx
      refine ⟨fun x => a • φ x, (testSpace D).smul_mem a hφ, ext_inner_left ℝ fun w => ?_⟩
      have hm : MemLp (fun x => a • φ x) 2 D.vol := (isTest_memLp hφ.1 2).const_smul a
      rw [real_inner_smul_right, ← pair_toH (isTest_memLp hφ.1 2), ← pair_toH hm, Dom.pair, Dom.pair, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_smul_right])
  have hdense : ∀ v : D.H, ∀ ε > 0, ∃ φ, D.IsSolTest φ ∧ dist v (toH D φ) < ε := fun v ε hε => by
    have hv : v ∈ V.topologicalClosure := by rw [hV]; trivial
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hv ε hε
    obtain ⟨φ, hφ, rfl⟩ := hspan w hw
    exact ⟨φ, hφ, hw'⟩
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨φ, hφ, hφv⟩ := hdense v (ε / 2) (by positivity)
  obtain ⟨R, hR⟩ := hd φ hφ
  set B : ℝ≥0∞ := D.vol (Metric.closedBall 0 R) with hB
  have hBt : B < ⊤ := vol_closedBall_lt D R
  set δ : ℝ := ε / 2 / (√B.toReal + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨i, hi⟩ := hR δ hδ0
  refine ⟨i, ?_⟩
  have h1 : ‖toH D φ - toH D (ψ i)‖ ≤ δ * √B.toReal := by
    have hm : MemLp (fun x => φ x - ψ i x) 2 D.vol := (isTest_memLp hφ.1 2).sub (isTest_memLp (hψ i).1 2)
    have h2 : toH D φ - toH D (ψ i) = toH D fun x => φ x - ψ i x := by
      refine ext_inner_left ℝ fun w => ?_
      rw [inner_sub_right, ← pair_toH (isTest_memLp hφ.1 2), ← pair_toH (isTest_memLp (hψ i).1 2), ← pair_toH hm,
        Dom.pair, Dom.pair, Dom.pair, ← integral_sub (integrable_inner_test w.1 hφ.1)
        (integrable_inner_test w.1 (hψ i).1)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [inner_sub_right])
    have h3 : ‖toH D φ - toH D (ψ i)‖ₑ ^ 2 ≤ ENNReal.ofReal ((δ * √B.toReal) ^ 2) := by
      rw [h2]
      refine (toH_sq_le _).trans ?_
      have h4 : ∀ᵐ x ∂D.vol, ‖φ x - ψ i x‖ₑ ^ 2
          ≤ (Metric.closedBall (0 : E3) R).indicator (fun _ => ENNReal.ofReal (δ ^ 2)) x := by
        filter_upwards [hi] with x hx
        by_cases hxR : x ∈ Metric.closedBall (0 : E3) R
        · have := hx.1
          rw [indicator_of_mem hxR] at this ⊢
          rw [ofReal_sq_norm]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) this 2)
        · have := hx.1
          rw [indicator_of_notMem hxR] at this ⊢
          rw [ofReal_sq_norm, le_antisymm this (norm_nonneg _)]; simp
      refine (lintegral_mono_ae h4).trans ?_
      have hBe : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBt.ne).symm
      rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, ← hB, mul_pow,
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity), ← hBe]
    rw [ofReal_sq_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    exact le_of_sq_le_sq h3 (by positivity)
  have h2 : δ * √B.toReal < ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg B.toReal]
  calc dist v (toH D (ψ i)) ≤ dist v (toH D φ) + dist (toH D φ) (toH D (ψ i)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hφv (by rw [dist_eq_norm]; exact (h1.trans h2.le))
    _ = ε := by ring

/-! ### The weak limit of a path -/

/-- Uniform approximation preserves uniform convergence and continuity. -/
theorem unifTo_of_approx {l : Filter ℕ} {g : ℕ → ℝ≥0 → ℝ} {G : ℝ≥0 → ℝ} (h : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    ∃ (g' : ℕ → ℝ≥0 → ℝ) (G' : ℝ≥0 → ℝ), Continuous G' ∧ UnifTo l g' G' ∧
      (∀ᶠ n in l, ∀ t ≤ T, |g n t - g' n t| ≤ ε) ∧ ∀ t ≤ T, |G t - G' t| ≤ ε) : Continuous G ∧ UnifTo l g G := by
  refine ⟨?_, fun T ε hε => ?_⟩
  · rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨g', G', hc, -, -, h1⟩ := h (s + 1) (ε / 4) (by positivity)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.1 hc s (ε / 4) (by positivity)
    refine ⟨min δ 1, lt_min hδ one_pos, fun t ht => ?_⟩
    have h3 := h2 t (ht.trans_le (min_le_left _ _))
    have h4 : t ≤ s + 1 := by
      have h5 := ht.trans_le (min_le_right _ _)
      rw [NNReal.dist_eq, abs_lt] at h5
      rw [← NNReal.coe_le_coe]; push_cast; linarith [h5.2]
    have h5 := h1 t h4
    have h6 := h1 s le_self_add
    rw [Real.dist_eq] at h3 ⊢
    rw [abs_lt] at h3 ⊢
    rw [abs_le] at h5 h6
    constructor <;> linarith [h3.1, h3.2, h5.1, h5.2, h6.1, h6.2]
  · obtain ⟨g', G', -, h1, h2, h3⟩ := h T (ε / 3) (by positivity)
    filter_upwards [h1 T (ε / 3) (by positivity), h2] with n h4 h5 t ht
    have h6 := h4 t ht
    have h7 := h5 t ht
    have h8 := h3 t ht
    rw [abs_le] at *
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **The weak limit of a path**, from uniform convergence against a dense set of tests. -/
theorem weak_path {un : ℕ → ℝ≥0 → D.H} {ψ : ℕ → E3 → E3} (hψ : ∀ i, D.IsSolTest (ψ i))
    (hψd : DenseRange fun i => toH D (ψ i))
    (hM : ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ᶠ n in U, ∀ t ≤ T, ‖un n t‖ₑ ≤ M)
    (htest : ∀ i, ∃ G : ℝ≥0 → ℝ, Continuous G ∧ UnifTo U (fun n t => D.pair (un n t) (ψ i)) G) :
    (∀ T M : ℝ≥0, (∀ᶠ n in U, ∀ t ≤ T, ‖un n t‖ₑ ≤ M) → ∀ t ≤ T, ‖wlim U (fun n => un n t)‖ₑ ≤ M) ∧
      ∀ w : D.H, (Continuous fun t => (inner ℝ (wlim U fun n => un n t) w : ℝ)) ∧
        UnifTo U (fun n t => (inner ℝ (un n t) w : ℝ)) fun t => inner ℝ (wlim U fun n => un n t) w := by
  have conv : ∀ {x : D.H} {M : ℝ≥0}, ‖x‖ₑ ≤ M ↔ ‖x‖ ≤ M := fun {x M} => by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal_iff M.coe_nonneg
  have hb : ∀ T M : ℝ≥0, (∀ᶠ n in U, ∀ t ≤ T, ‖un n t‖ₑ ≤ M) → ∀ t ≤ T, ‖wlim U (fun n => un n t)‖ₑ ≤ M :=
    fun T M h t ht => conv.2 (wlim_spec (h.mono fun n hn => conv.1 (hn t ht))).2
  have hw : ∀ t, ∀ w : D.H, Tendsto (fun n => (inner ℝ (un n t) w : ℝ)) U
      (𝓝 (inner ℝ (wlim U fun n => un n t) w)) := fun t => by
    obtain ⟨M, hM'⟩ := hM t
    exact (wlim_spec (hM'.mono fun n hn => conv.1 (hn t le_rfl))).1
  refine ⟨hb, fun w => unifTo_of_approx fun T ε hε => ?_⟩
  obtain ⟨M, hM'⟩ := hM T
  obtain ⟨_, hi, ⟨i, rfl⟩⟩ := Metric.dense_iff.1 hψd w (ε / (M + 1)) (by positivity)
  obtain ⟨G, hG, hG'⟩ := htest i
  have hpt : ∀ t, G t = inner ℝ (wlim U fun n => un n t) (toH D (ψ i)) := fun t => by
    refine tendsto_nhds_unique (hG'.tendsto t) ?_
    simp only [pair_toH (isTest_memLp (hψ i).1 2)]
    exact hw t _
  have hsm : ∀ x : D.H, ‖x‖ₑ ≤ M → |(inner ℝ x w : ℝ) - inner ℝ x (toH D (ψ i))| ≤ ε := fun x hx => by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖w - toH D (ψ i)‖ ≤ ε / (M + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hi).le
    calc ‖x‖ * ‖w - toH D (ψ i)‖ ≤ M * (ε / (M + 1)) := by gcongr; exact conv.1 hx
      _ ≤ (M + 1) * (ε / (M + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  refine ⟨_, G, hG, hG', hM'.mono fun n hn t ht => ?_, fun t ht => ?_⟩
  · rw [pair_toH (isTest_memLp (hψ i).1 2)]; exact hsm _ (hn t ht)
  · rw [hpt]; exact hsm _ (hb T M hM' t ht)

theorem measurable_weak {u : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => (inner ℝ (u t) v : ℝ)) :
    Measurable u := by
  have h1 := (Evt.measurable_path hw).comp NNReal.continuous_coe.measurable
  have h2 : (fun r : ℝ => u r.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) = u := by funext t; simp
  rwa [h2] at h1

/-- Weak convergence of bounded sequences can be tested on a dense set. -/
theorem weak_of_dense {x : ℕ → D.H} {v : D.H} {M : ℝ} (hx : ∀ᶠ n in atTop, ‖x n‖ ≤ M) (hv : ‖v‖ ≤ M) {e : ℕ → D.H}
    (he : DenseRange e) (h : ∀ i, Tendsto (fun n => (inner ℝ (x n) (e i) : ℝ)) atTop (𝓝 (inner ℝ v (e i)))) (w : D.H) :
    Tendsto (fun n => (inner ℝ (x n) w : ℝ)) atTop (𝓝 (inner ℝ v w)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, hi, ⟨i, rfl⟩⟩ := Metric.dense_iff.1 he w (ε / (4 * (M + 1))) (by positivity)
  have hsm : ∀ y : D.H, ‖y‖ ≤ M → |(inner ℝ y w : ℝ) - inner ℝ y (e i)| ≤ ε / 4 := fun y hy => by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖w - e i‖ ≤ ε / (4 * (M + 1)) := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hi).le
    calc ‖y‖ * ‖w - e i‖ ≤ M * (ε / (4 * (M + 1))) := by gcongr
      _ ≤ (M + 1) * (ε / (4 * (M + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  filter_upwards [hx, (Metric.tendsto_nhds.1 (h i)) (ε / 4) (by positivity)] with n h1 h2
  have h3 := hsm _ h1
  have h4 := hsm _ hv
  rw [Real.dist_eq] at h2 ⊢
  rw [abs_le] at h3 h4
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end NoFeller.Lim
