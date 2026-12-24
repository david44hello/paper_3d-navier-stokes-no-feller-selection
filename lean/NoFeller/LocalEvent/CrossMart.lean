-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.DriveProb
public import NoFeller.LocalEvent.CrossPath

@[expose] public section

/-!
# The integral of a deterministic curve against the driving process
-/

namespace NoFeller.Evt

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {u : ℝ≥0 → Ω → D.H}

/-- A martingale stopped at a fixed time. -/
theorem mart_min [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) (s : ℝ≥0) :
    Martingale (fun t => Y (min t s)) ℱ P := by
  refine ⟨fun t => (hY.1 (min t s)).mono (ℱ.mono (min_le_left _ _)), fun a b hab => ?_⟩
  rcases le_total s a with h1 | h1
  · simp only [min_eq_right h1, min_eq_right (h1.trans hab)]
    rw [condExp_of_stronglyMeasurable (ℱ.le a) ((hY.1 s).mono (ℱ.mono h1)) (hY.integrable s)]
  · simp only [min_eq_left h1]
    exact hY.condExp_ae_eq (le_min hab h1)

theorem sq_add_orth {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (h0 : ∫ ω, f ω * g ω ∂P = 0) :
    ∫⁻ ω, ‖f ω + g ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P := by
  have hfg : MemLp (fun ω => f ω + g ω) 2 P := hf.add hg
  rw [sq_eq_integral hfg, sq_eq_integral hf, sq_eq_integral hg, ← ENNReal.ofReal_add
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
  congr 1
  have h1 : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have h2 : ∫ ω, (f ω + g ω) ^ 2 ∂P = ∫ ω, (f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω)) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h3 : ∫ ω, (f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω)) ∂P
      = ∫ ω, (f ω ^ 2 + g ω ^ 2) ∂P + ∫ ω, 2 * (f ω * g ω) ∂P :=
    integral_add (hf.integrable_sq.add hg.integrable_sq) (h1.const_mul 2)
  rw [h2, h3, integral_const_mul, h0, mul_zero, add_zero]
  exact integral_add hf.integrable_sq hg.integrable_sq

/-- Exchange of the arguments, with real times. -/
theorem meas_swap {g : ℝ≥0 → Ω → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable fun p : Ω × ℝ => g p.2.toNNReal p.1 :=
  hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

theorem split_int [SFinite P] {g : Ω → ℝ → ℝ≥0∞} (hg : Measurable fun p : Ω × ℝ => g p.1 p.2) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) : ∫⁻ ω, (∫⁻ r in Ioc a b, g ω r) ∂P + ∫⁻ ω, (∫⁻ r in Ioc b c, g ω r) ∂P
      = ∫⁻ ω, (∫⁻ r in Ioc a c, g ω r) ∂P := by
  have hma : Measurable fun ω => ∫⁻ r in Ioc a b, g ω r := hg.lintegral_prod_right'
  rw [← lintegral_add_left hma]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_union measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hab hbc]
  exact Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)

theorem mass_add [SFinite P] (S : NoiseSol Φ P ℱ h u) {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    mass Φ P u a b + mass Φ P u b c = mass Φ P u a c := by
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (measurable_normG Φ).comp (prog_measurable S.prog)
  exact split_int (P := P) (g := fun ω r => ‖Φ.G (u r.toNNReal ω)‖ₑ ^ 2)
    (meas_swap hgm)
    (NNReal.coe_le_coe.2 hab) (NNReal.coe_le_coe.2 hbc)

variable [Countable ι] [IsProbabilityMeasure P] {J : Set ℕ} {e : J → D.H} {τ : J → testSpace D}
  {ψ : ℕ → testSpace D}

/-- The Riemann sums are square integrable martingales. -/
theorem riemann_mart (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) (hu0 : ∀ᵐ ω ∂P, u 0 ω = h) {g : ℕ → ℝ≥0}
    (hg : Monotone g) (hg0 : g 0 = 0) (w : ℕ → D.H) {c : ℝ≥0∞} (hct : c ≠ ⊤) :
    ∀ m : ℕ, (∀ j < m, ‖w j‖ₑ ^ 2 ≤ c) → ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z ℱ P ∧
      (∀ t, Measurable[ℱ (min t (g m))] (Z t)) ∧
      (∀ᵐ ω ∂P, ∀ t, Z t ω = ∑ j ∈ Finset.range m,
        (inner ℝ (drive h e τ (fun r => u r ω) (min t (g (j + 1)))) (w j)
          - inner ℝ (drive h e τ (fun r => u r ω) (min t (g j))) (w j) : ℝ)) ∧
      ∀ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P ≤ c * mass Φ P u 0 (min t (g m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ _ => 0, martingale_const ℱ P 0, fun t => measurable_const, ae_of_all _ fun ω t => by simp,
      fun t => by simp⟩
  | succ m ih =>
    intro hw
    obtain ⟨Z, hZ, hZm, hZe, hZ2⟩ := ih fun j hj => hw j (hj.trans (Nat.lt_succ_self m))
    obtain ⟨Y, hY, hYe, hYi⟩ := drive_mart S he hτ hψ (w m)
    have hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
      filter_upwards [hYe, hu0] with ω h1 h2
      rw [h1]
      have h3 : drive h e τ (fun r => u r ω) 0 = 0 := by
        unfold drive
        refine (tsum_congr fun i => ?_).trans tsum_zero
        have h4 : noise h (fun r => u r ω) (τ i).1 0 = 0 := by simp [noise, h2, timeInt]
        rw [h4, zero_smul]
      rw [h3, inner_zero_left]
    have hY2 : ∀ t, MemLp (Y t) 2 P := by
      intro t
      refine memLp_of_sq (hY.integrable t).1 (lt_of_le_of_lt ?_
        (ENNReal.mul_lt_top (by finiteness) (mass_lt S 0 t) : ‖w m‖ₑ ^ 2 * mass Φ P u 0 t < ⊤))
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hYi 0 t zero_le)
      filter_upwards [hY0] with ω h1
      rw [h1, sub_zero]
    have hgm : g m ≤ g (m + 1) := hg (Nat.le_succ m)
    refine ⟨fun t ω => Z t ω + (Y (min t (g (m + 1))) ω - Y (min t (g m)) ω),
      hZ.add ((mart_min hY (g (m + 1))).sub (mart_min hY (g m))), fun t => ?_, ?_, fun t => ?_⟩
    · have h1 : min t (g m) ≤ min t (g (m + 1)) := min_le_min le_rfl hgm
      exact ((hZm t).mono (ℱ.mono h1) le_rfl).add
        ((hY.1 _).measurable.sub ((hY.1 _).measurable.mono (ℱ.mono h1) le_rfl))
    · filter_upwards [hZe, hYe] with ω h1 h2 t
      rw [Finset.sum_range_succ, h1, h2, h2]
    · have h1 : min t (g m) ≤ min t (g (m + 1)) := min_le_min le_rfl hgm
      have hZt : MemLp (Z t) 2 P := memLp_of_sq (hZ.integrable t).1 ((hZ2 t).trans_lt
        (ENNReal.mul_lt_top hct.lt_top (mass_lt S 0 _)))
      refine (le_of_eq (sq_add_orth (f := Z t) (g := fun ω => Y (min t (g (m + 1))) ω - Y (min t (g m)) ω)
        hZt ((hY2 _).sub (hY2 _)) (mart_orth hY h1 (hY2 _) (hY2 _) (hZm t) hZt))).trans ?_
      calc _ ≤ c * mass Φ P u 0 (min t (g m)) + c * mass Φ P u (min t (g m)) (min t (g (m + 1))) := by
            refine add_le_add (hZ2 t) ((hYi _ _ h1).trans ?_)
            exact mul_le_mul' (hw m (Nat.lt_succ_self m)) le_rfl
        _ = _ := by rw [← mul_add, mass_add S zero_le h1]

/-- **The maximal inequality for the integral of a deterministic curve.** -/
theorem cross_prob (S : NoiseSol Φ P ℱ h u) (he : Orthonormal ℝ e) (hτ : ∀ i, qt (τ i) = e i)
    (hψ : ∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) (hu0 : ∀ᵐ ω ∂P, u 0 ω = h) {t₁ : ℝ≥0}
    (ht₁ : 0 < t₁) {v v' : ℝ → D.H} {K : ℝ} (V : Curve t₁ v v' K) {c : ℝ≥0∞} (hct : c ≠ ⊤)
    (hc : ∀ s < t₁, ‖v s‖ₑ ^ 2 ≤ c) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ t₁, l < |(inner ℝ (drive h e τ (fun r => u r ω) t) (v t) : ℝ)
        - ∫ r in Icc (0 : ℝ) t, inner ℝ (drive h e τ (fun r => u r ω) r.toNNReal) (v' r)|}
      ≤ c * mass Φ P u 0 t₁ / ENNReal.ofReal (l ^ 2) := by
  set Ξ : Ω → ℝ≥0 → ℝ := fun ω t => (inner ℝ (drive h e τ (fun r => u r ω) t) (v t) : ℝ)
        - ∫ r in Icc (0 : ℝ) t, inner ℝ (drive h e τ (fun r => u r ω) r.toNNReal) (v' r) with hΞ
  choose Z hZ hZm hZe hZ2 using fun n : ℕ => riemann_mart S he hτ hψ hu0 (grid_mono t₁ n) (grid_zero t₁ n)
    (fun j => v (grid t₁ n j)) hct (n + 1) fun j hj => hc _ (grid_lt ht₁ (Nat.lt_succ_iff.1 hj))
  have hpath : ∀ᵐ ω ∂P, ContinuousOn (Ξ ω) (Icc 0 t₁) ∧
      ∀ t ≤ t₁, Tendsto (fun n => Z n t ω) atTop (𝓝 (Ξ ω t)) := by
    filter_upwards [ae_drivePath S he hτ hψ, ae_all_iff.2 hZe, hu0] with ω h1 h2 h3
    obtain ⟨T, hT⟩ := exists_nat_ge t₁
    obtain ⟨C, hC0, hC⟩ := h1.norm_le he T
    have hC' : ∀ t ≤ t₁, ‖drive h e τ (fun r => u r ω) t‖ ≤ C := fun t ht => hC t (ht.trans hT)
    have h4 : drive h e τ (fun r => u r ω) 0 = 0 := by
      unfold drive
      refine (tsum_congr fun i => ?_).trans tsum_zero
      have h5 : noise h (fun r => u r ω) (τ i).1 0 = 0 := by simp [noise, h3, timeInt]
      rw [h5, zero_smul]
    refine ⟨V.path_cont ht₁ (h1.weakCont he) hC', fun t ht => ?_⟩
    refine (riemann_limit (h1.weakCont he) h4 ht₁ hC' V ht).congr fun n => ?_
    rw [h2 n t]
  have hM := fun n => mart_min (hZ n) t₁
  have hb : ∀ n t, ∫⁻ ω, ‖Z n (min t t₁) ω‖ₑ ^ 2 ∂P ≤ c * mass Φ P u 0 t₁ := by
    intro n t
    refine (hZ2 n _).trans (mul_le_mul' le_rfl ?_)
    rw [grid_last]
    refine lintegral_mono fun ω => lintegral_mono_set (Ioc_subset_Ioc_right ?_)
    exact_mod_cast min_le_right _ _
  have hfin : c * mass Φ P u 0 t₁ < ⊤ := ENNReal.mul_lt_top hct.lt_top (mass_lt S 0 t₁)
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Z n (min t t₁) ω) atTop (𝓝 (Ξ ω (min t t₁))) := fun t => by
    filter_upwards [hpath] with ω h1 using h1.2 _ (min_le_right _ _)
  have hW := mart_limit hM (fun _ => hfin) hb (Z := fun t ω => Ξ ω (min t t₁)) hlim
  set W : ℝ≥0 → Ω → ℝ := fun t ω => limsup (fun n => Z n (min t t₁) ω) atTop with hWdef
  have hWe : ∀ᵐ ω ∂P, ∀ t, W t ω = Ξ ω (min t t₁) := by
    filter_upwards [hpath] with ω h1 t using (h1.2 _ (min_le_right _ _)).limsup_eq
  have hWc : ∀ᵐ ω ∂P, ∀ _ : Unit, Continuous fun t => W t ω := by
    filter_upwards [hpath, hWe] with ω h1 h2 _
    simp only [h2]
    exact h1.1.comp_continuous (continuous_id.min continuous_const) fun t => ⟨zero_le, min_le_right _ _⟩
  have hd := doob (Finset.univ : Finset Unit) (Y := fun _ => W) (fun _ => hW) hWc t₁ (l := l ^ 2) (by positivity)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hd
  refine (measure_mono_ae ?_).trans (hd.trans ?_)
  · filter_upwards [hWe] with ω h1
    rintro ⟨t, ht, h2⟩
    refine ⟨t, ht, ?_⟩
    rw [h1, min_eq_left ht, ← sq_abs (Ξ ω t)]
    exact pow_lt_pow_left₀ h2 hl.le two_ne_zero
  · gcongr
    refine lintegral_sq_le_of_tendsto (F := fun n ω => Z n (min t₁ t₁) ω)
      (fun n => ((hM n).integrable t₁).1) (fun n => hb n t₁) ?_
    filter_upwards [hWe, hlim t₁] with ω h1 h2
    rw [h1]
    exact h2

end NoFeller.Evt
