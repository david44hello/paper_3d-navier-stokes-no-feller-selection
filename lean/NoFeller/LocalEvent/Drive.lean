-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Tests
public import NoFeller.Stopped.StopEnergyMom

@[expose] public section

/-!
# The driving path in `H`, on one path of the solution

The tested noise is linear in the test. Along an orthonormal family made of tests it is square summable
outside a null set, and then it is the pairing with a path `M` in `H`. A countable dense family of tests
makes this true for all tests on one event.
-/

namespace NoFeller.Evt

open MeasureTheory Set Filter NoFeller.Stp InnerProductSpace
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

/-! ### Tests as elements of `H` -/

instance hasProj (D : Dom) : D.sol.HasOrthogonalProjection :=
  haveI := completeSpace_H D
  inferInstance

theorem inner_smul_H (x y : D.H) (r : ℝ) : inner ℝ x (r • y) = r * (inner ℝ x y : ℝ) :=
  real_inner_smul_right x y r

/-- The solenoidal part of a test. It differs from the test by a constant when the mean is zero by
convention. -/
noncomputable def qt : testSpace D →ₗ[ℝ] D.H where
  toFun φ := D.sol.orthogonalProjectionOnto (tL φ.2.1)
  map_add' φ ψ := by rw [← map_add]; rfl
  map_smul' c φ := by rw [← map_smul]; rfl

theorem pair_eq_qt (v : D.H) (φ : testSpace D) : D.pair v φ.1 = inner ℝ v (qt φ) := by
  rw [pair_eq_inner φ.2.1]
  exact (D.sol.inner_orthogonalProjectionOnto_eq_of_mem_left v (tL φ.2.1)).symm

/-- An orthonormal family of solenoidal parts of tests that spans a dense sequence of tests. -/
theorem exists_frame (D : Dom) : ∃ (J : Set ℕ) (e : J → D.H) (τ : J → testSpace D) (ψ : ℕ → testSpace D),
    Orthonormal ℝ e ∧ (∀ i, qt (τ i) = e i) ∧ (∀ n, qt (ψ n) ∈ Submodule.span ℝ (range e)) ∧
    ∀ φ, D.IsSolTest φ → ∃ R : ℕ, ∀ δ > 0, ∃ n, Near D R δ φ (ψ n).1 := by
  obtain ⟨ψ, hψ, hd⟩ := exists_dense_tests D
  set ψ' : ℕ → testSpace D := fun n => ⟨ψ n, hψ n⟩ with hψ'
  set f : ℕ → D.H := fun n => qt (ψ' n) with hf
  have h1 : ∀ i, gramSchmidtNormed ℝ f i ∈ LinearMap.range (qt (D := D)) := by
    intro i
    have h2 : gramSchmidtNormed ℝ f i ∈ Submodule.span ℝ (range f) := by
      rw [← span_gramSchmidt ℝ f, ← span_gramSchmidtNormed_range]
      exact Submodule.subset_span (mem_range_self i)
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨n, rfl⟩
    exact ⟨ψ' n, rfl⟩
  choose t ht using h1
  refine ⟨{i | gramSchmidtNormed ℝ f i ≠ 0}, fun i => gramSchmidtNormed ℝ f i, fun i => t i, ψ',
    gramSchmidtNormed_orthonormal' f, fun i => ht i, fun n => ?_, hd⟩
  have h3 : f n ∈ Submodule.span ℝ (range (gramSchmidtNormed ℝ f)) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    exact Submodule.subset_span (mem_range_self n)
  refine Submodule.span_le.2 ?_ h3
  rintro _ ⟨i, rfl⟩
  by_cases h4 : gramSchmidtNormed ℝ f i = 0
  · rw [h4]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨i, h4⟩, rfl⟩

/-! ### The tested noise is linear -/

theorem drift_integrableOn {u : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v)
    {φ : E3 → E3} (hφ : D.IsTest φ) (t : ℝ≥0) :
    IntegrableOn (fun r : ℝ => D.drift (u r.toNNReal) φ) (Icc (0 : ℝ) t) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 (path_drift_integrable hφ hw 0 t)

/-- The noise as a linear functional of the test. -/
theorem exists_noiseL (h : D.H) {u : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v)
    (t : ℝ≥0) : ∃ Λ : testSpace D →ₗ[ℝ] ℝ, ∀ φ, Λ φ = noise h u φ.1 t := by
  refine ⟨pairL (u t) - pairL h - ⟨⟨fun φ => timeInt t fun r => D.drift (u r) φ.1, fun φ ψ => ?_⟩,
    fun c φ => ?_⟩, fun φ => rfl⟩
  · unfold timeInt
    rw [← integral_add (drift_integrableOn hw φ.2.1 t) (drift_integrableOn hw ψ.2.1 t)]
    exact integral_congr_ae (ae_of_all _ fun r => (driftL (u r.toNNReal)).map_add φ ψ)
  · unfold timeInt
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun r => (driftL (u r.toNNReal)).map_smul c φ)

theorem noise_continuous (h : D.H) {u : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v)
    (φ : testSpace D) : Continuous fun t => noise h u φ.1 t := by
  unfold noise
  refine Continuous.sub (Continuous.sub ?_ continuous_const) ?_
  · simp only [pair_eq_qt]; exact hw _
  · have h1 := (intervalIntegral.continuous_primitive (path_drift_integrable φ.2.1 hw) 0).comp
      NNReal.continuous_coe
    refine h1.congr fun t => ?_
    simp only [Function.comp, timeInt]
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc]

/-! ### The driving path -/

variable {J : Set ℕ} {e : J → D.H} {τ : J → testSpace D}

/-- `M(t) = ∑ᵢ ⟨noise, eᵢ⟩ eᵢ`. -/
noncomputable def drive (h : D.H) (e : J → D.H) (τ : J → testSpace D) (u : ℝ≥0 → D.H) (t : ℝ≥0) : D.H :=
  ∑' i, noise h u (τ i).1 t • e i

/-- The properties of one path of the solution from which `M` is built. -/
structure DrivePath (h : D.H) (e : J → D.H) (τ : J → testSpace D) (ψ : ℕ → testSpace D)
    (u : ℝ≥0 → D.H) : Prop where
  weak : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v
  bound : ∀ T : ℕ, ∃ l : ℝ, ∀ t ≤ (T : ℝ≥0), ∀ s : Finset J, ∑ i ∈ s, noise h u (τ i).1 t ^ 2 ≤ l
  null : ∀ n t, ∃ c : J →₀ ℝ, qt (ψ n) = c.sum (fun i a => a • e i) ∧
    noise h u (ψ n).1 t = c.sum fun i a => a * noise h u (τ i).1 t

variable {h : D.H} {ψ : ℕ → testSpace D} {u : ℝ≥0 → D.H}

theorem DrivePath.hasSum (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e) (t : ℝ≥0) :
    HasSum (fun i => noise h u (τ i).1 t • e i) (drive h e τ u t) := by
  haveI := completeSpace_H D
  obtain ⟨l, hl⟩ := S.bound ⌈t⌉₊
  have h1 : Summable fun i => ‖noise h u (τ i).1 t‖ ^ 2 := by
    refine summable_of_sum_le (fun i => sq_nonneg _) (c := l) fun s => ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hl t (Nat.le_ceil t) s
  have h2 := (he.orthogonalFamily.summable_iff_norm_sq_summable fun i => noise h u (τ i).1 t).2 h1
  refine Summable.hasSum ?_
  simpa using h2

theorem DrivePath.inner_hasSum (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e) (t : ℝ≥0) (v : D.H) :
    HasSum (fun i => noise h u (τ i).1 t * inner ℝ (e i) v) (inner ℝ (drive h e τ u t) v) := by
  have h1 := (S.hasSum he t).mapL (innerSL ℝ v)
  simp only [innerSL_apply_apply, inner_smul_H] at h1
  simpa only [real_inner_comm] using h1

theorem DrivePath.inner_e (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e) (t : ℝ≥0) (i : J) :
    inner ℝ (drive h e τ u t) (e i) = noise h u (τ i).1 t := by
  classical
  refine (S.inner_hasSum he t (e i)).unique ?_
  have h1 := hasSum_ite_eq i (noise h u (τ i).1 t)
  refine h1.congr_fun fun j => ?_
  rw [orthonormal_iff_ite.1 he j i]
  by_cases h2 : j = i <;> simp [h2]

theorem DrivePath.norm_sq (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e) (t : ℝ≥0) :
    HasSum (fun i => noise h u (τ i).1 t ^ 2) (‖drive h e τ u t‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (S.inner_hasSum he t _).congr_fun fun i => ?_
  rw [real_inner_comm, S.inner_e he, sq]

theorem DrivePath.norm_le (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e) (T : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ (T : ℝ≥0), ‖drive h e τ u t‖ ≤ C := by
  obtain ⟨l, hl⟩ := S.bound T
  refine ⟨√l, Real.sqrt_nonneg _, fun t ht => Real.le_sqrt_of_sq_le ?_⟩
  exact hasSum_le_of_sum_le (S.norm_sq he t) (hl t ht)

/-- **The equation with the driving path, for every solenoidal test and every time.** -/
theorem DrivePath.equation (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e)
    (hd : ∀ φ, D.IsSolTest φ → ∃ R : ℕ, ∀ δ > 0, ∃ n, Near D R δ φ (ψ n).1) {φ : E3 → E3}
    (hφ : D.IsSolTest φ) (t : ℝ≥0) : D.pair (drive h e τ u t) φ = noise h u φ t := by
  haveI := completeSpace_H D
  -- the dense tests
  have h1 : ∀ n, D.pair (drive h e τ u t) (ψ n).1 = noise h u (ψ n).1 t := by
    intro n
    obtain ⟨c, h2, h3⟩ := S.null n t
    rw [pair_eq_qt, h2, h3, Finsupp.sum, Finsupp.sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_H, S.inner_e he]
  obtain ⟨R, hR⟩ := hd φ hφ
  obtain ⟨C, hC0, hC⟩ := weakCurve_bounded S.weak (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))
  set V : ℝ := (D.vol (Metric.closedBall 0 R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set K : ℝ := (V + 2 * ‖drive h e τ u t‖ ^ 2) + (V + 2 * C ^ 2) + (V + 2 * ‖h‖ ^ 2) + t * (V + 2 * C ^ 2)
    with hK
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ δ > 0, |D.pair (drive h e τ u t) φ - noise h u φ t| ≤ δ * K := by
    intro δ hδ
    obtain ⟨n, hn⟩ := hR δ hδ
    have hb := near_bound hδ.le hφ (ψ n).2 hn
    have hu : ∀ r ≤ t, 2 * ‖u r‖ ^ 2 ≤ 2 * C ^ 2 := fun r hr => by
      have := hC r ⟨zero_le, hr⟩
      gcongr
    have a1 := (hb (drive h e τ u t)).1
    have a2 := (hb (u t)).1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hu t le_rfl)) hδ.le)
    have a3 := (hb h).1
    have a4 : |timeInt t (fun r => D.drift (u r) φ) - timeInt t fun r => D.drift (u r) (ψ n).1|
        ≤ δ * (V + 2 * C ^ 2) * t := by
      unfold timeInt
      rw [← integral_sub (drift_integrableOn S.weak hφ.1 t) (drift_integrableOn S.weak (ψ n).2.1 t),
        ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (by simp) (C := δ * (V + 2 * C ^ 2)) fun r hr => ?_).trans
        (le_of_eq ?_)
      · rw [Real.norm_eq_abs]
        exact (hb _).2.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hu _ (Real.toNNReal_le_iff_le_coe.2 hr.2))) hδ.le)
      · simp [Measure.real, Real.volume_Icc]
    have h4 : D.pair (drive h e τ u t) φ - noise h u φ t
        = (D.pair (drive h e τ u t) φ - D.pair (drive h e τ u t) (ψ n).1)
          - (D.pair (u t) φ - D.pair (u t) (ψ n).1) + (D.pair h φ - D.pair h (ψ n).1)
          + (timeInt t (fun r => D.drift (u r) φ) - timeInt t fun r => D.drift (u r) (ψ n).1) := by
      rw [h1 n]; unfold noise; ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_
    calc _ ≤ δ * (V + 2 * ‖drive h e τ u t‖ ^ 2) + δ * (V + 2 * C ^ 2) + δ * (V + 2 * ‖h‖ ^ 2)
          + δ * (V + 2 * C ^ 2) * t := by gcongr
      _ = δ * K := by rw [hK]; ring
  have h5 : |D.pair (drive h e τ u t) φ - noise h u φ t| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h6 := key (η / (K + 1)) (by positivity)
    refine h6.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h5 (abs_nonneg _)))

/-- The driving path is weakly continuous. -/
theorem DrivePath.weakCont (S : DrivePath h e τ ψ u) (he : Orthonormal ℝ e) (v : D.H) :
    Continuous fun t => inner ℝ (drive h e τ u t) v := by
  haveI := completeSpace_H D
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨T, hT⟩ : ∃ T : ℕ, t₀ < T := exists_nat_gt t₀
  obtain ⟨C, hC0, hC⟩ := S.norm_le he T
  -- the approximations of `v`
  have hv : Summable fun i => inner ℝ (e i) v * inner ℝ (e i) v := by
    have := he.inner_products_summable v
    refine this.congr fun i => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  set w : Finset J → D.H := fun s => ∑ i ∈ s, (inner ℝ (e i) v : ℝ) • e i with hw
  have hsum : Summable fun i => (inner ℝ (e i) v : ℝ) • e i := by
    have h1 := (he.orthogonalFamily.summable_iff_norm_sq_summable fun i => (inner ℝ (e i) v : ℝ)).2
      (he.inner_products_summable v)
    simpa using h1
  obtain ⟨w', hw'⟩ := hsum
  have hlim : Tendsto w atTop (𝓝 w') := hw'
  have heq : ∀ t, inner ℝ (drive h e τ u t) v = (inner ℝ (drive h e τ u t) w' : ℝ) := by
    intro t
    have h1 := (S.inner_hasSum he t v)
    have h2 := hw'.mapL (innerSL ℝ (drive h e τ u t))
    simp only [innerSL_apply_apply, inner_smul_H, S.inner_e he] at h2
    exact h1.unique (h2.congr_fun fun i => mul_comm _ _)
  simp only [heq]
  have hcont : ∀ s, Continuous fun t => inner ℝ (drive h e τ u t) (w s) := by
    intro s
    simp only [hw, inner_sum, inner_smul_H, S.inner_e he]
    exact continuous_finsetSum _ fun i _ => (noise_continuous h S.weak (τ i)).const_mul _
  have hunif : TendstoUniformlyOn (fun s t => (inner ℝ (drive h e τ u t) (w s) : ℝ))
      (fun t => inner ℝ (drive h e τ u t) w') atTop (Iic (T : ℝ≥0)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hlim) (ε / (C + 1)) (by positivity)] with s hs t ht
    rw [Real.dist_eq, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans_lt ?_
    rw [dist_eq_norm, norm_sub_rev] at hs
    calc ‖drive h e τ u t‖ * ‖w' - w s‖ ≤ C * ‖w' - w s‖ := by gcongr; exact hC t ht
      _ ≤ (C + 1) * ‖w' - w s‖ := by gcongr; linarith
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := by field_simp
  exact (hunif.continuousOn (Frequently.of_forall fun s => (hcont s).continuousOn)).continuousAt
    (Iic_mem_nhds hT)

end NoFeller.Evt
