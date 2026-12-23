-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Domain

@[expose] public section

/-!
# The defect as the divergence of a square integrable tensor
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {R : ℝ} {u : Fin 3 → ℝ → E3 → ℝ} {D : Dom}

/-- The components of a test. -/
noncomputable def cps (φ : E3 → E3) (i : Fin 3) (x : E3) : ℝ := φ x i

/-- The localized field at time `t`. -/
noncomputable def Vf (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (t : ℝ) : E3 → E3 :=
  vec fun i => Vt R u i t

theorem loc_Vt (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x, ∑ i, dd i (u i t) x = 0) : Loc R fun i => Vt R u i t :=
  ⟨cc_Vs hR fun i => (hu i).slice ht, fun i => Vs_off hR _ i,
    Vs_div hR (fun i => (hu i).slice ht) hd⟩

/-- The zero order coefficient of the tested equation. -/
noncomputable def Aco (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (i : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  dt (Vt R u i) t x - lap (Vt R u i t) x

theorem dt_vec {F : Fin 3 → ℝ → E3 → ℝ} (hF : ∀ i, JS (Ioi 0) (F i)) {t : ℝ} (ht : 0 < t) (x : E3)
    (i : Fin 3) : deriv (fun r => vec (fun i => F i r) x) t i = dt (F i) t x := by
  have h0 : DifferentiableAt ℝ (fun r => vec (fun i => F i r) x) t :=
    differentiableAt_euclidean.2 fun i =>
      ((hF i).hasDerivAt isOpen_Ioi (show t ∈ Ioi (0 : ℝ) from ht) x).differentiableAt
  exact (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    h0.hasDerivAt).deriv).symm

theorem cc_Aco (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t) (i : Fin 3) :
    Cc (Aco R u i t) := by
  have e : Aco R u i t = fun x => Vs R (fun i => dt (u i) t) i x - lap (Vt R u i t) x :=
    funext fun x => by rw [Aco, dt_Vt hR hu ht]
  rw [e]
  exact (cc_Vs hR (fun i => ((hu i).dt isOpen_Ioi).slice ht) i).sub
    (cc_Vs hR (fun i => (hu i).slice ht) i).lap

/-- The tested equation on the domain. -/
theorem eqn_eq (hR : 0 < R) (hR2 : R < 1 / 2) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x, ∑ i, dd i (u i t) x = 0) {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, (inner ℝ (deriv (fun r => Vf R u r x) t - lap3 (Vf R u t) x) (φ x)
        - inner ℝ (Vf R u t x) (fderiv ℝ φ x (Vf R u t x))) ∂D.vol = RR R u t (cps φ) := by
  have hL := loc_Vt hR hu ht hd
  have hs : ContDiff ℝ ∞ (Vf R u t) := smooth_vec fun i => (hL.cc i).smooth
  have hcφ : ∀ i, ContDiff ℝ ∞ (cps φ i) := smooth_comp hφ
  have hjs := js_Vt hR hu
  have e : ∀ x, inner ℝ (deriv (fun r => Vf R u r x) t - lap3 (Vf R u t) x) (φ x)
        - inner ℝ (Vf R u t x) (fderiv ℝ φ x (Vf R u t x))
      = (∑ i, Aco R u i t x * cps φ i x)
        - ∑ i, ∑ l, Vt R u i t x * Vt R u l t x * dd l (cps φ i) x := by
    intro x
    rw [inner_eq_sum, inner_eq_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.sub_apply, lap3_apply hs]
      have h1 : deriv (fun r => Vf R u r x) t i = dt (Vt R u i) t x := dt_vec hjs ht x i
      rw [h1]; rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_vec hφ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        change Vt R u i t x * (Vt R u l t x * dd l (cps φ i) x) = _
        ring
  have cA := cc_Aco hR hu ht
  have i1 : ∀ i, Integrable fun x => Aco R u i t x * cps φ i x := fun i => by
    simpa only [mul_comm] using integrable_mul_cc (hcφ i).continuous (cA i)
  have i2 : ∀ i l, Integrable fun x => Vt R u i t x * Vt R u l t x * dd l (cps φ i) x :=
    fun i l => by
      simpa only [mul_comm] using integrable_mul_cc (smooth_dd (hcφ i) l).continuous
        ((hL.cc i).mul_right (hL.cc l).smooth)
  rw [integral_congr_ae (Eventually.of_forall e), integral_vol D fun x hx => ?_]
  · rw [integral_sub (integrable_finsetSum _ fun i _ => i1 i)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => i2 i l),
      integral_finsetSum _ fun i _ => i1 i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => i2 i l]
    simp only [integral_finsetSum _ fun l _ => i2 _ l]
    rfl
  · rw [mem_ball_zero_iff, not_lt] at hx
    have hx' : R < ‖x‖ := by linarith
    have h1 : ∀ i, Aco R u i t x = 0 := fun i => by
      rw [Aco, dt_Vt hR hu ht, Vs_off hR _ i x hx']
      rw [lap_zero_off (hL.off i) x hx', sub_zero]
    have h2 : ∀ i, Vt R u i t x = 0 := fun i => hL.off i x hx'
    simp [h1, h2]

/-- Constants do not matter. -/
theorem RR_sub_const (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x, ∑ i, dd i (u i t) x = 0) (hd' : ∀ x, ∑ i, dd i (dt (u i) t) x = 0)
    {φ : Fin 3 → E3 → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (c : Fin 3 → ℝ) :
    RR R u t (fun i x => φ i x - c i) = RR R u t φ := by
  have hL := loc_Vt hR hu ht hd
  have cA := cc_Aco hR hu ht
  have hL' : Loc R (Vs R fun i => dt (u i) t) :=
    ⟨cc_Vs hR fun i => ((hu i).dt isOpen_Ioi).slice ht, fun i => Vs_off hR _ i,
      Vs_div hR (fun i => ((hu i).dt isOpen_Ioi).slice ht) hd'⟩
  have z : ∀ i, ∫ x, Aco R u i t x = 0 := by
    intro i
    have e : ∀ x, Aco R u i t x = Vs R (fun i => dt (u i) t) i x - lap (Vt R u i t) x := fun x => by
      rw [Aco, dt_Vt hR hu ht]
    simp only [e]
    rw [integral_sub (hL'.cc i).integrable (hL.cc i).lap.integrable, hL'.integral_zero i]
    have h1 := ibp_lap (contDiff_const (c := (1 : ℝ))) (hL.cc i)
    have h2 : lap (fun _ : E3 => (1 : ℝ)) = fun _ => 0 := by
      funext x; simp [lap, dd_const]
    rw [h2] at h1
    simp only [one_mul, zero_mul, integral_zero] at h1
    rw [h1, sub_zero]
  have e1 : ∀ i, ∫ x, Aco R u i t x * (φ i x - c i) = ∫ x, Aco R u i t x * φ i x := by
    intro i
    have i1 : Integrable fun x => Aco R u i t x * φ i x := by
      simpa only [mul_comm] using integrable_mul_cc (hφ i).continuous (cA i)
    simp only [mul_sub]
    rw [integral_sub i1 ((cA i).integrable.mul_const _), integral_mul_const, z, zero_mul, sub_zero]
  have e2 : ∀ i l, dd l (fun x => φ i x - c i) = dd l (φ i) := fun i l => by
    rw [dd_sub (hφ i) contDiff_const, dd_const]; simp
  have e3 : ∀ ψ : Fin 3 → E3 → ℝ, RR R u t ψ = (∑ i, ∫ x, Aco R u i t x * ψ i x)
      - ∑ i, ∑ l, ∫ x, Vt R u i t x * Vt R u l t x * dd l (ψ i) x := fun ψ => rfl
  rw [e3, e3]
  simp only [e1, e2]

/-- The defect functional. -/
noncomputable def lT (R : ℝ) (u : Fin 3 → ℝ → E3 → ℝ) (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i))
    (D : Dom) (t : ℝ) : Tst D →ₗ[ℝ] ℝ :=
  open Classical in
  if ht : 0 < t then
    { toFun := fun φ => -RR R u t (cps φ)
      map_add' := fun φ ψ => by
        have hcc : ∀ i, Cc (Vt R u i t) := cc_Vs hR fun i => (hu i).slice ht
        have cA := cc_Aco hR hu ht
        have hc : ∀ (φ : Tst D) i, ContDiff ℝ ∞ (cps φ i) := fun φ => smooth_comp φ.2.1.smooth
        have i1 : ∀ (φ : Tst D) i, Integrable fun x => Aco R u i t x * cps φ i x := fun φ i => by
          simpa only [mul_comm] using integrable_mul_cc (hc φ i).continuous (cA i)
        have i2 : ∀ (φ : Tst D) i l, Integrable fun x =>
            Vt R u i t x * Vt R u l t x * dd l (cps φ i) x := fun φ i l => by
          simpa only [mul_comm] using integrable_mul_cc (smooth_dd (hc φ i) l).continuous
            ((hcc i).mul_right (hcc l).smooth)
        have e3 : ∀ ψ : Fin 3 → E3 → ℝ, RR R u t ψ = (∑ i, ∫ x, Aco R u i t x * ψ i x)
            - ∑ i, ∑ l, ∫ x, Vt R u i t x * Vt R u l t x * dd l (ψ i) x := fun ψ => rfl
        have e4 : ∀ i, cps ((φ + ψ : Tst D) : E3 → E3) i = fun x => cps φ i x + cps ψ i x :=
          fun i => rfl
        have e5 : ∀ i, ∫ x, Aco R u i t x * cps ((φ + ψ : Tst D) : E3 → E3) i x
            = (∫ x, Aco R u i t x * cps φ i x) + ∫ x, Aco R u i t x * cps ψ i x := fun i => by
          rw [← integral_add (i1 φ i) (i1 ψ i)]
          exact integral_congr_ae (Eventually.of_forall fun x => by simp only [e4]; ring)
        have e6 : ∀ i l, ∫ x, Vt R u i t x * Vt R u l t x
              * dd l (cps ((φ + ψ : Tst D) : E3 → E3) i) x
            = (∫ x, Vt R u i t x * Vt R u l t x * dd l (cps φ i) x)
              + ∫ x, Vt R u i t x * Vt R u l t x * dd l (cps ψ i) x := fun i l => by
          rw [← integral_add (i2 φ i l) (i2 ψ i l)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [e4, dd_add (hc φ i) (hc ψ i)]; ring
        simp only [e3, e5, e6, Finset.sum_add_distrib]; ring
      map_smul' := fun c φ => by
        have hc : ∀ (φ : Tst D) i, ContDiff ℝ ∞ (cps φ i) := fun φ => smooth_comp φ.2.1.smooth
        have e3 : ∀ ψ : Fin 3 → E3 → ℝ, RR R u t ψ = (∑ i, ∫ x, Aco R u i t x * ψ i x)
            - ∑ i, ∑ l, ∫ x, Vt R u i t x * Vt R u l t x * dd l (ψ i) x := fun ψ => rfl
        have e4 : ∀ i, cps ((c • φ : Tst D) : E3 → E3) i = fun x => c * cps φ i x := fun i => rfl
        have e5 : ∀ i, ∫ x, Aco R u i t x * cps ((c • φ : Tst D) : E3 → E3) i x
            = c * ∫ x, Aco R u i t x * cps φ i x := fun i => by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x => by simp only [e4]; ring)
        have e6 : ∀ i l, ∫ x, Vt R u i t x * Vt R u l t x
              * dd l (cps ((c • φ : Tst D) : E3 → E3) i) x
            = c * ∫ x, Vt R u i t x * Vt R u l t x * dd l (cps φ i) x := fun i l => by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [e4, dd_const_mul (hc φ i)]; ring
        simp only [e3, e5, e6, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]; ring }
  else 0

theorem lT_apply (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {t : ℝ} (ht : 0 < t) (φ : Tst D) :
    lT R u hR hu D t φ = -RR R u t (cps φ) := by
  rw [lT, dite_eq_left ht]; rfl

/-- The tested equation is continuous in time. -/
theorem continuousOn_RR (hR : 0 < R) (hu : ∀ i, JS (Ioi 0) (u i)) {φ : Fin 3 → E3 → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : ContinuousOn (fun t => RR R u t φ) (Ioi 0) := by
  have hI := isOpen_Ioi (a := (0 : ℝ))
  have hjs := js_Vt hR hu
  have hK := isCompact_closedBall (0 : E3) R
  have hoff : ∀ i, ∀ t ∈ Ioi (0 : ℝ), ∀ x ∉ closedBall (0 : E3) R, Vt R u i t x = 0 :=
    fun i t _ x hx => Vs_off hR _ i x (by simpa using hx)
  have c1 : ∀ i, ContinuousOn (fun t => ∫ x, (dt (Vt R u i) t x - lap (Vt R u i t) x) * φ i x)
      (Ioi 0) := fun i => by
    refine (((hjs i).dt hI).sub ((hjs i).lap hI)).mul (JS.of_space (hφ i))
      |>.continuousOn_integral hI hK fun t ht x hx => ?_
    rw [JS.dt_support hI (hoff i) t ht x hx, lap_zero_off (fun x hx => hoff i t ht x
      (by simpa using hx)) x (by simpa using hx)]; ring
  have c2 : ∀ i l, ContinuousOn (fun t => ∫ x, Vt R u i t x * Vt R u l t x * dd l (φ i) x)
      (Ioi 0) := fun i l => by
    refine (((hjs i).mul (hjs l)).mul (JS.of_space (smooth_dd (hφ i) l))).continuousOn_integral
      hI hK fun t ht x hx => ?_
    rw [hoff i t ht x hx]; ring
  exact (continuousOn_finsetSum _ fun i _ => c1 i).sub
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => c2 i l)

instance sfinite_vol (D : Dom) : SFinite D.vol := by
  cases D
  · exact (inferInstance : SFinite (volume : Measure E3))
  · exact (inferInstance : SFinite ((volume : Measure E3).restrict cube))
  · exact (inferInstance : SFinite ((volume : Measure E3).restrict cube))

instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

theorem second_countable (D : Dom) : SecondCountableTopology (PiLp 2 fun _ : Fin 3 => D.L2) := by
  have h : SecondCountableTopology D.L2 := Lp.SecondCountableTopology
  exact PiLp.secondCountableTopology 2 _

/-- **The defect tensor.** -/
theorem exists_defect (D : Dom) (hR : 0 < R) (hR2 : R < 1 / 2) : ∃ K, 0 < K ∧
    ∀ {C : ℝ} {u : Fin 3 → ℝ → E3 → ℝ} {q : Fin 3 → Fin 3 → ℝ → E3 → ℝ} {E : ℝ → ℝ},
    FlowB u q C → (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ E t) → (∀ t ∈ Ioo (0 : ℝ) 1, ∀ i l,
      eLpNorm (fun x => u i t x * u l t x - q i l t x) 2 volume ≤ ENNReal.ofReal (E t)) →
    ∃ d : ℝ → PiLp 2 fun _ : Fin 3 => D.L2, StronglyMeasurable d ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ‖d t‖ ≤ K * (C + C ^ 2 + E t)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ φ, D.IsSolTest φ →
        ∫ x, (inner ℝ (deriv (fun r => Vf R u r x) t - lap3 (Vf R u t) x) (φ x)
          - inner ℝ (Vf R u t x) (fderiv ℝ φ x (Vf R u t x))) ∂D.vol
        = -∫ x, ∑ j, inner ℝ (d t j x) (fderiv ℝ φ x (EuclideanSpace.single j 1)) ∂D.vol := by
  obtain ⟨K, hK, h⟩ := defect_bound hR
  refine ⟨K * 9, by positivity, ?_⟩
  intro C u q E b hE he
  have hC := b.nonneg
  have hu := b.flow.smooth
  have hsub : closedBall (0 : E3) R ⊆ hB := closedBall_subset_ball hR2
  have sc := second_countable D
  obtain ⟨d, hd1, hd2, hd3⟩ := exists_riesz_family (gradMap D) (lT R u hR hu D)
    (fun t => K * 9 * (C + C ^ 2 + E t)) (Ioo 0 1)
    (fun t ht => by have := hE t ht; positivity) (fun t ht φ => by
      rw [lT_apply hR hu ht.1, abs_neg]
      have hs : ∀ i, ContDiff ℝ ∞ (cps φ i) := smooth_comp φ.2.1.smooth
      have hN := norm_nonneg (gradMap D φ)
      have hg := fun i j => gradMap_norm φ i j
      choose c hc using fun i => poincare' (hs i) hN (hg i)
      have hT : TestB R (fun i x => cps φ i x - c i) (9 * ‖gradMap D φ‖) := by
        have e2 : ∀ i l, dd l (fun x => cps φ i x - c i) = dd l (cps φ i) := fun i l => by
          have := dd_sub (hs i) (contDiff_const (c := c i)) l
          rw [dd_const] at this
          simpa using this
        refine ⟨by positivity, fun i => (hs i).sub contDiff_const, fun x => ?_, fun i => ?_,
          fun i j => ?_⟩
        · simp only [e2]
          have := φ.2.2 x
          rwa [div3_eq φ.2.1.smooth] at this
        · exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hc i)
        · rw [e2]
          refine ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hg i j)).trans
            (ENNReal.ofReal_le_ofReal (by linarith))
      rw [← RR_sub_const hR hu ht.1 (b.flow.div t ht.1) (b.flow.dt_div ht.1) hs c]
      exact (h b hT ht (hE t ht) (he t ht)).trans (le_of_eq (by ring)))
    (fun φ => by
      have h1 : ContinuousOn (fun t => lT R u hR hu D t φ) (Ioo 0 1) := by
        refine ((continuousOn_RR hR hu (smooth_comp φ.2.1.smooth)).neg.mono
          fun t ht => ht.1).congr fun t ht => ?_
        exact lT_apply hR hu ht.1 φ
      have h2 := h1.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Ioo
      have e : (Ioo (0 : ℝ) 1).piecewise (fun t => lT R u hR hu D t φ) (fun _ => 0)
          = (Ioo (0 : ℝ) 1).indicator fun t => lT R u hR hu D t φ := by
        classical
        funext t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · rw [piecewise_eq_of_mem _ _ _ ht, indicator_of_mem ht]
        · rw [piecewise_eq_of_notMem _ _ _ ht, indicator_of_notMem ht]
      rwa [e] at h2)
  refine ⟨d, hd1, hd2, fun t ht φ hφ => ?_⟩
  rw [eqn_eq hR hR2 hu ht.1 (b.flow.div t ht.1) hφ.1.smooth]
  have h1 := hd3 t ht ⟨φ, hφ⟩
  rw [lT_apply hR hu ht.1, inner_gradMap] at h1
  have h2 : ((⟨φ, hφ⟩ : Tst D) : E3 → E3) = φ := rfl
  rw [h2] at h1
  rw [h1, neg_neg]

end NoFeller.Cut
