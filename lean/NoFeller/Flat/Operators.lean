-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Chart

@[expose] public section

/-!
# Norms of multiplication operators and of explicit sources
-/

namespace NoFeller

open MeasureTheory Set
open scoped ENNReal

theorem measurableSet_chartDomain (ν : ℝ) : MeasurableSet (chartDomain ν) :=
  (measurable_fst measurableSet_Ico).inter
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))

theorem ae_ages (ν : ℝ) : ∀ᵐ x ∂chartMeasure ν, x ∈ ages := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (measurableSet_chartDomain ν)] with x hx using hx.2

theorem chartMeasure_ac (ν : ℝ) : chartMeasure ν ≪ volume.restrict ages :=
  (withDensity_absolutelyContinuous _ _).trans
    (Measure.restrict_mono (fun _ hx => hx.2) le_rfl).absolutelyContinuous

theorem measurableSet_ages : MeasurableSet ages :=
  measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)

theorem aesm_of_continuousOn {G : Type*} [NormedAddCommGroup G] [SecondCountableTopology G]
    {f : Pt → G} (hf : ContinuousOn f ages) (ν : ℝ) :
    AEStronglyMeasurable f (chartMeasure ν) :=
  (hf.aestronglyMeasurable measurableSet_ages).mono_ac (chartMeasure_ac ν)

theorem matOf_apply (M : Fin 2 → Fin 2 → Pt → ℝ) (x : Pt) (v : V2) (i : Fin 2) :
    matOf M x v i = M i 0 x * v 0 + M i 1 x * v 1 := by
  simp [matOf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem norm_matOf_le {M : Fin 2 → Fin 2 → Pt → ℝ} {A : ℝ} {x : Pt}
    (h : ∀ i j, |M i j x| ≤ A) : ‖matOf M x‖ ≤ 4 * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by simpa using PiLp.norm_apply_le v i
  have hc : ∀ i, |matOf M x v i| ≤ 2 * A * ‖v‖ := by
    intro i
    rw [matOf_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul (h i 0) (hv 0) (abs_nonneg _) hA
    have := mul_le_mul (h i 1) (hv 1) (abs_nonneg _) hA
    linarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h0 := hc 0
  have h1 := hc 1
  have hp : 0 ≤ 2 * A * ‖v‖ := by positivity
  have s0 : ‖matOf M x v 0‖ ^ 2 ≤ (2 * A * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using h0) 2
  have s1 : ‖matOf M x v 1‖ ^ 2 ≤ (2 * A * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using h1) 2
  nlinarith

theorem continuousOn_matOf {M : Fin 2 → Fin 2 → Pt → ℝ} (h : ∀ i j, ContinuousOn (M i j) ages) :
    ContinuousOn (matOf M) ages := by
  have h1 : ContinuousOn (fun x => (Matrix.of fun i j => M i j x : Matrix (Fin 2) (Fin 2) ℝ))
      ages := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h i j
  have h2 : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).toAlgEquiv.toLinearMap
  exact h2.comp_continuousOn h1

/-- A coefficient that is continuous and bounded at positive ages. -/
structure Coef (M : Fin 2 → Fin 2 → Pt → ℝ) (A : ℝ) : Prop where
  cont : ∀ i j, ContinuousOn (M i j) ages
  le : ∀ i j, ∀ x ∈ ages, |M i j x| ≤ A

theorem Coef.memLp {M : Fin 2 → Fin 2 → Pt → ℝ} {A : ℝ} (h : Coef M A) (ν : ℝ) :
    MemLp (matOf M) ∞ (chartMeasure ν) :=
  memLp_top_of_bound (aesm_of_continuousOn (continuousOn_matOf h.cont) ν) (4 * A) <| by
    filter_upwards [ae_ages ν] with x hx using norm_matOf_le fun i j => h.le i j x hx

theorem Coef.nonneg {M : Fin 2 → Fin 2 → Pt → ℝ} {A : ℝ} (h : Coef M A) : 0 ≤ A :=
  (abs_nonneg _).trans (h.le 0 0 (0, 0, 1) (by simp [ages]))

theorem Coef.norm_mulOp_le {M : Fin 2 → Fin 2 → Pt → ℝ} {A : ℝ} (h : Coef M A) (ν : ℝ) :
    ‖mulOp ν (matOf M)‖ ≤ 4 * A := by
  have hA := h.nonneg
  rw [mulOp, dite_eq_left (h.memLp ν)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F => ?_
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine (ContinuousLinearMap.norm_holder_apply_apply_le _ _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.id ℝ (V2 →L[ℝ] V2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(h.memLp ν).toLp (matOf M)‖ ≤ 4 * A := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [eLpNorm_exponent_top]
    · refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [ae_ages ν] with x hx using norm_matOf_le fun i j => h.le i j x hx
    · exact (h.memLp ν).aestronglyMeasurable
  calc _ ≤ 1 * (4 * A) * ‖F‖ := by gcongr
    _ = _ := by ring

theorem mulOp_coeFn {ν : ℝ} {a : Pt → V2 →L[ℝ] V2} (h : MemLp a ∞ (chartMeasure ν)) (F : Src ν) :
    mulOp ν a F =ᵐ[chartMeasure ν] fun x => a x (F x) := by
  rw [mulOp, dite_eq_left h, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := pX)
    (ContinuousLinearMap.id ℝ (V2 →L[ℝ] V2)) (h.toLp a) F, h.coeFn_toLp] with x h1 h2
  rw [h1, h2]; rfl

/-- Multiplication operators whose matrix functions agree at positive ages up to a sum. -/
theorem mulOp_add_of {ν : ℝ} {M N P : Fin 2 → Fin 2 → Pt → ℝ} {A B C : ℝ} (hM : Coef M A)
    (hN : Coef N B) (hP : Coef P C) (h : ∀ i j, ∀ x ∈ ages, M i j x = N i j x + P i j x) :
    mulOp ν (matOf M) = mulOp ν (matOf N) + mulOp ν (matOf P) := by
  ext1 F
  refine Lp.ext ?_
  rw [add_apply]
  filter_upwards [mulOp_coeFn (hM.memLp ν) F, mulOp_coeFn (hN.memLp ν) F,
    mulOp_coeFn (hP.memLp ν) F, Lp.coeFn_add (mulOp ν (matOf N) F) (mulOp ν (matOf P) F),
    ae_ages ν] with x h1 h2 h3 h4 hx
  rw [h1, h4, Pi.add_apply, h2, h3]
  ext i
  simp only [PiLp.add_apply, matOf_apply, h i _ x hx]
  ring

theorem mulOp_smul_of {ν : ℝ} {M N : Fin 2 → Fin 2 → Pt → ℝ} {A B : ℝ} (hM : Coef M A)
    (hN : Coef N B) (a : ℝ) (h : ∀ i j, ∀ x ∈ ages, M i j x = a * N i j x) :
    mulOp ν (matOf M) = a • mulOp ν (matOf N) := by
  ext1 F
  refine Lp.ext ?_
  rw [smul_apply]
  filter_upwards [mulOp_coeFn (hM.memLp ν) F, mulOp_coeFn (hN.memLp ν) F,
    Lp.coeFn_smul a (mulOp ν (matOf N) F), ae_ages ν] with x h1 h2 h4 hx
  rw [h1, h4, Pi.smul_apply, h2]
  ext i
  simp only [PiLp.smul_apply, matOf_apply, h i _ x hx, smul_eq_mul]
  ring

end NoFeller
