-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws.Approx
public import NoFeller.LocalEvent.Noise
public import NavierStokesPrevalence.Analysis.Interpolation.JointVersion

@[expose] public section

/-!
# Measurability of the terms of the local energy inequality

The weighted dissipation is a Borel function on `H`, because the graph of the weak gradient is a Polish space that is
mapped injectively. The flux along a weakly continuous path is measurable by a jointly measurable version of the path.
-/

namespace NoFeller.Exa

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt NavierStokesPrevalence
open scoped ENNReal NNReal Topology ContDiff

variable {D : Dom} {ι : Type}

/-! ### Multiplication with a bounded weight -/

theorem weight_memLp {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) :
    MemLp (fun x => χ x • ContinuousLinearMap.id ℝ E3) ⊤ D.vol := by
  refine memLp_top_of_cont (hc.smul continuous_const) (C := C) fun x => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC x)

/-- Multiplication with a bounded weight on `L²`. -/
noncomputable def wmul (D : Dom) {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) : D.L2 →L[ℝ] D.L2 :=
  mulL2 (weight_memLp hc hC)

theorem wmul_ae {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (w : D.L2) :
    ∀ᵐ x ∂D.vol, wmul D hc hC w x = χ x • w x := by
  filter_upwards [mulL2_ae (weight_memLp (D := D) hc hC) w] with x hx
  rw [wmul, hx]; rfl

theorem wmul_inner {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (v w : D.L2) :
    (inner ℝ (wmul D hc hC v) w : ℝ) = ∫ x, χ x * inner ℝ (v x) (w x) ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wmul_ae hc hC v] with x hx
  rw [hx, real_inner_smul_left]

theorem wmul_sq {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (w : D.L2) :
    ∫ x, χ x * ‖w x‖ ^ 2 ∂D.vol = inner ℝ (wmul D hc hC w) w := by
  rw [wmul_inner]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [real_inner_self_eq_norm_sq])

theorem weight_sq_int {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (w : D.L2) :
    Integrable (fun x => χ x * ‖w x‖ ^ 2) D.vol :=
  (integrable_norm_sq w).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hC)

/-! ### The weighted dissipation -/

/-- The graph of the weak gradient. -/
def wgraph (D : Dom) : Set (D.H × (Fin 3 → D.L2)) := {z | D.IsWeakGrad z.1.1 z.2}

theorem wgraph_closed (D : Dom) : IsClosed (wgraph D) := by
  have h : wgraph D = ⋂ (φ : E3 → E3) (h : D.IsTest φ) (i : Fin 3),
      {z : D.H × (Fin 3 → D.L2) | (inner ℝ (z.2 i) (tL h) : ℝ)
        = -inner ℝ z.1.1 (tL (isTest_fderiv h (EuclideanSpace.single i 1)))} := by
    ext z
    simp only [wgraph, mem_ofPred_eq, mem_iInter, inner_tL]
    rfl
  rw [h]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact ((continuous_apply i).comp continuous_snd).inner continuous_const
  · exact ((continuous_subtype_val.comp continuous_fst).inner continuous_const).neg

/-- The weighted dissipation of a field without weak gradient is zero. -/
theorem dissipOn_none {χ : E3 → ℝ} {v : D.H} (h : ¬ ∃ g, D.IsWeakGrad v.1 g) : D.dissipOn χ v = 0 := by
  unfold Dom.dissipOn Dom.wgrad
  rw [dite_eq_right h]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [AEEqFun.coeFn_zero (μ := D.vol) (β := E3)] with x hx
  simp [hx]

theorem dissipOn_eq {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) {v : D.H} {g : Fin 3 → D.L2}
    (hg : D.IsWeakGrad v.1 g) : D.dissipOn χ v = ∑ i, inner ℝ (wmul D hc hC (g i)) (g i) := by
  unfold Dom.dissipOn
  rw [Dom.wgrad_eq hg]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => weight_sq_int hc hC (g i)]
  exact Finset.sum_congr rfl fun i _ => wmul_sq hc hC (g i)

/-- **The weighted dissipation is Borel measurable.** -/
theorem measurable_dissipOn {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) :
    Measurable (D.dissipOn χ) := by
  haveI := separable_L2 D
  haveI := completeSpace_H D
  haveI : PolishSpace (wgraph D) := (wgraph_closed D).polishSpace
  letI : MeasurableSpace (wgraph D) := borel _
  haveI : BorelSpace (wgraph D) := ⟨rfl⟩
  have hinj : Function.Injective fun z : wgraph D => z.1.1 := by
    rintro ⟨⟨v, g⟩, hg⟩ ⟨⟨v', g'⟩, hg'⟩ h
    simp only at h
    subst h
    have := weakGrad_unique (D := D) (u := v.1) hg hg'
    subst this
    rfl
  have hemb : MeasurableEmbedding fun z : wgraph D => z.1.1 :=
    (continuous_fst.comp continuous_subtype_val).measurableEmbedding hinj
  have hF : Continuous fun z : wgraph D => ∑ i, (inner ℝ (wmul D hc hC (z.1.2 i)) (z.1.2 i) : ℝ) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun z : wgraph D => z.1.2 i := (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact ((wmul D hc hC).continuous.comp h1).inner h1
  have h := hemb.measurable_extend hF.measurable (measurable_const (a := (0 : ℝ)))
  convert h using 1
  funext v
  by_cases hv : ∃ g, D.IsWeakGrad v.1 g
  · obtain ⟨g, hg⟩ := hv
    have h1 := hemb.injective.extend_apply (fun z : wgraph D => ∑ i, (inner ℝ (wmul D hc hC (z.1.2 i)) (z.1.2 i) : ℝ))
      (fun _ => 0) (⟨(v, g), hg⟩ : wgraph D)
    exact (dissipOn_eq hc hC hg).trans h1.symm
  · rw [dissipOn_none hv, Function.extend_apply']
    rintro ⟨⟨⟨v', g⟩, hg⟩, h1⟩
    simp only at h1
    subst h1
    exact hv ⟨g, hg⟩

/-! ### The energies of the noise -/

theorem energyOn_eq {χ : E3 → ℝ} (hc : Continuous χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (w : D.H) :
    D.energyOn χ w = inner ℝ (wmul D hc hC w.1) w.1 / 2 := by
  rw [← wmul_sq, Dom.energyOn, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem energyOn_nonneg {χ : E3 → ℝ} (h0 : ∀ x, 0 ≤ χ x) (w : D.H) : 0 ≤ D.energyOn χ w :=
  integral_nonneg fun x => mul_nonneg (h0 x) (by positivity)

theorem energyOn_le {χ : E3 → ℝ} {C : ℝ} (h0 : ∀ x, 0 ≤ χ x) (hC : ∀ x, |χ x| ≤ C) (w : D.H) :
    D.energyOn χ w ≤ C * ‖w‖ ^ 2 := by
  have h1 : ∫ x, C * ‖w.1 x‖ ^ 2 ∂D.vol = C * ‖w‖ ^ 2 := by
    rw [integral_const_mul, integral_norm_sq]; rfl
  rw [← h1]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (h0 x) (by positivity))
    ((integrable_norm_sq w.1).const_mul C) (ae_of_all _ fun x => ?_)
  have h2 := (le_abs_self _).trans (hC x)
  have h3 := h0 x
  have h4 : 0 ≤ ‖w.1 x‖ ^ 2 := by positivity
  simp only
  nlinarith

theorem normG_hasSum (Φ : Diffusion D ι) (v : D.H) : HasSum (fun k => ‖Φ.G v k‖ ^ 2) (‖Φ.G v‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by simp) (Φ.G v)
  simpa using this

theorem coordG_cont (Φ : Diffusion D ι) (k : ι) : Continuous fun v => Φ.G v k :=
  (lp.lipschitzWith_one_eval (E := fun _ : ι => D.H) 2 k).continuous.comp (continuous_G Φ)

theorem measurable_sumEnergy [Countable ι] (Φ : Diffusion D ι) {χ : E3 → ℝ} (hc : Continuous χ) (h0 : ∀ x, 0 ≤ χ x)
    {C : ℝ} (hC : ∀ x, |χ x| ≤ C) : Measurable fun v => ∑' k, D.energyOn χ (Φ.G v k) := by
  have h1 : (fun v => ∑' k, D.energyOn χ (Φ.G v k))
      = fun v => (∑' k, ENNReal.ofReal (D.energyOn χ (Φ.G v k))).toReal := by
    funext v
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun k => (ENNReal.toReal_ofReal (energyOn_nonneg h0 _)).symm
  rw [h1]
  refine (Measurable.ennreal_tsum fun k => ?_).ennreal_toReal
  have h2 : Continuous fun w : D.H => D.energyOn χ w := by
    simp only [energyOn_eq hc hC]
    have h3 : Continuous fun w : D.H => w.1 := continuous_subtype_val
    exact (((wmul D hc hC).continuous.comp h3).inner h3).div_const 2
  exact (h2.comp (coordG_cont Φ k)).measurable.ennreal_ofReal

/-! ### The flux along a path -/

/-- A weakly continuous curve in `L²(ℝ³)` has a jointly measurable version. -/
theorem joint_version {w : ℝ → L2Field} (hw : ∀ ψ : L2Field, Continuous fun t => (inner ℝ (w t) ψ : ℝ)) :
    ∃ v : ℝ → E3 → E3, StronglyMeasurable (fun z : ℝ × E3 => v z.1 z.2) ∧
      ∀ t, v t =ᵐ[(volume : Measure E3)] (w t : E3 → E3) := by
  have htime : ∀ (n : ℕ) (x : E3), Continuous fun t : ℝ => Interp.avg n (w t : E3 → E3) x := by
    intro n x
    have hcoord : ∀ v : E3, Continuous fun t : ℝ => (inner ℝ v (Interp.avg n (w t : E3 → E3) x) : ℝ) := by
      intro v
      have hη := Interp.isSmoothCompactVec_ker_smul n x v
      have hmem : MemLp (fun y => Interp.ker n (x - y) • v) 2 (volume : Measure E3) :=
        hη.1.continuous.memLp_of_hasCompactSupport hη.2
      refine (hw (hmem.toLp _)).congr fun t => ?_
      have hc : Continuous fun y => Interp.ker n (x - y) :=
        (Interp.ker_continuous n).comp (continuous_const.sub continuous_id)
      have hs : HasCompactSupport fun y => Interp.ker n (x - y) :=
        (Interp.ker_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)
      have hint : Integrable fun y => Interp.ker n (x - y) • (w t : E3 → E3) y :=
        (Interp.locallyIntegrable_of_memLp_two (Lp.memLp (w t))).integrable_smul_left_of_hasCompactSupport hc hs
      rw [Interp.avg_eq_swap, ← integral_inner hint, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    have hpi : Continuous fun t : ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i =>
        (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (Interp.avg n (w t : E3 → E3) x) : ℝ) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => hcoord _)
    refine hpi.congr fun t => ?_
    ext i
    simp [EuclideanSpace.inner_single_left]
  have hm : ∀ n : ℕ, StronglyMeasurable fun z : ℝ × E3 => Interp.avg n (w z.1 : E3 → E3) z.2 := fun n =>
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t x => Interp.avg n (w t : E3 → E3) x)
      (htime n) fun t => (Interp.avg_contDiff n (Lp.memLp (w t))).continuous.stronglyMeasurable
  refine ⟨fun t x => limUnder atTop fun n => Interp.avg n (w t : E3 → E3) x, StronglyMeasurable.limUnder hm, fun t => ?_⟩
  filter_upwards [Interp.avg_tendsto_ae (Lp.memLp (w t))] with x hx
  exact hx.limUnder_eq

theorem weak_L2 {u : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => (inner ℝ (u t) v : ℝ)) (ψ : D.L2) :
    Continuous fun t : ℝ => (inner ℝ (u t.toNNReal).1 ψ : ℝ) := by
  haveI := completeSpace_H D
  haveI : D.sol.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  refine ((hw (D.sol.orthogonalProjectionOnto ψ)).comp continuous_real_toNNReal).congr fun t => ?_
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u t.toNNReal) ψ

/-- **The flux along a path is measurable.** -/
theorem measurable_fluxOn {u : ℝ≥0 → Dom.space.H} (hw : ∀ v, Continuous fun t => (inner ℝ (u t) v : ℝ))
    {p : ℝ≥0 → E3 → ℝ} (hp : Measurable fun z : ℝ≥0 × E3 => p z.1 z.2) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Measurable fun r : ℝ => Dom.space.fluxOn χ (u r.toNNReal) (p r.toNNReal) := by
  obtain ⟨v, hv, hve⟩ := joint_version (w := fun r => (u r.toNNReal).1) (weak_L2 hw)
  have hvm := hv.measurable
  have hpm : Measurable fun z : ℝ × E3 => p z.1.toNNReal z.2 :=
    hp.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hd1 : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hd2 : Continuous (lapS χ) := by
    unfold lapS
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ χ z (EuclideanSpace.single i 1) :=
      (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hap : Measurable fun z : ℝ × E3 => fderiv ℝ χ z.2 (v z.1 z.2) := by
    have h1 : Continuous fun q : E3 × E3 => fderiv ℝ χ q.1 q.2 := (hd1.comp continuous_fst).clm_apply continuous_snd
    exact h1.measurable.comp (measurable_snd.prodMk hvm)
  have hF : Measurable fun z : ℝ × E3 => ‖v z.1 z.2‖ ^ 2 / 2 * lapS χ z.2
      + (‖v z.1 z.2‖ ^ 2 / 2 + p z.1.toNNReal z.2) * fderiv ℝ χ z.2 (v z.1 z.2) :=
    (((hvm.norm.pow_const 2).div_const 2).mul (hd2.measurable.comp measurable_snd)).add
      ((((hvm.norm.pow_const 2).div_const 2).add hpm).mul hap)
  have h := (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E3))).measurable
  convert h using 1
  funext r
  refine integral_congr_ae ?_
  have h1 : v r =ᵐ[(volume : Measure E3)] ((u r.toNNReal).1 : E3 → E3) := hve r
  filter_upwards [h1] with x hx
  rw [hx]

end NoFeller.Exa
