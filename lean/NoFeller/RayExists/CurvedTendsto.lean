-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.CurvedCont

@[expose] public section

/-!
# Strong continuity of the row and of its right inverse
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E)

theorem inletCol_cont {m : ℝ} (hm : 0 < m) : ∃ n1 : ℝ, 0 < n1 ∧ n1 ≤ 1 ∧ n1 ≤ D.νT ∧ ∀ nu, 0 < nu → nu < n1 →
    Continuous fun e => inletCol nu e (D.ψ nu) (Z.inlet m nu) := by
  obtain ⟨C, N, n1, hC, h1, h2, h3, H⟩ := inlet_profile Z hm
  obtain ⟨C0, hC0, B⟩ := srcOf_bound
  refine ⟨n1, h1, h2, h3, fun nu p q => ?_⟩
  obtain ⟨sm, bd⟩ := H nu p q
  have sp : Sm (D.ψ nu) := D.ψ_smooth nu p (q.trans_le h3)
  have one : ∀ l, Continuous fun e => srcOf nu (inletSource nu e (D.ψ nu) (Z.inlet m nu l)) := by
    intro l
    refine (src_interp (nu := nu) (n := 3) le_rfl (ff := fun e => inletSource nu e (D.ψ nu) (Z.inlet m nu l))
      (fun i => pf_inletSource sp (sm l) nu i) fun k => ?_).2
    exact (B nu p _ (C * nu⁻¹ ^ N) (by positivity) (fun i => ((pf_inletSource sp (sm l) nu i).sm _).continuousOn)
      fun i x hx => bd _ (nd_mem k).1.le (by linarith [(nd_mem k).2]) l i x hx).1
  unfold inletCol
  refine continuous_finsetSum _ fun l _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ V2 (Src nu) (EuclideanSpace.proj l)).continuous.comp (one l)

theorem cont_within {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hc : Continuous f) (S : Set ℝ) (e0 : ℝ) :
    Tendsto f (𝓝[S] e0) (𝓝 (f e0)) := (hc.tendsto e0).mono_left nhdsWithin_le_nhds

theorem tendsto_clm {X Y A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter A} {f : A → X →L[ℝ] Y} {g : A → X} {f0 : X →L[ℝ] Y} {g0 : X} (hf : Tendsto f l (𝓝 f0))
    (hg : Tendsto g l (𝓝 g0)) : Tendsto (fun a => f a (g a)) l (𝓝 (f0 g0)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := Y)).continuous.tendsto (f0, g0)).comp (hf.prodMk_nhds hg)

variable {Z}

/-- The convergence of the row along a convergent family. -/
theorem row_tendsto (H : FreeEquation E) {m nu : ℝ} (hn : 0 < nu) (hn1 : nu ≤ 1)
    (c1 : ∀ j, Continuous fun e => mulOp nu (matOf (diag fun x => √x.2.2 * vel e (D.ψ nu) j x)))
    (c2 : Continuous fun e => mulOp nu (matOf fun i j x => x.2.2 * ![radial e (vel e (D.ψ nu) i) x, pd 1 (vel e (D.ψ nu) i) x] j))
    (c3 : Continuous fun e => inletCol nu e (D.ψ nu) (Z.inlet m nu))
    {e0 : ℝ} (he : e0 ∈ Eok nu) {S : Set ℝ} (hS : S ⊆ Eok nu) {zz : ℝ → Src nu × V2} {z0 : Src nu × V2}
    (hz : Tendsto zz (𝓝[S] e0) (𝓝 z0)) :
    Tendsto (fun e => row nu e (D.ψ nu) (Z.inlet m nu) (E.T nu e) (zz e)) (𝓝[S] e0)
      (𝓝 (row nu e0 (D.ψ nu) (Z.inlet m nu) (E.T nu e0) z0)) := by
  have hf : Tendsto (fun e => (zz e).1) (𝓝[S] e0) (𝓝 z0.1) := (continuous_fst.tendsto _).comp hz
  have ha : Tendsto (fun e => (zz e).2) (𝓝[S] e0) (𝓝 z0.2) := (continuous_snd.tendsto _).comp hz
  obtain ⟨t1, t2, t3, _⟩ := resp_cont (E := E) H hn hn1 he hS hf
  have a1 := tendsto_clm (cont_within (c1 0) S e0) t2
  have a2 := tendsto_clm (cont_within (c1 1) S e0) t3
  have a3 := tendsto_clm (cont_within c2 S e0) t1
  have a4 := tendsto_clm (cont_within c3 S e0) ha
  have := (hf.add ((a1.add a2).add a3)).add a4
  exact this

/-- **Strong continuity of the curved right inverse.** -/
theorem curved_tendsto (H : FreeEquation E) {m nu : ℝ} (hn : 0 < nu) (hn1 : nu ≤ 1)
    (c1 : ∀ j, Continuous fun e => mulOp nu (matOf (diag fun x => √x.2.2 * vel e (D.ψ nu) j x)))
    (c2 : Continuous fun e => mulOp nu (matOf fun i j x => x.2.2 * ![radial e (vel e (D.ψ nu) i) x, pd 1 (vel e (D.ψ nu) i) x] j))
    (c3 : Continuous fun e => inletCol nu e (D.ψ nu) (Z.inlet m nu))
    {e0 : ℝ} (he : e0 ∈ Eok nu) {S : Set ℝ} (hS : S ⊆ Eok nu) (he0 : e0 ∈ S)
    (hB : ∀ e ∈ S, ‖(row nu e (D.ψ nu) (Z.inlet m nu) (E.T nu e) - row nu 0 (D.ψ nu) (Z.inlet m nu) (E.T nu 0))
      ∘L Z.J m nu‖ ≤ 1 / 2) {gg : ℝ → Src nu} {g0 : Src nu} (hg : Tendsto gg (𝓝[S] e0) (𝓝 g0)) :
    Tendsto (fun e => Z.curved m nu e (gg e)) (𝓝[S] e0) (𝓝 (Z.curved m nu e0 g0)) := by
  set A : ℝ → (Src nu × V2 →L[ℝ] Src nu) := fun e => row nu e (D.ψ nu) (Z.inlet m nu) (E.T nu e)
  set JJ := Z.J m nu
  set B : ℝ → (Src nu →L[ℝ] Src nu) := fun e => (A e - A 0) ∘L JJ
  set I1 := ContinuousLinearMap.id ℝ (Src nu)
  have hu : ∀ e ∈ S, IsUnit (I1 + B e) := by
    intro e hs
    have : ‖-B e‖ < 1 := by rw [norm_neg]; linarith [hB e hs]
    have := isUnit_one_sub_of_norm_lt_one this
    rwa [sub_neg_eq_add] at this
  set NN : ℝ → (Src nu →L[ℝ] Src nu) := fun e => Ring.inverse (I1 + B e)
  have inv1 : ∀ e ∈ S, ∀ y, NN e ((I1 + B e) y) = y := fun e hs y => by
    have := Ring.inverse_mul_cancel _ (hu e hs)
    exact congrArg (fun T : Src nu →L[ℝ] Src nu => T y) this
  have inv2 : ∀ e ∈ S, ∀ y, (I1 + B e) (NN e y) = y := fun e hs y => by
    have := Ring.mul_inverse_cancel _ (hu e hs)
    exact congrArg (fun T : Src nu →L[ℝ] Src nu => T y) this
  have nN : ∀ e ∈ S, ∀ y, ‖NN e y‖ ≤ 2 * ‖y‖ := fun e hs y => by
    have h1 := inv2 e hs y
    have h2 : NN e y = y - B e (NN e y) := by
      rw [eq_sub_iff_add_eq]; exact h1
    have h3 : ‖B e (NN e y)‖ ≤ 1 / 2 * ‖NN e y‖ := (B e).le_of_opNorm_le (hB e hs) _
    have h4 : ‖NN e y‖ ≤ ‖y‖ + ‖B e (NN e y)‖ := by
      conv_lhs => rw [h2]
      exact norm_sub_le _ _
    linarith
  set y0 := NN e0 g0
  have hy : (I1 + B e0) y0 = g0 := inv2 e0 he0 g0
  -- the row on the fixed vector `J y0`
  have t1 := row_tendsto (Z := Z) (m := m) H hn hn1 c1 c2 c3 he hS (tendsto_const_nhds (x := JJ y0))
  have t2 : Tendsto (fun e => (I1 + B e) y0) (𝓝[S] e0) (𝓝 ((I1 + B e0) y0)) :=
    tendsto_const_nhds.add (t1.sub tendsto_const_nhds)
  rw [hy] at t2
  have t3 : Tendsto (fun e => 2 * ‖gg e - (I1 + B e) y0‖) (𝓝[S] e0) (𝓝 0) := by
    have := ((hg.sub t2).norm).const_mul 2
    simpa using this
  have t4 : Tendsto (fun e => NN e (gg e)) (𝓝[S] e0) (𝓝 y0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
    filter_upwards [self_mem_nhdsWithin] with e hs
    have : NN e (gg e) - y0 = NN e (gg e - (I1 + B e) y0) := by rw [map_sub, inv1 e hs]
    rw [this]
    exact nN e hs _
  exact (JJ.continuous.tendsto _).comp t4

end

end NoFeller.Ray
