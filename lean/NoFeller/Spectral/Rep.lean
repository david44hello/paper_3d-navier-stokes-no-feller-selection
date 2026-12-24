-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.ModeReg
public import NoFeller.Spectral.LinSol
import Mathlib

@[expose] public section

/-!
# The smooth representative of a global linear solution in similarity variables
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3} {f : ℝ → EnergySpace}

/-- A linear solution on the whole time axis. -/
def Glob (U : ℝ → E3 → E3) (f : ℝ → EnergySpace) : Prop := ∀ σ τ, σ ≤ τ → freeSys.Mild (fun r => coef U r (f r)) σ τ f

/-- The smooth representative. -/
noncomputable def Bs (f : ℝ → EnergySpace) (τ : ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 fun i => ce (-τ) * rp (compL2 i (toPh f (Real.exp τ))) (ce (-τ) • y)

theorem Bs_apply (f : ℝ → EnergySpace) (τ : ℝ) (y : E3) (i : Fin 3) :
    Bs f τ y i = ce (-τ) * rp (compL2 i (toPh f (Real.exp τ))) (ce (-τ) • y) := rfl

theorem contDiff_ce : ContDiff ℝ ∞ ce := by unfold ce; fun_prop

theorem Glob.treg (h : Back P U A) (hf : Glob U f) {a b : ℝ} (hab : a < b) (m : ℕ) (i : Fin 3) :
    TReg (Real.exp a) (Real.exp b) m fun t => compL2 i (toPh f t) :=
  h.mode_reg (hf (a - 1) b (by linarith)) (Real.exp_lt_exp.2 (by linarith)) (Real.exp_lt_exp.2 hab) le_rfl m i

theorem Glob.contDiff (h : Back P U A) (hf : Glob U f) : ContDiff ℝ ∞ (Function.uncurry (Bs f)) := by
  refine contDiff_iff_contDiffAt.2 fun q₀ => ?_
  obtain ⟨τ₀, y₀⟩ := q₀
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E3 => ce (-q.1) := contDiff_ce.comp contDiff_fst.neg
  have h2 : ContDiff ℝ ∞ fun q : ℝ × E3 => (Real.exp q.1, ce (-q.1) • q.2) := (Real.contDiff_exp.comp contDiff_fst).prodMk (h1.smul contDiff_snd)
  refine contDiffAt_euclidean.2 fun i => ?_
  have h3 := contDiffOn_rp fun m => hf.treg h (show τ₀ - 1 < τ₀ + 1 by linarith) m i
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => rp (compL2 i (toPh f p.1)) p.2) (Real.exp τ₀, ce (-τ₀) • y₀) :=
    h3.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith)⟩, mem_univ _⟩)
  have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => rp (compL2 i (toPh f (Real.exp q.1))) (ce (-q.1) • q.2)) (τ₀, y₀) :=
    ContDiffAt.comp (g := fun p : ℝ × Space3 => rp (compL2 i (toPh f p.1)) p.2) (f := fun q : ℝ × E3 => (Real.exp q.1, ce (-q.1) • q.2)) (τ₀, y₀)
      h4 h2.contDiffAt
  exact h1.contDiffAt.mul h5

theorem Glob.contDiff_slice (h : Back P U A) (hf : Glob U f) (τ : ℝ) : ContDiff ℝ ∞ (Bs f τ) :=
  (hf.contDiff h).comp (contDiff_const.prodMk contDiff_id)

theorem toPh_back (f : ℝ → EnergySpace) (τ : ℝ) : (f τ).1 = dl (ce (-τ)) (toPh f (Real.exp τ)) := by
  rw [toPh, Real.log_exp, dil_dil (ce_pos _).ne', mul_comm, ce_mul_exp', dil_one]

theorem mem_exp {a b τ : ℝ} (hτ : τ ∈ Icc a b) : Real.exp τ ∈ Icc (Real.exp a) (Real.exp b) := ⟨Real.exp_le_exp.2 hτ.1, Real.exp_le_exp.2 hτ.2⟩

/-- `Bs f τ` represents `f τ`. -/
theorem Glob.ae (h : Back P U A) (hf : Glob U f) (τ : ℝ) : (f τ).1 =ᵐ[volume] Bs f τ := by
  have hc := (ce_pos (-τ)).ne'
  have h1 : ∀ i, ∀ᵐ x : Space3, compL2 i (toPh f (Real.exp τ)) x = rp (compL2 i (toPh f (Real.exp τ))) x := fun i =>
    (hf.treg h (show τ - 1 < τ + 1 by linarith) 0 i).reg.ae_rp (mem_exp ⟨by linarith, by linarith⟩)
  rw [toPh_back f τ]
  filter_upwards [dil_ae (ce (-τ)) (toPh f (Real.exp τ)), eventually_all.2 fun i => ae_comp_smul hc (h1 i),
    eventually_all.2 fun i => ae_comp_smul hc (compL2_ae i (toPh f (Real.exp τ)))] with x a b c
  ext i
  rw [a, Bs_apply, ← b i, c i]; rfl

/-- The derivatives of the representative are continuous curves in `L²`. -/
theorem Glob.words (h : Back P U A) (hf : Glob U f) (a b : ℝ) (i : Fin 3) (w : List (Fin 3)) :
    ∃ D : ℝ → L2Scalar, ContinuousOn D (Icc a b) ∧ ∀ τ ∈ Icc a b, D τ =ᵐ[volume] pdw w fun y => Bs f τ y i := by
  have hreg := (hf.treg h (show a < max a b + 1 by linarith [le_max_left a b]) 0 i).reg
  obtain ⟨D, hD⟩ := hreg.exists_tree
  have hsub : ∀ τ ∈ Icc a b, Real.exp τ ∈ Icc (Real.exp a) (Real.exp (max a b + 1)) := fun τ hτ =>
    mem_exp ⟨hτ.1, by linarith [hτ.2, le_max_right a b]⟩
  refine ⟨fun τ => ce (-τ) ^ w.length • dl (ce (-τ)) (D w (Real.exp τ)), ?_, fun τ hτ => ?_⟩
  · refine ContinuousOn.smul ((contDiff_ce.continuous.comp continuous_neg).pow _).continuousOn ?_
    exact continuousOn_dl (l := fun τ => -τ) continuous_neg.continuousOn (((hD.reg w 0).cont).comp Real.continuous_exp.continuousOn hsub)
  · have hc := (ce_pos (-τ)).ne'
    have ht := hsub τ hτ
    have hnil : D [] (Real.exp τ) = compL2 i (toPh f (Real.exp τ)) := congrFun hD.nil _
    have e1 := HInf.pdw_rp (D := fun w => D w (Real.exp τ)) (hD.at ht) w
    have hs := HInf.contDiff (D := fun w => D w (Real.exp τ)) (hD.at ht) []
    have h1 : ∀ᵐ x, D w (Real.exp τ) x = rp (D w (Real.exp τ)) x := rp_ae (hat_integrable (HInf.two (D := fun w => D w (Real.exp τ)) (hD.at ht) w)).1
    have e2 : (pdw w fun y => Bs f τ y i) = fun x => ce (-τ) * ce (-τ) ^ w.length * rp (D w (Real.exp τ)) (ce (-τ) • x) := by
      funext x
      rw [← e1, ← pdw_scale hs]
      simp only [hnil]; rfl
    rw [e2]
    filter_upwards [Lp.coeFn_smul (ce (-τ) ^ w.length) (dl (ce (-τ)) (D w (Real.exp τ))), dil_ae (ce (-τ)) (D w (Real.exp τ)), ae_comp_smul hc h1] with x a b c
    rw [a, Pi.smul_apply, b, c, smul_eq_mul, smul_eq_mul]; ring

/-- The representative is divergence free. -/
theorem Glob.div (h : Back P U A) (hf : Glob U f) (τ : ℝ) (y : E3) : div3 (Bs f τ) y = 0 := by
  have hs := hf.contDiff_slice h τ
  have hc : Continuous fun x => ∑ i, partialDerivScalar i (fun x => Bs f τ x i) x :=
    continuous_finsetSum _ fun i _ => (contDiff_pdS (contDiff_comp_i hs i) i).continuous
  have h1 : (fun x => ∑ i, partialDerivScalar i (fun x => Bs f τ x i) x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun g hg hgc => ?_
    have h2 := (f τ).2 g ⟨hg, hgc⟩
    have h3 : ∫ x : Space3, inner ℝ ((f τ).1 x) (gradScalar g x) = ∫ x, inner ℝ (Bs f τ x) (gradScalar g x) := by
      refine integral_congr_ae ?_
      filter_upwards [hf.ae h τ] with x hx; rw [hx]
    have h4 := integral_grad_test hs (g := g) ⟨hg, hgc⟩
    rw [← h3, h2, eq_comm, neg_eq_zero] at h4
    rw [← h4]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
  have h2 := (hc.ae_eq_iff_eq volume continuous_const).1 h1
  rw [div3_eq hs]; exact congrFun h2 y

end NoFeller.Spectral
