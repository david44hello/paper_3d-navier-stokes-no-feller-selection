-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBoundTest

@[expose] public section

/-!
# Section 6: the quadratic form of the energy identity vanishes on solenoidal fields with a gradient
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {F : CutFamily Q D ρ} {g : D.H} {f : E3 → E3}
  {C₀ : ℝ}

/-- `h` is integrable with integral `r`. -/
def HasInt (μ : Measure E3) (h : E3 → ℝ) (r : ℝ) : Prop := Integrable h μ ∧ ∫ x, h x ∂μ = r

theorem HasInt.add {μ : Measure E3} {h h' : E3 → ℝ} {r r' : ℝ} (H : HasInt μ h r)
    (H' : HasInt μ h' r') : HasInt μ (fun x => h x + h' x) (r + r') :=
  ⟨H.1.add H'.1, by rw [integral_add H.1 H'.1, H.2, H'.2]⟩

theorem HasInt.sum {μ : Measure E3} {h : Fin 3 → E3 → ℝ} {r : Fin 3 → ℝ}
    (H : ∀ j, HasInt μ (h j) (r j)) : HasInt μ (fun x => ∑ j, h j x) (∑ j, r j) :=
  ⟨integrable_finsetSum _ fun j _ => (H j).1, by
    rw [integral_finsetSum _ fun j _ => (H j).1]
    exact Finset.sum_congr rfl fun j _ => (H j).2⟩

theorem HasInt.unique {μ : Measure E3} {h h' : E3 → ℝ} {r r' : ℝ} (H : HasInt μ h r)
    (H' : HasInt μ h' r') (he : ∀ x, h x = h' x) : r = r' := by
  rw [← H.2, ← H'.2, funext he]

theorem hasInt_inner (u v : D.L2) {a b : E3 → E3} (hu : ∀ᵐ x ∂D.vol, u x = a x)
    (hv : ∀ᵐ x ∂D.vol, v x = b x) :
    HasInt D.vol (fun x => (inner ℝ (a x) (b x) : ℝ)) (inner ℝ u v) :=
  ⟨integrable_inner_ae u v hu hv, (inner_eq_integral u v hu hv).symm⟩

/-- The coefficients of the energy identity at one time, as elements of `L²` and operators. -/
structure KeyCoef (F : CutFamily Q D ρ) (f : E3 → E3) (b q : ℝ) where
  /-- the field `V` -/
  V : D.L2
  /-- its derivatives -/
  dV : Fin 3 → D.L2
  /-- the time derivative of `V_b` -/
  dt : D.L2
  /-- the residual -/
  R : Fin 3 → D.L2
  /-- the action of `∇V` -/
  M : D.L2 →L[ℝ] D.L2
  /-- the maps `w ↦ w_j V` -/
  N : Fin 3 → D.L2 →L[ℝ] D.L2
  V_ae : ∀ᵐ x ∂D.vol, V x = vt F f b q x
  dV_ae : ∀ j, ∀ᵐ x ∂D.vol, dV j x = fderiv ℝ (vt F f b q) x (ej j)
  dt_ae : ∀ᵐ x ∂D.vol, dt x = dvb F b q x
  R_ae : ∀ j, ∀ᵐ x ∂D.vol, R j x = resid F f b q j x
  M_ae : ∀ u, ∀ᵐ x ∂D.vol, M u x = fderiv ℝ (vt F f b q) x (u x)
  N_ae : ∀ j u, ∀ᵐ x ∂D.vol, N j u x = u x j • vt F f b q x

/-- The coefficients exist. -/
theorem exists_coef (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) : ∃ c : KeyCoef F f b q, c.V = (F.VH b q).1 + g.1 ∧
      c.dV = fun j => tL (isTest_fderiv (vb_solTest F hρ' hb ⟨hq.1, hq.2.le⟩).1 (ej j)) + hf.dL j := by
  have hq' : q ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hv := (vb_solTest F hρ' hb hq').1
  obtain ⟨K, -, hVK⟩ := vt_bdd (F := F) hρ' hf hb hq'
  obtain ⟨K', -, hVK'⟩ := vt_fderiv_bdd (F := F) hρ' hf hb hq'
  have hs := (vt_per (F := F) hρ' hf hb hq').smooth
  have hM : MemLp (fderiv ℝ (vt F f b q)) ⊤ D.vol :=
    memLp_top_of_cont (hs.continuous_fderiv (by simp)) hVK'
  have hN : ∀ j, MemLp (colA (vt F f b q) j) ⊤ D.vol := colA_memLp hs.continuous hVK
  refine ⟨{ V := (F.VH b q).1 + g.1
            dV := fun j => tL (isTest_fderiv hv (ej j)) + hf.dL j
            dt := tL (dvb_solTest F hρ' hb hq).1
            R := residL F hf b q
            M := mulL2 hM
            N := fun j => mulL2 (hN j)
            V_ae := ?_
            dV_ae := fun j => ?_
            dt_ae := tL_ae _
            R_ae := residL_ae hf hb hq'
            M_ae := mulL2_ae hM
            N_ae := fun j => mulL2_ae (hN j) }, rfl, rfl⟩
  · filter_upwards [Lp.coeFn_add (F.VH b q).1 g.1, VH_ae F hb hq', hf.ae] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, vt]
  · filter_upwards [Lp.coeFn_add (tL (isTest_fderiv hv (ej j))) (hf.dL j),
      tL_ae (isTest_fderiv hv (ej j)), hf.dL_ae j] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, vt_fderiv hρ' hf hb hq', add_apply]

/-- The quadratic form. -/
noncomputable def KeyCoef.form {b q : ℝ} (c : KeyCoef F f b q) (w : D.L2) (G : Fin 3 → D.L2) : ℝ :=
  ∑ j, inner ℝ (c.dV j) (G j) + inner ℝ (w + c.V) (c.M (w + c.V)) + inner ℝ w c.dt
    + ∑ j, inner ℝ (c.N j w) (G j) + ∑ j, inner ℝ (c.R j) (G j)

theorem KeyCoef.continuous_form {b q : ℝ} (c : KeyCoef F f b q) :
    Continuous fun z : D.L2 × (Fin 3 → D.L2) => c.form z.1 z.2 := by
  unfold KeyCoef.form
  fun_prop

/-- The identity between the integrands. -/
theorem form_pointwise (v f φ v' : E3) (A B P : E3 →L[ℝ] E3) (R : Fin 3 → E3) :
    ∑ j, inner ℝ ((A + B) (ej j)) (P (ej j)) + inner ℝ (φ + (v + f)) ((A + B) (φ + (v + f)))
        + inner ℝ φ v' + ∑ j, inner ℝ (φ j • (v + f)) (P (ej j))
        + ∑ j, inner ℝ (R j - B (ej j) + (v + f) j • f + f j • v) (P (ej j))
      = (inner ℝ v' φ + ∑ j, inner ℝ (A (ej j)) (P (ej j)) - inner ℝ v (P v)
          + ∑ j, inner ℝ (R j) (P (ej j)))
        + ((inner ℝ (φ + (v + f)) ((A + B) (φ + (v + f))) + inner ℝ (v + f) (P (φ + (v + f)))) : ℝ) := by
  have h1 : ∑ j, inner ℝ (φ j • (v + f)) (P (ej j)) = (inner ℝ (v + f) (P φ) : ℝ) := by
    simp only [real_inner_smul_left]
    exact sum_col P φ (v + f)
  have h2 : ∑ j, inner ℝ ((v + f) j • f) (P (ej j)) = (inner ℝ f (P (v + f)) : ℝ) := by
    simp only [real_inner_smul_left]
    exact sum_col P (v + f) f
  have h3 : ∑ j, inner ℝ (f j • v) (P (ej j)) = (inner ℝ v (P f) : ℝ) := by
    simp only [real_inner_smul_left]
    exact sum_col P f v
  have h4 : ∑ j, inner ℝ (R j - B (ej j) + (v + f) j • f + f j • v) (P (ej j))
      = ∑ j, inner ℝ (R j) (P (ej j)) - ∑ j, inner ℝ (B (ej j)) (P (ej j))
        + (inner ℝ f (P (v + f)) : ℝ) + inner ℝ v (P f) := by
    rw [← h2, ← h3]
    simp only [inner_add_left, inner_sub_left, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h5 : ∑ j, inner ℝ ((A + B) (ej j)) (P (ej j))
      = ∑ j, inner ℝ (A (ej j)) (P (ej j)) + (∑ j, inner ℝ (B (ej j)) (P (ej j)) : ℝ) := by
    simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
  have h6 : (inner ℝ (v + f) (P (φ + (v + f))) : ℝ) = inner ℝ (v + f) (P φ) + inner ℝ v (P v)
      + inner ℝ v (P f) + inner ℝ f (P (v + f)) := by
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  rw [h1, h4, h5, h6, real_inner_comm v' φ]
  ring

/-- The form vanishes on smooth solenoidal tests. -/
theorem KeyCoef.form_test (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (c : KeyCoef F f b q) {φ : E3 → E3} (hφ : D.IsSolTest φ) :
    c.form (tL hφ.1) (fun j => tL (isTest_fderiv hφ.1 (ej j))) = 0 := by
  have hq' : q ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hY : ∀ᵐ x ∂D.vol, (tL hφ.1 + c.V : D.L2) x = φ x + vt F f b q x := by
    filter_upwards [Lp.coeFn_add (tL hφ.1) c.V, tL_ae hφ.1, c.V_ae] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  have hMY : ∀ᵐ x ∂D.vol, c.M (tL hφ.1 + c.V) x
      = fderiv ℝ (vt F f b q) x (φ x + vt F f b q x) := by
    filter_upwards [c.M_ae (tL hφ.1 + c.V), hY] with x h1 h2
    rw [h1, h2]
  have hN : ∀ j, ∀ᵐ x ∂D.vol, c.N j (tL hφ.1) x = φ x j • vt F f b q x := fun j => by
    filter_upwards [c.N_ae j (tL hφ.1), tL_ae hφ.1] with x h1 h2
    rw [h1, h2]
  have hd := fun j => tL_ae (isTest_fderiv hφ.1 (ej j))
  have H1 := (((HasInt.sum fun j => hasInt_inner (c.dV j) _ (c.dV_ae j) (hd j)).add
    (hasInt_inner _ _ hY hMY)).add (hasInt_inner _ _ (tL_ae hφ.1) c.dt_ae)).add
    (HasInt.sum fun j => hasInt_inner _ _ (hN j) (hd j)) |>.add
    (HasInt.sum fun j => hasInt_inner _ _ (c.R_ae j) (hd j))
  have H2 : HasInt D.vol _ 0 := background_test (F := F) hρ' hb hq hφ
  have H3 : HasInt D.vol _ 0 := flow_test (F := F) hρ' hf hb hq' hφ
  have key := H1.unique (H2.add H3) fun x => by
    simp only [vt_fderiv hρ' hf hb hq']
    exact form_pointwise (vb F b q x) (f x) (φ x) (dvb F b q x) (fderiv ℝ (vb F b q) x)
      (fderiv ℝ f x) (fderiv ℝ φ x) fun j => F.defect b q j x
  rw [add_zero] at key
  exact key

/-- The form vanishes on solenoidal fields with a gradient. -/
theorem KeyCoef.form_zero (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {b q : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (c : KeyCoef F f b q) (w : D.H) {G : Fin 3 → D.L2}
    (hG : D.IsWeakGrad w.1 G) : c.form w.1 G = 0 := by
  have hcl : IsClosed {z : D.L2 × (Fin 3 → D.L2) | c.form z.1 z.2 = 0} :=
    isClosed_eq c.continuous_form continuous_const
  have hmem : (w.1, G) ∈ closure {z : D.L2 × (Fin 3 → D.L2) | c.form z.1 z.2 = 0} := by
    refine EMetric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨φ, hφ, h1, h2⟩ := exists_sol_approx D w G hG hε
    have h3 : ∀ (u : D.L2) {ψ : E3 → E3} (h : D.IsTest ψ),
        eLpNorm (fun x => u x - ψ x) 2 D.vol = edist u (tL h) := fun u ψ h => by
      rw [Lp.edist_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [tL_ae h] with x hx
      rw [Pi.sub_apply, hx]
    refine ⟨(tL hφ.1, fun j => tL (isTest_fderiv hφ.1 (ej j))), c.form_test hρ' hf hb hq hφ, ?_⟩
    rw [Prod.edist_eq, max_lt_iff]
    rw [edist_pi_def]
    refine ⟨?_, (Finset.sup_lt_iff hε).2 fun j _ => ?_⟩
    · rw [← h3]; exact h1
    · rw [← h3]; exact h2 j
  rw [hcl.closure_eq] at hmem
  exact hmem

end NoFeller.Stp
