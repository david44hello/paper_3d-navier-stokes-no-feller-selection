-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Grad
public import NoFeller.Spectral.Coef
public import NoFeller.Defs.Profile
import Mathlib

@[expose] public section

/-!
# `IsLinSol` and mild solutions
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (IsDeriv)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### The two descriptions of the energy space -/

theorem gradient_eq (g : E3 → ℝ) (x : E3) : gradient g x = gradScalar g x := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : inner ℝ (gradient g x) v = fderiv ℝ g x v := by
    unfold gradient; exact InnerProductSpace.toDual_symm_apply
  have hv : v = ∑ k, v k • basis3 k := by
    ext i; simp [basis3, Fin.sum_univ_three]; fin_cases i <;> simp
  rw [h1, PiLp.inner_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_real_mul, smul_eq_mul, mul_comm]; rfl

theorem mem_sol_iff (u : L2Field) : (u ∈ (Dom.space.sol : Submodule ℝ L2Field)) ↔ IsWeaklyDivFree u := by
  refine (Submodule.mem_orthogonal (𝕜 := ℝ) (E := L2Field) (Submodule.span ℝ Dom.space.gradients) u).trans ?_
  constructor
  · intro h φ hφ
    have hg : MemLp (gradScalar φ) 2 (volume : Measure Space3) := (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
    have h1 := h (cl (gradScalar φ)) (Submodule.subset_span (Or.inl ⟨φ, ⟨hφ.1, fun _ => hφ.2, fun h0 => absurd rfl h0⟩, by
      filter_upwards [cl_ae hg] with x hx; exact hx.trans (gradient_eq φ x).symm⟩))
    have h2 := inner_cl hg u
    rw [← h2, real_inner_comm]; exact h1
  · intro h s hs
    refine Submodule.span_induction (p := fun s _ => inner ℝ s u = 0) ?_ (inner_zero_left _) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hs
    rintro s (⟨g, hg, hs⟩ | ⟨h0, -⟩)
    · have hφ : IsSmoothCompactScalar g := ⟨hg.smooth, hg.support rfl⟩
      have h1 := h g hφ
      change inner ℝ (s : L2Field) u = 0
      rw [L2.inner_def, ← h1]
      refine integral_congr_ae ?_
      filter_upwards [hs] with x hx
      have e : s x = gradScalar g x := hx.trans (gradient_eq g x)
      change inner ℝ (s x) (u x) = inner ℝ (u x) (gradScalar g x)
      rw [e, real_inner_comm]
    · exact absurd h0 (by simp)

/-- The energy space of the project as the energy space of the library. -/
noncomputable def toE (u : Dom.space.H) : EnergySpace := ⟨u.1, (mem_sol_iff u.1).1 u.2⟩

/-- The converse direction. -/
noncomputable def ofE (u : EnergySpace) : Dom.space.H := ⟨u.1, (mem_sol_iff u.1).2 u.2⟩

theorem toE_ofE (u : EnergySpace) : toE (ofE u) = u := rfl
theorem ofE_toE (u : Dom.space.H) : ofE (toE u) = u := rfl
theorem norm_toE (u : Dom.space.H) : ‖toE u‖ = ‖u‖ := rfl

theorem continuous_toE : Continuous toE := Continuous.subtype_mk continuous_subtype_val _
theorem continuous_ofE : Continuous ofE := Continuous.subtype_mk continuous_subtype_val _

/-! ### Tests -/

theorem solTest_iff (φ : E3 → E3) : Dom.space.IsSolTest φ ↔ IsSmoothCompactSolenoidal φ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1.smooth, h1.support rfl⟩, fun x => ?_⟩
    rw [← h2 x]
    exact Finset.sum_congr rfl fun i _ => (dk_apply (h1.smooth.differentiable (by simp)) i i x).symm
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1.1, fun _ => h1.2, fun h0 => absurd rfl h0⟩, fun x => ?_⟩
    rw [← h2 x]
    exact Finset.sum_congr rfl fun i _ => dk_apply (h1.1.differentiable (by simp)) i i x

theorem pair_eq (u : Dom.space.H) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) : Dom.space.pair u φ = inner ℝ (toE u).1 (cl φ) :=
  (inner_cl (memLp_test hφ) u.1).symm

theorem fderiv_sum (F : E3 → E3) (y v : E3) : fderiv ℝ F y v = ∑ k, v k • dk k F y := by
  have hv : v = ∑ k, v k • basis3 k := by
    ext i; simp [basis3, Fin.sum_univ_three]; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

/-- The pairing of the flux with a test. -/
theorem pT_flux {V : E3 → E3} {C : ℝ} (hV : Bdd V C) (u : L2Field) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    Integrable (fun y => inner ℝ (V y) (fderiv ℝ φ y (u y)) + inner ℝ (u y) (fderiv ℝ φ y (V y))) ∧
    pT (fluxT V u) (Dt φ) = ∫ y, (inner ℝ (V y) (fderiv ℝ φ y (u y)) + inner ℝ (u y) (fderiv ℝ φ y (V y))) := by
  have hint : ∀ j k, Integrable fun y => fluxT V u j k y * compL2 j (cl (dk k φ)) y := fun j k => (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hsum : (fun y => ∑ j, ∑ k, fluxT V u j k y * compL2 j (cl (dk k φ)) y) =ᵐ[volume]
      fun y => inner ℝ (V y) (fderiv ℝ φ y (u y)) + inner ℝ (u y) (fderiv ℝ φ y (V y)) := by
    have h1 : ∀ᵐ y : E3, ∀ j k, compL2 j (cl (dk k φ)) y = dk k φ y j := eventually_all.2 fun j => eventually_all.2 fun k => by
      filter_upwards [compL2_ae j (cl (dk k φ)), cl_test_ae (test_dk hφ k)] with y a b
      rw [a, b]
    filter_upwards [eventually_all.2 fun j => eventually_all.2 fun k => fluxT_ae hV u j k, h1] with y a b
    simp_rw [a, b]
    rw [fderiv_sum φ y (u y), fderiv_sum φ y (V y), inner_sum, inner_sum]
    have e : ∀ (p q : E3) k, inner ℝ p (q k • dk k φ y) = ∑ j, p j * q k * dk k φ y j := fun p q k => by
      rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_real_mul]; ring
    simp_rw [e]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI : Integrable fun y => ∑ j, ∑ k, fluxT V u j k y * compL2 j (cl (dk k φ)) y := integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
  refine ⟨hI.congr hsum, ?_⟩
  rw [← integral_congr_ae hsum, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  unfold pT Dt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k]
  exact Finset.sum_congr rfl fun k _ => by rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun y => inner_real_mul _ _)

/-- The right side of the linearized equation in terms of `L²` pairings. -/
theorem lin_rhs {V : E3 → E3} {C : ℝ} (hV : Bdd V C) (u : L2Field) {φ : E3 → E3} (hφ : IsSmoothCompactVec φ) :
    ∫ y, (inner ℝ (u y) (lap3 φ y - (2⁻¹ : ℝ) • fderiv ℝ φ y y - φ y) + inner ℝ (V y) (fderiv ℝ φ y (u y)) + inner ℝ (u y) (fderiv ℝ φ y (V y))) =
      inner ℝ u (cl (Ladj φ)) + pT (fluxT V u) (Dt φ) := by
  obtain ⟨h1, h2⟩ := pT_flux hV u hφ
  have hL := memLp_test (test_Ladj hφ)
  have h3 : Integrable fun y => inner ℝ (u y) (Ladj φ y) := by
    refine (L2.integrable_inner (𝕜 := ℝ) u (cl (Ladj φ))).congr ?_
    filter_upwards [cl_ae hL] with y hy; rw [hy]
  rw [h2, inner_cl hL, ← integral_add h3 h1]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [Ladj]; ring)

/-- Solutions in the sense of the project are mild. -/
theorem isLinSol_mild {U : ℝ → E3 → E3} {C : ℝ} (hU : Bg U C) {σ T : ℝ} (hσT : σ ≤ T) {f : ℝ → Dom.space.H} (h : IsLinSol U σ T f) :
    freeSys.Mild (fun r => coef U r (toE (f r))) σ T fun r => toE (f r) := by
  have hc : ContinuousOn (fun r => toE (f r)) (Icc σ T) := continuous_toE.comp_continuousOn h.continuous
  refine weak_mild hσT ⟨hc, fun φ hφ t ht => ?_⟩ (hU.good.continuousOn_source hc)
  have h1 := h.equation φ ((solTest_iff φ).2 hφ) t ht
  rw [pair_eq _ hφ.1, pair_eq _ hφ.1] at h1
  rw [h1]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => lin_rhs (hU.bdd r) (f r).1 hφ.1

/-! ### The gradient -/

theorem ce_mul_exp' (s : ℝ) : ce s * ce (-s) = 1 := by rw [← ce_add, add_neg_cancel, ce_zero]

theorem IsDS.dl {l : Fin 3} {f f' : L2Scalar} (h : IsDS l f f') {c : ℝ} (hc : 0 < c) : IsDS l (HeatDrift.dil c f) (c • HeatDrift.dil c f') := by
  unfold IsDS at *
  filter_upwards [hatL2_dil hc f, hatL2_dil hc f', hatL2_smul_ae c (HeatDrift.dil c f'), ae_comp_smul (inv_ne_zero hc.ne') h] with ξ h1 h2 h3 h4
  rw [h3, h2, h1, h4]
  unfold derivSym
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [PiLp.smul_apply, smul_eq_mul]
  push_cast; field_simp

theorem isWeakGrad_iff (u : Dom.space.H) (g : Fin 3 → L2Field) : Dom.space.IsWeakGrad u.1 g ↔ ∀ k, IsDeriv k (toE u).1 (g k) := by
  have h1 := weakGrad_iff (toE u).1 g
  constructor
  · intro h
    exact h1.1 fun i η hη => h η ⟨hη.1, fun _ => hη.2, fun h0 => absurd rfl h0⟩ i
  · intro h φ hφ i
    exact h1.2 h i φ ⟨hφ.smooth, hφ.support rfl⟩

theorem dissip_le (u : Dom.space.H) {τ T : ℝ} (hτ : τ ≤ T) {x : L2Field} (hx : (toE u).1 = dl (ce (-τ)) x) :
    Dom.space.dissip u ≤ ENNReal.ofReal (3 * Real.exp (T / 2)) * ⨆ n, ENNReal.ofReal (Dn n x) := by
  have hpos : (0 : ℝ) < 3 * Real.exp (T / 2) := by positivity
  by_cases hS : (⨆ n, ENNReal.ofReal (Dn n x)) = ⊤
  · rw [hS, ENNReal.mul_top (by simpa using hpos)]; exact le_top
  · set S := (⨆ n, ENNReal.ofReal (Dn n x)).toReal with hSd
    obtain ⟨w, hw1, hw2⟩ := exists_grad_of_Dn (u := x) (M := S) fun n => by
      rw [← ENNReal.ofReal_le_iff_le_toReal hS]; exact le_iSup (fun n => ENNReal.ofReal (Dn n x)) n
    set c := ce (-τ) with hc
    have hc0 : 0 < c := ce_pos _
    have hcT : c ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by linarith)
    set g : Fin 3 → L2Field := fun k => c • dl c (w k) with hg
    have hgd : Dom.space.IsWeakGrad u.1 g := (isWeakGrad_iff u g).2 fun k => by
      rw [hx]
      intro j
      have h0 : IsDS k (compL2 j x) (compL2 j (w k)) := hw1 k j
      have := h0.dl hc0
      change IsDS k (compL2 j (dl c x)) (compL2 j (c • dl c (w k)))
      rw [compL2_dil j hc0.ne', map_smul, compL2_dil j hc0.ne']; exact this
    have hn : ∀ k, ‖g k‖ ^ 2 = c * ‖w k‖ ^ 2 := fun k => by
      simp only [hg]
      rw [norm_smul, norm_dil_apply, Real.norm_of_nonneg hc0.le, abs_of_pos hc0, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    refine (iInf₂_le g hgd).trans ?_
    have e1 : ∑ i, ‖g i‖ₑ ^ 2 = ENNReal.ofReal (∑ i, ‖g i‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    have e2 : (⨆ n, ENNReal.ofReal (Dn n x)) = ENNReal.ofReal S := (ENNReal.ofReal_toReal hS).symm
    change ∑ i, ‖g i‖ₑ ^ 2 ≤ _
    rw [e1, e2, ← ENNReal.ofReal_mul hpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hn]
    rw [← Finset.mul_sum]
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    calc c * ∑ i, ‖w i‖ ^ 2 ≤ Real.exp (T / 2) * (3 * S) := mul_le_mul hcT hw2 (by positivity) (by positivity)
      _ = _ := by ring

/-- Mild solutions are solutions in the sense of the project. -/
theorem mild_isLinSol {U : ℝ → E3 → E3} {C : ℝ} (hU : Bg U C) {σ T : ℝ} (hσT : σ ≤ T) {f : ℝ → Dom.space.H}
    (h : freeSys.Mild (fun r => coef U r (toE (f r))) σ T fun r => toE (f r)) : IsLinSol U σ T f := by
  have hG := hU.good.continuousOn_source h.cont
  have hw := mild_weak h hG
  refine ⟨continuous_ofE.comp_continuousOn h.cont, ?_, fun φ hφ t ht => ?_⟩
  · -- the gradient
    have hph := mild_toPh h hG
    have hGc := continuousOn_toPhT hG
    have hexp : Real.exp σ ≤ Real.exp T := Real.exp_le_exp.2 hσT
    obtain ⟨B, -, hB⟩ := ph_energy hph hGc hexp
    set z := toPh fun r => toE (f r) with hz
    have h1 := lintegral_iSup_Dn hph.cont hexp hB
    set Ψ : ℝ → ℝ≥0∞ := fun t => ⨆ n, ENNReal.ofReal (Dn n (z t)) with hΨ
    have hfz : ∀ τ, (toE (f τ)).1 = dl (ce (-τ)) (z (Real.exp τ)) := fun τ => by
      rw [hz, toPh, Real.log_exp, dil_dil (ce_pos _).ne', mul_comm, ce_mul_exp', dil_one]
    have h2 : ∀ τ ∈ Icc σ T, Dom.space.dissip (f τ) ≤ ENNReal.ofReal (3 * Real.exp (T / 2)) * Ψ (Real.exp τ) := fun τ hτ => dissip_le (f τ) hτ.2 (hfz τ)
    have h3 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioc σ T) (f := Real.exp) (f' := Real.exp) measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn Ψ
    have h4 : Real.exp '' Ioc σ T = Ioc (Real.exp σ) (Real.exp T) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨Real.exp_lt_exp.2 hy.1, Real.exp_le_exp.2 hy.2⟩
      · intro hx
        have h0 := (Real.exp_pos σ).trans hx.1
        exact ⟨Real.log x, ⟨(Real.lt_log_iff_exp_lt h0).2 hx.1, (Real.log_le_iff_le_exp h0).2 hx.2⟩, Real.exp_log h0⟩
    rw [h4] at h3
    have h5 : ∫⁻ τ in Ioc σ T, ENNReal.ofReal (Real.exp σ) * Ψ (Real.exp τ) ≤ ENNReal.ofReal B := by
      refine le_trans (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_) (h3.symm.le.trans h1)
      gcongr
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 hτ.1.le
    have hfin : ∫⁻ τ in Ioc σ T, Ψ (Real.exp τ) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h5
      by_contra hcon
      rw [not_lt, top_le_iff] at hcon
      rw [hcon, ENNReal.mul_top (by simpa using Real.exp_pos σ)] at h5
      exact absurd h5 (not_le.2 ENNReal.ofReal_lt_top)
    calc ∫⁻ τ in Icc σ T, Dom.space.dissip (f τ) ≤ ∫⁻ τ in Icc σ T, ENNReal.ofReal (3 * Real.exp (T / 2)) * Ψ (Real.exp τ) :=
          setLIntegral_mono' measurableSet_Icc h2
      _ = ENNReal.ofReal (3 * Real.exp (T / 2)) * ∫⁻ τ in Ioc σ T, Ψ (Real.exp τ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · have hφ' := (solTest_iff φ).1 hφ
    rw [pair_eq _ hφ'.1, pair_eq _ hφ'.1, hw.eq φ hφ' t ht]
    congr 1
    exact intervalIntegral.integral_congr fun r _ => (lin_rhs (hU.bdd r) (f r).1 hφ'.1).symm

end NoFeller.Spectral
