-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Tests
public import NoFeller.Spectral.Concrete
import Mathlib

@[expose] public section

/-!
# Mild solutions satisfy the weak equation in similarity variables
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (IsDeriv)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### The adjoint of the free semigroup on `L²` -/

/-- `Ts h = e^{(e^h - 1)Δ} Ed h`. -/
noncomputable def Ts (h : ℝ) : L2Field →L[ℝ] L2Field := (heatV (Real.exp h - 1)).comp (Ed h)

theorem Ts_apply (h : ℝ) (g : L2Field) : Ts h g = heatV (Real.exp h - 1) (Ed h g) := rfl

theorem Ts_zero (g : L2Field) : Ts 0 g = g := by rw [Ts_apply, Ed_zero, Real.exp_zero, sub_self, heatV_zero]

theorem inner_freeT {h : ℝ} (hh : 0 ≤ h) (x : EnergySpace) (g : L2Field) : inner ℝ (freeT h x).1 g = inner ℝ x.1 (Ts h g) := by
  rw [freeT_coe hh, inner_dl_exp, inner_heatV (exp_sub_one_nonneg hh)]; rfl

theorem continuous_ce : Continuous ce := by unfold ce; fun_prop

theorem continuous_Ed_apply (g : L2Field) : Continuous fun h => Ed h g :=
  continuous_ce.smul (continuous_dil continuous_ce ce_pos continuous_const)

theorem continuousOn_Ts (g : L2Field) : ContinuousOn (fun h => Ts h g) (Ici 0) := by
  intro h₀ hh₀
  have hh₀' : 0 ≤ h₀ := hh₀
  have hmem : ∀ᶠ h in 𝓝[Ici 0] h₀, 0 ≤ h := self_mem_nhdsWithin
  change Tendsto (fun h => heatV (Real.exp h - 1) (Ed h g)) (𝓝[Ici 0] h₀) (𝓝 (heatV (Real.exp h₀ - 1) (Ed h₀ g)))
  have h1 : Tendsto (fun h => Ed h g) (𝓝[Ici 0] h₀) (𝓝 (Ed h₀ g)) :=
    ((continuous_Ed_apply g).tendsto h₀).mono_left nhdsWithin_le_nhds
  refine tendsto_clm_apply_of_bdd (A := fun h : ℝ => heatV (Real.exp h - 1)) (v := fun h => Ed h g) (v₀ := Ed h₀ g)
    (M := 1) (hmem.mono fun h hh => ?_)
    (tendsto_heatV (hmem.mono fun h hh => exp_sub_one_nonneg hh) (exp_sub_one_nonneg hh₀') ?_ _) h1
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul]; exact norm_heatV_apply_le (exp_sub_one_nonneg hh) u
  · exact ((by fun_prop : Continuous fun h : ℝ => Real.exp h - 1).tendsto h₀).mono_left nhdsWithin_le_nhds

/-- The heat flow has the right derivative `Δφ` at time zero. -/
theorem tendsto_heatV_slope {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) :
    Tendsto (fun t : ℝ => t⁻¹ • (heatV t (cl φ) - cl φ)) (𝓝[>] 0) (𝓝 (cl (lap3 φ))) := by
  have hsum : cl (lap3 φ) = (cl (dk 0 (dk 0 φ)) + cl (dk 1 (dk 1 φ))) + cl (dk 2 (dk 2 φ)) := by
    have h := fun k => memLp_test (test_dk (test_dk hφ k) k)
    rw [← cl_add (h 0) (h 1), ← cl_add (φ := fun x => dk 0 (dk 0 φ) x + dk 1 (dk 1 φ) x) ((h 0).add (h 1)) (h 2)]
    congr 1; funext x; rw [lap3_eq, Fin.sum_univ_three]
  have h1 : ∀ i, hatL2 (compL2 i (cl (lap3 φ))) =ᵐ[volume]
      fun ξ => -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 (compL2 i (cl φ)) ξ := by
    intro i
    rw [hsum, map_add, map_add, hatL2_add, hatL2_add]
    have hd := fun k => (isDeriv_cl hφ k) i
    have hdd := fun k => (isDeriv_cl (test_dk hφ k) k) i
    filter_upwards [hd 0, hd 1, hd 2, hdd 0, hdd 1, hdd 2,
      Lp.coeFn_add (hatL2 (compL2 i (cl (dk 0 (dk 0 φ)))) + hatL2 (compL2 i (cl (dk 1 (dk 1 φ))))) (hatL2 (compL2 i (cl (dk 2 (dk 2 φ))))),
      Lp.coeFn_add (hatL2 (compL2 i (cl (dk 0 (dk 0 φ))))) (hatL2 (compL2 i (cl (dk 1 (dk 1 φ)))))]
      with ξ a0 a1 a2 b0 b1 b2 c1 c2
    rw [c1, Pi.add_apply, c2, Pi.add_apply, b0, b1, b2, a0, a1, a2]
    have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [hn]
    unfold derivSym
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) * hatL2 (compL2 i (cl φ)) ξ) * Complex.I_sq
  have h2 : ∀ i, Tendsto (fun t : ℝ => compL2 i (t⁻¹ • (heatV t (cl φ) - cl φ))) (𝓝[>] 0) (𝓝 (compL2 i (cl (lap3 φ)))) := fun i => by
    refine (tendsto_heat_slope (h1 i)).congr fun t => ?_
    rw [map_smul, map_sub, compL2_heatV]
  have h3 : ∀ v : L2Field, v = ∑ i, ForcedHeat.embL2 i (compL2 i v) := fun v => by
    refine ForcedHeat.ext_compL2 fun i => ?_
    rw [map_sum]; simp_rw [ForcedHeat.compL2_embL2]; simp
  rw [h3 (cl (lap3 φ))]
  refine (tendsto_finsetSum _ fun i _ => ((ForcedHeat.embL2 i).continuous.tendsto _).comp (h2 i)).congr fun t => ?_
  exact (h3 _).symm

theorem tendsto_exp_sub_one_div : Tendsto (fun k : ℝ => k⁻¹ * (Real.exp k - 1)) (𝓝[>] 0) (𝓝 1) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi 0) => (ne_of_gt hx : x ≠ 0))
  rw [Real.exp_zero] at h1
  refine h1.congr fun k => ?_
  simp [slope_def_field, div_eq_inv_mul]

/-- The adjoint semigroup has the right derivative `Ladj φ` at time zero on test fields. -/
theorem tendsto_Ts_slope {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) :
    Tendsto (fun k : ℝ => k⁻¹ • (Ts k (cl φ) - cl φ)) (𝓝[>] 0) (𝓝 (cl (Ladj φ))) := by
  have hexp : Tendsto (fun k : ℝ => Real.exp k - 1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun k : ℝ => Real.exp k - 1 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk; exact exp_sub_one_pos hk
  have hpos : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  have t1 : Tendsto (fun k : ℝ => heatV (Real.exp k - 1) (k⁻¹ • (Ed k (cl φ) - cl φ))) (𝓝[>] 0) (𝓝 (cl (Bf φ))) := by
    refine tendsto_clm_apply_of_bdd (A := fun k : ℝ => heatV (Real.exp k - 1)) (M := 1) (hpos.mono fun k hk => ?_) (w := cl (Bf φ)) (v₀ := cl (Bf φ)) ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
        rw [one_mul]; exact norm_heatV_apply_le (exp_sub_one_pos hk).le u
    · have := tendsto_heatV (hpos.mono fun k hk => (exp_sub_one_pos hk).le) le_rfl (hexp.mono_right nhdsWithin_le_nhds) (cl (Bf φ))
      rwa [heatV_zero] at this
    · have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_Ed_zero hφ)).mono_left
        (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi 0) => (ne_of_gt hx : x ≠ 0))
      refine h1.congr fun k => ?_
      rw [slope_def_module, sub_zero, Ed_zero]
  have t2 : Tendsto (fun k : ℝ => (k⁻¹ * (Real.exp k - 1)) • ((Real.exp k - 1)⁻¹ • (heatV (Real.exp k - 1) (cl φ) - cl φ))) (𝓝[>] 0)
      (𝓝 ((1 : ℝ) • cl (lap3 φ))) := tendsto_exp_sub_one_div.smul ((tendsto_heatV_slope hφ).comp hexp)
  have h := t2.add t1
  rw [one_smul, ← cl_Ladj hφ] at h
  refine h.congr' ?_
  filter_upwards [hpos] with k hk
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (exp_sub_one_pos hk).ne', mul_one, map_smul, ← smul_add, map_sub, Ts_apply]
  congr 1; abel

/-! ### The pairing of the drift kernel with test fields -/

/-- The pairing of tensors. -/
noncomputable def pT (g q : Ten) : ℝ := ∑ j, ∑ k, inner ℝ (g j k) (q j k)

theorem continuous_pT : Continuous fun p : Ten × Ten => pT p.1 p.2 := by
  unfold pT
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
  exact ((cmp j k).continuous.comp continuous_fst).inner ((cmp j k).continuous.comp continuous_snd)

theorem continuousOn_pT {X : Type*} [TopologicalSpace X] {s : Set X} {g q : X → Ten} (hg : ContinuousOn g s)
    (hq : ContinuousOn q s) : ContinuousOn (fun x => pT (g x) (q x)) s :=
  continuous_pT.comp_continuousOn (f := fun x => (g x, q x)) (hg.prodMk hq)

/-- The gradient of a test field after the adjoint semigroup. -/
noncomputable def Qt (φ : Space3 → Space3) (h : ℝ) : Ten := fun j k => compL2 j (ce h • Ts h (cl (dk k φ)))

/-- The gradient of a test field. -/
noncomputable def Dt (φ : Space3 → Space3) : Ten := fun j k => compL2 j (cl (dk k φ))

theorem Qt_zero (φ : Space3 → Space3) : Qt φ 0 = Dt φ := by
  funext j k; simp only [Qt, Dt, ce_zero, one_smul, Ts_zero]

theorem continuousOn_Qt (φ : Space3 → Space3) : ContinuousOn (Qt φ) (Ici 0) := by
  refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
  exact (compL2 j).continuous.comp_continuousOn (continuous_ce.continuousOn.smul (continuousOn_Ts _))

theorem isWeaklyDivFree_cl {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) : IsWeaklyDivFree (cl φ) := by
  rw [isWeaklyDivFree_iff]
  have hd := fun k : Fin 3 => (isDeriv_cl hφ.1 k) k
  have hz : ∑ k, compL2 k (cl (dk k φ)) = 0 := by
    refine Lp.ext ?_
    have h1 : ∀ᵐ x : Space3, ∀ k, compL2 k (cl (dk k φ)) x = dk k φ x k := eventually_all.2 fun k => by
      filter_upwards [compL2_ae k (cl (dk k φ)), cl_test_ae (test_dk hφ.1 k)] with x h1 h2
      rw [h1, h2]
    filter_upwards [ForcedHeat.coeFn_sum_scalar fun k => compL2 k (cl (dk k φ)), h1,
      Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h2 h3 h4
    rw [h2, h4, Pi.zero_apply]
    simp_rw [h3]
    have h5 := hφ.2 x
    unfold divVec at h5
    rw [← h5]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x (hφ.1.1.differentiable (by simp) x).hasFDerivAt
    have h7 : fderiv ℝ (fun y => φ y i) x = (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (fderiv ℝ φ x) := h6.fderiv
    unfold partialDerivScalar dk
    rw [h7]; rfl
  have h1 := ForcedHeat.hatL2_sum_three fun k => compL2 k (cl (dk k φ))
  rw [hz] at h1
  have h0 : hatL2 0 = 0 := by simpa using hatL2_smul 0 (0 : L2Scalar)
  rw [h0] at h1
  filter_upwards [eventually_all.2 hd, h1, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with ξ a b c
  rw [c, Pi.zero_apply] at b
  simp_rw [a] at b
  unfold derivSym at b
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine (mul_eq_zero.1 (?_ : (2 * Real.pi * Complex.I : ℂ) * _ = 0)).resolve_left hpi
  rw [b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pairing of the drift kernel with a solenoidal test field. -/
theorem inner_KT {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) {h : ℝ} (hh : 0 < h) (g : Ten) :
    inner ℝ (KT h g).1 (cl φ) = -pT g (Qt φ h) := by
  have hEd := fun k => isDeriv_cl (test_dilF hφ.1 h) k
  rw [KT_coe hh, inner_dl_exp, driftT_apply, Ed_cl hφ.1, sum_inner, pT, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_driftJK (exp_sub_one_pos hh) j k (g j k) (isWeaklyDivFree_cl (sol_dilF hφ h)) (hEd k j)]
  congr 2
  rw [dk_dilF hφ.1.1, cl_smul (memLp_test (test_dilF (test_dk hφ.1 k) h)), ← Ed_cl (test_dk hφ.1 k)]
  simp only [Qt, map_smul, Ts_apply, compL2_heatV]

/-! ### The weak equation -/

/-- The weak equation in similarity variables with a tensor source, in terms of `L²` pairings. -/
structure WeakF (G : ℝ → Ten) (σ τ : ℝ) (f : ℝ → EnergySpace) : Prop where
  cont : ContinuousOn f (Icc σ τ)
  eq : ∀ φ, IsSmoothCompactSolenoidal φ → ∀ t ∈ Icc σ τ, inner ℝ (f t).1 (cl φ) = inner ℝ (f σ).1 (cl φ)
    + ∫ r in σ..t, (inner ℝ (f r).1 (cl (Ladj φ)) + pT (G r) (Dt φ))

theorem continuousOn_pair {f : ℝ → EnergySpace} {s : Set ℝ} (hf : ContinuousOn f s) (g : L2Field) :
    ContinuousOn (fun t => inner ℝ (f t).1 g) s :=
  (continuous_subtype_val.comp_continuousOn hf).inner continuousOn_const

theorem continuousOn_weak_rhs {G : ℝ → Ten} {f : ℝ → EnergySpace} {s : Set ℝ} (hf : ContinuousOn f s) (hG : ContinuousOn G s)
    (g : L2Field) (q : Ten) : ContinuousOn (fun r => inner ℝ (f r).1 g + pT (G r) q) s :=
  (continuousOn_pair hf g).add (continuousOn_pT hG continuousOn_const)

/-- Averages of a continuous function of the time and the lag over short intervals. -/
theorem tendsto_avg {Φ : ℝ × ℝ → ℝ} {t τ : ℝ} (ht : t < τ) (hcont : ContinuousOn Φ (Icc t τ ×ˢ Ici 0)) :
    Tendsto (fun k : ℝ => k⁻¹ * ∫ s in Ioo t (t + k), Φ (s, t + k - s)) (𝓝[>] 0) (𝓝 (Φ (t, 0))) := by
  have h0 : ((t, 0) : ℝ × ℝ) ∈ Icc t τ ×ˢ Ici (0 : ℝ) := ⟨⟨le_rfl, ht.le⟩, le_rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hcont (t, 0) h0) (ε / 2) (half_pos hε)
  have hτ' : 0 < min δ (τ - t) := lt_min hδ (sub_pos.2 ht)
  filter_upwards [Ioo_mem_nhdsGT hτ'] with k hk
  have hk1 : k < δ := hk.2.trans_le (min_le_left _ _)
  have hk2 : k < τ - t := hk.2.trans_le (min_le_right _ _)
  have hb : ∀ s ∈ Ioo t (t + k), ‖Φ (s, t + k - s) - Φ (t, 0)‖ ≤ ε / 2 := by
    intro s hs
    have h1 := hd (x := (s, t + k - s)) ⟨⟨hs.1.le, by linarith [hs.2]⟩, mem_Ici.2 (by linarith [hs.2])⟩ (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hs.1]), sub_zero,
        abs_of_pos (by linarith [hs.2])]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [← dist_eq_norm]; exact h1.le
  have hint : IntegrableOn (fun s => Φ (s, t + k - s)) (Ioo t (t + k)) := by
    refine (ContinuousOn.integrableOn_Icc (a := t) (b := t + k) ?_).mono_set Ioo_subset_Icc_self
    exact hcont.comp (f := fun s : ℝ => (s, t + k - s)) (by fun_prop) fun s hs =>
      ⟨⟨hs.1, by linarith [hs.2]⟩, mem_Ici.2 (by linarith [hs.2])⟩
  have hvol : volume.real (Ioo t (t + k)) = k := by
    rw [Real.volume_real_Ioo_of_le (by linarith [hk.1])]; ring
  have e1 : k⁻¹ * (∫ s in Ioo t (t + k), Φ (s, t + k - s)) - Φ (t, 0) =
      k⁻¹ * ∫ s in Ioo t (t + k), (Φ (s, t + k - s) - Φ (t, 0)) := by
    rw [integral_sub hint (integrableOn_const (by simp)), setIntegral_const, hvol, smul_eq_mul, mul_sub,
      ← mul_assoc k⁻¹ k, inv_mul_cancel₀ hk.1.ne', one_mul]
  rw [dist_eq_norm, e1, norm_mul, norm_inv, Real.norm_of_nonneg hk.1.le]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo t (t + k)) (by simp) hb
  rw [hvol] at h2
  calc k⁻¹ * _ ≤ k⁻¹ * (ε / 2 * k) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hk.1.le)
    _ = ε / 2 := by have := hk.1.ne'; field_simp
    _ < ε := half_lt_self hε

/-- The pairing with a fixed field as a functional on the energy space. -/
noncomputable def pairL (g : L2Field) : EnergySpace →L[ℝ] ℝ := (innerSL ℝ g).comp SolenoidalSubmodule.subtypeL

theorem pairL_apply (g : L2Field) (w : EnergySpace) : pairL g w = inner ℝ w.1 g := by
  rw [real_inner_comm]; rfl

/-- The increment of the pairings of a mild solution over a short time. -/
theorem mild_increment {G : ℝ → Ten} {t τ : ℝ} {f : ℝ → EnergySpace} (h : freeSys.Mild G t τ f)
    (hG : ContinuousOn G (Icc t τ)) {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) {k : ℝ} (hk : 0 < k)
    (hkτ : t + k ≤ τ) : inner ℝ (f (t + k)).1 (cl φ) - inner ℝ (f t).1 (cl φ) =
      inner ℝ (f t).1 (Ts k (cl φ) - cl φ) + ∫ s in Ioo t (t + k), pT (G s) (Qt φ (t + k - s)) := by
  have hmem : t + k ∈ Icc t τ := ⟨by linarith, hkτ⟩
  have h1 := congrArg (pairL (cl φ)) (h.eq (t + k) hmem)
  have hi := freeSys.integrableOn_K (hG.mono (Icc_subset_Icc_right hkτ))
  rw [map_sub, ← (pairL (cl φ)).integral_comp_comm hi, add_sub_cancel_left] at h1
  have e2 : ∫ s in Ioo t (t + k), pairL (cl φ) (freeSys.K (t + k - s) (G s)) =
      -∫ s in Ioo t (t + k), pT (G s) (Qt φ (t + k - s)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [pairL_apply]; exact inner_KT hφ (sub_pos.2 hs.2) (G s)
  rw [e2, pairL_apply, pairL_apply] at h1
  have e3 : inner ℝ (freeSys.S k (f t)).1 (cl φ) = inner ℝ (f t).1 (Ts k (cl φ)) := inner_freeT hk.le _ _
  rw [h1, e3, inner_sub_right]; ring

theorem tendsto_inner_slope {φ : Space3 → Space3} (hφ : IsSmoothCompactVec φ) (x : L2Field) :
    Tendsto (fun k : ℝ => inner ℝ x (k⁻¹ • (Ts k (cl φ) - cl φ))) (𝓝[>] 0) (𝓝 (inner ℝ x (cl (Ladj φ)))) :=
  ((innerSL ℝ x).continuous.tendsto _).comp (tendsto_Ts_slope hφ)

/-- The right derivative of the pairings of a mild solution. -/
theorem mild_hasDerivWithinAt {G : ℝ → Ten} {σ τ : ℝ} {f : ℝ → EnergySpace} (h : freeSys.Mild G σ τ f)
    (hG : ContinuousOn G (Icc σ τ)) {φ : Space3 → Space3} (hφ : IsSmoothCompactSolenoidal φ) {t : ℝ} (ht : t ∈ Ico σ τ) :
    HasDerivWithinAt (fun t => inner ℝ (f t).1 (cl φ)) (inner ℝ (f t).1 (cl (Ladj φ)) + pT (G t) (Dt φ)) (Ioi t) t := by
  have h' := h.restrictLeft hG ht.1
  have hG' : ContinuousOn G (Icc t τ) := hG.mono (Icc_subset_Icc_left ht.1)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hsub : Tendsto (fun r : ℝ => r - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => r - t := by fun_prop
      simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.2 hr
  have t1 := tendsto_inner_slope hφ.1 (f t).1
  have hcont : ContinuousOn (fun q : ℝ × ℝ => pT (G q.1) (Qt φ q.2)) (Icc t τ ×ˢ Ici 0) :=
    continuousOn_pT (hG'.comp (f := fun q : ℝ × ℝ => q.1) continuousOn_fst fun q hq => hq.1)
      ((continuousOn_Qt φ).comp (f := fun q : ℝ × ℝ => q.2) continuousOn_snd fun q hq => hq.2)
  have t2 := tendsto_avg ht.2 hcont
  simp only [Qt_zero] at t2
  refine ((t1.add t2).comp hsub).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
  have h1 := mild_increment h' hG' hφ (sub_pos.2 hr.1) (by linarith [hr.2])
  rw [add_sub_cancel] at h1
  simp only [Function.comp_apply]
  rw [slope_def_field, h1, real_inner_smul_right, add_sub_cancel, div_eq_inv_mul, mul_add]

/-- Mild solutions satisfy the weak equation. -/
theorem mild_weak {G : ℝ → Ten} {σ τ : ℝ} {f : ℝ → EnergySpace} (h : freeSys.Mild G σ τ f) (hG : ContinuousOn G (Icc σ τ)) :
    WeakF G σ τ f := by
  refine ⟨h.cont, fun φ hφ t ht => ?_⟩
  have hsub : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc_right ht.2
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (continuousOn_pair (h.cont.mono hsub) (cl φ))
    (fun r hr => mild_hasDerivWithinAt h hG hφ ⟨hr.1.le, hr.2.trans_le ht.2⟩)
    ((continuousOn_weak_rhs (h.cont.mono hsub) (hG.mono hsub) (cl (Ladj φ)) (Dt φ)).intervalIntegrable_of_Icc ht.1)
  rw [h1]; ring

end NoFeller.Spectral
