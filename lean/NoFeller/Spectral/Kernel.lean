-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Ray
public import NavierStokesPrevalence.Analysis.HeatDrift.Weak
public import NavierStokesPrevalence.Analysis.ForcedHeat.Operators
import Mathlib

@[expose] public section

/-!
# The drift kernel on tensors

`KT h g = T₀(h) P div g` for a tensor `g` with components in `L²(ℝ³)`, and `fluxT V u = V ⊗ u + u ⊗ V`.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- Tensors with components in `L²(ℝ³)`. -/
abbrev Ten : Type := Fin 3 → Fin 3 → L2Scalar

/-- The component `(j, k)` of a tensor. -/
noncomputable def cmp (j k : Fin 3) : Ten →L[ℝ] L2Scalar :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => L2Scalar) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → L2Scalar) j)

@[simp] theorem cmp_apply (j k : Fin 3) (g : Ten) : cmp j k g = g j k := rfl

theorem norm_cmp_apply_le (j k : Fin 3) (g : Ten) : ‖g j k‖ ≤ ‖g‖ :=
  (norm_le_pi_norm (g j) k).trans (norm_le_pi_norm g j)

/-- A tensor-valued function is continuous if its components are. -/
theorem ten_norm_le {g : Ten} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j k, ‖g j k‖ ≤ C) : ‖g‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun j => (pi_norm_le_iff_of_nonneg hC).2 fun k => h j k

/-- Bounded measurable fields. -/
structure Bdd (V : Space3 → Space3) (C : ℝ) : Prop where
  meas : Measurable V
  bound : ∀ y, ‖V y‖ ≤ C

theorem Bdd.nonneg {V : Space3 → Space3} {C : ℝ} (h : Bdd V C) : 0 ≤ C := (norm_nonneg _).trans (h.bound 0)

theorem Bdd.comp {V : Space3 → Space3} {C : ℝ} (h : Bdd V C) (j : Fin 3) : IsBddMeas (fun y => V y j) C :=
  ⟨(EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).continuous.measurable.comp h.meas, fun y => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (V y) j).trans (h.bound y)⟩

theorem Bdd.sub {V W : Space3 → Space3} {C D : ℝ} (hV : Bdd V C) (hW : Bdd W D) :
    Bdd (fun y => V y - W y) (C + D) :=
  ⟨hV.meas.sub hW.meas, fun y => (norm_sub_le _ _).trans (add_le_add (hV.bound y) (hW.bound y))⟩

theorem Bdd.mono {V : Space3 → Space3} {C D : ℝ} (hV : Bdd V C) (h : ∀ y, ‖V y‖ ≤ D) : Bdd V D := ⟨hV.meas, h⟩

/-- The tensor `V ⊗ u + u ⊗ V`. -/
noncomputable def fluxT (V : Space3 → Space3) : L2Field →L[ℝ] Ten :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k => fluxJK V j k

@[simp] theorem fluxT_apply (V : Space3 → Space3) (u : L2Field) (j k : Fin 3) : fluxT V u j k = fluxJK V j k u := rfl

theorem fluxT_ae {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) (u : L2Field) (j k : Fin 3) :
    fluxT V u j k =ᵐ[volume] fun y => V y j * u y k + V y k * u y j := by
  change ((mulB fun y => V y j) (compL2 k u) + (mulB fun y => V y k) (compL2 j u) : L2Scalar) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (mulB (fun y => V y j) (compL2 k u)) (mulB (fun y => V y k) (compL2 j u)),
    mulB_ae (hV.comp j) (compL2 k u), mulB_ae (hV.comp k) (compL2 j u), compL2_ae j u, compL2_ae k u]
    with y e1 e2 e3 e4 e5
  rw [e1, Pi.add_apply, e2, e3, e4, e5]

theorem norm_fluxT_le {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) : ‖fluxT V‖ ≤ 2 * C := by
  have hC := hV.nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ten_norm_le (by positivity) fun j k => ?_
  have h : ∀ j k : Fin 3, ‖mulB (fun y => V y j) (compL2 k u)‖ ≤ C * ‖u‖ := fun j k =>
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_mulB_le (hV.comp j)) _).trans
      (mul_le_mul_of_nonneg_left (norm_compL2_le k u) hC)
  calc ‖fluxT V u j k‖ ≤ ‖mulB (fun y => V y j) (compL2 k u)‖ + ‖mulB (fun y => V y k) (compL2 j u)‖ := norm_add_le _ _
    _ ≤ 2 * C * ‖u‖ := by linarith [h j k, h k j]

theorem fluxT_sub {V W : Space3 → Space3} {C D : ℝ} (hV : Bdd V C) (hW : Bdd W D) :
    fluxT (fun y => V y - W y) = fluxT V - fluxT W := by
  refine ContinuousLinearMap.ext fun u => funext fun j => funext fun k => Lp.ext ?_
  have e : (fluxT V - fluxT W) u j k = fluxT V u j k - fluxT W u j k := rfl
  rw [e]
  filter_upwards [fluxT_ae (hV.sub hW) u j k, fluxT_ae hV u j k, fluxT_ae hW u j k,
    Lp.coeFn_sub (fluxT V u j k) (fluxT W u j k)] with y h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]
  simp only [PiLp.sub_apply]; ring

theorem norm_fluxT_sub_le {V W : Space3 → Space3} {C D ε : ℝ} (hV : Bdd V C) (hW : Bdd W D)
    (h : ∀ y, ‖V y - W y‖ ≤ ε) : ‖fluxT V - fluxT W‖ ≤ 2 * ε := by
  rw [← fluxT_sub hV hW]
  exact norm_fluxT_le ((hV.sub hW).mono h)

/-- The operator `g ↦ e^{tΔ} P div g`. -/
noncomputable def driftT (t : ℝ) : Ten →L[ℝ] L2Field := ∑ j, ∑ k, (driftJK t j k).comp (cmp j k)

theorem driftT_apply (t : ℝ) (g : Ten) : driftT t g = ∑ j, ∑ k, driftJK t j k (g j k) := by
  simp only [driftT, sum_apply, ContinuousLinearMap.comp_apply, cmp_apply]

theorem driftV_eq (V : Space3 → Space3) (t : ℝ) (u : L2Field) : driftV V t u = driftT t (fluxT V u) := by
  rw [driftV_apply, driftT_apply]; rfl

theorem norm_driftJK_le {t : ℝ} (ht : 0 < t) (j k : Fin 3) : ‖driftJK t j k‖ ≤ 6 * t ^ (-(1 / 2) : ℝ) := by
  have hpos : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.le _
  exact (norm_colOp_le _ (by positivity) fun i => norm_mult_le (isSymbol_driftSym ht i j k)).trans (by linarith)

theorem norm_driftT_le {t : ℝ} (ht : 0 < t) : ‖driftT t‖ ≤ 54 * t ^ (-(1 / 2) : ℝ) := by
  have hpos : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.le _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [driftT_apply]
  have h : ∀ j k : Fin 3, ‖driftJK t j k (g j k)‖ ≤ 6 * t ^ (-(1 / 2) : ℝ) * ‖g‖ := fun j k =>
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_driftJK_le ht j k) _).trans
      (mul_le_mul_of_nonneg_left (norm_cmp_apply_le j k g) (by positivity))
  calc ‖∑ j, ∑ k, driftJK t j k (g j k)‖ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖driftJK t j k (g j k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, 6 * t ^ (-(1 / 2) : ℝ) * ‖g‖ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h j k
    _ = _ := by simp; ring

theorem isWeaklyDivFree_driftT {t : ℝ} (ht : 0 < t) (g : Ten) : IsWeaklyDivFree (driftT t g) := by
  rw [driftT_apply]
  exact Submodule.sum_mem SolenoidalSubmodule fun j _ => Submodule.sum_mem SolenoidalSubmodule fun k _ =>
    isWeaklyDivFree_driftJK ht j k _

theorem heatV_driftT {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (g : Ten) : heatV s (driftT t g) = driftT (s + t) g := by
  simp only [driftT_apply, map_sum, heatV_driftJK hs ht]

/-- The drift kernel `T₀(h) P div` in similarity variables. -/
noncomputable def KT (h : ℝ) : Ten →L[ℝ] EnergySpace :=
  if hh : 0 < h then ((dl (Real.exp (h / 2))).comp (driftT (Real.exp h - 1))).codRestrict SolenoidalSubmodule
    fun g => isWeaklyDivFree_dil (Real.exp_pos _) (isWeaklyDivFree_driftT (exp_sub_one_pos hh) g) else 0

theorem KT_coe {h : ℝ} (hh : 0 < h) (g : Ten) :
    (KT h g).1 = dl (Real.exp (h / 2)) (driftT (Real.exp h - 1) g) := by rw [KT, dite_eq_left hh]; rfl

theorem KT_of_nonpos {h : ℝ} (hh : h ≤ 0) : KT h = 0 := by rw [KT, dite_eq_right (not_lt.2 hh)]

theorem norm_KT_le {h : ℝ} (hh : 0 < h) : ‖KT h‖ ≤ 54 * (Real.exp (-h / 4) * h ^ (-(1 / 2) : ℝ)) := by
  have hpos := exp_sub_one_pos hh
  have h1 : (Real.exp h - 1) ^ (-(1 / 2) : ℝ) ≤ h ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hh (by linarith [Real.add_one_le_exp h]) (by norm_num)
  have h2 : 0 ≤ h ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hh.le _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  change ‖(KT h g).1‖ ≤ _
  rw [KT_coe hh, norm_dil_apply, sqrt_abs_exp]
  have h3 := (driftT (Real.exp h - 1)).le_of_opNorm_le (norm_driftT_le hpos) g
  calc Real.exp (-h / 4) * ‖driftT (Real.exp h - 1) g‖
      ≤ Real.exp (-h / 4) * (54 * h ^ (-(1 / 2) : ℝ) * ‖g‖) := by gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

theorem norm_KT_le' (h : ℝ) : ‖KT h‖ ≤ 54 * h ^ (-(1 / 2) : ℝ) := by
  rcases le_or_gt h 0 with hh | hh
  · rw [KT_of_nonpos hh]
    refine (norm_zero (E := Ten →L[ℝ] EnergySpace)).le.trans ?_
    rcases hh.eq_or_lt with rfl | h0
    · rw [Real.zero_rpow (by norm_num)]; simp
    · have : h ^ (-(1 / 2) : ℝ) = 0 := by
        rw [Real.rpow_def_of_neg h0, show (-(1 / 2) : ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg,
          Real.cos_pi_div_two, mul_zero]
      rw [this]; simp
  · refine (norm_KT_le hh).trans ?_
    have h1 : Real.exp (-h / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 0 ≤ h ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hh.le _
    nlinarith

theorem KT_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) : KT (s + t) = (freeT s).comp (KT t) := by
  ext1 g
  refine Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, freeT_coe hs, KT_coe ht, KT_coe (by linarith), dil_heat_dil hs,
    heatV_driftT (mul_nonneg (Real.exp_pos _).le (exp_sub_one_nonneg hs)) (exp_sub_one_pos ht)]
  congr 3
  rw [Real.exp_add]; ring

/-- The kernel is strongly continuous at positive lags. -/
theorem continuousOn_KT_apply (g : Ten) : ContinuousOn (fun h => KT h g) (Ioi 0) := by
  intro h₀ hh₀
  have hpos : 0 < h₀ := hh₀
  refine ContinuousAt.continuousWithinAt ?_
  have hnear : ∀ᶠ h in 𝓝 h₀, h₀ / 2 < h := eventually_gt_nhds (by linarith)
  have e : ∀ h, h₀ / 2 < h → KT h g = freeT (h - h₀ / 2) (KT (h₀ / 2) g) := fun h hh => by
    rw [← ContinuousLinearMap.comp_apply, ← KT_add (by linarith) (by linarith), sub_add_cancel]
  change Tendsto (fun h => KT h g) (𝓝 h₀) (𝓝 (KT h₀ g))
  rw [e h₀ (by linarith)]
  refine Tendsto.congr' (hnear.mono fun h hh => (e h hh).symm) ?_
  have hsub : Tendsto (fun h : ℝ => h - h₀ / 2) (𝓝 h₀) (𝓝[Set.Ici 0] (h₀ - h₀ / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_id.sub continuous_const).tendsto _, ?_⟩
    filter_upwards [hnear] with h hh
    exact Set.mem_Ici.2 (by linarith)
  exact (continuousOn_freeT (KT (h₀ / 2) g) (h₀ - h₀ / 2) (Set.mem_Ici.2 (by linarith))).tendsto.comp hsub

/-- The kernel applied to a continuous curve of tensors. -/
theorem continuousOn_KT_comp {X : Type*} [TopologicalSpace X] {S : Set X} {h : X → ℝ} {g : X → Ten}
    (hh : ContinuousOn h S) (hpos : ∀ x ∈ S, 0 < h x) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => KT (h x) (g x)) S := by
  intro x hx
  have hx0 := hpos x hx
  refine tendsto_clm_apply_of_bdd (M := 54 * (h x / 2) ^ (-(1 / 2) : ℝ)) ?_ ?_ (hg x hx)
  · have : ∀ᶠ y in 𝓝[S] x, h x / 2 < h y := (hh x hx).eventually_const_lt (by linarith)
    filter_upwards [this] with y hy
    refine (norm_KT_le' _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hy.le (by norm_num)
  · exact ((continuousOn_KT_apply (g x) (h x) hx0).continuousAt (Ioi_mem_nhds hx0)).tendsto.comp (hh x hx)

end NoFeller.Spectral
