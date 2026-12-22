-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Noise
import Mathlib

@[expose] public section

/-!
# The scheme as an approximate solution

The velocity is constant on the steps, the coefficient is taken at the velocity itself, and the errors are the
suprema of the discrepancies in the weak equation and in the energy inequality.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- Selection by a measurable index with countably many values. -/
theorem measurable_select {X E : Type*} {mX : MeasurableSpace X} [MeasurableSpace E] {N : X → ℕ} {g : ℕ → X → E}
    (hN : Measurable N) (hg : ∀ k, (N ⁻¹' {k}).Nonempty → Measurable (g k)) : Measurable fun x => g (N x) x := by
  intro S hS
  have e : (fun x => g (N x) x) ⁻¹' S = ⋃ k, (N ⁻¹' {k}) ∩ (g k ⁻¹' S) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx => ⟨N x, rfl, hx⟩, fun ⟨k, hk, hx⟩ => by rw [hk]; exact hx⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hne : (N ⁻¹' {k}).Nonempty
  · exact (hN (measurableSet_singleton k)).inter (hg k hne hS)
  · rw [not_nonempty_iff_eq_empty.1 hne, empty_inter]; exact MeasurableSet.empty

theorem measurable_idx (τ : ℝ≥0) : Measurable (idx τ) :=
  (Nat.measurable_floor (R := ℝ≥0)).comp (measurable_id.div_const τ)

open Classical in
/-- The velocity process. -/
noncomputable def UU (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : D.H :=
  if t = 0 then h else uu Φ q h W (idx q.τ t) ω

theorem UU_zero (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (ω : Ω) : UU Φ q h W 0 ω = h := by simp [UU]

theorem UU_pos (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    UU Φ q h W t ω = uu Φ q h W (idx q.τ t) ω := if_neg ht.ne'

theorem uu_meas [Countable ι] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (k : ℕ) :
    Measurable[ℱ (gt q.τ k)] (uu Φ q h W k) := (cont_vel q).measurable.comp (zz_meas hW Φ q h k)

theorem UU_prog [Countable ι] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι) (h : D.H) :
    IsProgressive ℱ (UU Φ q h W) := by
  classical
  intro s
  let _ : MeasurableSpace Ω := ℱ s
  have h1 : Measurable fun p : Iic s × Ω => idx q.τ p.1.1 :=
    (measurable_idx q.τ).comp (measurable_subtype_coe.comp measurable_fst)
  have h2 : Measurable fun p : Iic s × Ω => uu Φ q h W (idx q.τ p.1.1) p.2 := by
    refine measurable_select (g := fun k (p : Iic s × Ω) => uu Φ q h W k p.2) h1 fun k ⟨p, hp⟩ => ?_
    have hk : gt q.τ k ≤ s := by
      have := gt_idx_le q.hτ p.1.1
      rw [show idx q.τ p.1.1 = k from hp] at this
      exact this.trans p.1.2
    exact ((uu_meas hW Φ q h k).mono (ℱ.mono hk) le_rfl).comp measurable_snd
  have h3 : MeasurableSet {p : Iic s × Ω | p.1.1 = 0} :=
    (measurable_subtype_coe.comp measurable_fst) (measurableSet_singleton (0 : ℝ≥0))
  exact Measurable.ite h3 measurable_const h2

theorem UU_meas [Countable ι] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι) (h : D.H) :
    Measurable fun p : ℝ≥0 × Ω => UU Φ q h W p.1 p.2 := by
  classical
  have h2 : Measurable fun p : ℝ≥0 × Ω => uu Φ q h W (idx q.τ p.1) p.2 :=
    measurable_select (g := fun k (p : ℝ≥0 × Ω) => uu Φ q h W k p.2) ((measurable_idx q.τ).comp measurable_fst)
      fun k _ => ((uu_meas hW Φ q h k).mono (ℱ.le _) le_rfl).comp measurable_snd
  have h3 : MeasurableSet {p : ℝ≥0 × Ω | p.1 = 0} := measurable_fst (measurableSet_singleton (0 : ℝ≥0))
  exact Measurable.ite h3 measurable_const h2

/-! ### The two kinds of coefficients -/

/-- A test as an element of `H`. -/
noncomputable def tf {φ : E3 → E3} (hφ : D.IsTest φ) : D.H := D.sol.orthogonalProjection ((hφ.memLp 2).toLp φ)

theorem proj_inner (x : D.L2) (v : D.H) : (inner ℝ (D.sol.orthogonalProjection x) v : ℝ) = inner ℝ x v.1 := by
  change (inner ℝ (D.sol.starProjection x) v.1 : ℝ) = _
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 v.2]

theorem pair_tf {φ : E3 → E3} (hφ : D.IsTest φ) (v : D.H) : D.pair v φ = inner ℝ (tf hφ) v := by
  rw [pair_eq v hφ, tf, proj_inner, real_inner_comm]

theorem lin_const (x : D.H) : Lin (fun _ : D.H => x) ‖x‖ :=
  ⟨continuous_const, fun u => le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg u])⟩

/-- The projection of `χ u` on `H`. -/
noncomputable def wX {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) : D.H →L[ℝ] D.H :=
  D.sol.orthogonalProjection ∘L ((mulB D E3 (wt_of_bdd hχ).bd) ∘L D.sol.subtypeL)

theorem wX_inner {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) (u v : D.H) : (inner ℝ (wX hχ u) v : ℝ) = wq hχ u v :=
  proj_inner _ v

theorem wX_int {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) (u v : D.H) :
    ∫ x, χ x * inner ℝ (u.1 x) (v.1 x) ∂D.vol = inner ℝ (wX hχ u) v := by
  rw [wX_inner, wq, inner_mulB]

/-- The sup bound of a weight. -/
noncomputable def cX {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) : ℝ := (wt_of_bdd hχ).bdd.choose

theorem cX_spec {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) (x : E3) : ‖χ x‖ ≤ cX hχ := (wt_of_bdd hχ).bdd.choose_spec x

theorem cX_nonneg {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) : 0 ≤ cX hχ := (norm_nonneg _).trans (cX_spec hχ 0)

theorem proj_norm_le (x : D.L2) : ‖D.sol.orthogonalProjection x‖ ≤ ‖x‖ :=
  Submodule.norm_orthogonalProjection_apply_le _ _

theorem wX_le {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) (u : D.H) : ‖wX hχ u‖ ≤ cX hχ * ‖u‖ :=
  (proj_norm_le _).trans (norm_mulB_le (wt_of_bdd hχ).bd (cX_spec hχ) u.1)

theorem lin_wX {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) : Lin (wX hχ : D.H → D.H) (cX hχ) :=
  ⟨(wX hχ).continuous, fun u => (wX_le hχ u).trans (mul_le_mul_of_nonneg_left (by linarith) (cX_nonneg hχ))⟩

/-! ### The Itô integrals of the interface -/

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H)
include hW hq

/-- The noise term for the map `w`. -/
theorem ito_w {w : D.H → D.H} {B : ℝ} (hw : Lin w B) {β : ι → D.H → ℝ} (hβ : ∀ j u, β j u = inner ℝ (w u) (Φ.G u j)) :
    IsItoIntegral ℱ P W (fun k r ω => (q.F : Set ι).indicator (fun k => β k (UU Φ q h W r ω)) k)
      (elN W (aw Φ q h W w) q.F q.τ) := by
  classical
  refine elem_ito hW q.hτ (aw_known hW Φ h hw.cont) (aw_memLp hW Φ hq h hw) (fun j => ?_) fun r hr j ω => ?_
  · by_cases hj : j ∈ q.F
    · have e : (fun (r : ℝ≥0) (ω : Ω) => (q.F : Set ι).indicator (fun k => β k (UU Φ q h W r ω)) j)
          = fun r ω => β j (UU Φ q h W r ω) := by
        funext r ω; exact indicator_of_mem (Finset.mem_coe.2 hj) _
      rw [e]
      have hc : Continuous (β j) := by
        have : β j = fun u => inner ℝ (w u) (Φ.G u j) := funext (hβ j)
        rw [this]; exact hw.cont.inner (cont_G Φ j)
      exact fun s => hc.measurable.comp (UU_prog hW Φ q h s)
    · have e : (fun (r : ℝ≥0) (ω : Ω) => (q.F : Set ι).indicator (fun k => β k (UU Φ q h W r ω)) j) = fun _ _ => 0 := by
        funext r ω; exact indicator_of_notMem (fun hh => hj (Finset.mem_coe.1 hh)) _
      rw [e]; exact isProgressive_const ℱ 0
  · by_cases hj : j ∈ q.F
    · rw [indicator_of_mem (Finset.mem_coe.2 hj), if_pos hj, hβ, UU_pos Φ q h hr]; rfl
    · rw [indicator_of_notMem (fun hh => hj (Finset.mem_coe.1 hh)), if_neg hj]

end

/-! ### The discrepancies -/

/-- The pressure as a function of the velocity and the point. -/
noncomputable def pg (D : Dom) (q : Par ι) : D.H × E3 → ℝ := (exists_pressure q).choose

theorem pg_meas (q : Par ι) : Measurable (pg D q) := (exists_pressure q).choose_spec.1

theorem pg_ae (q : Par ι) (u : D.H) : (fun x => pg D q (u, x)) =ᵐ[D.vol] pr q u := (exists_pressure q).choose_spec.2 u

/-- The discrepancy in the weak equation. -/
noncomputable def dEq (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) {φ : E3 → E3} (hφ : D.IsSolTest φ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  D.pair (UU Φ q h W t ω) φ - (D.pair h φ + timeInt t (fun r => D.drift₂ (UU Φ q h W r ω) (adH q (UU Φ q h W r ω)) φ)
    + elN W (aw Φ q h W fun _ => tf hφ.1) q.F q.τ t ω)

/-- The discrepancy in the energy inequality. -/
noncomputable def dEn (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) {χ : E3 → ℝ}
    (hχ : D.IsBddWeight χ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  D.energyOn χ (UU Φ q h W t ω) + timeIntFrom s t (fun r => D.dissipOn χ (UU Φ q h W r ω))
    - (D.energyOn χ (UU Φ q h W s ω) + timeIntFrom s t (fun r =>
        D.fluxOn₂ χ (UU Φ q h W r ω) (adH q (UU Φ q h W r ω)) (fun x => pg D q (UU Φ q h W r ω, x))
        + ∑' k, (q.F : Set ι).indicator (fun k => D.energyOn χ (Φ.G (UU Φ q h W r ω) k)) k)
      + (elN W (aw Φ q h W (wX hχ)) q.F q.τ t ω - elN W (aw Φ q h W (wX hχ)) q.F q.τ s ω))

open Classical in
/-- The error in the weak equation. -/
noncomputable def eEq (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (φ : E3 → E3) (T : ℝ≥0) (ω : Ω) :
    ℝ≥0∞ := if hφ : D.IsSolTest φ then ⨆ t : Iic T, ENNReal.ofReal |dEq Φ q h W hφ t ω| else 0

open Classical in
/-- The error in the energy inequality. -/
noncomputable def eEn (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (χ : E3 → ℝ) (T : ℝ≥0) (ω : Ω) :
    ℝ≥0∞ := if hχ : D.IsBddWeight χ then
      ⨆ p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2 ∧ p.2 ≤ T}, ENNReal.ofReal (dEn Φ q h W hχ p.1.1 p.1.2 ω) else 0

theorem eEq_ge (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {φ : E3 → E3} (hφ : D.IsSolTest φ) {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ENNReal.ofReal |dEq Φ q h W hφ t ω| ≤ eEq Φ q h W φ T ω := by
  rw [eEq, dif_pos hφ]
  exact le_iSup (fun t : Iic T => ENNReal.ofReal |dEq Φ q h W hφ t ω|) ⟨t, ht⟩

theorem eEn_ge (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) {s t T : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ T) (ω : Ω) : ENNReal.ofReal (dEn Φ q h W hχ s t ω) ≤ eEn Φ q h W χ T ω := by
  rw [eEn, dif_pos hχ]
  exact le_iSup (fun p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2 ∧ p.2 ≤ T} => ENNReal.ofReal (dEn Φ q h W hχ p.1.1 p.1.2 ω))
    ⟨(s, t), hst, ht⟩

/-! ### Dissipation -/

theorem dissip_uu (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (k : ℕ) (ω : Ω) :
    D.dissip (uu Φ q h W k ω) = ENNReal.ofReal (ds q (zz Φ q h W k ω)) := dissip_gsq (gr_weakGrad q _)

theorem dissip_adH_le (q : Par ι) {u : D.H} {g : Fin 3 → D.L2} (hg : D.IsWeakGrad u.1 g) :
    D.dissip (adH q u) ≤ D.dissip u := by
  have h1 : D.IsWeakGrad (adH q u).1 (cut q.m u • fun i => mollL D q.n (g i)) :=
    weakGrad_smul (cut q.m u) (mollL_weakGrad q.n hg)
  rw [dissip_gsq h1, dissip_gsq hg]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Pi.smul_apply, norm_smul]
  have h2 := norm_mollL_le q.n (g i)
  rcases cut_cases q.m u with ⟨-, h3⟩ | ⟨-, h3⟩
  · rw [h3, norm_one, one_mul]; exact h2
  · rw [h3, norm_zero, zero_mul]; exact norm_nonneg _

theorem timeLInt_dissip (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (T : ℝ≥0) (ω : Ω) :
    timeLInt T (fun r => D.dissip (UU Φ q h W r ω))
      = ∑ k ∈ Finset.range (nst q T), ENNReal.ofReal (ds q (zz Φ q h W k ω)) * len q.τ k T :=
  timeLInt_step q.hτ (c := fun k => ENNReal.ofReal (ds q (zz Φ q h W k ω)))
    (fun r hr => by rw [UU_pos Φ q h hr, dissip_uu]) (le_nst q T)

theorem ae_pos_time {p : ℝ → Prop} (h : ∀ r, 0 < r → p r) : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), p r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using h r hr

/-- **The scheme as an approximate solution.** -/
noncomputable def scheme [Countable ι] [hP : IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι)
    (hq : Good D q) (h : D.H) : ApproxSol Φ h Ω where
  mΩ := mΩ
  P := P
  prob := hP
  ℱ := ℱ
  W := W
  brownian := hW
  F := q.F
  u := UU Φ q h W
  v := UU Φ q h W
  b := fun t ω => adH q (UU Φ q h W t ω)
  p := fun t ω x => pg D q (UU Φ q h W t ω, x)
  errEq := eEq Φ q h W
  errEn := eEn Φ q h W
  u_prog := UU_prog hW Φ q h
  v_prog := UU_prog hW Φ q h
  b_prog := fun s => (measurable_adH q).comp (UU_prog hW Φ q h s)
  p_meas := by
    have h1 : Measurable fun z : ℝ≥0 × Ω × E3 => UU Φ q h W z.1 z.2.1 :=
      (UU_meas hW Φ q h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (pg_meas q).comp (h1.prodMk (measurable_snd.comp measurable_snd))
  initial := ae_of_all _ fun ω => UU_zero Φ q h ω
  gradient := ae_of_all _ fun ω T => by
    rw [timeLInt_dissip]
    exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
  b_norm := ae_of_all _ fun ω => ae_pos_time fun r _ => norm_adH_le q _
  b_grad := ae_of_all _ fun ω => ae_pos_time fun r hr => by
    rw [UU_pos Φ q h (Real.toNNReal_pos.2 hr)]
    exact dissip_adH_le q (gr_weakGrad q _)
  pressure := ae_of_all _ fun ω => ae_pos_time fun r _ => isPressure_pr q _ (pg_ae q _)
  equation := fun φ hφ => ⟨elN W (aw Φ q h W fun _ => tf hφ.1) q.F q.τ,
    ito_w hW Φ hq h (lin_const (tf hφ.1)) (β := fun k u => D.pair (Φ.G u k) φ) fun j u => pair_tf hφ.1 _,
    ae_of_all _ fun ω T t ht => eEq_ge Φ q h hφ ht ω⟩
  energy := fun χ hχ => ⟨elN W (aw Φ q h W (wX hχ)) q.F q.τ,
    ito_w hW Φ hq h (lin_wX hχ) (β := fun k u => ∫ x, χ x * inner ℝ (u.1 x) ((Φ.G u k).1 x) ∂D.vol)
      fun j u => wX_int hχ u _,
    ae_of_all _ fun ω T => ⟨fun t ht => eEn_ge Φ q h hχ zero_le ht ω,
      ae_pos_time fun s _ t hst ht => eEn_ge Φ q h hχ hst ht ω⟩⟩

end NoFeller.Sch
