-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.DevEnergy
import Mathlib

@[expose] public section

/-!
# The deviation of a path in `H`, and its bounds in time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-- The pairing with a test is continuous along a weakly continuous path. -/
theorem weak_pair {X : Type*} [TopologicalSpace X] {u : X → D.H} (h : ∀ v : D.H, Continuous fun t => (inner ℝ (u t) v : ℝ)) {φ : E3 → E3} (hφ : D.IsTest φ) :
    Continuous fun t => D.pair (u t) φ := by
  have := completeSpace_H D
  have : D.sol.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  refine (h (D.sol.orthogonalProjectionOnto (tL hφ))).congr fun t => ?_
  rw [pair_eq_inner hφ]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u t) _

/-- `‖U(s)‖₄²` is measurable along a measurable curve. -/
theorem x4_curve {U : ℝ → D.H} (hU : Measurable U) : Measurable fun r : ℝ => x4 D (U r).1 := by
  obtain ⟨v, -, h1, -, h2, -⟩ := exists_versions hU
  have h3 : (fun r : ℝ => x4 D (U r).1) = fun r => x4 D (v r) := funext fun r => (x4_congr (h2 r)).symm
  rw [h3]
  exact (Measurable.lintegral_prod_right' (ν := D.vol) (h1.enorm.pow_const 4)).pow_const _

/-- The time integral of `‖U‖₄²` on short intervals. -/
theorem x4_short (D : Dom) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ → D.H), Measurable U → ∀ ε t : ℝ, 0 < ε → ε ≤ t → t ≤ 1 →
    (∀ s ∈ Ioo ε t, ‖U s‖ ^ 2 ≤ B) → ∫⁻ s in Ioo ε t, D.dissip (U s) ≤ ENNReal.ofReal A →
      ∫⁻ s in Ioo ε t, x4 D (U s).1 ≤ ENNReal.ofReal (C * t ^ (1 / 4 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := x4_time D
  refine ⟨c * B ^ (1 / 4 : ℝ) * (A + B) ^ (3 / 4 : ℝ), by positivity, fun U hU ε t hε hεt ht h1 h2 => ?_⟩
  refine (h U hU ε t A B hεt hA hB h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : 0 ≤ t - ε := by linarith
  have h4 : (A + B * (t - ε)) ^ (3 / 4 : ℝ) ≤ (A + B) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  have h5 : (t - ε) ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h3 (by linarith) (by norm_num)
  gcongr

variable {lam : ℝ} {Q : Profile lam} {ρ : ℝ} {ι : Type}

/-- All fields that belong to one path. -/
structure Raw (F : CutFamily Q D ρ) (Φ : Diffusion D ι) (b : ℝ) (ε : ℝ≥0) (h : D.H) (a κ Λ B T : ℝ) (u M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ)
    (N : ℕ → ℝ≥0 → ℝ) (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (uL mL : ℝ → E3 → E3) (gL : ℝ → Fin 3 → E3 → E3) (pL pV : ℝ → E3 → ℝ)
    (Dm : ℝ → Fin 3 → E3 → E3) : Prop where
  path : NearPath F Φ b ε h a κ Λ B T u M p N
  pd : PathD D h u M p
  near : Near D u M p ε uL mL gL pL
  sol : ∀ t : ℝ≥0, SolP ε (ε + t) uL mL gL pL
  bg : BgP (F.V b) pV Dm
  mpV : Measurable (Function.uncurry pV)
  mDm : ∀ j, Measurable fun q : ℝ × E3 => Dm q.1 j q.2
  link : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 1)), (∀ j, Dm s j =ᵐ[volume] onB (1 / 4) (F.defect b s j)) ∧
        pV s =ᵐ[volume] onB (1 / 4) (pressD D (tenT F hρ' hb s))
  ε_pos : 0 < ε
  ε_le : (ε : ℝ) ≤ T
  T_lt : T < 1

/-- Every path has such fields. -/
theorem exists_raw (F : CutFamily Q D ρ) (Φ : Diffusion D ι) {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) (hN : NearPath F Φ b ε h a κ Λ B T u M p N) (hε : 0 < ε) (hεT : (ε : ℝ) ≤ T) (hT : T < 1) :
    ∃ (uL mL : ℝ → E3 → E3) (gL : ℝ → Fin 3 → E3 → E3) (pL pV : ℝ → E3 → ℝ) (Dm : ℝ → Fin 3 → E3 → E3),
      Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm := by
  have P : PathD D h u M p := ⟨hN.weakCont, hN.gradient_all, hN.p_meas, hN.pressure, hN.M_cont, hN.equation⟩
  obtain ⟨uL, mL, gL, pL, h1, h2⟩ := P.near hN.initial hN.M_zero ε
  obtain ⟨pV, Dm, h3, h4, h5, h6⟩ := exists_bgp F hρ' hb
  exact ⟨uL, mL, gL, pL, pV, Dm, hN, P, h1, h2, h3, h4, h5, h6, hε, hεT, hT⟩

namespace Raw

variable {F : CutFamily Q D ρ} {Φ : Diffusion D ι} {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ}
    {Dm : ℝ → Fin 3 → E3 → E3} (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm)

include R in
theorem time {s : ℝ} (hs : s ∈ Icc (ε : ℝ) T) : s ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (NNReal.coe_pos.2 R.ε_pos) hs.1, hs.2.trans_lt R.T_lt⟩

/-- The end time, as a time of the path. -/
theorem end_eq (_ : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm) {t : ℝ} (ht : (ε : ℝ) ≤ t) : (ε : ℝ) + ((t - ε).toNNReal : ℝ) = t := by
  rw [Real.coe_toNNReal _ (by linarith)]
  ring

include R in
theorem solT {t : ℝ} (ht : (ε : ℝ) ≤ t) : SolP ε t uL mL gL pL := by
  have := R.sol (t - ε).toNNReal
  rwa [R.end_eq ht] at this

variable (F b ε u) in
/-- The deviation in `H`. -/
noncomputable def WD (s : ℝ) : D.H := u (s - ε).toNNReal - VH' F b s

variable (ε u) in
/-- The solution in absolute time. -/
def UD (s : ℝ) : D.H := u (s - ε).toNNReal

include R in
theorem UD_meas : Measurable (UD ε u) := R.pd.u_meas.comp (measurable_real_toNNReal.comp (measurable_id.sub_const _))

include R in
theorem WD_meas : Measurable (WD F b ε u) := R.UD_meas.sub (VH'_meas F hb)

include R in
theorem u_sq {s : ℝ} (hs : s ∈ Icc (ε : ℝ) T) : ‖UD ε u s‖ ^ 2 ≤ |B| := by
  refine (R.path.bounded _ ?_).trans (le_abs_self _)
  refine Real.toNNReal_le_iff_le_coe.2 ?_
  have := ε.2
  have := hs.2.trans R.T_lt.le
  push_cast
  linarith [ε.2, NNReal.coe_nonneg ε]

theorem V_sq (F : CutFamily Q D ρ) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ‖VH' F b s‖ ^ 2 ≤ (‖F.ψ‖ + F.C) ^ 2 := by
  rw [VH'_eq F (Ioo_subset_Ioc_self hs)]
  exact pow_le_pow_left₀ (norm_nonneg _) (VH_norm_le F hb (Ioo_subset_Ioc_self hs)) 2

/-- The bound for the energy of the deviation. -/
noncomputable def bW (F : CutFamily Q D ρ) (B : ℝ) : ℝ := 2 * |B| + 2 * (‖F.ψ‖ + F.C) ^ 2

/-- The bound for the dissipation of the deviation. -/
noncomputable def aW (F : CutFamily Q D ρ) (B : ℝ) : ℝ := 2 * |B| + 12 * F.C ^ 2

include R in
theorem w_sq {s : ℝ} (hs : s ∈ Icc (ε : ℝ) T) : ‖WD F b ε u s‖ ^ 2 ≤ bW F B := by
  have h1 := R.u_sq hs
  have h2 := V_sq F hb (R.time hs)
  have h3 := norm_sub_le (UD ε u s) (VH' F b s)
  have h4 : ‖WD F b ε u s‖ ^ 2 ≤ (‖UD ε u s‖ + ‖VH' F b s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [bW]
  nlinarith [sq_nonneg (‖UD ε u s‖ - ‖VH' F b s‖)]

include R in
theorem u_dis : ∫⁻ s in Ioo (ε : ℝ) T, D.dissip (UD ε u s) ≤ ENNReal.ofReal |B| := by
  have h1 := R.path.gradient
  have mD : Measurable fun r : ℝ => D.dissip (u r.toNNReal) := (measurable_dissip D).comp R.pd.U_meas
  have h2 := lint_shift ε (1 : ℝ) mD
  have h3 : ∫⁻ s in Ioo (ε : ℝ) T, D.dissip (UD ε u s) ≤ ∫⁻ s in Icc (ε : ℝ) (ε + 1), D.dissip (u (s - ε).toNNReal) := by
    refine lintegral_mono_set fun s hs => ⟨hs.1.le, ?_⟩
    linarith [hs.2, R.T_lt, NNReal.coe_nonneg ε]
  refine h3.trans (h2.le.trans (h1.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))))

theorem V_dis (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {ε T : ℝ} (hε : 0 ≤ ε) (hεT : ε ≤ T) (hT : T ≤ 1) :
    ∫⁻ s in Ioo ε T, D.dissip (VH' F b s) ≤ ENNReal.ofReal (6 * F.C ^ 2) := by
  have hC := C_nonneg F
  calc ∫⁻ s in Ioo ε T, D.dissip (VH' F b s) ≤ ∫⁻ s in Ioo ε T, ENNReal.ofReal (3 * F.C ^ 2 * s ^ ((1 / 2 : ℝ) - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hε.trans_lt hs.1, hs.2.le.trans hT⟩
        rw [VH'_eq F hs']
        exact dissip_VH F hρ' hb hs'
    _ ≤ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (3 * F.C ^ 2 * s ^ ((1 / 2 : ℝ) - 1)) := lintegral_mono_set (Ioo_subset_Ioo_left hε)
    _ ≤ _ := (half_time (hε.trans hεT) hT (3 * F.C ^ 2) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith))

include R in
theorem w_dis : ∫⁻ s in Ioo (ε : ℝ) T, D.dissip (WD F b ε u s) ≤ ENNReal.ofReal (aW F B) := by
  have h1 := R.u_dis
  have h2 := V_dis F hρ' hb (NNReal.coe_nonneg ε) R.ε_le R.T_lt.le
  have mU : Measurable fun s => 2 * D.dissip (UD ε u s) := ((measurable_dissip D).comp R.UD_meas).const_mul 2
  calc ∫⁻ s in Ioo (ε : ℝ) T, D.dissip (WD F b ε u s) ≤ ∫⁻ s in Ioo (ε : ℝ) T, (2 * D.dissip (UD ε u s) + 2 * D.dissip (VH' F b s)) :=
        lintegral_mono fun s => dissip_sub_le _ _
    _ = 2 * (∫⁻ s in Ioo (ε : ℝ) T, D.dissip (UD ε u s)) + 2 * ∫⁻ s in Ioo (ε : ℝ) T, D.dissip (VH' F b s) := by
        rw [lintegral_add_left mU, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * ENNReal.ofReal |B| + 2 * ENNReal.ofReal (6 * F.C ^ 2) := add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity), aW]
        congr 1
        ring

/-- The fields of the deviation belong to the deviation in `H`. -/
theorem Vc_ae (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) (hb : b ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : Vc F b s =ᵐ[volume] onB (1 / 4) (VH' F b s).1 := by
  have hs' := Ioo_subset_Ioc_self hs
  have h1 : onB (1 / 4) (Vc F b s) = Vc F b s := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : E3) (1 / 4)
    · exact onB_in _ hx
    · rw [onB_out _ hx, Vc_eq F b hs']
      refine (V_zero F hb hs' ?_).symm
      rw [mem_ball_zero_iff, not_lt] at hx
      linarith
  rw [VH'_eq F hs', ← h1]
  exact onB_ae (D := D) (VH_Vc F hb hs').symm

include R in
theorem w_ae {s : ℝ} (hs : s ∈ Icc (ε : ℝ) T) : (fun x => uL s x - Vc F b s x) =ᵐ[volume] onB (1 / 4) (WD F b ε u s).1 := by
  have h3 : (WD F b ε u s).1 =ᵐ[D.vol] fun x => (UD ε u s).1 x - (VH' F b s).1 x := Lp.coeFn_sub (UD ε u s).1 (VH' F b s).1
  filter_upwards [R.near.u_ae s, Vc_ae F hρ' hb (R.time hs), onB_ae (D := D) h3] with x h1 h2 h4
  rw [h1, h2, h4]
  by_cases hx : x ∈ Metric.ball (0 : E3) (1 / 4)
  · rw [onB_in _ hx, onB_in _ hx, onB_in _ hx]
    rfl
  · rw [onB_out _ hx, onB_out _ hx, onB_out _ hx, sub_zero]

end Raw

end NoFeller.Pth
