-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.MakeDev
import Mathlib

@[expose] public section

/-!
# The centered estimate for one path
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom} {lam : ℝ} {Q : Profile lam} {ρ : ℝ} {ι : Type}

/-- From the mass near the center to the statement on the domain. -/
theorem mass_dom {F : CutFamily Q D ρ} {Φ : Diffusion D ι} {b : ℝ} {ε : ℝ≥0} {h : D.H} {a κ Λ B T : ℝ} {u M : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ}
    {N : ℕ → ℝ≥0 → ℝ} {hρ' : ρ < 1 / 8} {hb : b ∈ Icc (0 : ℝ) 1} {uL mL : ℝ → E3 → E3} {gL : ℝ → Fin 3 → E3 → E3} {pL pV : ℝ → E3 → ℝ}
    {Dm : ℝ → Fin 3 → E3 → E3} (R : Raw F Φ b ε h a κ Λ B T u M p N hρ' hb uL mL gL pL pV Dm) {t : ℝ≥0} (h1 : ε ≤ t) (h2 : (t : ℝ) ≤ T) {r X : ℝ}
    (hX : 0 ≤ X) (hsmall : mss r (fun x => uL t x - Vc F b t x) ≤ ENNReal.ofReal X) (hbig : 1 / 32 < r → Raw.bW F B ≤ X) :
    ∫ x in Metric.ball (0 : E3) r, ‖(u (t - ε) - F.VH b t).1 x‖ ^ 2 ∂D.vol ≤ X := by
  have htI : (t : ℝ) ∈ Icc (ε : ℝ) T := ⟨by exact_mod_cast h1, h2⟩
  have hW : u (t - ε) - F.VH b t = Raw.WD F b ε u t := by
    rw [Raw.WD, VH'_eq F (Ioo_subset_Ioc_self (R.time htI))]
    rfl
  rw [hW]
  refine real_le_of_lint (fun x => by positivity) hX ?_
  have e1 : ∀ x, ENNReal.ofReal (‖(Raw.WD F b ε u t).1 x‖ ^ 2) = ‖(Raw.WD F b ε u t).1 x‖ₑ ^ 2 := fun x => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e1]
  by_cases hr : r ≤ 1 / 4
  · refine le_trans (le_of_eq ?_) hsmall
    rw [lintegral_ball_dom (by linarith)]
    refine setLIntegral_congr_fun_ae measurableSet_ball ?_
    filter_upwards [R.w_ae htI] with x hx hb'
    rw [hx, onB_in _ (Metric.ball_subset_ball hr hb')]
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lint_dom_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((R.w_sq htI).trans (hbig (by linarith [not_le.1 hr])))

/-- **The centered estimate for one path.** -/
theorem path_bound (h0 : 0 < lam) (h8 : lam < 1 / 8) (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (F : CutFamily Q D ρ) {a κ : ℝ} (ha : lam < a)
    (ha' : a < 2 * lam) (hκ : 0 < κ) (hκ' : 1 / 2 + 2 * a + κ < 1) {g : D.H} (hg : D.Centered g) [Countable ι] (Φ : Diffusion D ι) :
    ∃ Λ > (0 : ℝ), ∀ B : ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ R ≥ (1 : ℝ), ∃ C : ℝ,
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ (ε : ℝ≥0) (hε : 0 < ε), ∀ T : ℝ, T ≤ T₀ → (ε : ℝ) ≤ T →
        ∀ (u M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℕ → ℝ≥0 → ℝ),
          NearPath F Φ b ε (F.VH b ε + D.mollH ε hε g) a κ Λ B T u M p N →
          ∀ t : ℝ≥0, ε ≤ t → (t : ℝ) ≤ T →
            ∫ x in Metric.ball (0 : E3) (R * √t), ‖(u (t - ε) - F.VH b t).1 x‖ ^ 2 ∂D.vol
              ≤ C * (t : ℝ) ^ (1 / 2 + 2 * a) := by
  have ha0 : 0 < a := h0.trans ha
  have hd : 1 / 2 < 1 / 2 + 2 * a := by linarith
  have hd1 : 1 / 2 + 2 * a < 1 := by linarith
  have hdd : 1 / 2 + 2 * a < 1 / 2 + 4 * lam := by linarith
  have hFC := C_nonneg F
  obtain ⟨CV, hCV, hV⟩ := V_ball F
  obtain ⟨K₀, hK₀, hmoll⟩ := moll_ball g hg
  refine ⟨2 * (4 * K₀ + 5) + CV, by positivity, fun B => ?_⟩
  obtain ⟨Ct, hCt, htop⟩ := top_const (ι := ι) F B
  have hbW : 0 ≤ Raw.bW F B := by
    rw [Raw.bW]
    positivity
  have haW : 0 ≤ Raw.aW F B := by
    rw [Raw.aW]
    positivity
  set C₂ : ℝ := 2 * F.C + Ct with hC₂
  set B₁ : ℝ := Raw.bW F B + Raw.aW F B with hB₁
  obtain ⟨T₁, hT₁, hboot⟩ := boot (C₂ := C₂) (B₁ := B₁) hd hd1 hdd hκ hK₀.le fun C₁ => smallMass h0 hρ F ha0 ha hd1 hdd hκ C₁
  refine ⟨min T₁ (1 / 256), by positivity, (min_le_right _ _).trans (by norm_num), fun R₁ hR₁ => ?_⟩
  set c : ℝ := Dev.cst (1 / 2 + 2 * a) C₂ K₀ (4 * K₀ + 5) B₁ with hc
  have hc0 : 0 ≤ c := by
    rw [hc, Dev.cst]
    positivity
  refine ⟨c * R₁ ^ (2 * (1 / 2 + 2 * a)), fun b hb ε hε T hT hεT u M p N hN t h1 h2 => ?_⟩
  have hT2 : T ≤ 1 / 256 := hT.trans (min_le_right _ _)
  have hT16 : √T ≤ 1 / 16 := by
    rw [show (1 / 16 : ℝ) = √(1 / 256) by rw [show (1 / 256 : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT2
  obtain ⟨uL, mL, gL, pL, pV, Dm, R⟩ := exists_raw F Φ hρ' hb hN hε hεT (by linarith)
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  set P := R.dev h0 h8 ha0.le hκ hT16 (C₂ := C₂) (K₀ := K₀) (K := 4 * K₀ + 5) (B₁ := B₁) (CV := CV) (Ct := Ct) (by linarith) (by linarith) (by linarith) (by linarith)
    (htop h0 h8 Φ R) (fun r hr hr4 => R.w_init hε' rfl hmoll (by linarith) hr hr4) hCV.le (hV b hb) le_rfl with hP
  have hyp := hboot _ ⟨b, hb, rfl⟩ ε T P (hT.trans (min_le_left _ _))
  have htI : (t : ℝ) ∈ Icc (ε : ℝ) T := ⟨by exact_mod_cast h1, h2⟩
  have ht0 : (0 : ℝ) < t := hε'.trans_le htI.1
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  have hR0 : 0 < R₁ := one_pos.trans_le hR₁
  have hm := P.mass_of (by linarith) le_rfl hyp htI (R := R₁ * √t) (le_mul_of_one_le_left hst.le hR₁)
  have e1 : c * (R₁ * √t) ^ (2 * (1 / 2 + 2 * a)) = c * R₁ ^ (2 * (1 / 2 + 2 * a)) * (t : ℝ) ^ (1 / 2 + 2 * a) := by
    rw [Real.mul_rpow hR0.le hst.le, Real.rpow_mul hst.le 2, Real.rpow_two, Real.sq_sqrt ht0.le, mul_assoc]
  rw [← e1]
  refine mass_dom R h1 h2 (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _)) hm fun hr => ?_
  have h3 := P.big_radius (R := R₁ * √t) (by linarith) hr
  exact le_trans (by linarith) h3

end NoFeller.Pth
