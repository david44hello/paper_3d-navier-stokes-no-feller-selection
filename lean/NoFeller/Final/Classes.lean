-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Laws
public import NoFeller.LocalEvent

@[expose] public section

/-!
# Suitable solutions are stopped-energy solutions

So the class of stopped-energy solutions is not empty, and selections of both classes exist.
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

theorem timeLInt_le {s t : ℝ≥0} (h : s ≤ t) (f : ℝ≥0 → ℝ≥0∞) : timeLInt s f ≤ timeLInt t f :=
  lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast h))

theorem half_sq_add {x b : ℝ} (hb : 0 ≤ b) :
    2 * ENNReal.ofReal (x ^ 2 / 2 + b / 2) = ENNReal.ofReal (x ^ 2) + ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) hb, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The expected energy inequality at a random time, from the pathwise global energy inequality. -/
theorem Evt.EnergySol.mean_le {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {Φ : Diffusion D ι} {h : D.H} {u : ℝ≥0 → Ω → D.H} {N : ℝ≥0 → Ω → ℝ}
    (S : Evt.EnergySol Φ P ℱ h u N) (hd : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => D.dissip (u r ω)) < ⊤)
    {ρ : Ω → ℝ≥0} (hρ : Evt.IsOpt ℱ ρ) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) :
    ∫⁻ ω, (‖u (ρ ω) ω‖ₑ ^ 2 + 2 * timeLInt (ρ ω) fun r => D.dissip (u r ω)) ∂P
        ≤ ‖h‖ₑ ^ 2 + ∫⁻ ω, timeLInt (ρ ω) (fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ∂P ∧
      ∫⁻ ω, timeLInt (ρ ω) (fun r => ‖Φ.G (u r ω)‖ₑ ^ 2) ∂P < ⊤ := by
  obtain ⟨L, hL⟩ := Stp.normG_le Φ
  have hgm : Measurable (Function.uncurry fun (r : ℝ≥0) ω => ‖Φ.G (u r ω)‖ₑ ^ 2) :=
    (Stp.measurable_normG Φ).comp (Stp.prog_measurable S.prog)
  set a : Ω → ℝ≥0∞ := fun ω => timeLInt (ρ ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2 with ha
  set B : Ω → ℝ≥0∞ := fun ω => timeLInt T fun r => ‖Φ.G (u r ω)‖ₑ ^ 2 with hB
  have mB : Measurable B := Evt.measurable_timeLInt_at hgm measurable_const
  have ma : Measurable a := Evt.measurable_timeLInt_at hgm hρ.measurable
  have iB : ∫⁻ ω, B ω ∂P < ⊤ := (Evt.mean_G_le S hL le_rfl le_rfl).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (Evt.gConst_ne Φ L _ T).lt_top)
  have ab : ∀ ω, a ω ≤ B ω := fun ω => timeLInt_le (hT ω) _
  refine ⟨?_, (lintegral_mono ab).trans_lt iB⟩
  have fB : ∀ᵐ ω ∂P, B ω < ⊤ := ae_lt_top mB iB.ne
  set K : Ω → ℝ := fun ω => ‖h‖ ^ 2 / 2 + (B ω).toReal / 2 with hK
  have iK : Integrable K P :=
    (integrable_const _).add ((integrable_toReal_of_lintegral_ne_top mB.aemeasurable iB.ne).div_const 2)
  have low : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, -K ω ≤ N s ω := by
    filter_upwards [S.energy, fB] with ω h1 h2 s hs
    have h3 := h1 s
    have h4 : (timeLInt s fun r => ‖Φ.G (u r ω)‖ₑ ^ 2).toReal ≤ (B ω).toReal :=
      ENNReal.toReal_mono h2.ne (timeLInt_le (hs.trans (hT ω)) _)
    have h5 : 0 ≤ ‖u s ω‖ ^ 2 / 2 + (timeLInt s fun r => D.dissip (u r ω)).toReal := by positivity
    simp only [hK]; linarith
  have F := Evt.fatou_opt S.mart S.zero hρ hT iK low
  have K2 : 2 * ∫⁻ ω, ENNReal.ofReal (K ω) ∂P = ‖h‖ₑ ^ 2 + ∫⁻ ω, B ω ∂P := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    have h1 : ∀ᵐ ω ∂P, 2 * ENNReal.ofReal (K ω) = ‖h‖ₑ ^ 2 + B ω := by
      filter_upwards [fB] with ω h2
      rw [hK, half_sq_add ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2.ne, Evt.enorm_sq]
    rw [lintegral_congr_ae h1, lintegral_add_left measurable_const]
    simp
  have key : ∀ᵐ ω ∂P, (‖u (ρ ω) ω‖ₑ ^ 2 + 2 * timeLInt (ρ ω) fun r => D.dissip (u r ω)) + B ω
      ≤ 2 * ENNReal.ofReal (N (ρ ω) ω + K ω) + a ω := by
    filter_upwards [S.energy, fB, hd] with ω h1 h2 h3
    have h4 := h1 (ρ ω)
    have fa : a ω < ⊤ := (ab ω).trans_lt h2
    have e1 : (‖u (ρ ω) ω‖ₑ ^ 2 + 2 * timeLInt (ρ ω) fun r => D.dissip (u r ω)) + B ω
        = ENNReal.ofReal (‖u (ρ ω) ω‖ ^ 2 + 2 * (timeLInt (ρ ω) fun r => D.dissip (u r ω)).toReal
            + (B ω).toReal) := by
      rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal h2.ne, ENNReal.ofReal_toReal (h3 _).ne,
        ← Evt.enorm_sq, ENNReal.ofReal_ofNat]
    have h5 : 0 ≤ N (ρ ω) ω + K ω := by
      have h6 : 0 ≤ ‖u (ρ ω) ω‖ ^ 2 / 2 + (timeLInt (ρ ω) fun r => D.dissip (u r ω)).toReal := by positivity
      have h7 : (a ω).toReal ≤ (B ω).toReal := ENNReal.toReal_mono h2.ne (ab ω)
      have h8 : (a ω).toReal = (timeLInt (ρ ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2).toReal := rfl
      simp only [hK]; linarith
    have e2 : 2 * ENNReal.ofReal (N (ρ ω) ω + K ω) + a ω
        = ENNReal.ofReal (2 * (N (ρ ω) ω + K ω) + (a ω).toReal) := by
      rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal fa.ne, ENNReal.ofReal_ofNat]
    rw [e1, e2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : (a ω).toReal = (timeLInt (ρ ω) fun r => ‖Φ.G (u r ω)‖ₑ ^ 2).toReal := rfl
    simp only [hK]; linarith
  have h9 := lintegral_mono_ae key
  rw [lintegral_add_right _ mB, lintegral_add_right _ ma, lintegral_const_mul' _ _ (by simp)] at h9
  refine ENNReal.le_of_add_le_add_right iB.ne (h9.trans ?_)
  calc 2 * ∫⁻ ω, ENNReal.ofReal (N (ρ ω) ω + K ω) ∂P + ∫⁻ ω, a ω ∂P
      ≤ 2 * ∫⁻ ω, ENNReal.ofReal (K ω) ∂P + ∫⁻ ω, a ω ∂P := by gcongr
    _ = _ := by rw [K2]; ring

/-- **Class (a) is contained in class (b):** every suitable solution is a stopped-energy solution. -/
theorem MartSol.IsSuitable.isStopped {Φ : Diffusion D ι} {h : D.H} {Ω : Type} {X : MartSol Φ h Ω}
    (hX : X.IsSuitable) : X.toWeakSol.IsStopped := by
  letI := X.mΩ
  haveI := X.prob
  obtain ⟨pr, _, _, hχ⟩ := hX
  obtain ⟨N₁, I₁, hN₁⟩ := hχ _ (Or.inr rfl)
  have SE : Evt.EnergySol Φ X.P X.ℱ h X.u N₁ := by
    refine ⟨X.progressive, I₁.localMart, I₁.zero, X.weakCont, ?_⟩
    filter_upwards [X.weakCont, X.gradient, X.initial, I₁.zero, hN₁] with ω a1 a2 a3 a4 a5 t
    have h1 := Evt.energy_path Φ a1 a2 (a5.1 t)
    rw [a3, a4, sub_zero] at h1
    exact h1
  rintro τ hτ ⟨T, hT⟩
  refine SE.mean_le X.gradient (fun t => ?_) hT
  have := hτ.measurableSet_lt t
  simpa only [WithTop.coe_lt_coe] using this

/-- Selections of suitable solutions exist. -/
theorem exists_selection [Countable ι] (Φ : Diffusion D ι) (s : ℝ) :
    Nonempty (Selection Φ s fun Y => Y.InSuitable) := by
  choose Ω X hX using fun h : D.Hs s => suitable_exists Φ h.1
  exact ⟨⟨Ω, fun h => (X h).toWeakSol, fun h => ⟨X h, rfl, hX h⟩⟩⟩

/-- Selections of stopped-energy solutions exist. -/
theorem exists_selection_stopped [Countable ι] (Φ : Diffusion D ι) (s : ℝ) :
    Nonempty (Selection Φ s fun Y => Y.IsStopped) := by
  choose Ω X hX using fun h : D.Hs s => suitable_exists Φ h.1
  exact ⟨⟨Ω, fun h => (X h).toWeakSol, fun h => (hX h).isStopped⟩⟩

end NoFeller
