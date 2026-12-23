-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalEvent.Events

@[expose] public section

/-!
# The stochastic part of the local estimate
-/

namespace NoFeller

open MeasureTheory Set Filter Evt
open scoped ENNReal NNReal Topology

section path

variable {D : Dom} {ι : Type}

/-- The properties of almost every path. -/
structure AePath (Φ : Diffusion D ι) (h : D.H) {J : Set ℕ} (e : J → D.H) (τ : J → testSpace D)
    (ψ : ℕ → testSpace D) (u : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℕ → ℝ≥0 → ℝ) : Prop where
  drive : DrivePath h e τ ψ u
  initial : u 0 = h
  gradient : ∀ T, timeLInt T (fun r => D.dissip (u r)) < ⊤
  pressure : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal)
  N_zero : ∀ k, N k 0 = 0
  N_cont : ∀ k, Continuous (N k)
  energy : ∀ k t, EnergyIneq Φ (D.cutAt k) u p (N k) 0 t
  zero : Evt.drive h e τ u 0 = 0

/-- A path outside the bad events has the properties `NearPath`. -/
theorem AePath.near {lam : ℝ} {Q : Profile lam} {ρ : ℝ} (F : CutFamily Q D ρ) {Φ : Diffusion D ι} {h : D.H}
    {J : Set ℕ} {e : J → D.H} {τ : J → testSpace D} {ψ : ℕ → testSpace D} {u : ℝ≥0 → D.H}
    {p : ℝ≥0 → E3 → ℝ} {N : ℕ → ℝ≥0 → ℝ} (S : AePath Φ h e τ ψ u p N) (he : Orthonormal ℝ e)
    (hd : ∀ φ, D.IsSolTest φ → ∃ R : ℕ, ∀ δ > 0, ∃ n, Near D R δ φ (ψ n).1)
    (hpm : Measurable (Function.uncurry p)) {b a κ Λ R CB T q : ℝ} {ε : ℝ≥0} {L : ℝ≥0}
    (hq : q = 1 / 2 + 2 * a + κ) (hq1 : q < 1) (hR0 : 0 < R) (hT1 : T ≤ 1)
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2)
    (hCB : CB = 2 * ‖Φ.G 0‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R) (n3 : CB * T ^ (1 - q) ≤ 1)
    (g0 : ∀ t ≤ (1 : ℝ≥0), ‖u t‖ ^ 2 / 2 + (timeLInt t fun r => D.dissip (u r)).toReal ≤ R)
    (g1 : ¬ ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ T ∧ (t : ℝ) ^ q < ‖Evt.drive h e τ u t‖ ^ 2)
    (g2 : ¬ ((∀ r ≤ (1 : ℝ≥0), ‖Φ.G (u r)‖ₑ ^ 2 ≤ ENNReal.ofReal CB) ∧ ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
        (t : ℝ) ≤ rad k ^ 2 ∧ (∀ s ≤ t, D.energyOn (D.cutAt k) (u s) ≤ Λ * rad k) ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |N k t|))
    (g3 : ¬ ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (t : ℝ) ≤ rad k ^ 2 ∧ (ε + t : ℝ) ≤ 1 ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |F.crossNoise b ε (Evt.drive h e τ u) k t|) :
    NearPath F Φ b ε h a κ Λ (2 * R) T u (Evt.drive h e τ u) p N := by
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  have hub : ∀ t ≤ (1 : ℝ≥0), ‖u t‖ ^ 2 / 2 ≤ R := fun t ht =>
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (g0 t ht)
  have hG : ∀ r ≤ (1 : ℝ≥0), ‖Φ.G (u r)‖ₑ ^ 2 ≤ ENNReal.ofReal CB := by
    intro r hr
    refine (normG_le_ener hL (hub r hr)).trans (le_of_eq ?_)
    rw [hCB, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ← enorm_sq,
      ENNReal.ofReal_pow L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simp
  have hTn : ∀ t : ℝ≥0, (t : ℝ) ≤ T → t ≤ 1 := fun t ht => by exact_mod_cast ht.trans hT1
  refine ⟨S.initial, S.drive.weak, fun t ht => by linarith [hub t ht], ?_, S.gradient, hpm, S.pressure, S.zero, S.drive.weakCont he,
    fun φ hφ t => ?_, S.N_zero, S.N_cont, S.energy, fun t ht => ?_, fun t ht => ?_, fun k t ht ht2 hs => ?_,
    fun k t ht ht2 hεt => ?_⟩
  · rw [← ENNReal.ofReal_toReal (S.gradient 1).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := g0 1 le_rfl
    have h2 : 0 ≤ ‖u 1‖ ^ 2 / 2 := by positivity
    linarith
  · have h1 := S.drive.equation he hd hφ t
    simp only [h1, Stp.noise]
    ring
  · rw [← hq]
    rcases eq_or_ne t 0 with rfl | h1
    · rw [S.zero, norm_zero, zero_pow two_ne_zero]
      exact Real.rpow_nonneg (by simp) _
    · exact not_lt.1 fun h2 => g1 ⟨t, pos_iff_ne_zero.2 h1, ht, h2⟩
  · rw [← hq]
    rcases eq_or_ne t 0 with rfl | h1
    · simp [timeLInt]
    · have ht0 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 h1
      calc timeLInt t (fun r => ‖Φ.G (u r)‖ₑ ^ 2) ≤ ∫⁻ _ in Icc (0 : ℝ) t, ENNReal.ofReal CB :=
            setLIntegral_mono' measurableSet_Icc fun r hr =>
              hG _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans (hTn t ht))
        _ = ENNReal.ofReal (CB * t) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hCB0]
        _ ≤ ENNReal.ofReal ((t : ℝ) ^ q) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 : (t : ℝ) = (t : ℝ) ^ (1 - q) * (t : ℝ) ^ q := by
              rw [← Real.rpow_add ht0]; simp
            have h3 : (t : ℝ) ^ (1 - q) ≤ T ^ (1 - q) :=
              Real.rpow_le_rpow ht0.le ht (by linarith)
            have h4 : 0 ≤ (t : ℝ) ^ q := Real.rpow_nonneg ht0.le _
            calc CB * t = CB * (t : ℝ) ^ (1 - q) * (t : ℝ) ^ q := by rw [mul_assoc, ← h2]
              _ ≤ CB * T ^ (1 - q) * (t : ℝ) ^ q := by gcongr
              _ ≤ 1 * (t : ℝ) ^ q := by gcongr
              _ = _ := one_mul _
  · exact not_lt.1 fun h1 => g2 ⟨hG, k, t, ht, ht2, hs, h1⟩
  · exact not_lt.1 fun h1 => g3 ⟨k, t, ht, ht2, hεt, h1⟩

theorem sum_le_left {x y s z : ℝ} (hy : 0 ≤ y * s) (hz : 0 ≤ z) : x * z * s ≤ (x * s + y * s) * z := by
  have h1 : 0 ≤ y * s * z := mul_nonneg hy hz
  calc x * z * s = x * s * z := by ring
    _ ≤ x * s * z + y * s * z := le_add_of_nonneg_right h1
    _ = _ := by ring

theorem sum_le_right {x y s z : ℝ} (hx : 0 ≤ x * s) (hz : 0 ≤ z) : y * z * s ≤ (x * s + y * s) * z := by
  rw [add_comm]; exact sum_le_left hx hz

/-- The good event at a time `T` that is small in terms of the constants. -/
theorem good_event {lam : ℝ} {Q : Profile lam} {ρ : ℝ} (F : CutFamily Q D ρ) (hρ' : ρ < 1 / 8) {a κ q : ℝ}
    (ha0 : 0 < a) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hp : 0 < 1 - 8 * a - 4 * κ) (hq : q = 1 / 2 + 2 * a + κ)
    (hq0 : 0 < q) (hq1 : q < 1) [Countable ι] (Φ : Diffusion D ι) {L : ℝ≥0}
    (hL : ∀ v : D.H, ‖Φ.G v‖ₑ ^ 2 ≤ 2 * ‖Φ.G 0‖ₑ ^ 2 + 2 * (L : ℝ≥0∞) ^ 2 * ‖v‖ₑ ^ 2) {η : ℝ} (hη : 0 < η)
    {A Λ CG E R CB s₁ c₁ c₂ T : ℝ} (hCG0 : 0 ≤ CG) (hCGe : ENNReal.ofReal CG = gConst Φ L A 1) (hE0 : 0 ≤ E)
    (hEe : ENNReal.ofReal E = eConst Φ L A 1) (hR : R = A ^ 2 / 2 + 4 * E / η + 1) (hR0 : 0 < R)
    (hCB : CB = 2 * ‖Φ.G 0‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R) (hCB0 : 0 ≤ CB) (hs₁0 : 0 < s₁)
    (hs₁ : s₁ = (1 - (1 / 2 : ℝ) ^ (1 - 8 * a - 4 * κ))⁻¹)
    (hc₁ : c₁ = (2 * |Λ| + 1) * (CB + 1) * s₁ + vConst F * CG * s₁)
    (hc₂ : c₂ = CG * 2 ^ q * (1 - (1 / 2 : ℝ) ^ (1 - q))⁻¹) (hT : 0 < T) (hT1 : T ≤ 1)
    (n1 : c₁ * T ^ κ ≤ η / 4) (n2 : c₂ * T ^ (1 - q) ≤ η / 4) (n3 : CB * T ^ (1 - q) ≤ 1) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) {ε : ℝ≥0} (hε : 0 < ε) {h : D.H} (hA : ‖h‖ ≤ A) {Ω : Type}
    (X : MartSol Φ h Ω) (hX : X.IsSuitable) :
    ∃ S : Set Ω, MeasurableSet[X.mΩ] S ∧ X.P S ≤ ENNReal.ofReal η ∧ ∀ ω ∉ S,
      ∃ (M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℕ → ℝ≥0 → ℝ),
        NearPath F Φ b ε h a κ Λ (2 * R) T (fun t => X.u t ω) M p N := by
  letI := X.mΩ
  haveI := X.prob
  obtain ⟨pr, hpm, hpr, hχ⟩ := hX
  obtain ⟨N₁, I₁, hN₁⟩ := hχ _ (Or.inr rfl)
  choose N IN hN using fun k => hχ _ (cutAt_weight D k)
  -- the global energy and the driving path
  have SE : EnergySol Φ X.P X.ℱ h X.u N₁ := by
    refine ⟨X.progressive, I₁.localMart, I₁.zero, X.weakCont, ?_⟩
    filter_upwards [X.weakCont, X.gradient, X.initial, I₁.zero, hN₁] with ω a1 a2 a3 a4 a5 t
    have h1 := energy_path Φ a1 a2 (a5.1 t)
    rw [a3, a4, sub_zero] at h1
    exact h1
  have SN : NoiseSol Φ X.P X.ℱ h X.u := by
    refine ⟨X.progressive, X.weakCont, X.initial, fun φ hφ => Stp.exists_mart X.toWeakSol hφ, fun T' => ?_⟩
    exact (mean_G_le SE hL hA le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (gConst_ne Φ L A T').lt_top)
  have hmass : ∀ t ≤ (1 : ℝ≥0), mass Φ X.P X.u 0 t ≤ t * ENNReal.ofReal CG := by
    intro t ht
    rw [mass_zero_eq, hCGe]
    exact mean_G_le SE hL hA ht
  obtain ⟨J, e, τ, ψ, he, hτ, hψ, hd⟩ := exists_frame D
  -- the bad events
  have hh : ‖h‖ ^ 2 / 2 ≤ R := by
    have h1 : ‖h‖ ^ 2 ≤ A ^ 2 := by gcongr
    have h2 : 0 ≤ 4 * E / η := by positivity
    rw [hR]; linarith
  have e0 := energy_prob SE hL hA 1 hh hR0
  have e1 := event_drive SN he hτ hψ hCG0 hmass hq0.le hq1 hT hT1
  have e2 := event_noise IN hCB0 Λ hT hT1 hκ hκ1 hp
  rw [← hs₁] at e2
  have e3 := event_cross F hρ' hb SN he hτ hψ hCG0 hmass hε hT hT1 hκ hκ1 hp
  rw [← hs₁] at e3
  set E0 := {ω | ¬ ∀ t ≤ (1 : ℝ≥0), ‖X.u t ω‖ ^ 2 / 2 + (timeLInt t fun r => D.dissip (X.u r ω)).toReal ≤ R}
  set E1 := {ω | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ T ∧ (t : ℝ) ^ q < ‖drive h e τ (fun r => X.u r ω) t‖ ^ 2}
  set E2 := {ω | (∀ r ≤ (1 : ℝ≥0), ‖Φ.G (X.u r ω)‖ₑ ^ 2 ≤ ENNReal.ofReal CB) ∧ ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
        (t : ℝ) ≤ rad k ^ 2 ∧ (∀ s ≤ t, D.energyOn (D.cutAt k) (X.u s ω) ≤ Λ * rad k) ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ) < |N k t ω|}
  set E3 := {ω | ∃ k, ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (t : ℝ) ≤ rad k ^ 2 ∧ (ε + t : ℝ) ≤ 1 ∧
        rad k ^ (2 * (1 / 2 + 2 * a) + κ)
          < |F.crossNoise b ε (drive h e τ fun r => X.u r ω) k t|}
  have hTκ : 0 < T ^ κ := Real.rpow_pos_of_pos hT _
  have hv0 := vConst_nonneg F
  have p0 : X.P E0 ≤ ENNReal.ofReal (η / 4) := by
    refine e0.trans ?_
    rw [← hEe, ← ENNReal.ofReal_div_of_pos hR0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hR0, hR]
    have h1 : η / 4 * (4 * E / η) = E := by field_simp
    nlinarith [sq_nonneg A]
  have p1 : X.P E1 ≤ ENNReal.ofReal (η / 4) := by
    refine e1.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) n2))
    rw [hc₂]; ring
  have p2 : X.P E2 ≤ ENNReal.ofReal (η / 4) := e2.trans (ENNReal.ofReal_le_ofReal (le_trans
    (sum_le_left (by positivity) hTκ.le) (hc₁ ▸ n1)))
  have p3 : X.P E3 ≤ ENNReal.ofReal (η / 4) := e3.trans (ENNReal.ofReal_le_ofReal (le_trans
    (sum_le_right (by positivity) hTκ.le) (hc₁ ▸ n1)))
  -- the almost sure properties
  set E4 := {ω | ¬ AePath Φ h e τ ψ (fun r => X.u r ω) (fun r => pr r ω) fun k t => N k t ω}
  have p4 : X.P E4 = 0 := by
    have good : ∀ᵐ ω ∂X.P, AePath Φ h e τ ψ (fun r => X.u r ω) (fun r => pr r ω) fun k t => N k t ω := by
      filter_upwards [ae_drivePath SN he hτ hψ, X.initial, X.gradient, hpr,
        ae_all_iff.2 fun k => (IN k).zero, ae_all_iff.2 fun k => (IN k).localMart.1,
        ae_all_iff.2 hN, drive_zero (e := e) (τ := τ) X.initial] with ω a1 a2 a3 a4 a5 a6 a7 a8
      exact ⟨a1, a2, a3, a4, a5, a6, fun k t => (a7 k).1 t, a8⟩
    exact good
  refine ⟨toMeasurable X.P (E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4), measurableSet_toMeasurable _ _, ?_, fun ω hω => ?_⟩
  · rw [measure_toMeasurable]
    have hη4 : (0 : ℝ) ≤ η / 4 := by positivity
    calc X.P (E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4) ≤ X.P E0 + X.P E1 + X.P E2 + X.P E3 + X.P E4 := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)
          + ENNReal.ofReal (η / 4) + 0 := by gcongr; exact p4.le
      _ = ENNReal.ofReal η := by
          rw [add_zero, ← ENNReal.ofReal_add hη4 hη4, ← ENNReal.ofReal_add (by positivity) hη4,
            ← ENNReal.ofReal_add (by positivity) hη4]
          congr 1; ring
  -- a good path
  have hω' : ω ∉ E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 := fun h1 => hω (subset_toMeasurable _ _ h1)
  simp only [mem_union, not_or] at hω'
  obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩ := hω'
  exact ⟨_, _, _, (not_not.1 g4).near F he hd
    (hpm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) hq hq1 hR0 hT1 hL hCB n3
    (not_not.1 g0) g1 g2 g3⟩

end path

/-- **The good event.** For data of bounded energy, outside an event of small probability every path of a
suitable solution has the properties `NearPath`, up to a time `T` and with an energy bound `B` that do
not depend on `b`, `ε`, the datum or the solution. -/
theorem near_path_event {lam : ℝ} (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (F : CutFamily Q D ρ) {a κ : ℝ} (ha : lam < a)
    (ha' : a < 2 * lam) (hκ : 0 < κ) (hκ' : 8 * a + 4 * κ < 1)
    {ι : Type} [Countable ι] (Φ : Diffusion D ι) {η : ℝ} (hη : 0 < η) (A Λ : ℝ) :
    ∃ B : ℝ, ∀ T₀ : ℝ, 0 < T₀ → ∃ T : ℝ, 0 < T ∧ T ≤ T₀ ∧
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ≥0, 0 < ε → ∀ h : D.H, ‖h‖ ≤ A →
        ∀ (Ω : Type) (X : MartSol Φ h Ω), X.IsSuitable →
          ∃ S : Set Ω, MeasurableSet[X.mΩ] S ∧ X.P S ≤ ENNReal.ofReal η ∧ ∀ ω ∉ S,
            ∃ (M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℕ → ℝ≥0 → ℝ),
              NearPath F Φ b ε h a κ Λ B T (fun t => X.u t ω) M p N := by
  obtain ⟨L, hL⟩ := Stp.normG_le Φ
  -- the exponents
  set q : ℝ := 1 / 2 + 2 * a + κ with hq
  have ha0 : 0 < a := h0.trans ha
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; linarith
  have hp : 0 < 1 - 8 * a - 4 * κ := by linarith
  have hκ1 : κ ≤ 1 := by linarith
  -- the constants
  set CG : ℝ := (gConst Φ L A 1).toReal with hCG
  have hCG0 : 0 ≤ CG := ENNReal.toReal_nonneg
  have hCGe : ENNReal.ofReal CG = gConst Φ L A 1 := ENNReal.ofReal_toReal (gConst_ne Φ L A 1)
  set E : ℝ := (eConst Φ L A 1).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hEe : ENNReal.ofReal E = eConst Φ L A 1 := ENNReal.ofReal_toReal (eConst_lt Φ L A 1).ne
  set R : ℝ := A ^ 2 / 2 + 4 * E / η + 1 with hR
  have hR0 : 0 < R := by positivity
  set CB : ℝ := 2 * ‖Φ.G 0‖ ^ 2 + 4 * (L : ℝ) ^ 2 * R with hCB
  have hCB0 : 0 ≤ CB := by positivity
  set s₁ : ℝ := (1 - (1 / 2 : ℝ) ^ (1 - 8 * a - 4 * κ))⁻¹ with hs₁
  have hs₁0 : 0 < s₁ := inv_pos.2 (sub_pos.2 (half_rpow_lt hp))
  set c₁ : ℝ := (2 * |Λ| + 1) * (CB + 1) * s₁ + vConst F * CG * s₁ with hc₁
  set c₂ : ℝ := CG * 2 ^ q * (1 - (1 / 2 : ℝ) ^ (1 - q))⁻¹ with hc₂
  refine ⟨2 * R, fun T₀ hT₀ => ?_⟩
  obtain ⟨T, hT, hTT, hT1, n1, n2, n3⟩ := exists_small_time (c₁ := c₁) (c₂ := c₂) (c₃ := CB) hκ
    (show 0 < 1 - q by linarith) (show 0 < η / 4 by positivity) hT₀
  refine ⟨T, hT, hTT, fun b hb ε hε h hA Ω X hX => ?_⟩
  exact good_event F hρ' ha0 hκ hκ1 hp hq hq0 hq1 Φ hL hη hCG0 hCGe hE0 hEe hR hR0 hCB hCB0 hs₁0 hs₁ hc₁ hc₂
    hT hT1 n1 n2 n3 hb hε hA X hX

end NoFeller
