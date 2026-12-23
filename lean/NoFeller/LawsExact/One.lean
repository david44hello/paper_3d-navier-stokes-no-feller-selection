-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Moment
public import NoFeller.LawsExact.Weighted
public import NoFeller.LawsExact.PathLimit

@[expose] public section

/-!
# One suitable solution as an approximate solution without error
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

/-! ### The two forms of the energy inequality -/

theorem fluxOn₂_self (χ : E3 → ℝ) (v : D.H) (p : E3 → ℝ) : D.fluxOn₂ χ v v p = D.fluxOn χ v p := by
  unfold Dom.fluxOn₂ Dom.fluxOn
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem energyIneq₂_of {Φ : Diffusion D ι} {χ : E3 → ℝ} {u : ℝ≥0 → D.H} {p : ℝ≥0 → E3 → ℝ} {N : ℝ≥0 → ℝ} {s t : ℝ≥0}
    (h : EnergyIneq Φ χ u p N s t) : EnergyIneq₂ Φ univ χ u u u p N 0 s t := by
  unfold EnergyIneq₂
  unfold EnergyIneq at h
  simp only [indicator_univ, fluxOn₂_self]
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h)]

theorem oneF_eq (Φ : Diffusion D ι) (k : ι) (v : D.H) :
    ∫ x, (1 : ℝ) * inner ℝ (v.1 x) ((Φ.G v k).1 x) ∂D.vol = oneF Φ k v := by
  simp only [one_mul]
  exact (L2.inner_def (𝕜 := ℝ) v.1 (Φ.G v k).1).symm

/-- The statement of `ener_four` for a given constant. -/
def EnerBound (Φ : Diffusion D ι) (A : ℝ) (T C : ℝ≥0) : Prop := ∀ (Ω : Type)
    (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 mΩ)
    (W : ι → ℝ≥0 → Ω → ℝ) (h : D.H) (u : ℝ≥0 → Ω → D.H) (N : ℝ≥0 → Ω → ℝ), ‖h‖ ≤ A →
    EnergySol Φ P ℱ h u N → IsItoIntegral ℱ P W (fun k r ω => oneF Φ k (u r ω)) N →
    ∫⁻ ω, supTo (ener Φ h u N) (fun _ => T) ω ^ 4 ∂P ≤ C

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {Φ : Diffusion D ι} {h : D.H} {u : ℝ≥0 → Ω → D.H} {N : ℝ≥0 → Ω → ℝ}

/-- The measurable majorant of the energy on `[0, T]`. -/
theorem exists_major [Countable ι] [IsProbabilityMeasure P] {A : ℝ} {T C : ℝ≥0} (hC : EnerBound Φ A T C) (hA : ‖h‖ ≤ A)
    (S : EnergySol Φ P ℱ h u N) (I : IsItoIntegral ℱ P W (fun k r ω => oneF Φ k (u r ω)) N)
    (hg : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => D.dissip (u r ω)) < ⊤) :
    ∃ Z : Ω → ℝ≥0∞, Measurable Z ∧ (∀ᵐ ω ∂P, (∀ t ≤ T, ‖u t ω‖ₑ ^ 2 ≤ 2 * Z ω) ∧
      timeLInt T (fun r => D.dissip (u r ω)) ≤ Z ω) ∧ ∫⁻ ω, Z ω ^ 4 ∂P ≤ C := by
  have hm : AEMeasurable (supTo (ener Φ h u N) fun _ => T) P := ener_aemeas S (isOpt_const T) (T := T) fun _ => le_rfl
  obtain ⟨Y, -, hYe⟩ := exists_adapted S.mart
  refine ⟨hm.mk _, hm.measurable_mk, ?_, ?_⟩
  · filter_upwards [hm.ae_eq_mk, S.path hYe, S.energy, hg] with ω h1 ⟨h2, _, _, h3⟩ h4 h5
    rw [← h1]
    constructor
    · intro t ht
      have h6 : 2 * ENNReal.ofReal (ener Φ h u N t ω) = ENNReal.ofReal (2 * ener Φ h u N t ω) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
      calc ‖u t ω‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal (ener Φ h u N t ω) := by
            rw [enorm_sq, h6]
            exact ENNReal.ofReal_le_ofReal (by linarith [h3 t])
        _ ≤ _ := by gcongr; exact le_supTo (ρ := fun _ => T) h2 ht
    · rw [← ENNReal.ofReal_toReal (h5 T).ne]
      refine (ENNReal.ofReal_le_ofReal ?_).trans (le_supTo (ρ := fun _ => T) h2 le_rfl)
      have h7 := h4 T
      unfold ener
      linarith [show 0 ≤ ‖u T ω‖ ^ 2 / 2 by positivity]
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hC Ω mΩ P inferInstance ℱ W h u N hA S I)
    filter_upwards [hm.ae_eq_mk] with ω h1
    rw [h1]

/-- The path has eighth moments. -/
theorem path4_of_major [IsProbabilityMeasure P] (hu : IsProgressive ℱ u)
    (hw : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ))
    (h : ∀ T : ℝ≥0, ∃ (Z : Ω → ℝ≥0∞) (C : ℝ≥0), (∀ᵐ ω ∂P, ∀ t ≤ T, ‖u t ω‖ₑ ^ 2 ≤ 2 * Z ω) ∧ ∫⁻ ω, Z ω ^ 4 ∂P ≤ C) :
    Path4 ℱ P u where
  prog := hu
  weak := hw
  eight := by
    intro T
    obtain ⟨Z, C, h1, h2⟩ := h T
    have hm : Measurable fun p : ℝ × Ω => ‖u p.1.toNNReal p.2‖ₑ ^ 8 :=
      ((prog_measurable hu).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm.pow_const 8
    rw [lintegral_tP T hm]
    have hc : (T : ℝ≥0∞) * 16 ≠ ⊤ := by finiteness
    calc ∫⁻ ω, (∫⁻ r in Icc (0 : ℝ) T, ‖u r.toNNReal ω‖ₑ ^ 8) ∂P ≤ ∫⁻ ω, T * 16 * Z ω ^ 4 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [h1] with ω h3
          calc ∫⁻ r in Icc (0 : ℝ) T, ‖u r.toNNReal ω‖ₑ ^ 8 ≤ ∫⁻ _ in Icc (0 : ℝ) T, 16 * Z ω ^ 4 := by
                refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
                calc ‖u r.toNNReal ω‖ₑ ^ 8 = (‖u r.toNNReal ω‖ₑ ^ 2) ^ 4 := by rw [← pow_mul]
                  _ ≤ (2 * Z ω) ^ 4 := by gcongr; exact h3 _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
                  _ = _ := by rw [mul_pow]; norm_num
            _ = _ := by
                rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]; ring
      _ = T * 16 * ∫⁻ ω, Z ω ^ 4 ∂P := lintegral_const_mul' _ _ hc
      _ ≤ T * 16 * C := by gcongr
      _ < ⊤ := by finiteness

/-- **The energy inequality for bounded weights.** -/
theorem energy_bdd [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (hu : Path4 ℱ P u)
    (hg : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => D.dissip (u r ω)) < ⊤) {p : ℝ≥0 → Ω → E3 → ℝ}
    (hpm : Measurable fun z : ℝ≥0 × Ω × E3 => p z.1 z.2.1 z.2.2)
    (hp : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal ω) (p r.toNNReal ω))
    (hE : ∀ χ, D.IsWeight χ → ∃ N : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W (fun k r ω => wF Φ χ k (u r ω)) N ∧
      ∀ᵐ ω ∂P, (∀ t, EnergyIneq Φ χ (fun r => u r ω) (fun r => p r ω) (fun r => N r ω) 0 t) ∧
        ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ≥ s.toNNReal,
          EnergyIneq Φ χ (fun r => u r ω) (fun r => p r ω) (fun r => N r ω) s.toNNReal t)
    {χ : E3 → ℝ} (hχ : D.IsBddWeight χ) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W (fun k r ω => wF Φ χ k (u r ω)) N ∧
      ∀ᵐ ω ∂P, (∀ t, EnergyIneq Φ χ (fun r => u r ω) (fun r => p r ω) (fun r => N r ω) 0 t) ∧
        ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ≥ s.toNNReal,
          EnergyIneq Φ χ (fun r => u r ω) (fun r => p r ω) (fun r => N r ω) s.toNNReal t := by
  by_cases hD : D = .space
  · subst hD
    obtain ⟨χs, C, hc⟩ := exists_cutSeq hχ
    choose Nj hNj hEj using fun j => hE (χs j) (hc.weight j)
    obtain ⟨c, hF⟩ := exists_fconv Φ hc.smooth.continuous hc.val (fun j => (hc.smooths j).continuous) hc.vals hc.val_lim
    obtain ⟨φ, N, hφ, hN, hl⟩ := ito_limit hW hu hF hNj
    have hc' := hc.comp hφ
    refine ⟨N, hN, ?_⟩
    filter_upwards [hl, hu.weak, hg, hp, ae_all_iff.2 hEj] with ω h1 h2 h3 h4 h5
    have hpm' : Measurable fun z : ℝ≥0 × E3 => p z.1 ω z.2 :=
      hpm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    refine ⟨fun t => energyIneq_lim Φ h2 h3 hpm' h4 hc' h1 fun j => (h5 (φ j)).1 t, ?_⟩
    filter_upwards [ae_all_iff.2 fun j => (h5 j).2] with s hs t ht
    exact energyIneq_lim Φ h2 h3 hpm' h4 hc' h1 fun j => hs (φ j) t ht
  · exact hE χ (Or.inl ⟨⟨hχ.smooth, fun h => absurd h hD, hχ.periodic⟩, hχ.nonneg⟩)

/-- **One suitable solution.** -/
theorem suitable_one [Countable ι] (Φ : Diffusion D ι) {A : ℝ} {C : ℝ≥0 → ℝ≥0} (hC : ∀ T, EnerBound Φ A T (C T))
    {h : D.H} (hA : ‖h‖ ≤ A) {Ω : Type} (X : MartSol Φ h Ω) (hX : X.IsSuitable) :
    ∃ Y : ApproxSol Φ h Ω, (Y.mΩ = X.mΩ ∧ Y.u = X.u ∧ ∀ S, MeasurableSet[X.mΩ] S → Y.P S = X.P S) ∧
      Y.F = univ ∧ Y.v = Y.u ∧ Y.b = Y.u ∧ (∀ φ T ω, Y.errEq φ T ω = 0) ∧ (∀ χ T ω, Y.errEn χ T ω = 0) ∧
      ∀ T : ℝ≥0, ∃ Z : Ω → ℝ≥0∞, Measurable[Y.mΩ] Z ∧ (∀ᵐ ω ∂Y.P, (∀ t ≤ T, ‖Y.u t ω‖ₑ ^ 2 ≤ 2 * Z ω) ∧
        timeLInt T (fun r => D.dissip (Y.u r ω)) ≤ Z ω) ∧ ∫⁻ ω, Z ω ^ 4 ∂Y.P ≤ C T := by
  revert hX
  obtain ⟨⟨mΩ, P, prob, ℱ, u, hprog, hweak, hinit, hgrad, -⟩, W, hbr, hint⟩ := X
  rintro ⟨p, hpm, hpp, hen⟩
  simp only at hint hpp hen ⊢
  -- the global inequality
  obtain ⟨N, I, hN⟩ := hen (fun _ => 1) (Or.inr rfl)
  have I' : IsItoIntegral ℱ P W (fun k r ω => oneF Φ k (u r ω)) N := by
    simpa only [oneF_eq] using I
  have S : EnergySol Φ P ℱ h u N := by
    refine ⟨hprog, I'.localMart, I'.zero, hweak, ?_⟩
    filter_upwards [hN, hweak, hgrad, hinit, I'.zero] with ω h1 h2 h3 h4 h5 t
    have h6 := energy_path Φ h2 h3 (h1.1 t)
    simp only [h4, h5, sub_zero] at h6
    exact h6
  have hmaj := fun T => exists_major (hC T) hA S I' hgrad
  have hu4 : Path4 ℱ P u := path4_of_major hprog hweak fun T => by
    obtain ⟨Z, -, h1, h2⟩ := hmaj T
    exact ⟨Z, C T, by filter_upwards [h1] with ω h using h.1, h2⟩
  refine ⟨{ mΩ := mΩ, P := P, prob := prob, ℱ := ℱ, W := W, brownian := hbr, F := univ, u := u, v := u, b := u, p := p,
            errEq := fun _ _ _ => 0, errEn := fun _ _ _ => 0, u_prog := hprog, v_prog := hprog, b_prog := hprog,
            p_meas := hpm, initial := hinit, gradient := hgrad,
            b_norm := ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl,
            b_grad := ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl,
            pressure := ?_, equation := ?_, energy := ?_ },
    ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hmaj⟩
  · filter_upwards [hpp] with ω h1
    filter_upwards [h1] with r h2 using ⟨h2.mem, h2.equation, h2.mean⟩
  · intro φ hφ
    obtain ⟨M, h1, h2⟩ := hint φ hφ
    refine ⟨M, by simpa only [indicator_univ] using h1, ?_⟩
    filter_upwards [h2] with ω h3 T t _
    have h4 : D.pair (u t ω) φ - (D.pair h φ + timeInt t (fun r => D.drift₂ (u r ω) (u r ω) φ) + M t ω) = 0 :=
      sub_eq_zero.2 (h3 t)
    rw [h4]
    simp
  · intro χ hχ
    obtain ⟨M, h1, h2⟩ := energy_bdd hbr hu4 hgrad hpm hpp hen hχ
    refine ⟨M, by simp only [indicator_univ]; exact h1, ?_⟩
    filter_upwards [h2] with ω h3 T
    refine ⟨fun t _ => energyIneq₂_of (h3.1 t), ?_⟩
    filter_upwards [h3.2] with s hs t ht _ using energyIneq₂_of (hs t ht)

end NoFeller.Exa
