-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.TailWt
public import NoFeller.LawsLimit.WeakLim

@[expose] public section

/-!
# No mass escapes to infinity

The defect `Δ(S)`, the limit of `∫₀ˢ |u_n - u|²`, has mean zero by Gronwall's lemma.
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth NoFeller.Loeb
open scoped ENNReal NNReal Topology

section General

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- On a complete space a process with almost surely continuous paths has a version with continuous paths. -/
theorem exists_cont [P.IsComplete] {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ t, Measurable (Z t))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) : ∃ Z' : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => Z' t ω) ∧
      Measurable (Function.uncurry Z') ∧ ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω := by
  classical
  let G : Set Ω := {ω | Continuous fun t => Z t ω}
  have hG : MeasurableSet G := by
    have h1 : P Gᶜ = 0 := ae_iff.1 hc
    exact (Measure.IsComplete.out' _ h1).of_compl
  have hcont : ∀ ω, Continuous fun t => G.indicator (Z t) ω := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]; exact hω
    · simp only [indicator_of_notMem hω]; exact continuous_const
  refine ⟨fun t => G.indicator (Z t), hcont, ?_, ?_⟩
  · exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t => G.indicator (Z t)) hcont
      fun t => ((hZ t).indicator hG).stronglyMeasurable).measurable
  · filter_upwards [hc] with ω hω t
    exact indicator_of_mem (show ω ∈ G from hω) _

/-- Gronwall's lemma for the means of a nonnegative process with a centered perturbation. -/
theorem mean_gronwall [IsProbabilityMeasure P] {Δ N : ℝ≥0 → Ω → ℝ} (hΔc : ∀ ω, Continuous fun t => Δ t ω)
    (hΔm : Measurable (Function.uncurry Δ)) (hNc : ∀ ω, Continuous fun t => N t ω)
    (hNm : Measurable (Function.uncurry N)) {T : ℝ≥0} {Q : Ω → ℝ} (hQ : Integrable Q P)
    (hΔ0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ Δ t ω) (hΔQ : ∀ᵐ ω ∂P, ∀ t ≤ T, Δ t ω ≤ Q ω)
    (hN0 : ∀ t ≤ T, ∫ ω, N t ω ∂P = 0) {C : ℝ≥0} (hN2 : ∀ t ≤ T, ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P ≤ C) {ρ : Ω → ℝ}
    (hρ : Integrable ρ P) (hρ0 : ∀ᵐ ω ∂P, 0 ≤ ρ ω) {b : ℝ≥0}
    (hin : ∀ᵐ ω ∂P, ∀ S ≤ T, Δ S ω ≤ ρ ω + b * timeInt S (fun t => Δ t ω) + 4 * timeInt S fun t => N t ω) :
    ∫⁻ ω, ENNReal.ofReal (Δ T ω) ∂P ≤ ENNReal.ofReal (Real.exp (2 * ((b + 1 : ℝ≥0) : ℝ) * T))
      * (2 * ∫⁻ ω, ENNReal.ofReal (ρ ω) ∂P) := by
  set y : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (Δ t ω) ∂P with hy
  have hQ0 : ∀ᵐ ω ∂P, 0 ≤ Q ω := by
    filter_upwards [hΔ0, hΔQ] with ω h1 h2 using (h1 0 zero_le).trans (h2 0 zero_le)
  have hyK : ∀ t ≤ T, y t ≤ ∫⁻ ω, ENNReal.ofReal (Q ω) ∂P := fun t ht => by
    refine lintegral_mono_ae ?_
    filter_upwards [hΔQ] with ω h1 using ENNReal.ofReal_le_ofReal (h1 t ht)
  have hK : ∫⁻ ω, ENNReal.ofReal (Q ω) ∂P ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQ hQ0]; exact ENNReal.ofReal_ne_top
  have hΔmt : ∀ t, Measurable (Δ t) := fun t => hΔm.comp (measurable_const.prodMk measurable_id)
  have hNmt : ∀ t, Measurable (N t) := fun t => hNm.comp (measurable_const.prodMk measurable_id)
  have hstep : ∀ S ≤ T, y S ≤ (∫⁻ ω, ENNReal.ofReal (ρ ω) ∂P) + ((b + 1 : ℝ≥0) : ℝ≥0∞) * timeLInt S y := by
    intro S hS
    have iΔ : Integrable (Δ S) P := hQ.mono' (hΔmt S).aestronglyMeasurable (by
      filter_upwards [hΔ0, hΔQ] with ω h1 h2
      rw [Real.norm_of_nonneg (h1 S hS)]; exact h2 S hS)
    -- the time integral of the defect
    have mI : Measurable fun ω => timeInt S fun t => Δ t ω :=
      (measurable_timeInt (f := Δ) hΔm).comp (measurable_const.prodMk measurable_id)
    have I0 : ∀ᵐ ω ∂P, 0 ≤ timeInt S fun t => Δ t ω := by
      filter_upwards [hΔ0] with ω h1
      exact setIntegral_nonneg measurableSet_Icc fun r hr => h1 _ ((toNN_le hr).trans hS)
    have iI : Integrable (fun ω => timeInt S fun t => Δ t ω) P := by
      refine (hQ.const_mul (S : ℝ)).mono' mI.aestronglyMeasurable ?_
      filter_upwards [hΔ0, hΔQ, I0] with ω h1 h2 h3
      rw [Real.norm_of_nonneg h3]
      have h4 := timeInt_mono (t := S) (integrable_cont (hΔc ω) S) (g := fun _ => Q ω) (integrable_const _)
        fun r hr => h2 r (hr.trans hS)
      refine h4.trans (le_of_eq ?_)
      simp [timeInt]
    -- the time integral of the noise
    have mN : Measurable fun ω => timeInt S fun t => N t ω :=
      (measurable_timeInt (f := N) hNm).comp (measurable_const.prodMk measurable_id)
    have hprod : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) => N r.toNNReal ω)
        (P.prod (volume.restrict (Icc (0 : ℝ) S))) := by
      have hm1 : Measurable (Function.uncurry fun (ω : Ω) (r : ℝ) => N r.toNNReal ω) :=
        hNm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
      refine ⟨hm1.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hm1.enorm.aemeasurable]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc (g := fun _ => (1 + C : ℝ≥0∞)) fun r hr => ?_) ?_
      · calc ∫⁻ ω, ‖N r.toNNReal ω‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖N r.toNNReal ω‖ₑ ^ 2) ∂P :=
              lintegral_mono fun ω => enorm_le_one_add_sq _
          _ = 1 + ∫⁻ ω, ‖N r.toNNReal ω‖ₑ ^ 2 ∂P := by rw [lintegral_add_left measurable_const]; simp
          _ ≤ _ := by gcongr; exact hN2 _ ((toNN_le hr).trans hS)
      · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]; finiteness
    have iN : Integrable (fun ω => timeInt S fun t => N t ω) P := hprod.integral_prod_left
    have eN : ∫ ω, (timeInt S fun t => N t ω) ∂P = 0 := by
      have h1 := integral_integral_swap hprod
      refine h1.trans ?_
      refine (setIntegral_congr_fun measurableSet_Icc fun r hr => hN0 _ ((toNN_le hr).trans hS)).trans ?_
      simp
    -- means
    have iB : Integrable (fun ω => ρ ω + b * timeInt S fun t => Δ t ω) P := hρ.add (iI.const_mul _)
    have hmean : ∫ ω, Δ S ω ∂P ≤ ∫ ω, (ρ ω + b * timeInt S fun t => Δ t ω) ∂P := by
      have h1 : ∫ ω, Δ S ω ∂P ≤ ∫ ω, ((ρ ω + b * timeInt S fun t => Δ t ω) + 4 * timeInt S fun t => N t ω) ∂P := by
        refine integral_mono_ae iΔ (iB.add (iN.const_mul 4)) ?_
        filter_upwards [hin] with ω h1 using h1 S hS
      rwa [integral_add iB (iN.const_mul 4), integral_const_mul, eN, mul_zero, add_zero] at h1
    have hBnn : ∀ᵐ ω ∂P, 0 ≤ ρ ω + b * timeInt S fun t => Δ t ω := by
      filter_upwards [hρ0, I0] with ω h1 h2 using add_nonneg h1 (mul_nonneg b.coe_nonneg h2)
    have h2 := ENNReal.ofReal_le_ofReal hmean
    rw [ofReal_integral_eq_lintegral_ofReal iΔ (hΔ0.mono fun ω h => h S hS),
      ofReal_integral_eq_lintegral_ofReal iB hBnn] at h2
    refine h2.trans ?_
    have h3 : ∫⁻ ω, ENNReal.ofReal (ρ ω + b * timeInt S fun t => Δ t ω) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (ρ ω) + b * timeLInt S fun t => ENNReal.ofReal (Δ t ω)) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hρ0, I0, hΔ0] with ω h1 h2 h4
      rw [ENNReal.ofReal_add h1 (mul_nonneg b.coe_nonneg h2), ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      gcongr
      refine le_of_eq (ofReal_integral_eq_lintegral_ofReal (integrable_cont (hΔc ω) S) ?_)
      exact (ae_restrict_mem measurableSet_Icc).mono fun r hr => h4 _ ((toNN_le hr).trans hS)
    refine h3.trans ?_
    have m2 : Measurable fun ω => b * timeLInt S fun t => ENNReal.ofReal (Δ t ω) :=
      ((measurable_timeLInt_joint (f := fun t ω => ENNReal.ofReal (Δ t ω)) hΔm.ennreal_ofReal).comp
        (measurable_const.prodMk measurable_id)).const_mul _
    rw [lintegral_add_right _ m2, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    have h5 : ∫⁻ ω, (timeLInt S fun t => ENNReal.ofReal (Δ t ω)) ∂P = timeLInt S y := by
      unfold timeLInt
      rw [lintegral_lintegral_swap]
      exact ((hΔm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        measurable_fst)).ennreal_ofReal).aemeasurable
    rw [h5]
    gcongr
    exact le_self_add
  exact Evt.gronwall (by positivity) hK hyK hstep le_rfl

end General

variable {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {hn : ℕ → D.H} {Ωn : ℕ → Type}
  [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ}
  {Pn : ∀ n, Measure (Ωn n)} {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)}
  {ℱn : ∀ n, Filtration ℝ≥0 (mn n)} {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {F : ℕ → Set ι}
  {un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H} {pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ}

/-- One random bound for the velocities, with moments. -/
theorem ASeq.exists_max (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) (T : ℝ≥0) :
    ∃ Y : Om Ωn → ℝ≥0∞, Measurable Y ∧ (∫⁻ ω, Y ω ^ 4 ∂P < ⊤) ∧
      ∀ᵐ ω ∂P, ∀ M, Y ω < M → ∀ᶠ n in U, ∀ t ≤ T, ‖un n t (ω n)‖ₑ ≤ M := by
  obtain ⟨C, Y, hY⟩ := A.mom_u T
  refine ⟨fun ω => ulim U fun n => Y n (ω n), ?_, ?_, ?_⟩
  · exact (measurable_lim (P := P) (m := mn) (fun n => (hY n).1) (Eventually.of_forall fun ω => tendsto_ulim _)).mono
      (L.lsig_le fun _ => le_rfl) le_rfl
  · refine (L.fatou (X := fun n ω => Y n ω ^ 4) (fun n => (hY n).1.pow_const 4) (Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun n => (hY n).2.2)).trans_lt ENNReal.coe_lt_top
    exact ((ENNReal.continuous_pow 4).tendsto _).comp (tendsto_ulim _)
  · filter_upwards [L.ae_box (Eventually.of_forall fun n => (hY n).2.1)] with ω h1 M hM
    filter_upwards [h1, (tendsto_ulim (U := U) fun n => Y n (ω n)).eventually (gt_mem_nhds hM)] with n h2 h3 t ht
    exact (h2 t ht).trans (le_of_lt h3)

/-- One random bound for the fluxes, with a finite mean. -/
theorem ASeq.exists_flux (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) (T : ℝ≥0) :
    ∃ Z : Om Ωn → ℝ≥0∞, Measurable Z ∧ (∫⁻ ω, Z ω ∂P < ⊤) ∧
      ∀ᵐ ω ∂P, ∀ (χ : E3 → ℝ) (c : ℝ≥0), WD χ c → ∀ᶠ n in U,
        timeLInt T (fun r => ‖D.fluxOn₂ χ (un n r (ω n)) (bn n r (ω n)) (pn n r (ω n))‖ₑ) ≤ c * (Z ω + 1) := by
  obtain ⟨C, Y, hY⟩ := A.mom_u T
  obtain ⟨C', hC'⟩ := A.mom_g T
  obtain ⟨B, hB⟩ := fluxOn₂_le D
  set Z : ∀ n, Ωn n → ℝ≥0∞ := fun n ω => B * ((3 * T + 1) * (1 + Y n ω ^ 4
    + (timeLInt T fun r => D.dissip (un n r ω)) ^ 2)) with hZ
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    (((measurable_const.add ((hY n).1.pow_const 4)).add ((A.dissip_meas n T).pow_const 2)).const_mul _).const_mul _
  have hZe : ∀ n, ∫⁻ ω, Z n ω ∂Pn n ≤ B * ((3 * T + 1) * (1 + C + C')) := fun n => by
    have := A.prob n
    have m1 : Measurable fun ω => 1 + Y n ω ^ 4 := measurable_const.add ((hY n).1.pow_const 4)
    rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by finiteness), lintegral_add_left m1,
      lintegral_add_left measurable_const]
    gcongr
    · simp
    · exact (hY n).2.2
    · exact hC' n
  refine ⟨fun ω => ulim U fun n => Z n (ω n), ?_, ?_, ?_⟩
  · exact (measurable_lim (P := P) (m := mn) hZm (Eventually.of_forall fun ω => tendsto_ulim _)).mono
      (L.lsig_le fun _ => le_rfl) le_rfl
  · exact (L.fatou hZm (Eventually.of_forall fun ω => tendsto_ulim _) (Eventually.of_forall hZe)).trans_lt
      (by finiteness)
  · have hfin := L.ae_lt_top hZm (c := B * ((3 * T + 1) * (1 + C + C'))) (by finiteness) (Eventually.of_forall hZe)
    filter_upwards [L.ae_box (Eventually.of_forall fun n => (hY n).2.1), A.ae_raw L,
      L.ae_box (Eventually.of_forall A.press), hfin] with ω h1 h2 h3 ⟨M, h4⟩ χ c hχ
    have hlt : (ulim U fun n => Z n (ω n)) < (ulim U fun n => Z n (ω n)) + 1 := by
      have h5 : (ulim U fun n => Z n (ω n)) ≤ M := le_of_tendsto (tendsto_ulim _) h4
      exact ENNReal.lt_add_right (h5.trans_lt ENNReal.coe_lt_top).ne one_ne_zero
    obtain ⟨M', hM'⟩ := h2.bdd T
    filter_upwards [h1, h2.b_le, h3, hM', (tendsto_ulim (U := U) fun n => Z n (ω n)).eventually (gt_mem_nhds hlt)]
      with n n1 n2 n3 n4 n5
    refine le_trans ?_ (mul_le_mul_right (le_of_lt n5) _)
    set y := Y n (ω n)
    set d := timeLInt T fun r => D.dissip (un n r (ω n)) with hd
    have m1 : Measurable fun r => un n r (ω n) := h2.mun n
    have mq : Measurable fun r => q1 D (un n r (ω n)) := (measurable_q1 D).comp m1
    rcases eq_or_ne y ⊤ with hy | hy
    · have : Z n (ω n) = ⊤ ∨ B = 0 := by
        rcases eq_or_ne B 0 with hB0 | hB0
        · exact Or.inr hB0
        · left
          have e1 : Y n (ω n) = ⊤ := hy
          simp only [hZ, e1]
          have e2 : (B : ℝ≥0∞) ≠ 0 := by simpa using hB0
          simp [ENNReal.mul_top, e2]
      rcases this with h6 | h6
      · rcases eq_or_ne c 0 with hc | hc
        · -- a weight without derivatives
          rw [hc, ENNReal.coe_zero, zero_mul]
          refine (lintegral_mono_ae ?_).trans (le_of_eq (lintegral_zero (μ := volume.restrict (Icc (0 : ℝ) T))))
          filter_upwards [ae_fin m1 n4.2, ae_Icc_of_ae (p := fun r => ‖bn n r (ω n)‖ₑ ≤ ‖un n r (ω n)‖ₑ ∧
            D.dissip (bn n r (ω n)) ≤ D.dissip (un n r (ω n))) n2, ae_Icc_of_ae (p := fun r =>
            D.IsPressure₂ (un n r (ω n)) (bn n r (ω n)) (pn n r (ω n))) n3] with r r1 r2 r3
          have := hB hχ r2.1 r2.2 r1 r3
          rwa [hc, ENNReal.coe_zero, zero_mul] at this
        · rw [h6, ENNReal.mul_top (by simpa using hc)]; exact le_top
      · refine (lintegral_mono_ae ?_).trans (le_of_eq (lintegral_zero (μ := volume.restrict (Icc (0 : ℝ) T)))) |>.trans
          zero_le'
        filter_upwards [ae_fin m1 n4.2, ae_Icc_of_ae (p := fun r => ‖bn n r (ω n)‖ₑ ≤ ‖un n r (ω n)‖ₑ ∧
          D.dissip (bn n r (ω n)) ≤ D.dissip (un n r (ω n))) n2, ae_Icc_of_ae (p := fun r =>
          D.IsPressure₂ (un n r (ω n)) (bn n r (ω n)) (pn n r (ω n))) n3] with r r1 r2 r3
        have := hB hχ r2.1 r2.2 r1 r3
        rwa [h6, ENNReal.coe_zero, zero_mul, mul_zero] at this
    calc timeLInt T (fun r => ‖D.fluxOn₂ χ (un n r (ω n)) (bn n r (ω n)) (pn n r (ω n))‖ₑ)
        ≤ timeLInt T fun r => c * (B * (y ^ 2 + y * (q1 D (un n r (ω n)) + y ^ 2))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_fin m1 n4.2, ae_Icc_of_ae (p := fun r =>
            ‖bn n r (ω n)‖ₑ ≤ ‖un n r (ω n)‖ₑ ∧ D.dissip (bn n r (ω n)) ≤ D.dissip (un n r (ω n))) n2,
            ae_Icc_of_ae (p := fun r => D.IsPressure₂ (un n r (ω n)) (bn n r (ω n)) (pn n r (ω n))) n3]
            with r r0 r1 r2 r3
          have hr := n1 _ (toNN_le r0)
          refine (hB hχ r2.1 r2.2 r1 r3).trans ?_
          gcongr
      _ = c * (B * (y ^ 2 * T + y * ((timeLInt T fun r => q1 D (un n r (ω n))) + y ^ 2 * T))) := by
          rw [timeLInt_const_mul (by simp), timeLInt_const_mul (by simp), timeLInt_add_fun measurable_const,
            timeLInt_const, timeLInt_const_mul hy, timeLInt_add_fun mq, timeLInt_const]
      _ ≤ c * (B * (y ^ 2 * T + y * ((y ^ 2 * T + d) + y ^ 2 * T))) := by
          gcongr
          unfold q1
          rw [timeLInt_add_fun (m1.enorm.pow_const 2)]
          refine add_le_add ?_ le_rfl
          rw [← timeLInt_const]
          exact timeLInt_mono_fun fun r hr => pow_le_pow_left₀ zero_le' (n1 r hr) 2
      _ ≤ c * Z n (ω n) := by
          refine mul_le_mul_right (mul_le_mul_right ?_ _) _
          have p2 : y ^ 2 ≤ 1 + y ^ 4 := by
            rcases le_total y 1 with h | h
            · exact (pow_le_one₀ zero_le' h).trans le_self_add
            · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
          have p3 : y ^ 3 ≤ 1 + y ^ 4 := by
            rcases le_total y 1 with h | h
            · exact (pow_le_one₀ zero_le' h).trans le_self_add
            · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
          have p1 : y * d ≤ y ^ 2 + d ^ 2 := by
            rcases le_total y d with h | h
            · calc y * d ≤ d * d := by gcongr
                _ = d ^ 2 := (sq d).symm
                _ ≤ _ := le_add_self
            · calc y * d ≤ y * y := by gcongr
                _ = y ^ 2 := (sq y).symm
                _ ≤ _ := le_self_add
          calc y ^ 2 * T + y * ((y ^ 2 * T + d) + y ^ 2 * T) = y ^ 2 * T + 2 * (y ^ 3 * T) + y * d := by ring
            _ ≤ (1 + y ^ 4) * T + 2 * ((1 + y ^ 4) * T) + ((1 + y ^ 4) + d ^ 2) := by
                gcongr; exact p1.trans (by gcongr)
            _ ≤ ((1 + y ^ 4) * T + 2 * ((1 + y ^ 4) * T) + ((1 + y ^ 4) + d ^ 2)) + 3 * T * d ^ 2 := le_self_add
            _ = _ := by ring

end NoFeller.Lim
