-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.FinalBound

@[expose] public section

/-!
# Section 6: expectations, absorption and Markov's inequality
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {b : ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → Ω → D.H} {ε S : ℝ≥0}

/-- The expected weighted integral of a density with bounded expectation. -/
theorem expect_weighted_le [SFinite P] (hu : Measurable (Function.uncurry u)) {G : D.H → ℝ≥0∞}
    (hG : Measurable G) {K d : ℝ} (hGK : ∀ r ≤ S, ∫⁻ ω, G (u r ω) ∂P ≤ ENNReal.ofReal K) :
    Measurable (fun ω => ∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-d)) * G (u (q - ε).toNNReal ω)) ∧
    ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-d)) * G (u (q - ε).toNNReal ω)) ∂P
      ≤ ∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-d)) * ENNReal.ofReal K := by
  have hw : Measurable fun q : ℝ => ENNReal.ofReal (q ^ (-d)) := by fun_prop
  have hj : Measurable fun p : ℝ × Ω => ENNReal.ofReal (p.1 ^ (-d)) * G (u (p.1 - ε).toNNReal p.2) := by
    refine (hw.comp measurable_fst).mul (hG.comp ?_)
    exact Measurable.comp (g := Function.uncurry u) (f := fun p : ℝ × Ω => ((p.1 - ε).toNNReal, p.2)) hu
      ((measurable_real_toNNReal.comp (measurable_fst.sub_const _)).prodMk measurable_snd)
  refine ⟨hj.lintegral_prod_left', ?_⟩
  rw [lintegral_lintegral_swap (f := fun ω (q : ℝ) => ENNReal.ofReal (q ^ (-d)) * G (u (q - ε).toNNReal ω))
    (hj.comp measurable_swap).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioo fun q hq => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hGK _ (Real.toNNReal_le_iff_le_coe.2 (by linarith [hq.2]))) _

/-- The expected right side of the weighted energy inequality. -/
theorem expect_right [IsProbabilityMeasure P] (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀)
    (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {a c C T₀ K : ℝ} {N : ℕ}
    (hLB : BlockBound F f a c N C T₀ b) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hT₀ : (ε : ℝ) + S ≤ T₀) (hu : Measurable (Function.uncurry u)) {G : D.H → ℝ≥0∞} (hG : Measurable G)
    (hGK : ∀ r ≤ S, ∫⁻ ω, G (u r ω) ∂P ≤ ENNReal.ofReal K)
    (hnm : ∀ φ, D.IsSolTest φ → Measurable fun p : ℝ≥0 × Ω =>
      noise (F.VH b ε + g) (fun r => u r p.2) φ p.1)
    (hn2 : ∀ φ, D.IsSolTest φ → ∀ s, ∫⁻ ω, ‖noise (F.VH b ε + g) (fun r => u r ω) φ s‖ₑ ^ 2 ∂P
      ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ∫⁻ ω, timeLInt s (fun r => G (u r ω)) ∂P)
    (hweak : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ))
    (hinit : ∀ᵐ ω ∂P, u 0 ω = F.VH b ε + g) {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hτS : ∀ ω, τ ω ≤ S)
    (hA : ∀ ω, ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q) ≤ 1) :
    ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a)))
        * (G (u (q - ε).toNNReal ω) + 2 * pot F f b q (wpath F g b ε u ω q) + 2 * res2 F f b q)) ∂P
      ≤ 2 * (ENNReal.ofReal c
          * ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q)) ∂P)
        + ((∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * ENNReal.ofReal K)
          + 2 * (∑' k, meanErr F f a C K b ε (ε + S) k)
          + 2 * (∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * res2 F f b q)) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hS0 : (0 : ℝ) ≤ S := S.2
  have ht0 : (0 : ℝ) < ε + S := by linarith
  set nz : (E3 → E3) → ℝ≥0 → Ω → ℝ := fun φ r ω => noise (F.VH b ε + g) (fun r => u r ω) φ r with hnz
  set A : Ω → ℝ≥0∞ := fun ω => ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q) with hAdef
  set g1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ q in Ioo (ε : ℝ) (ε + S),
    ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * G (u (q - ε).toNNReal ω) with hg1
  set R3 : ℝ≥0∞ := ∫⁻ q in Ioo (ε : ℝ) (ε + S),
    ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * res2 F f b q with hR3
  set nb : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ q in Ioo (ε : ℝ) (tk (ε + S) k),
    ∑' n, ENNReal.ofReal (wgt n) * ‖nuk nz D ε (ε + S) k n ω q‖ₑ ^ 2 with hnb
  set er : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (C * tk (ε + S) k ^ (-(1 / 2 + 2 * a)))
    * ((∫⁻ q in Ioo (ε : ℝ) (tk (ε + S) k), res2 F f b q)
      + ENNReal.ofReal (tk (ε + S) k)⁻¹ * nb k ω) with her
  have hAm : Measurable A := energy_meas F hb hε hS hu hτ hτS a
  obtain ⟨hg1m, hg1E⟩ := expect_weighted_le (P := P) (ε := ε) (S := S) (d := 1 / 2 + 2 * a) hu hG hGK
  have hnbm : ∀ k, Measurable (nb k) := fun k =>
    (nuk_sum_measurable ht0 hnm k).lintegral_prod_left'
  have herm : ∀ k, Measurable (er k) := fun k =>
    (((hnbm k).const_mul _).const_add _).const_mul _
  have h1 : ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a)))
        * (G (u (q - ε).toNNReal ω) + 2 * pot F f b q (wpath F g b ε u ω q) + 2 * res2 F f b q)) ∂P
      ≤ ∫⁻ ω, (g1 ω + 2 * (ENNReal.ofReal c * A ω + ∑' k, er k ω) + 2 * R3) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hweak, hinit] with ω h2 h3
    exact path_right F hρ' hf hb hε hS hLB hc hT₀ hu hG hnm (hτS ω) h2 h3 (hA ω)
  refine h1.trans ?_
  have hsm : Measurable fun ω => ∑' k, er k ω := Measurable.ennreal_tsum herm
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hg1m,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left (hAm.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun k => (herm k).aemeasurable,
    lintegral_const, measure_univ, mul_one]
  have h4 : ∀ k, ∫⁻ ω, er k ω ∂P ≤ meanErr F f a C K b ε (ε + S) k := by
    intro k
    have h5 := expect_noise_block (P := P) (nz := nz) (gg := fun r ω => G (u r ω)) ht0 le_rfl hnm
      (hG.comp hu) hK hGK hn2 k
    rw [her, meanErr]
    simp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right h5 _)) _
  calc _ ≤ (∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * ENNReal.ofReal K)
        + 2 * (ENNReal.ofReal c * (∫⁻ ω, A ω ∂P) + ∑' k, meanErr F f a C K b ε (ε + S) k) + 2 * R3 :=
        add_le_add (add_le_add hg1E (mul_le_mul_right
          (add_le_add le_rfl (ENNReal.tsum_le_tsum h4)) 2)) le_rfl
    _ = _ := by ring

/-- The probability bound for an abstract path with the stopped energy inequality. -/
theorem prob_bound [IsProbabilityMeasure P] (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀)
    (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2) {a C T₀ K : ℝ} {N : ℕ}
    (ha0 : 0 < 1 / 2 + 2 * a) (ha1 : 1 / 2 + 2 * a ≤ 1)
    (hLB : BlockBound F f a ((1 / 2 + 2 * a) / 4) N C T₀ b) (hK : 0 ≤ K)
    (hT₀ : (ε : ℝ) + S ≤ T₀) (hprog : IsProgressive ℱ u) {G : D.H → ℝ≥0∞} (hG : Measurable G)
    (hGK : ∀ r ≤ S, ∫⁻ ω, G (u r ω) ∂P ≤ ENNReal.ofReal K)
    (hnm : ∀ φ, D.IsSolTest φ → Measurable fun p : ℝ≥0 × Ω =>
      noise (F.VH b ε + g) (fun r => u r p.2) φ p.1)
    (hn2 : ∀ φ, D.IsSolTest φ → ∀ s, ∫⁻ ω, ‖noise (F.VH b ε + g) (fun r => u r ω) φ s‖ₑ ^ 2 ∂P
      ≤ (∫⁻ x, ‖φ x‖ₑ ^ 2 ∂D.vol) * ∫⁻ ω, timeLInt s (fun r => G (u r ω)) ∂P)
    (hweak : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ))
    (hinit : ∀ᵐ ω ∂P, u 0 ω = F.VH b ε + g)
    (hfin : ∫⁻ ω, timeLInt S (fun s => rrp F f g b ε G u s ω) ∂P < ⊤)
    (hstop : ∀ τ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ S) →
      ∫⁻ ω, (‖dev F g b (τ ω + ε) (u (τ ω) ω)‖ₑ ^ 2
          + timeLInt (τ ω) fun s => D.dissip (dev F g b (s + ε) (u s ω))) ∂P
        ≤ ∫⁻ ω, timeLInt (τ ω) (fun s => rrp F f g b ε G u s ω) ∂P) {M : ℝ}
    (hM : (∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * ENNReal.ofReal K)
          + 2 * (∑' k, meanErr F f a C K b ε (ε + S) k)
          + 2 * (∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * res2 F f b q)
        ≤ ENNReal.ofReal M) :
    P {ω | ((ε : ℝ) + S) ^ ((1 / 2 + 2 * a) / 2) < ‖u S ω - F.VH b (ε + S) - g‖}
      ≤ ENNReal.ofReal (2 / (1 / 2 + 2 * a) + 1) * ENNReal.ofReal M := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hS0 : (0 : ℝ) ≤ S := S.2
  have ht0 : (0 : ℝ) < ε + S := by linarith
  have hu : Measurable (Function.uncurry u) := prog_measurable hprog
  obtain ⟨τ, hτ, hτS, hA1, hA2, key⟩ :=
    weighted_dev F hρ' hf hb hε hS ha0 hprog hweak hG hfin hstop
  have hright := expect_right F hρ' hf hb hε hS hLB (by positivity) hK hT₀ hu hG hGK hnm hn2 hweak hinit
    hτ hτS hA1
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / 2 + 2 * a := ⟨_, rfl⟩
  have hAm := energy_meas F (g := g) hb hε hS hu hτ hτS a
  have hTm := terminal_meas F (g := g) hb hε hS hu hτ hτS
  set A : Ω → ℝ≥0∞ := fun ω => ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q) with hAdef
  set W : Ω → ℝ≥0∞ := fun ω => ‖wpath F g b ε u ω (ε + τ ω)‖ₑ ^ 2 with hW
  -- the energy on the left
  have hleft : ENNReal.ofReal (1 / 2 + 2 * a) * (∫⁻ ω, A ω ∂P)
      ≤ ∫⁻ ω, ((∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal ((1 / 2 + 2 * a)
              * q ^ (-(1 / 2 + 2 * a) - 1)) * ‖wpath F g b ε u ω q‖ₑ ^ 2)
          + ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a)))
              * D.dissip (wpath F g b ε u ω q)) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    have hwm := wpath_meas F (g := g) hb hε hS hu (hτS ω) ω
    have hw2 : AEMeasurable (fun q : ℝ => ENNReal.ofReal ((1 / 2 + 2 * a) * q ^ (-(1 / 2 + 2 * a) - 1))
        * ‖wpath F g b ε u ω q‖ₑ ^ 2) (volume.restrict (Ioo (ε : ℝ) (ε + τ ω))) :=
      (by fun_prop : Measurable fun q : ℝ => ENNReal.ofReal ((1 / 2 + 2 * a)
        * q ^ (-(1 / 2 + 2 * a) - 1))).aemeasurable.mul (hwm.enorm.pow_const 2)
    simp only [hAdef]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hw2]
    exact setLIntegral_mono' measurableSet_Ioo fun q hq => den_split ha0.le ha1 (hε0.trans hq.1) _
  rw [← hd] at key hright hleft hM ha0 ha1 ⊢
  have hEA : ∫⁻ ω, A ω ∂P ≤ 1 := by
    refine (lintegral_mono hA1).trans ?_
    simp
  have hEAt : ∫⁻ ω, A ω ∂P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hEA
  have hmain : ENNReal.ofReal (((ε : ℝ) + S) ^ (-d)) * (∫⁻ ω, W ω ∂P)
      + ENNReal.ofReal (d / 2) * (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal M := by
    have h1 := (add_le_add le_rfl hleft).trans (key.trans (hright.trans (add_le_add le_rfl hM)))
    have h2 : 2 * (ENNReal.ofReal (d / 4) * ∫⁻ ω, A ω ∂P) = ENNReal.ofReal (d / 2) * ∫⁻ ω, A ω ∂P := by
      have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [this, ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]
      congr 2; ring
    have h3 : ENNReal.ofReal d = ENNReal.ofReal (d / 2) + ENNReal.ofReal (d / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h2, h3, add_mul, ← add_assoc, add_comm _ (ENNReal.ofReal (d / 2) * _)] at h1
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEAt)).1 h1
  have hEA2 : ∫⁻ ω, A ω ∂P ≤ ENNReal.ofReal (2 / d) * ENNReal.ofReal M := by
    have h1 := mul_le_mul_right (le_add_self.trans hmain) (ENNReal.ofReal (2 / d))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : 2 / d * (d / 2) = 1 := by field_simp
    rwa [h2, ENNReal.ofReal_one, one_mul] at h1
  -- Markov's inequality
  set H : Ω → ℝ≥0∞ := fun ω => A ω + ENNReal.ofReal (((ε : ℝ) + S) ^ (-d)) * W ω with hH
  have hHm : Measurable H := hAm.add (hTm.const_mul _)
  have hsub : P {ω | ((ε : ℝ) + S) ^ (d / 2) < ‖u S ω - F.VH b (ε + S) - g‖} ≤ P {ω | 1 ≤ H ω} := by
    refine measure_mono_ae ?_
    filter_upwards [hA2] with ω hω hE
    change ((ε : ℝ) + S) ^ (d / 2) < ‖u S ω - F.VH b (ε + S) - g‖ at hE
    change 1 ≤ H ω
    rcases (hτS ω).lt_or_eq with h1 | h1
    · exact (hω h1).trans le_self_add
    · refine le_trans ?_ le_add_self
      have h2 : W ω = ENNReal.ofReal (‖u S ω - F.VH b (ε + S) - g‖ ^ 2) := by
        simp only [hW, wpath, dev, h1, add_sub_cancel_left, Real.toNNReal_coe]
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [h2, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (((ε : ℝ) + S) ^ (d / 2)) ^ 2 = ((ε : ℝ) + S) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        congr 1; push_cast; ring
      have h4 : ((ε : ℝ) + S) ^ d ≤ ‖u S ω - F.VH b (ε + S) - g‖ ^ 2 := by
        rw [← h3]
        exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hE.le 2
      calc (1 : ℝ) = ((ε : ℝ) + S) ^ (-d) * ((ε : ℝ) + S) ^ d := by
            rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg ht0.le _)
  have hmarkov : P {ω | 1 ≤ H ω} ≤ ∫⁻ ω, H ω ∂P := by
    have := mul_meas_ge_le_lintegral (μ := P) hHm 1
    rwa [one_mul] at this
  refine hsub.trans (hmarkov.trans ?_)
  rw [hH, lintegral_add_left hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add (by positivity) zero_le_one, add_mul, ENNReal.ofReal_one, one_mul]
  exact add_le_add hEA2 (le_self_add.trans hmain)

end NoFeller.Stp
