-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Flat.Inlet

@[expose] public section

/-!
# The norm of `C_ε - C₀`
-/

namespace NoFeller

open Set MeasureTheory
open scoped ENNReal

/-- The profile `s (1+s)^{-2} (1+|η|)^{-2}` is in the source space, with a norm that does not
depend on the cell. -/
theorem srcOf_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ν, 0 < ν → ∀ (f : Fin 2 → Pt → ℝ) (A : ℝ), 0 ≤ A →
    (∀ i, ContinuousOn (f i) ages) →
    (∀ i, ∀ x ∈ ages, |f i x| ≤ A * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) →
    MemLp (fun x => (WithLp.toLp 2 fun i => f i x : V2)) pX (chartMeasure ν) ∧
      ‖srcOf ν f‖ ≤ C₀ * A := by
  -- the integrable majorant
  have I1 : Integrable (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  set I : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  set p : ℝ := 11 / 4 with hp
  refine ⟨2 * (I * I) ^ (1 / p), by positivity, fun ν hν f A hA hc hf => ?_⟩
  have c0 : 0 < cell ν := by rw [cell]; positivity
  set F : Pt → V2 := fun x => WithLp.toLp 2 fun i => f i x with hF
  have mF : AEStronglyMeasurable F (chartMeasure ν) := by
    refine aesm_of_continuousOn ?_ ν
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hc)
  have nF : ∀ x ∈ ages,
      ‖F x‖ ≤ 2 * A * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
    intro x hx
    have hs : 0 < x.2.2 := hx
    set B := A * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) with hB
    have hB0 : 0 ≤ B := by positivity
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have e : 2 * A * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) = 2 * B := by
      rw [hB]; ring
    rw [e]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h0 : ‖F x 0‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf 0 x hx) 2
    have h1 : ‖F x 1‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf 1 x hx) 2
    nlinarith
  have hp0 : pX ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : (1 : ℝ≥0∞) ≤ pX)).ne'
  have hpt : pX ≠ ∞ := ENNReal.ofReal_ne_top
  have hpr : pX.toReal = p := ENNReal.toReal_ofReal (by norm_num)
  -- the integral
  have key : ∫⁻ x, ‖F x‖ₑ ^ p ∂chartMeasure ν ≤ ENNReal.ofReal ((2 * A) ^ p * (I * I)) := by
    have m0 : Measurable fun x : Pt => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell ν) := by
      fun_prop
    rw [chartMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ m0
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    set G : Pt → ℝ := fun x => (Ico 0 (cell ν)).indicator (fun _ => (cell ν)⁻¹) x.1
      * (((1 + |x.2.1|) ^ 2)⁻¹ * ((1 + |x.2.2|) ^ 2)⁻¹) with hG
    have iq : Integrable ((Ico 0 (cell ν)).indicator fun _ : ℝ => (cell ν)⁻¹) :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have iG : Integrable G := iq.mul_prod (I1.mul_prod I1)
    have vG : ∫ x, G x = I * I := by
      have e1 : ∫ x, G x = (∫ q, (Ico 0 (cell ν)).indicator (fun _ : ℝ => (cell ν)⁻¹) q)
          * ∫ z : ℝ × ℝ, ((1 + |z.1|) ^ 2)⁻¹ * ((1 + |z.2|) ^ 2)⁻¹ :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
          ((Ico 0 (cell ν)).indicator fun _ : ℝ => (cell ν)⁻¹)
          (fun z : ℝ × ℝ => ((1 + |z.1|) ^ 2)⁻¹ * ((1 + |z.2|) ^ 2)⁻¹)
      have e2 : ∫ z : ℝ × ℝ, ((1 + |z.1|) ^ 2)⁻¹ * ((1 + |z.2|) ^ 2)⁻¹ = I * I :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹)
      rw [e1, e2, integral_indicator measurableSet_Ico]
      simp [c0.le, c0.ne']
    calc ∫⁻ x in chartDomain ν, ((fun x : Pt => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell ν))
            * fun x => ‖F x‖ₑ ^ p) x
        ≤ ∫⁻ x in chartDomain ν, ENNReal.ofReal ((2 * A) ^ p * G x) := by
          refine setLIntegral_mono' (measurableSet_chartDomain ν) fun x hx => ?_
          have hs : 0 < x.2.2 := hx.2
          have n := nF x hx.2
          rw [Pi.mul_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hG, indicator_of_mem hx.1, abs_of_pos hs]
          set u := 1 + x.2.2 with hu
          set v := 1 + |x.2.1| with hv
          have u1 : 1 ≤ u := by rw [hu]; linarith
          have v1 : 1 ≤ v := by rw [hv]; linarith [abs_nonneg x.2.1]
          have n2 : ‖F x‖ ^ p ≤ (2 * A) ^ p * (x.2.2 ^ p * (u ^ 2)⁻¹ ^ p * (v ^ 2)⁻¹ ^ p) := by
            calc ‖F x‖ ^ p ≤ (2 * A * (x.2.2 * (u ^ 2)⁻¹ * (v ^ 2)⁻¹)) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) n (by positivity)
              _ = _ := by
                rw [Real.mul_rpow (x := 2 * A) (by positivity) (by positivity),
                  Real.mul_rpow (x := x.2.2 * (u ^ 2)⁻¹) (by positivity) (by positivity),
                  Real.mul_rpow (x := x.2.2) (by positivity) (by positivity)]
          have w1 : x.2.2 ^ (-(9 / 8) : ℝ) * (x.2.2 ^ p * (u ^ 2)⁻¹ ^ p) ≤ (u ^ 2)⁻¹ := by
            have q1 : x.2.2 ^ (-(9 / 8) : ℝ) * x.2.2 ^ p = x.2.2 ^ (13 / 8 : ℝ) := by
              rw [← Real.rpow_add hs]; norm_num [hp]
            have q2 : x.2.2 ^ (13 / 8 : ℝ) ≤ u ^ (13 / 8 : ℝ) :=
              Real.rpow_le_rpow hs.le (by rw [hu]; linarith) (by norm_num)
            have q3 : (u ^ 2)⁻¹ ^ p = u ^ (-(11 / 2) : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
              norm_num [hp]
            have q4 : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
              rw [Real.rpow_neg (by positivity)]; norm_cast
            rw [← mul_assoc, q1, q3, q4]
            calc _ ≤ u ^ (13 / 8 : ℝ) * u ^ (-(11 / 2) : ℝ) := by gcongr
              _ = u ^ (13 / 8 + -(11 / 2) : ℝ) := (Real.rpow_add (by positivity) _ _).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le u1 (by norm_num)
          have w2 : (v ^ 2)⁻¹ ^ p ≤ (v ^ 2)⁻¹ := by
            refine Real.rpow_le_self_of_le_one (by positivity) ?_ (by norm_num [hp])
            exact inv_le_one_of_one_le₀ (one_le_pow₀ v1)
          calc x.2.2 ^ (-(9 / 8) : ℝ) / cell ν * ‖F x‖ ^ p
              ≤ x.2.2 ^ (-(9 / 8) : ℝ) / cell ν
                * ((2 * A) ^ p * (x.2.2 ^ p * (u ^ 2)⁻¹ ^ p * (v ^ 2)⁻¹ ^ p)) := by gcongr
            _ = (2 * A) ^ p * ((cell ν)⁻¹
                * ((x.2.2 ^ (-(9 / 8) : ℝ) * (x.2.2 ^ p * (u ^ 2)⁻¹ ^ p)) * (v ^ 2)⁻¹ ^ p)) := by
                rw [div_eq_mul_inv]; ring
            _ ≤ (2 * A) ^ p * ((cell ν)⁻¹ * ((u ^ 2)⁻¹ * (v ^ 2)⁻¹)) := by gcongr
            _ = _ := by ring
      _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * A) ^ p * G x) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ x, (2 * A) ^ p * G x) := by
          refine (ofReal_integral_eq_lintegral_ofReal (iG.const_mul _)
            (Filter.Eventually.of_forall fun x => ?_)).symm
          simp only [hG]
          have : 0 ≤ (Ico 0 (cell ν)).indicator (fun _ => (cell ν)⁻¹) x.1 :=
            indicator_nonneg (fun _ _ => by positivity) _
          positivity
      _ = _ := by rw [integral_const_mul, vG]
  have nrm : eLpNorm F pX (chartMeasure ν) ≤ ENNReal.ofReal (2 * (I * I) ^ (1 / p) * A) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt mF, hpr]
    refine (ENNReal.rpow_le_rpow key (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    rw [mul_one_div_cancel (by norm_num [hp]), Real.rpow_one]; ring
  have mem : MemLp F pX (chartMeasure ν) := nrm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨mem, ?_⟩
  rw [srcOf, dite_eq_left mem, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) nrm

variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E)

/-- A smooth function whose derivatives of every order are bounded at polynomial cost. -/
def BD (f : ℝ → Pt → ℝ) : Prop :=
  (∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → Sm (f ν)) ∧ ∀ w : List (Fin 3), PB fun ν _ x => pds w (f ν) x

/-- The same with every polynomial weight in `η`. -/
def BDη (f : ℝ → Pt → ℝ) : Prop :=
  (∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → Sm (f ν)) ∧
    ∀ (w : List (Fin 3)) (n : ℕ), PB fun ν _ x => x.2.1 ^ n * pds w (f ν) x

theorem BD.mul : ∀ (n : ℕ) {f g : ℝ → Pt → ℝ}, BD f → BDη g → ∀ w : List (Fin 3), w.length = n →
    ∀ k, PB fun ν _ x => x.2.1 ^ k * pds w (fun y => f ν y * g ν y) x := by
  intro n
  induction n with
  | zero =>
    intro f g hf hg w hw k
    obtain rfl := List.length_eq_zero_iff.1 hw
    exact ((hf.2 []).mul (hg.2 [] k)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by
      simp only [pds]; ring
  | succ n ih =>
    intro f g hf hg w hw k
    obtain ⟨ν₁, h1, sf⟩ := hf.1
    obtain ⟨ν₂, h2, sg⟩ := hg.1
    rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
    · simp at hw
    rw [List.concat_eq_append] at hw ⊢
    have hw' : w'.length = n := by simpa using hw
    have f' : BD fun ν => pd i (f ν) := ⟨⟨ν₁, h1, fun ν a b => (sf ν a b).pd i⟩, fun w => by
      simpa only [pds_concat] using hf.2 (w ++ [i])⟩
    have g' : BDη fun ν => pd i (g ν) := ⟨⟨ν₂, h2, fun ν a b => (sg ν a b).pd i⟩, fun w n => by
      simpa only [pds_concat] using hg.2 (w ++ [i]) n⟩
    refine ((ih f' hg w' hw' k).add (ih hf g' w' hw' k)).congr (min ν₁ ν₂) (lt_min h1 h2)
      fun ν a b ε _ _ x hx => ?_
    have s1 := sf ν a (b.trans_le (min_le_left _ _))
    have s2 := sg ν a (b.trans_le (min_le_right _ _))
    rw [pds_concat, pds_congr (fun y hy => pd_mul s1 s2 i hy) w' x hx,
      pds_add ((s1.pd i).mul s2) (s1.mul (s2.pd i)) w' x hx]
    ring

theorem cut_bounded (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |iteratedDeriv k Z.cut u| ≤ B := by
  have hc : Continuous (iteratedDeriv k Z.cut) :=
    Z.cut_smooth.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 1, by positivity, fun u => ?_⟩
  have const : ∀ c : ℝ, |c| ≤ 1 → |iteratedDeriv k (fun _ : ℝ => c) u| ≤ max B 1 := by
    intro c hc
    simp only [iteratedDeriv_const]
    split_ifs
    · exact hc.trans (le_max_right _ _)
    · simp
  rcases lt_or_ge u 0 with h | h
  · have : Z.cut =ᶠ[nhds u] fun _ => 1 := by
      filter_upwards [gt_mem_nhds h] with v hv using Z.cut_young v (by linarith)
    rw [this.iteratedDeriv_eq]; exact const 1 (by simp)
  · rcases le_or_gt u 1 with h' | h'
    · exact (by simpa using hB u ⟨h, h'⟩ : _ ≤ B).trans (le_max_left _ _)
    · have : Z.cut =ᶠ[nhds u] fun _ => 0 := by
        filter_upwards [lt_mem_nhds h'] with v hv using Z.cut_old v (by linarith)
      rw [this.iteratedDeriv_eq]; exact const 0 (by simp)

theorem inlet_decay {m : ℝ} (hm : 0 < m) (i : Fin 2) (w : List (Fin 3)) (n : ℕ) :
    PB fun ν _ x => x.2.1 ^ n * pds w (Z.inlet m ν i) x := by
  have hS := Z.Sig_pos m hm
  have a : BD fun ν x => Z.cut (ν / Z.Sig m * x.2.2) := by
    refine ⟨⟨1, one_pos, fun ν _ _ => Z.cut_smooth.comp_contDiffOn
      (contDiffOn_const.mul sm_age)⟩, fun w => ?_⟩
    obtain ⟨B, hB0, hB⟩ := cut_bounded Z w.length
    refine (PB.const (max 1 (Z.Sig m)⁻¹ ^ w.length * B)).mono' fun ν p q ε _ _ x _ => ?_
    obtain ⟨c, hc, h⟩ := pds_profile Z.cut_smooth (ν / Z.Sig m) 0 (t := fun x : Pt => x.2.2) 2
      differentiable_snd.snd pd_age w
    simp only [add_zero] at h
    rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ max 1 (Z.Sig m)⁻¹ ^ w.length * B)]
    refine mul_le_mul (hc.trans ?_) (hB _) (abs_nonneg _) (by positivity)
    refine pow_le_pow_left₀ (by positivity) (max_le_max le_rfl ?_) _
    rw [abs_of_pos (by positivity), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) q.le
  have b : BDη fun ν x => Z.stream ν i (x.1, x.2.1) := by
    obtain ⟨ν₁, h1, hs⟩ := Z.stream_smooth
    exact ⟨⟨ν₁, h1, fun ν p q => ((hs ν p q i).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn⟩,
      fun w n => (Z.stream_decay i w n).toPB⟩
  exact BD.mul _ a b w rfl n

theorem inlet_sp {m : ℝ} (hm : 0 < m) (i : Fin 2) : SP fun ν _ => Z.inlet m ν i := by
  obtain ⟨ν₁, h1, hs⟩ := Z.stream_smooth
  have hS := Z.Sig_pos m hm
  refine ⟨⟨ν₁, h1, fun ν a b _ _ _ => (Z.cut_smooth.comp_contDiffOn
    (contDiffOn_const.mul sm_age)).mul ((hs ν a b i).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn⟩, fun w j k => ?_⟩
  set T := Z.Sig m with hTdef
  have hT : PB fun ν _ _ => (1 + T * ν⁻¹) ^ j := by
    refine ⟨(1 + T) ^ j, j, 1, by positivity, one_pos, le_rfl, fun ν a b _ _ _ _ _ => ?_⟩
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    have : 1 ≤ ν⁻¹ := (one_le_inv₀ a).2 b.le
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [add_mul, one_mul]; gcongr
  refine (hT.mul (inlet_decay Z hm i w k)).mono 1 one_pos fun ν a b ε _ _ x hx => ?_
  have hs : 0 < x.2.2 := hx
  by_cases hx2 : x.2.2 ≤ T / ν
  · rw [abs_mul, abs_mul ((1 + T * ν⁻¹) ^ j)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [div_eq_mul_inv] at hx2
    linarith
  · have z : pds w (Z.inlet m ν i) x = 0 := by
      have op : IsOpen {y : Pt | T / ν < y.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      have : ∀ (w : List (Fin 3)), ∀ y ∈ {y : Pt | T / ν < y.2.2},
          pds w (Z.inlet m ν i) y = 0 := by
        intro w
        induction w with
        | nil =>
          intro y hy
          have h2 : 1 / 2 ≤ ν / T * y.2.2 := by
            have := mul_lt_mul_of_pos_left (show T / ν < y.2.2 from hy) (by positivity : 0 < ν / T)
            have e : ν / T * (T / ν) = 1 := by field_simp
            linarith
          simp only [pds, FlatInverse.inlet, inletOf]
          rw [Z.cut_old _ h2, zero_mul]
        | cons l w ih =>
          intro y hy
          have : pds w (Z.inlet m ν i) =ᶠ[nhds y] fun _ => 0 := by
            filter_upwards [op.mem_nhds hy] with z hz using ih z hz
          simp [pds, pd, this.fderiv_eq]
      exact this w x (not_le.1 hx2)
    simp [z]

/-- The brackets of the inlet source decay. -/
theorem src_bounds {f : ℝ → ℝ → Pt → ℝ} (h : SP f) (i : Fin 2) :
    Dec (fun ν ε => src₀ ν (D.ψ ν) (f ν ε) i) ∧
    Dec (fun ν ε => src₁ ν ε (D.ψ ν) (f ν ε) (vel₁ (f ν ε) i) i) := by
  have h0 := h.vel_zero i
  have he := h.vel i
  have h1 : SP fun ν ε => vel₁ (f ν ε) i := by
    fin_cases i
    · refine cast (congrArg SP ?_) (h.smul (PB.const 0))
      funext ν ε x; change 0 * _ = (0 : ℝ); ring
    · exact h.axial
  have a1 : PB fun ν _ x => -pd 1 (D.ψ ν) x :=
    ((psi_bound D [1] 0 0 (by simp)).neg).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by simp [pds]
  have a0 : PB fun ν _ x => pd 0 (D.ψ ν) x :=
    (psi_bound D [0] 0 0 (by simp)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by simp [pds]
  have ax : PB fun ν _ x => axial (D.ψ ν) x :=
    PB.of_sqrt 1 (by simpa only [pow_one] using psi_axial D)
  have g0 : ∀ j, PB fun ν _ x => grad₀ (D.ψ ν) i j x := fun j =>
    (psi_grad₀ D i j 0 0 (by simp)).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by simp
  have g1 : ∀ j, PB fun ν ε x => grad₁ ε (D.ψ ν) i j x := fun j => PB.of_sqrt 2 (psi_grad₁ D i j)
  refine ⟨?_, ?_⟩
  · exact ((h0.pd 2).dec.sub (PB.visc.dec_mul (((h0.pd 0).pd 0).dec.add ((h0.pd 1).pd 1).dec))).add
      (((a1.dec_mul (h0.pd 0).dec).add (a0.dec_mul (h0.pd 1).dec)).add
        (((g0 0).dec_mul (h.pd 1).neg.dec).add ((g0 1).dec_mul (h.pd 0).dec)))
  · have hi : Dec fun ν ε x => if i = 0 then vel ε (f ν ε) i x else 0 := by
      by_cases hi : i = 0
      · simpa only [hi, ite_true] using (h.vel 0).dec
      · simp only [hi, ite_false]
        exact fun j k => (PB.const 0).congr 1 one_pos fun _ _ _ _ _ _ _ _ => by simp
    have t1 : Dec fun ν ε x => ν * (2 * (dil (pd 0 (vel ε (f ν ε) i)) x + pd 0 (vel ε (f ν ε) i) x)
        - ε * (dil (dil (vel ε (f ν ε) i)) x + dil (vel ε (f ν ε) i) x
        + (dil (vel ε (f ν ε) i) x + vel ε (f ν ε) i x)
        - if i = 0 then vel ε (f ν ε) i x else 0)) :=
      PB.visc.dec_mul (((PB.const 2).dec_mul ((he.pd 0).dil.dec.add (he.pd 0).dec)).sub
        (PB.eps.dec_mul (((he.dil.dil.dec.add he.dil.dec).add (he.dil.dec.add he.dec)).sub hi)))
    exact (((h1.pd 2).dec.sub
      (PB.visc.dec_mul (((h1.pd 0).pd 0).dec.add ((h1.pd 1).pd 1).dec))).add t1).add
      (((((a1.dec_mul ((h1.pd 0).dec.sub (he.dil.dec.add he.dec))).add
        (ax.dec_mul (he.pd 1).dec)).add (a0.dec_mul (h1.pd 1).dec)).add
        ((g1 0).dec_mul (h.pd 1).neg.dec)).add
        (((g0 1).add (PB.eps.mul (g1 1))).dec_mul h.axial.dec) |>.add
          ((g1 1).dec_mul (h.pd 0).dec))

theorem Sm.radial {f : Pt → ℝ} (h : Sm f) (ε : ℝ) : Sm (radial ε f) :=
  (h.pd 0).sub (contDiffOn_const.mul (h.dil.add h))

theorem sm_inletSource {ψ φ : Pt → ℝ} (hψ : Sm ψ) (hφ : Sm φ) (ν ε : ℝ) (i : Fin 2) :
    Sm (inletSource ν ε ψ φ i) := by
  have e := hφ.vel ε i
  have hi : Sm fun x => if i = 0 then vel ε φ i x else 0 := by
    split_ifs
    · exact e
    · exact contDiffOn_const
  have c : ∀ {f : Pt → ℝ} (a : ℝ), Sm f → Sm fun x => a * f x := fun a h => contDiffOn_const.mul h
  exact sm_age.mul (((e.pd 2).sub (c ν (((((e.pd 0).pd 0).add ((e.pd 1).pd 1)).sub
    (c (2 * ε) ((e.pd 0).dil.add (e.pd 0)))).add
      (c (ε ^ 2) (((Sm.dil (f := fun y => dil (vel ε φ i) y + vel ε φ i y) (e.dil.add e)).add
        (e.dil.add e)).sub hi))))).add
    (((((hψ.vel ε 0).mul (e.radial ε)).add ((hψ.vel ε 1).mul (e.pd 1))).add
      ((hφ.vel ε 0).mul ((hψ.vel ε i).radial ε))).add ((hφ.vel ε 1).mul ((hψ.vel ε i).pd 1))))

/-- Decay as a pointwise bound by the integrable profile. -/
theorem Dec.profile {f : ℝ → ℝ → Pt → ℝ} (h : Dec f) : ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧
    0 < ν₁ ∧ ν₁ ≤ 1 ∧ ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages,
      |x.2.2 * f ν ε x|
        ≤ C * ν⁻¹ ^ N * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := (((h 2 0).abs).add ((h 2 2).abs)).const_mul 2
  refine ⟨C, N, ν₁, hC, h1, h1', fun ν a b ε c d x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have t := (le_abs_self _).trans (H ν a b ε c d x hx)
  beta_reduce at t
  rw [pow_zero, one_mul, abs_mul, abs_mul ((1 + x.2.2) ^ 2), abs_mul (x.2.1 ^ 2),
    abs_of_pos (by positivity : 0 < (1 + x.2.2) ^ 2), abs_of_nonneg (sq_nonneg x.2.1)] at t
  have q : (1 + |x.2.1|) ^ 2 ≤ 2 * (1 + x.2.1 ^ 2) := by
    have : x.2.1 ^ 2 = |x.2.1| ^ 2 := (sq_abs _).symm
    rw [this]; nlinarith [sq_nonneg (1 - |x.2.1|)]
  have hv : 0 < (1 + |x.2.1|) ^ 2 := by positivity
  have t2 : (1 + x.2.2) ^ 2 * (1 + |x.2.1|) ^ 2 * |f ν ε x| ≤ C * ν⁻¹ ^ N := by
    refine le_trans ?_ t
    have : (1 + x.2.2) ^ 2 * (1 + |x.2.1|) ^ 2 * |f ν ε x|
        ≤ (1 + x.2.2) ^ 2 * (2 * (1 + x.2.1 ^ 2)) * |f ν ε x| := by gcongr
    refine this.trans (le_of_eq (by ring))
  rw [abs_mul, abs_of_pos hs]
  have e : C * ν⁻¹ ^ N * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)
      = x.2.2 * (C * ν⁻¹ ^ N * ((1 + x.2.2) ^ 2 * (1 + |x.2.1|) ^ 2)⁻¹) := by
    rw [mul_inv]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

theorem srcOf_sub {ν : ℝ} {f g : Fin 2 → Pt → ℝ}
    (hf : MemLp (fun x => (WithLp.toLp 2 fun i => f i x : V2)) pX (chartMeasure ν))
    (hg : MemLp (fun x => (WithLp.toLp 2 fun i => g i x : V2)) pX (chartMeasure ν)) :
    srcOf ν f - srcOf ν g = srcOf ν fun i x => f i x - g i x := by
  have e : (fun x => (WithLp.toLp 2 fun i => f i x - g i x : V2))
      = (fun x => (WithLp.toLp 2 fun i => f i x : V2)) - fun x => WithLp.toLp 2 fun i => g i x := by
    funext x; ext i; simp
  have h : MemLp (fun x => (WithLp.toLp 2 fun i => f i x - g i x : V2)) pX (chartMeasure ν) := by
    rw [e]; exact hf.sub hg
  rw [srcOf, srcOf, srcOf, dite_eq_left hf, dite_eq_left hg, dite_eq_left h, ← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by rw [e])

/-- `‖C_ε - C₀‖ ≤ ε P` for every `0 ≤ ε ≤ 1`. -/
theorem inletCol_sub_le {m : ℝ} (hm : 0 < m) : ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧
    ν₁ ≤ 1 ∧ ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖inletCol ν ε (D.ψ ν) (Z.inlet m ν) - inletCol ν 0 (D.ψ ν) (Z.inlet m ν)‖
        ≤ ε * (C * ν⁻¹ ^ N) := by
  obtain ⟨C₀, hC₀, B⟩ := srcOf_bound
  have one : ∀ i : Fin 2, ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧
      ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖srcOf ν (inletSource ν ε (D.ψ ν) (Z.inlet m ν i))
        - srcOf ν (inletSource ν 0 (D.ψ ν) (Z.inlet m ν i))‖ ≤ ε * (C * ν⁻¹ ^ N) := by
    intro i
    have hsp := inlet_sp Z hm i
    obtain ⟨ν₀, h0, hsm⟩ := hsp.smooth
    have P : ∀ i', ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 ≤ C ∧ 0 < ν₁ ∧ ν₁ ≤ 1 ∧
        ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ ages,
        |x.2.2 * src₀ ν (D.ψ ν) (Z.inlet m ν i) i' x|
          ≤ C * ν⁻¹ ^ N * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) ∧
        |x.2.2 * src₁ ν ε (D.ψ ν) (Z.inlet m ν i) (vel₁ (Z.inlet m ν i) i') i' x|
          ≤ C * ν⁻¹ ^ N * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
      intro i'
      obtain ⟨d0, d1⟩ := src_bounds (D := D) hsp i'
      obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := d0.profile
      obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := d1.profile
      refine ⟨C + C', N + N', min ν₁ ν₂, by positivity, lt_min h1 h2,
        (min_le_left _ _).trans h1', fun ν a b ε c d x hx => ?_⟩
      have hs : 0 < x.2.2 := hx
      have b1 := b.trans_le (min_le_left ν₁ ν₂)
      have b2 := b.trans_le (min_le_right ν₁ ν₂)
      have u := one_le_inv_pow a (b1.le.trans h1') N
      have v := one_le_inv_pow a (b1.le.trans h1') N'
      have w1 : C * ν⁻¹ ^ N ≤ (C + C') * ν⁻¹ ^ (N + N') := by
        rw [pow_add]
        calc C * ν⁻¹ ^ N ≤ C * (ν⁻¹ ^ N * ν⁻¹ ^ N') := by
              gcongr; exact le_mul_of_one_le_right (by positivity) v
          _ ≤ _ := by gcongr; linarith
      have w2 : C' * ν⁻¹ ^ N' ≤ (C + C') * ν⁻¹ ^ (N + N') := by
        rw [pow_add]
        calc C' * ν⁻¹ ^ N' ≤ C' * (ν⁻¹ ^ N * ν⁻¹ ^ N') := by
              gcongr; exact le_mul_of_one_le_left (by positivity) u
          _ ≤ _ := by gcongr; linarith
      exact ⟨(H ν a b1 ε c d x hx).trans (mul_le_mul_of_nonneg_right w1 (by positivity)),
        (H' ν a b2 ε c d x hx).trans (mul_le_mul_of_nonneg_right w2 (by positivity))⟩
    obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := P 0
    obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := P 1
    refine ⟨C₀ * (C + C'), N + N', min (min ν₁ ν₂) (min ν₀ D.νT), by positivity,
      lt_min (lt_min h1 h2) (lt_min h0 D.νT_pos),
      (min_le_left _ _).trans ((min_le_left _ _).trans h1'), fun ν a b ε c d => ?_⟩
    have b1 := b.trans_le ((min_le_left _ _).trans (min_le_left ν₁ ν₂))
    have b2 := b.trans_le ((min_le_left _ _).trans (min_le_right ν₁ ν₂))
    have b3 := b.trans_le ((min_le_right _ _).trans (min_le_left ν₀ D.νT))
    have b4 := b.trans_le ((min_le_right _ _).trans (min_le_right ν₀ D.νT))
    have u := one_le_inv_pow a (b1.le.trans h1') N
    have v := one_le_inv_pow a (b1.le.trans h1') N'
    set A := (C + C') * ν⁻¹ ^ (N + N') with hA
    have hA0 : 0 ≤ A := by positivity
    have w1 : C * ν⁻¹ ^ N ≤ A := by
      rw [hA, pow_add]
      calc C * ν⁻¹ ^ N ≤ C * (ν⁻¹ ^ N * ν⁻¹ ^ N') := by
            gcongr; exact le_mul_of_one_le_right (by positivity) v
        _ ≤ _ := by gcongr; linarith
    have w2 : C' * ν⁻¹ ^ N' ≤ A := by
      rw [hA, pow_add]
      calc C' * ν⁻¹ ^ N' ≤ C' * (ν⁻¹ ^ N * ν⁻¹ ^ N') := by
            gcongr; exact le_mul_of_one_le_left (by positivity) u
        _ ≤ _ := by gcongr; linarith
    have K : ∀ i', ∀ x ∈ ages,
        |x.2.2 * src₀ ν (D.ψ ν) (Z.inlet m ν i) i' x|
          ≤ A * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) ∧
        |x.2.2 * src₁ ν ε (D.ψ ν) (Z.inlet m ν i) (vel₁ (Z.inlet m ν i) i') i' x|
          ≤ A * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
      intro i' x hx
      have hs : 0 < x.2.2 := hx
      fin_cases i'
      · exact ⟨(H ν a b1 ε c d x hx).1.trans (mul_le_mul_of_nonneg_right w1 (by positivity)),
          (H ν a b1 ε c d x hx).2.trans (mul_le_mul_of_nonneg_right w1 (by positivity))⟩
      · exact ⟨(H' ν a b2 ε c d x hx).1.trans (mul_le_mul_of_nonneg_right w2 (by positivity)),
          (H' ν a b2 ε c d x hx).2.trans (mul_le_mul_of_nonneg_right w2 (by positivity))⟩
    have sψ := D.ψ_smooth ν a b4
    have sφ : Sm (Z.inlet m ν i) := hsm ν a b3 0 le_rfl zero_le_one
    have ct : ∀ ε' i', ContinuousOn (inletSource ν ε' (D.ψ ν) (Z.inlet m ν i) i') ages :=
      fun ε' i' => (sm_inletSource sψ sφ ν ε' i').continuousOn
    have s0 : ∀ i', ∀ x ∈ ages, inletSource ν 0 (D.ψ ν) (Z.inlet m ν i) i' x
        = x.2.2 * src₀ ν (D.ψ ν) (Z.inlet m ν i) i' x := fun i' x hx => by
      rw [inletSource_split sψ sφ ν 0 i' hx]; ring
    have m0 := (B ν a (inletSource ν 0 (D.ψ ν) (Z.inlet m ν i)) A hA0 (ct 0) fun i' x hx => by
      rw [s0 i' x hx]; exact (K i' x hx).1).1
    have me := (B ν a (inletSource ν ε (D.ψ ν) (Z.inlet m ν i)) (2 * A) (by positivity) (ct ε)
      fun i' x hx => by
        have hs : 0 < x.2.2 := hx
        rw [inletSource_split sψ sφ ν ε i' hx]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul ε, abs_of_nonneg c]
        have k1 := (K i' x hx).1
        have k2 := mul_le_mul d (K i' x hx).2 (abs_nonneg _) zero_le_one
        linarith).1
    rw [srcOf_sub me m0]
    refine (B ν a (fun i' x => inletSource ν ε (D.ψ ν) (Z.inlet m ν i) i' x
      - inletSource ν 0 (D.ψ ν) (Z.inlet m ν i) i' x) (ε * A) (by positivity) (fun i' => (ct ε i').sub (ct 0 i')) fun i' x hx => ?_).2.trans
      (le_of_eq (by rw [hA]; ring))
    rw [inletSource_split sψ sφ ν ε i' hx, s0 i' x hx, add_sub_cancel_left, abs_mul,
      abs_of_nonneg c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (K i' x hx).2 c
  obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := one 0
  obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := one 1
  refine ⟨C + C', N + N', min ν₁ ν₂, by positivity, lt_min h1 h2, (min_le_left _ _).trans h1',
    fun ν a b ε c d => ?_⟩
  have b1 := b.trans_le (min_le_left ν₁ ν₂)
  have u := one_le_inv_pow a (b1.le.trans h1') N
  have v := one_le_inv_pow a (b1.le.trans h1') N'
  have k1 := H ν a b1 ε c d
  have k2 := H' ν a (b.trans_le (min_le_right ν₁ ν₂)) ε c d
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun α => ?_
  have hv : ∀ i, |α i| ≤ ‖α‖ := fun i => by simpa using PiLp.norm_apply_le α i
  have e : (inletCol ν ε (D.ψ ν) (Z.inlet m ν) - inletCol ν 0 (D.ψ ν) (Z.inlet m ν)) α
      = α 0 • (srcOf ν (inletSource ν ε (D.ψ ν) (Z.inlet m ν 0))
          - srcOf ν (inletSource ν 0 (D.ψ ν) (Z.inlet m ν 0)))
        + α 1 • (srcOf ν (inletSource ν ε (D.ψ ν) (Z.inlet m ν 1))
          - srcOf ν (inletSource ν 0 (D.ψ ν) (Z.inlet m ν 1))) := by
    have p : ∀ i, (EuclideanSpace.proj i : V2 →L[ℝ] ℝ) α = α i := fun i => rfl
    simp only [inletCol, Fin.sum_univ_two, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      p, smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have q1 := mul_le_mul (hv 0) k1 (norm_nonneg _) (norm_nonneg _)
  have q2 := mul_le_mul (hv 1) k2 (norm_nonneg _) (norm_nonneg _)
  have r1 : C * ν⁻¹ ^ N ≤ C * ν⁻¹ ^ (N + N') := by
    rw [pow_add]; gcongr; exact le_mul_of_one_le_right (by positivity) v
  have r2 : C' * ν⁻¹ ^ N' ≤ C' * ν⁻¹ ^ (N + N') := by
    rw [pow_add]; gcongr; exact le_mul_of_one_le_left (by positivity) u
  have n : 0 ≤ ‖α‖ * ε := by positivity
  have z1 := mul_le_mul_of_nonneg_left r1 n
  have z2 := mul_le_mul_of_nonneg_left r2 n
  linarith

end NoFeller
