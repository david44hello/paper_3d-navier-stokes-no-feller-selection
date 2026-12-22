-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.KeyBound
public import NoFeller.Stopped.OptEnergy
public import NoFeller.Stopped.StopEnergyMeas

@[expose] public section

/-!
# Section 6: measurability of the densities along a progressive path
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {b : ℝ}

/-- The curve `V_b(q)`, set to zero outside `(0, 1]`. -/
noncomputable def VHm (b q : ℝ) : D.H := (Ioc (0 : ℝ) 1).indicator (F.VH b) q

theorem VHm_eq {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : VHm F b q = F.VH b q := indicator_of_mem hq _

theorem measurable_VHm (hb : b ∈ Icc (0 : ℝ) 1) : Measurable (VHm F b) := by
  classical
  have h := (continuousOn_VH F hb).measurable_piecewise (continuousOn_const (c := (0 : D.H)))
    measurableSet_Ioc
  have e : (Ioc (0 : ℝ) 1).piecewise (F.VH b) (fun _ => 0) = VHm F b := piecewise_eq_indicator
  rwa [e] at h

/-- The deviation with the measurable curve. -/
noncomputable def devm (g : D.H) (b q : ℝ) (u : D.H) : D.H := u - VHm F b q - g

theorem devm_eq {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (u : D.H) : devm F g b q u = dev F g b q u := by
  rw [devm, dev, VHm_eq F hq]

theorem measurable_devm (hb : b ∈ Icc (0 : ℝ) 1) :
    Measurable fun p : ℝ × D.H => devm F g b p.1 p.2 :=
  (measurable_snd.sub ((measurable_VHm F hb).comp measurable_fst)).sub_const g

theorem measurable_den (a : ℝ) : Measurable fun p : ℝ × D.H => den a p.1 p.2 := by
  unfold den
  have h1 : Measurable fun p : ℝ × D.H => D.dissip p.2 := (measurable_dissip D).comp measurable_snd
  have h2 : Measurable fun p : ℝ × D.H => ‖p.2‖ₑ ^ 2 := measurable_snd.enorm.pow_const 2
  exact (by fun_prop : Measurable fun p : ℝ × D.H => ENNReal.ofReal (p.1 ^ (-(1 / 2 + 2 * a)))).mul
    (h1.add ((by fun_prop : Measurable fun p : ℝ × D.H => ENNReal.ofReal p.1⁻¹).mul h2))

theorem pot_eq_V {q : ℝ} (w : D.H) :
    pot F f b q w = ∫⁻ x, ‖F.V b q x + f x‖ₑ ^ 2 * ‖w.1 x‖ₑ ^ 2 ∂D.vol := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_cell D] with x hx
  rw [vt, vb, ext_apply_cell D _ hx]

theorem continuous_pot (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : Continuous fun w : D.H => pot F f b q w := by
  have hc : Continuous (vt F f b q) :=
    (vb_solTest F hρ' hb hq).1.smooth.continuous.add hf.per.smooth.continuous
  set A : E3 → E3 →L[ℝ] E3 := fun x => ‖vt F f b q x‖ • ContinuousLinearMap.id ℝ E3 with hA
  have hAc : Continuous A := hc.norm.smul continuous_const
  have hAb : ∀ x, ‖A x‖ ≤ F.C / √q + C₀ := fun x => by
    rw [hA]
    simp only [norm_smul, norm_norm]
    refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    exact (norm_add_le _ _).trans (add_le_add (vb_le F hb hq x) (hf.bound x))
  have hm : MemLp A ⊤ D.vol := memLp_top_of_cont hAc hAb
  have h1 : ∀ w : D.H, pot F f b q w = ‖mulL2 hm w.1‖ₑ ^ 2 := by
    intro w
    rw [enorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [mulL2_ae hm w.1] with x hx
    rw [hx, hA]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [enorm_smul, enorm_norm, mul_pow]
  simp only [h1]
  exact (ENNReal.continuous_pow 2).comp ((mulL2 hm).continuous.comp continuous_subtype_val).enorm

/-- The potential term, set to zero outside `(0, 1]`. -/
noncomputable def potm (f : E3 → E3) (b q : ℝ) (w : D.H) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator (fun q => pot F f b q w) q

theorem potm_eq {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (w : D.H) : potm F f b q w = pot F f b q w :=
  indicator_of_mem hq _

theorem measurable_potm (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) :
    Measurable fun p : ℝ × D.H => potm F f b p.1 p.2 := by
  have h1 : ∀ q, Continuous fun w : D.H => potm F f b q w := by
    intro q
    by_cases hq : q ∈ Ioc (0 : ℝ) 1
    · simp only [potm_eq F hq]; exact continuous_pot F hρ' hf hb hq
    · simp only [potm, indicator_of_notMem hq]; exact continuous_const
  have h2 : ∀ w : D.H, Measurable fun q => potm F f b q w := by
    intro w
    classical
    have hV : Measurable ((Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator (Function.uncurry (F.V b))) := by
      have h := (F.smooth b hb).continuousOn.measurable_piecewise (continuousOn_const (c := (0 : E3)))
        (measurableSet_Ioc.prod MeasurableSet.univ)
      have e : (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).piecewise (Function.uncurry (F.V b)) (fun _ => 0)
          = (Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator (Function.uncurry (F.V b)) :=
        piecewise_eq_indicator
      rwa [e] at h
    have h3 : (fun q => potm F f b q w) = (Ioc (0 : ℝ) 1).indicator fun q =>
        ∫⁻ x, ‖(Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator (Function.uncurry (F.V b)) (q, x) + f x‖ₑ ^ 2
          * ‖w.1 x‖ₑ ^ 2 ∂D.vol := by
      funext q
      by_cases hq : q ∈ Ioc (0 : ℝ) 1
      · rw [potm_eq F hq, indicator_of_mem hq, pot_eq_V]
        refine lintegral_congr fun x => ?_
        rw [indicator_of_mem (show (q, x) ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3) from ⟨hq, mem_univ x⟩)]
        rfl
      · rw [potm, indicator_of_notMem hq, indicator_of_notMem hq]
    rw [h3]
    refine Measurable.indicator ?_ measurableSet_Ioc
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × E3 =>
      ‖(Ioc (0 : ℝ) 1 ×ˢ (univ : Set E3)).indicator (Function.uncurry (F.V b)) p + f p.2‖ₑ ^ 2
        * ‖w.1 p.2‖ₑ ^ 2) ?_
    exact ((hV.add (hf.per.smooth.continuous.measurable.comp measurable_snd)).enorm.pow_const 2).mul
      (((Lp.stronglyMeasurable w.1).measurable.comp measurable_snd).enorm.pow_const 2)
  have h4 := measurable_uncurry_of_continuous_of_measurable (u := fun (w : D.H) (q : ℝ) => potm F f b q w)
    h1 h2
  exact h4.comp measurable_swap

/-- Weakly continuous curves have a lower semicontinuous norm. -/
theorem lsc_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : Set ℝ≥0}
    {w : ℝ≥0 → H} (h : ∀ v : H, ContinuousOn (fun s => (inner ℝ (w s) v : ℝ)) A) :
    LowerSemicontinuousOn (fun s => ‖w s‖ₑ ^ 2) A := by
  intro s₀ hs₀ y hy
  rcases eq_or_ne (w s₀) 0 with h0 | h0
  · simp [h0] at hy
  have hc : 0 < ‖w s₀‖ := norm_pos_iff.2 h0
  have h1 : ContinuousOn (fun s => ENNReal.ofReal ((inner ℝ (w s) (w s₀) : ℝ) / ‖w s₀‖) ^ 2) A :=
    (ENNReal.continuous_pow 2).comp_continuousOn
      (ENNReal.continuous_ofReal.comp_continuousOn ((h (w s₀)).div_const _))
  have h2 : ENNReal.ofReal ((inner ℝ (w s₀) (w s₀) : ℝ) / ‖w s₀‖) ^ 2 = ‖w s₀‖ₑ ^ 2 := by
    have e : ‖w s₀‖ ^ 2 / ‖w s₀‖ = ‖w s₀‖ := by field_simp
    rw [real_inner_self_eq_norm_sq, e, ofReal_norm]
  have h3 := (h1 s₀ hs₀).eventually (lt_mem_nhds (by simp only [h2]; exact hy))
  refine h3.mono fun s hs => lt_of_lt_of_le hs ?_
  refine pow_le_pow_left' ?_ 2
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hc]
  exact real_inner_le_norm _ _

theorem measurable_timeLInt_prog {Ω : Type} {m' : MeasurableSpace Ω} {s : ℝ≥0} {v : Iic s × Ω → ℝ≥0∞}
    (hv : Measurable v) : Measurable fun ω => ∫⁻ r in Icc (0 : ℝ) s,
      v (⟨min r.toNNReal s, min_le_right _ _⟩, ω) := by
  refine Measurable.lintegral_prod_left' (f := fun p : ℝ × Ω =>
    v (⟨min p.1.toNNReal s, min_le_right _ _⟩, p.2)) (hv.comp ?_)
  exact (Measurable.subtype_mk ((measurable_real_toNNReal.comp measurable_fst).min
    measurable_const)).prodMk measurable_snd

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- An integrated density of a progressive path is adapted. -/
theorem adapted_timeLInt {E : Type*} [MeasurableSpace E] {u : ℝ≥0 → Ω → E} (hu : IsProgressive ℱ u)
    {H : ℝ≥0 → E → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) (s : ℝ≥0) :
    Measurable[ℱ s] fun ω => timeLInt s fun r => H r (u r ω) := by
  have h1 : (fun ω => timeLInt s (fun r => H r (u r ω)))
      = fun ω => ∫⁻ r in Icc (0 : ℝ) s, (fun p : Iic s × Ω => H p.1 (u p.1 p.2))
          (⟨min r.toNNReal s, min_le_right _ _⟩, ω) := by
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [min_eq_left this]
  rw [h1]
  refine @measurable_timeLInt_prog Ω (ℱ s) s (fun p : Iic s × Ω => H p.1 (u p.1 p.2)) ?_
  exact hH.comp ((measurable_subtype_coe.comp measurable_fst).prodMk (hu s))

end NoFeller.Stp
