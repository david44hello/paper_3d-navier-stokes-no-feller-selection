-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Grad
import Mathlib

@[expose] public section

/-!
# Translations and difference quotients in `L²(ℝ³)`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.HeatDrift renaming dil → dl
open NavierStokesPrevalence.ForcedHeat (IsDeriv fieldMult cutSym isSymbol_cutSym isSymbol_cut_deriv compL2_fieldMult
  fieldMult_fieldMult inner_fieldMult cutSym_mul_of_le conj_cutSym)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology ComplexConjugate SchwartzMap FourierTransform

/-! ### Weak derivatives of scalars -/

/-- `f'` is the weak derivative `∂_l f`, in terms of the transforms. -/
def IsDS (l : Fin 3) (f f' : L2Scalar) : Prop := hatL2 f' =ᵐ[volume] fun ξ => derivSym l ξ * hatL2 f ξ

theorem isDeriv_iff {l : Fin 3} {u w : L2Field} : IsDeriv l u w ↔ ∀ j, IsDS l (compL2 j u) (compL2 j w) := Iff.rfl

theorem IsDS.unique {l : Fin 3} {f f' f'' : L2Scalar} (h : IsDS l f f') (h' : IsDS l f f'') : f' = f'' :=
  hatL2_injective (Lp.ext (h.trans h'.symm))

theorem IsDS.add {l : Fin 3} {f f' g g' : L2Scalar} (h : IsDS l f f') (h' : IsDS l g g') : IsDS l (f + g) (f' + g') := by
  unfold IsDS at *
  filter_upwards [h, h', hatL2_add_ae f g, hatL2_add_ae f' g'] with ξ h1 h2 h3 h4
  rw [h4, h3, h1, h2]; ring

theorem IsDS.smul {l : Fin 3} {f f' : L2Scalar} (h : IsDS l f f') (c : ℝ) : IsDS l (c • f) (c • f') := by
  unfold IsDS at *
  filter_upwards [h, hatL2_smul_ae c f, hatL2_smul_ae c f'] with ξ h1 h2 h3
  rw [h3, h2, h1]; ring

/-! ### Translations -/

/-- The symbol `e^{2πi e·ξ}` of the translation by `e`. -/
noncomputable def trSym (e ξ : Space3) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ ξ e : ℝ) * Complex.I)

theorem isSymbol_trSym (e : Space3) : IsSymbol (trSym e) 1 where
  measurable := by unfold trSym; fun_prop
  bound ξ := by rw [trSym, Complex.norm_exp_ofReal_mul_I]
  herm ξ := by
    unfold trSym
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
    congr 1; push_cast; ring

/-- The translation `f(· + e)` of a scalar. -/
noncomputable def trS (e : Space3) : L2Scalar →L[ℝ] L2Scalar := mult (trSym e)

theorem trS_ae (e : Space3) (f : L2Scalar) : trS e f =ᵐ[volume] fun x => f (x + e) := by
  have hmp : MeasurePreserving (fun x : Space3 => x + e) volume volume := measurePreserving_add_right volume e
  have hmem : MemLp (fun x : Space3 => f (x + e)) 2 volume := (Lp.memLp f).comp_measurePreserving hmp
  set g : L2Scalar := hmem.toLp _ with hg
  have hgae : g =ᵐ[volume] fun x => f (x + e) := hmem.coeFn_toLp
  have key : hatL2 g =ᵐ[volume] fun ξ => trSym e ξ * hatL2 f ξ := by
    refine hatL2_ae_eq_of_forall g ((symbol_memLp_mul (isSymbol_trSym e) (Lp.memLp (hatL2 f))).locallyIntegrable one_le_two) ?_
    intro ψ _ hψ
    have hsm : ContDiff ℝ ∞ fun ξ : Space3 => ψ ξ * trSym e ξ := by
      refine ψ.smooth'.mul ?_
      unfold trSym
      have h1 : ContDiff ℝ ∞ fun ξ : Space3 => ((2 * Real.pi * inner ℝ ξ e : ℝ) : ℂ) * Complex.I :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul contDiff_const
      exact h1.cexp
    have hcs : HasCompactSupport fun ξ : Space3 => ψ ξ * trSym e ξ := hψ.mul_right
    set Ψ : 𝓢(Space3, ℂ) := hcs.toSchwartzMap hsm with hΨ
    have hΨx : ∀ ξ, Ψ ξ = ψ ξ * trSym e ξ := fun ξ => rfl
    have h2 : ∀ x : Space3, 𝓕 Ψ x = 𝓕 ψ (x - e) := by
      intro x
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [hΨx, smul_eq_mul, trSym]
      rw [mul_comm (ψ v), ← mul_assoc, ← Complex.exp_add, inner_sub_right]
      congr 2; push_cast; ring
    have h3 := integral_mul_hatL2 f Ψ
    have e1 : ∫ x : Space3, 𝓕 ψ x * (g x : ℂ) = ∫ x : Space3, 𝓕 ψ x * (f (x + e) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hgae] with x hx
      rw [hx]
    have e2 : ∫ x : Space3, 𝓕 ψ x * (f (x + e) : ℂ) = ∫ x : Space3, 𝓕 ψ (x - e) * (f x : ℂ) := by
      rw [← integral_add_right_eq_self (fun x : Space3 => 𝓕 ψ (x - e) * (f x : ℂ)) e]
      simp only [add_sub_cancel_right]
    rw [e1, e2]
    simp_rw [← h2, ← h3, hΨx, mul_assoc]
  have h1 : trS e f = g := mult_eq_of_ae (isSymbol_trSym e) key
  rw [h1]; exact hgae

/-- The translation of a field. -/
noncomputable def trF (e : Space3) : L2Field →L[ℝ] L2Field := fieldMult (trSym e)

theorem compL2_trF (e : Space3) (u : L2Field) (i : Fin 3) : compL2 i (trF e u) = trS e (compL2 i u) := compL2_fieldMult _ u i

theorem norm_trF_le (e : Space3) (u : L2Field) : ‖trF e u‖ ≤ ‖u‖ := ForcedHeat.norm_fieldMult_le (isSymbol_trSym e) u

theorem norm_trS_le (e : Space3) (f : L2Scalar) : ‖trS e f‖ ≤ ‖f‖ := by
  have := (mult (trSym e)).le_of_opNorm_le (norm_mult_le (isSymbol_trSym e)) f
  rwa [one_mul] at this

/-- The translation of a tensor. -/
noncomputable def trT (e : Space3) (g : Ten) : Ten := fun j k => trS e (g j k)

theorem heatV_trF {t : ℝ} (ht : 0 ≤ t) (e : Space3) (u : L2Field) : trF e (heatV t u) = heatV t (trF e u) := by
  refine L2Field_ext fun i => ?_
  rw [compL2_trF, compL2_heatV, compL2_heatV, compL2_trF, trS, ForcedHeat.mult_comm_apply (isSymbol_trSym e) (isSymbol_heatSym ht)]

theorem driftT_trT {t : ℝ} (ht : 0 < t) (e : Space3) (g : Ten) : trF e (driftT t g) = driftT t (trT e g) := by
  rw [driftT_apply, driftT_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => L2Field_ext fun i => ?_
  rw [compL2_trF, compL2_driftJK, compL2_driftJK, trS, ForcedHeat.mult_comm_apply (isSymbol_trSym e) (isSymbol_driftSym ht i j k)]
  rfl

/-! ### Difference quotients -/

/-- `(e^{ix} - 1)/(ix)`. -/
noncomputable def dqF (x : ℝ) : ℂ := if x = 0 then 1 else (Complex.exp (x * Complex.I) - 1) / (x * Complex.I)

theorem dqF_mul (x : ℝ) : dqF x * (x * Complex.I) = Complex.exp (x * Complex.I) - 1 := by
  unfold dqF
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ (mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero)

theorem norm_dqF_le (x : ℝ) : ‖dqF x‖ ≤ 1 := by
  unfold dqF
  split_ifs with h
  · simp
  · have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    rw [mul_comm] at h1
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, div_le_one (norm_pos_iff.2 h)]
    exact h1

theorem tendsto_dqF : Tendsto dqF (𝓝 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I)) Complex.I 0 := by
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have h3 := h2.cexp
    simpa using h3
  have h4 := hasDerivAt_iff_tendsto_slope.1 h1
  have h5 : Tendsto (fun x : ℝ => slope (fun x : ℝ => Complex.exp (x * Complex.I)) 0 x / Complex.I) (𝓝[≠] 0) (𝓝 1) := by
    have := h4.div_const Complex.I
    rwa [div_self Complex.I_ne_zero] at this
  rw [← nhdsNE_sup_pure]
  refine Tendsto.sup (h5.congr' ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    have h6 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    rw [slope_def_module, dqF, ite_eq_right hx0, sub_zero, Complex.real_smul]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast
    field_simp
  · rw [tendsto_pure_left]
    intro s hs
    have : dqF 0 = 1 := by simp [dqF]
    rw [this]; exact mem_of_mem_nhds hs

theorem dqF_neg (x : ℝ) : dqF (-x) = conj (dqF x) := by
  unfold dqF
  by_cases h : x = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.2 h), map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf

theorem measurable_dqF : Measurable dqF := by
  unfold dqF
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

/-- The symbol of the average of the translations between `0` and `h e_l`. -/
noncomputable def avSym (l : Fin 3) (h : ℝ) (ξ : Space3) : ℂ := dqF (2 * Real.pi * h * ξ l)

theorem isSymbol_avSym (l : Fin 3) (h : ℝ) : IsSymbol (avSym l h) 1 where
  measurable := measurable_dqF.comp ((measurable_coord l).const_mul _)
  bound _ := norm_dqF_le _
  herm ξ := by unfold avSym; rw [PiLp.neg_apply, mul_neg, dqF_neg]

/-- The average of the translations between `0` and `h e_l`. -/
noncomputable def avS (l : Fin 3) (h : ℝ) : L2Scalar →L[ℝ] L2Scalar := mult (avSym l h)

theorem norm_avS_le (l : Fin 3) (h : ℝ) : ‖avS l h‖ ≤ 1 := norm_mult_le (isSymbol_avSym l h)

theorem trSym_basis (l : Fin 3) (h : ℝ) (ξ : Space3) : trSym (h • basis3 l) ξ - 1 = h * (avSym l h ξ * derivSym l ξ) := by
  have h1 := dqF_mul (2 * Real.pi * h * ξ l)
  unfold trSym avSym derivSym
  rw [real_inner_smul_right, inner_basis3, show 2 * Real.pi * (h * ξ l) = 2 * Real.pi * h * ξ l by ring, ← h1]
  push_cast; ring

/-- The difference quotient of a function with a weak derivative is the average of the derivative. -/
theorem dq_eq {l : Fin 3} {f f' : L2Scalar} (hf : IsDS l f f') (h : ℝ) : trS (h • basis3 l) f - f = h • avS l h f' := by
  refine hatL2_injective (Lp.ext ?_)
  filter_upwards [hatL2_sub_ae (trS (h • basis3 l) f) f, hatL2_smul_ae h (avS l h f'), hatL2_mult (isSymbol_trSym (h • basis3 l)) f,
    hatL2_mult (isSymbol_avSym l h) f', hf] with ξ h1 h2 h3 h4 h5
  rw [h1, h2]
  have h6 : hatL2 (trS (h • basis3 l) f) ξ = trSym (h • basis3 l) ξ * hatL2 f ξ := h3
  have h7 : hatL2 (avS l h f') ξ = avSym l h ξ * hatL2 f' ξ := h4
  rw [h6, h7, h5]
  linear_combination hatL2 f ξ * trSym_basis l h ξ

theorem tendsto_avSym (l : Fin 3) (ξ : Space3) {ι : Type*} {F : Filter ι} {h : ι → ℝ} (hh : Tendsto h F (𝓝 0)) :
    Tendsto (fun n => avSym l (h n) ξ) F (𝓝 1) := by
  refine tendsto_dqF.comp ?_
  have := (hh.const_mul (2 * Real.pi)).mul_const (ξ l)
  simpa using this

theorem tendsto_avS (l : Fin 3) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (f : L2Scalar) :
    Tendsto (fun n => avS l (h n) f) atTop (𝓝 f) := by
  have h1 := tendsto_mult (l := atTop) (m := fun n => avSym l (h n)) (m₀ := fun _ => 1) (B := 1)
    (Eventually.of_forall fun n => isSymbol_avSym l (h n)) isSymbol_one (Eventually.of_forall fun ξ => tendsto_avSym l ξ hh) f
  rwa [mult_one] at h1

/-- Convergence of difference quotients gives a weak derivative. -/
theorem isDS_of_dq {l : Fin 3} {f w : L2Scalar} {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hw : Tendsto (fun n => (h n)⁻¹ • (trS (h n • basis3 l) f - f)) atTop (𝓝 w)) : IsDS l f w := by
  have key : ∀ N, mult (cutSym N) w = mult (fun ξ => cutSym N ξ * derivSym l ξ) f := by
    intro N
    have h1 : Tendsto (fun n => mult (cutSym N) ((h n)⁻¹ • (trS (h n • basis3 l) f - f))) atTop (𝓝 (mult (cutSym N) w)) :=
      ((mult (cutSym N)).continuous.tendsto _).comp hw
    have hs : ∀ n, IsSymbol (fun ξ => avSym l (h n) ξ * (cutSym N ξ * derivSym l ξ)) (1 * (2 * Real.pi * N)) := fun n =>
      isSymbol_mul' (isSymbol_avSym l (h n)) (isSymbol_cut_deriv N l)
    have h2 := tendsto_mult (l := atTop) (Eventually.of_forall hs) (by simpa using isSymbol_cut_deriv N l)
      (Eventually.of_forall fun ξ => by
        have := (tendsto_avSym l ξ hh).mul_const (cutSym N ξ * derivSym l ξ)
        rwa [one_mul] at this) f
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    refine hatL2_injective (Lp.ext ?_)
    filter_upwards [hatL2_mult (hs n) f, hatL2_mult (isSymbol_cutSym N) ((h n)⁻¹ • (trS (h n • basis3 l) f - f)),
      hatL2_smul_ae (h n)⁻¹ (trS (h n • basis3 l) f - f), hatL2_sub_ae (trS (h n • basis3 l) f) f,
      hatL2_mult (isSymbol_trSym (h n • basis3 l)) f] with ξ a b c d e
    have e' : hatL2 (trS (h n • basis3 l) f) ξ = trSym (h n • basis3 l) ξ * hatL2 f ξ := e
    rw [a, b, c, d, e']
    have h3 := trSym_basis l (h n) ξ
    have h4 : ((h n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne n
    have h5 : trSym (h n • basis3 l) ξ * hatL2 f ξ - hatL2 f ξ = (trSym (h n • basis3 l) ξ - 1) * hatL2 f ξ := by ring
    rw [h5, h3]
    push_cast
    field_simp
  unfold IsDS
  have h1 := fun N => hatL2_mult (isSymbol_cutSym N) w
  have h2 := fun N => hatL2_mult (isSymbol_cut_deriv N l) f
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ξ h3 h4
  obtain ⟨N, hN⟩ := (ForcedHeat.cutSym_eventually ξ).exists
  have h5 := h3 N
  rw [key N, h4 N, hN, one_mul, one_mul] at h5
  exact h5.symm

/-- Strong convergence of contractions to the identity is uniform along continuous curves on compact sets. -/
theorem tendstoUniformlyOn_of_strong {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℕ → E →L[ℝ] E}
    (hA : ∀ n, ‖A n‖ ≤ 1) (hs : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 x)) {I : Set X} (hI : IsCompact I) {F : X → E}
    (hF : ContinuousOn F I) : TendstoUniformlyOn (fun n t => A n (F t)) F atTop I := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hI, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε t₀ ht₀
  refine ⟨{t | dist (F t) (F t₀) < ε / 3}, (hF t₀ ht₀).eventually (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (hs (F t₀))) (ε / 3) (by positivity)] with n hn t ht
  have h1 : dist (F t) (F t₀) < ε / 3 := ht
  have h2 : dist (A n (F t)) (A n (F t₀)) ≤ dist (F t) (F t₀) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have := (A n).le_of_opNorm_le (hA n) (F t - F t₀)
    rwa [one_mul] at this
  calc dist (F t) (A n (F t)) ≤ dist (F t) (F t₀) + dist (F t₀) (A n (F t₀)) + dist (A n (F t₀)) (A n (F t)) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (F t₀) (A n (F t₀)), dist_comm (A n (F t₀)) (A n (F t))]; linarith

end NoFeller.Spectral
