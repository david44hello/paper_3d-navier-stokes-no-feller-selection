-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Sobolev
public import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib

@[expose] public section

/-!
# Curves that are smooth in time with values in every `H^n`
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.ForcedHeat (cutSym isSymbol_cutSym isSymbol_cut_deriv)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology FourierTransform

/-! ### All spatial derivatives at once -/

/-- `f` is continuous on `I` with values in every `H^n`. -/
def RegI (I : Set ℝ) (f : ℝ → L2Scalar) : Prop := ∀ n, RegS n I f

theorem RegI.step {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegI I f) (l : Fin 3) : ∃ f', (∀ t ∈ I, IsDS l (f t) (f' t)) ∧ RegI I f' := by
  obtain ⟨f', h1, -⟩ := (h 1).2 l
  refine ⟨f', h1, fun n => ?_⟩
  obtain ⟨f'', h2, h3⟩ := (h (n + 1)).2 l
  exact h3.congr fun t ht => (h1 t ht).unique (h2 t ht)

/-- A tree of derivatives of a curve. -/
structure Tree (I : Set ℝ) (f : ℝ → L2Scalar) (D : List (Fin 3) → ℝ → L2Scalar) : Prop where
  nil : D [] = f
  deriv : ∀ w l, ∀ t ∈ I, IsDS l (D w t) (D (l :: w) t)
  reg : ∀ w, RegI I (D w)

theorem RegI.exists_tree {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegI I f) : ∃ D, Tree I f D := by
  choose! d hd1 hd2 using fun (l : Fin 3) (f : ℝ → L2Scalar) (h : RegI I f) => h.step l
  set D : List (Fin 3) → ℝ → L2Scalar := fun w => w.foldr (fun l g => d l g) f with hD
  have hreg : ∀ w, RegI I (D w) := by
    intro w
    induction w with
    | nil => exact h
    | cons l w ih => exact hd2 l _ ih
  exact ⟨D, rfl, fun w l => hd1 l _ (hreg w), hreg⟩

theorem Tree.at {I : Set ℝ} {f : ℝ → L2Scalar} {D : List (Fin 3) → ℝ → L2Scalar} (h : Tree I f D) {t : ℝ} (ht : t ∈ I) :
    ∀ w l, IsDS l (D w t) (D (l :: w) t) := fun w l => h.deriv w l t ht

theorem HasTwo.sub {f g : L2Scalar} {f₁ f₂ g₁ g₂ : Fin 3 → L2Scalar} (h : HasTwo f f₁ f₂) (h' : HasTwo g g₁ g₂) :
    HasTwo (f - g) (fun l => f₁ l - g₁ l) (fun l => f₂ l - g₂ l) := by
  have key : ∀ {l : Fin 3} {f f' g g' : L2Scalar}, IsDS l f f' → IsDS l g g' → IsDS l (f - g) (f' - g') := fun {l f f' g g'} a b => by
    have := a.add (b.smul (-1))
    simpa [sub_eq_add_neg] using this
  exact fun l => ⟨key (h l).1 (h' l).1, key (h l).2 (h' l).2⟩

theorem HasTwo.smul {f : L2Scalar} {f₁ f₂ : Fin 3 → L2Scalar} (h : HasTwo f f₁ f₂) (c : ℝ) :
    HasTwo (c • f) (fun l => c • f₁ l) (fun l => c • f₂ l) := fun l => ⟨(h l).1.smul c, (h l).2.smul c⟩

theorem cS_nonneg : 0 ≤ cS := norm_nonneg _

/-- The representatives form a smooth coefficient on compact time intervals. -/
theorem RegI.sc {I : Set ℝ} (hI : IsCompact I) {f : ℝ → L2Scalar} (h : RegI I f) : SC (fun t => rp (f t)) I := by
  obtain ⟨D, hD⟩ := h.exists_tree
  have e : ∀ t ∈ I, ∀ w, pdw w (rp (f t)) = rp (D w t) := fun t ht w => by
    have := HInf.pdw_rp (D := fun w => D w t) (hD.at ht) w
    rwa [show D [] t = f t from congrFun hD.nil t] at this
  have hc : ∀ w, ContinuousOn (D w) I := fun w => (hD.reg w 0)
  refine ⟨fun t ht => ?_, fun w => ?_, fun w => ?_⟩
  · have := HInf.contDiff (D := fun w => D w t) (hD.at ht) []
    rwa [show D [] t = f t from congrFun hD.nil t] at this
  · have h1 : ContinuousOn (fun q : ℝ × Space3 => rp (D w q.1) q.2) (I ×ˢ univ) := by
      rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hfst : Tendsto (fun q : ℝ × Space3 => q.1) (𝓝[I ×ˢ univ] (t₀, x₀)) (𝓝[I] t₀) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (t₀, x₀)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with q hq using hq.1⟩
      have a1 : ∀ w, Tendsto (fun q : ℝ × Space3 => ‖D w q.1 - D w t₀‖) (𝓝[I ×ˢ univ] (t₀, x₀)) (𝓝 0) := fun w =>
        (tendsto_iff_norm_sub_tendsto_zero.1 (hc w t₀ ht₀)).comp hfst
      have a2 : Tendsto (fun q : ℝ × Space3 => ‖rp (D w t₀) q.2 - rp (D w t₀) x₀‖) (𝓝[I ×ˢ univ] (t₀, x₀)) (𝓝 0) := by
        have h2 := (continuous_rp (hat_integrable (HInf.two (D := fun w => D w t₀) (hD.at ht₀) w)).1).tendsto x₀
        exact (tendsto_iff_norm_sub_tendsto_zero.1 h2).comp ((continuous_snd.tendsto (t₀, x₀)).mono_left nhdsWithin_le_nhds)
      have a3 := (((a1 w).add (tendsto_finsetSum Finset.univ fun l _ => a1 (l :: l :: w))).const_mul cS).add a2
      simp only [Finset.sum_const_zero, add_zero, mul_zero] at a3
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a3
      filter_upwards [self_mem_nhdsWithin] with q hq
      have ht : q.1 ∈ I := hq.1
      have b1 := HInf.two (D := fun w => D w q.1) (hD.at ht) w
      have b2 := HInf.two (D := fun w => D w t₀) (hD.at ht₀) w
      have b3 := abs_rp_le_two (b1.sub b2) q.2
      rw [rp_sub (hat_integrable b1).1 (hat_integrable b2).1] at b3
      calc ‖rp (D w q.1) q.2 - rp (D w t₀) x₀‖ ≤ ‖rp (D w q.1) q.2 - rp (D w t₀) q.2‖ + ‖rp (D w t₀) q.2 - rp (D w t₀) x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add b3 le_rfl
    exact h1.congr fun q hq => by simp only [e q.1 hq.1 w]
  · choose B hB using fun w => hI.exists_bound_of_continuousOn (hc w)
    refine ⟨cS * (B w + ∑ l : Fin 3, B (l :: l :: w)), fun t ht x => ?_⟩
    rw [e t ht w]
    refine (abs_rp_le_two (HInf.two (D := fun w => D w t) (hD.at ht) w) x).trans (mul_le_mul_of_nonneg_left ?_ cS_nonneg)
    exact add_le_add (hB w t ht) (Finset.sum_le_sum fun l _ => hB _ t ht)

theorem RegI.ae_rp {I : Set ℝ} {f : ℝ → L2Scalar} (h : RegI I f) {t : ℝ} (ht : t ∈ I) : f t =ᵐ[volume] rp (f t) := by
  obtain ⟨D, hD⟩ := h.exists_tree
  have := HInf.two (D := fun w => D w t) (hD.at ht) []
  rw [show D [] t = f t from congrFun hD.nil t] at this
  exact rp_ae (hat_integrable this).1

/-! ### Time derivatives -/

/-- `f` is `C^m` in time on `(a, b)`, with values in every `H^n` and all derivatives continuous on `[a, b]`. -/
def TReg (a b : ℝ) : ℕ → (ℝ → L2Scalar) → Prop
  | 0, f => RegI (Icc a b) f
  | m + 1, f => RegI (Icc a b) f ∧ ∃ f', (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) ∧ TReg a b m f'

variable {a b : ℝ}

theorem TReg.reg {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) : RegI (Icc a b) f := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

theorem TReg.pred {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b (m + 1) f) : TReg a b m f := by
  induction m generalizing f with
  | zero => exact h.1
  | succ m ih =>
    obtain ⟨f', h1, h2⟩ := h.2
    exact ⟨h.1, f', h1, ih h2⟩

theorem TReg.add {m : ℕ} {f g : ℝ → L2Scalar} (h : TReg a b m f) (h' : TReg a b m g) : TReg a b m fun t => f t + g t := by
  induction m generalizing f g with
  | zero => exact fun n => (h n).add (h' n)
  | succ m ih =>
    obtain ⟨f', h1, h2⟩ := h.2
    obtain ⟨g', h3, h4⟩ := h'.2
    exact ⟨fun n => (h.1 n).add (h'.1 n), _, fun t ht => (h1 t ht).add (h3 t ht), ih h2 h4⟩

theorem TReg.smul {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) (c : ℝ) : TReg a b m fun t => c • f t := by
  induction m generalizing f with
  | zero => exact fun n => (h n).smul c
  | succ m ih =>
    obtain ⟨f', h1, h2⟩ := h.2
    exact ⟨fun n => (h.1 n).smul c, _, fun t ht => (h1 t ht).const_smul c, ih h2⟩

theorem TReg.congr {m : ℕ} {f g : ℝ → L2Scalar} (h : TReg a b m f) (hg : ∀ t ∈ Icc a b, g t = f t) : TReg a b m g := by
  cases m with
  | zero => exact fun n => (h n).congr hg
  | succ m =>
    obtain ⟨f', h1, h2⟩ := h.2
    refine ⟨fun n => (h.1 n).congr hg, f', fun t ht => (h1 t ht).congr_of_eventuallyEq ?_, h2⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hg s (Ioo_subset_Icc_self hs)

theorem RegI.zero (I : Set ℝ) : RegI I fun _ => 0 := by
  intro n
  have h0 : ∀ l, IsDS l 0 0 := fun l => by
    unfold IsDS
    filter_upwards [hatL2_zero_ae] with ξ hξ
    rw [hξ, mul_zero]
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact ⟨continuousOn_const, fun l => ⟨fun _ => 0, fun t _ => h0 l, ih⟩⟩

theorem TReg.zero (m : ℕ) : TReg a b m fun _ => 0 := by
  induction m with
  | zero => exact RegI.zero _
  | succ m ih => exact ⟨RegI.zero _, fun _ => 0, fun t _ => hasDerivAt_const t 0, ih⟩

/-- Curves that do not depend on time. -/
theorem TReg.const (m : ℕ) {f : L2Scalar} (h : RegI (Icc a b) fun _ => f) : TReg a b m fun _ => f := by
  cases m with
  | zero => exact h
  | succ m => exact ⟨h, fun _ => 0, fun t _ => hasDerivAt_const t f, TReg.zero m⟩

theorem TReg.sum {m : ℕ} {ι : Type*} {s : Finset ι} {f : ι → ℝ → L2Scalar} (h : ∀ i ∈ s, TReg a b m (f i)) : TReg a b m fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TReg.zero m
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem TReg.mult {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) {σ : Space3 → ℂ} {B : ℝ} (hσ : IsSymbol σ B) :
    TReg a b m fun t => NavierStokesPrevalence.mult σ (f t) := by
  induction m generalizing f with
  | zero => exact fun n => (h n).mult hσ
  | succ m ih =>
    obtain ⟨f', h1, h2⟩ := h.2
    exact ⟨fun n => (h.1 n).mult hσ, _, fun t ht => (NavierStokesPrevalence.mult σ).hasFDerivAt.comp_hasDerivAt t (h1 t ht), ih h2⟩

theorem TReg.mulC {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) {c : Space3 → ℝ} (hc : SC (fun _ => c) (Icc a b)) :
    TReg a b m fun t => HeatDrift.mulB c (f t) := by
  induction m generalizing f with
  | zero => exact fun n => (h n).mulB hc
  | succ m ih =>
    obtain ⟨f', h1, h2⟩ := h.2
    exact ⟨fun n => (h.1 n).mulB hc, _, fun t ht => (HeatDrift.mulB c).hasFDerivAt.comp_hasDerivAt t (h1 t ht), ih h2⟩

/-- Functions are determined by their low frequencies. -/
theorem eq_of_cut {f g : L2Scalar} (h : ∀ N, NavierStokesPrevalence.mult (cutSym N) f = NavierStokesPrevalence.mult (cutSym N) g) : f = g := by
  refine hatL2_injective (Lp.ext ?_)
  filter_upwards [ae_all_iff.2 fun N => hatL2_mult (isSymbol_cutSym N) f, ae_all_iff.2 fun N => hatL2_mult (isSymbol_cutSym N) g] with ξ h1 h2
  obtain ⟨N, hN⟩ := (ForcedHeat.cutSym_eventually ξ).exists
  have h3 := h1 N
  rw [h N, h2 N, hN, one_mul, one_mul] at h3
  exact h3.symm

theorem IsDS.cut {l : Fin 3} {f f' : L2Scalar} (h : IsDS l f f') (N : ℕ) :
    NavierStokesPrevalence.mult (cutSym N) f' = NavierStokesPrevalence.mult (fun ξ => cutSym N ξ * derivSym l ξ) f := by
  refine hatL2_injective (Lp.ext ?_)
  filter_upwards [h, hatL2_mult (isSymbol_cutSym N) f', hatL2_mult (isSymbol_cut_deriv N l) f] with ξ h1 h2 h3
  rw [h2, h3, h1]; ring

/-- Spatial derivatives commute with the time derivative. -/
theorem hasDerivAt_IsDS {l : Fin 3} {f f' fl fl' : ℝ → L2Scalar} (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hfl' : ContinuousOn fl' (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (h1 : ∀ t ∈ Icc a b, IsDS l (f t) (fl t))
    (h2 : ∀ t ∈ Icc a b, IsDS l (f' t) (fl' t)) : ∀ t ∈ Ioo a b, HasDerivAt fl (fl' t) t := by
  intro t ht
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have key : ∀ s ∈ Icc a b, fl s = fl a + ∫ r in a..s, fl' r := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have i1 : IntervalIntegrable f' volume a s := (hf'.mono hsub).intervalIntegrable_of_Icc hs.1
    have i2 : IntervalIntegrable fl' volume a s := (hfl'.mono hsub).intervalIntegrable_of_Icc hs.1
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hf.mono hsub) (fun r hr => hd r ⟨hr.1, hr.2.trans_le hs.2⟩) i1
    refine eq_of_cut fun N => ?_
    rw [map_add, (h1 s hs).cut N, (h1 a ha).cut N, ← ContinuousLinearMap.intervalIntegral_comp_comm _ i2]
    have e : ∫ r in a..s, NavierStokesPrevalence.mult (cutSym N) (fl' r) = ∫ r in a..s, NavierStokesPrevalence.mult (fun ξ => cutSym N ξ * derivSym l ξ) (f' r) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      exact (h2 r (hsub hr)).cut N
    rw [e, ContinuousLinearMap.intervalIntegral_comp_comm _ i1, h3, map_sub]; abel
  have h4 : HasDerivAt (fun s => fl a + ∫ r in a..s, fl' r) (fl' t) t := by
    refine (intervalIntegral.integral_hasDerivAt_right ((hfl'.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le) ?_ ?_).const_add _
    · exact ⟨Icc a b, Icc_mem_nhds ht.1 ht.2, hfl'.aestronglyMeasurable measurableSet_Icc⟩
    · exact hfl'.continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact key s (Ioo_subset_Icc_self hs)

theorem TReg.deriv {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) (l : Fin 3) :
    ∃ f', (∀ t ∈ Icc a b, IsDS l (f t) (f' t)) ∧ TReg a b m f' := by
  induction m generalizing f with
  | zero => exact RegI.step h l
  | succ m ih =>
    obtain ⟨g, h1, h2⟩ := h.2
    obtain ⟨fl, h3, h4⟩ := RegI.step h.1 l
    obtain ⟨gl, h5, h6⟩ := ih h2
    exact ⟨fl, h3, h4, gl, hasDerivAt_IsDS (h.1 0) (h2.reg 0) (h6.reg 0) h1 h3 h5, h6⟩

/-- Time derivatives in the supremum norm. -/
theorem TReg.sup_deriv {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) {f' : ℝ → L2Scalar} (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : TReg a b 0 f') {t : ℝ} (ht : t ∈ Ioo a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x, |rp (f s) x - rp (f t) x - (s - t) * rp (f' t) x| ≤ ε * |s - t| := by
  obtain ⟨D, hD⟩ := h.reg.exists_tree
  obtain ⟨D', hD'⟩ := RegI.exists_tree hf'
  have hder : ∀ w, ∀ t ∈ Ioo a b, HasDerivAt (D w) (D' w t) t := by
    intro w
    induction w with
    | nil => rw [hD.nil, hD'.nil]; exact hd
    | cons l w ih => exact hasDerivAt_IsDS (hD.reg w 0) (hD'.reg w 0) (hD'.reg _ 0) ih (hD.deriv w l) (hD'.deriv w l)
  have hcS := cS_nonneg
  set η := ε / (4 * (cS + 1)) with hη
  have hη0 : 0 < η := by positivity
  have ho : ∀ w, ∀ᶠ s in 𝓝 t, ‖D w s - D w t - (s - t) • D' w t‖ ≤ η * |s - t| := fun w => by
    have := (hasDerivAt_iff_isLittleO.1 (hder w t ht)).def hη0
    simpa using this
  filter_upwards [ho [], eventually_all.2 fun l : Fin 3 => ho [l, l], Ioo_mem_nhds ht.1 ht.2] with s h1 h2 hs x
  have hs' := Ioo_subset_Icc_self hs
  have ht' := Ioo_subset_Icc_self ht
  have a1 := HInf.two (D := fun w => D w s) (hD.at hs') []
  have a2 := HInf.two (D := fun w => D w t) (hD.at ht') []
  have a3 := (HInf.two (D := fun w => D' w t) (hD'.at ht') []).smul (s - t)
  have b := abs_rp_le_two ((a1.sub a2).sub a3) x
  rw [rp_sub (hat_integrable (a1.sub a2)).1 (hat_integrable a3).1, rp_sub (hat_integrable a1).1 (hat_integrable a2).1] at b
  have hsm : rp ((s - t) • D' [] t) x = (s - t) * rp (D' [] t) x := by
    unfold rp
    have e1 : 𝓕 (hatL2 ((s - t) • D' [] t) : Space3 → ℂ) (-x) = ((s - t : ℝ) : ℂ) * 𝓕 (hatL2 (D' [] t) : Space3 → ℂ) (-x) := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hatL2_smul_ae (s - t) (D' [] t)] with ξ hξ
      rw [hξ, mul_smul_comm]
    rw [e1, Complex.re_ofReal_mul]
  rw [hsm] at b
  simp only [hD.nil, hD'.nil] at b h1
  refine b.trans ?_
  have hsum : ∑ l : Fin 3, ‖D [l, l] s - D [l, l] t - (s - t) • D' [l, l] t‖ ≤ 3 * (η * |s - t|) := by
    refine (Finset.sum_le_sum fun l _ => h2 l).trans (le_of_eq ?_); simp
  calc cS * (‖f s - f t - (s - t) • f' t‖ + ∑ l : Fin 3, ‖D [l, l] s - D [l, l] t - (s - t) • D' [l, l] t‖)
      ≤ cS * (η * |s - t| + 3 * (η * |s - t|)) := mul_le_mul_of_nonneg_left (add_le_add h1 hsum) hcS
    _ = ε * |s - t| * (cS / (cS + 1)) := by rw [hη]; field_simp; ring
    _ ≤ ε * |s - t| := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))

/-- The operator of multiplication by a curve is differentiable in norm. -/
theorem TReg.hasDerivAt_mulB {m : ℕ} {f : ℝ → L2Scalar} (h : TReg a b m f) {f' : ℝ → L2Scalar} (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : TReg a b 0 f') {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt (fun t => HeatDrift.mulB (rp (f t))) (HeatDrift.mulB (rp (f' t))) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C, -, hC⟩ := (h.reg.sc isCompact_Icc).isBddMeas
  obtain ⟨C', -, hC'⟩ := (RegI.sc isCompact_Icc hf').isBddMeas
  filter_upwards [h.sup_deriv hd hf' ht hε, Ioo_mem_nhds ht.1 ht.2] with s h1 hs
  have hs' := Ioo_subset_Icc_self hs
  have ht' := Ioo_subset_Icc_self ht
  rw [Real.norm_eq_abs]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have e : (HeatDrift.mulB (rp (f s)) - HeatDrift.mulB (rp (f t)) - (s - t) • HeatDrift.mulB (rp (f' t))) g =
      HeatDrift.mulB (rp (f s)) g - HeatDrift.mulB (rp (f t)) g - (s - t) • HeatDrift.mulB (rp (f' t)) g := rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub (HeatDrift.mulB (rp (f s)) g - HeatDrift.mulB (rp (f t)) g) ((s - t) • HeatDrift.mulB (rp (f' t)) g),
    Lp.coeFn_sub (HeatDrift.mulB (rp (f s)) g) (HeatDrift.mulB (rp (f t)) g), Lp.coeFn_smul (s - t) (HeatDrift.mulB (rp (f' t)) g),
    mulB_ae (hC s hs') g, mulB_ae (hC t ht') g, mulB_ae (hC' t ht') g] with x a1 a2 a3 a4 a5 a6
  rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Pi.smul_apply, a4, a5, a6, smul_eq_mul,
    show rp (f s) x * g x - rp (f t) x * g x - (s - t) * (rp (f' t) x * g x) = (rp (f s) x - rp (f t) x - (s - t) * rp (f' t) x) * g x by ring,
    norm_mul]
  exact mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg _)

/-- Products of smooth curves are smooth. -/
theorem TReg.prod {m : ℕ} {f g : ℝ → L2Scalar} (hf : TReg a b m f) (hg : TReg a b m g) :
    TReg a b m fun t => HeatDrift.mulB (rp (f t)) (g t) := by
  induction m generalizing f g with
  | zero => exact fun n => (hg n).mulB (RegI.sc isCompact_Icc hf)
  | succ m ih =>
    obtain ⟨f', h1, h2⟩ := hf.2
    obtain ⟨g', h3, h4⟩ := hg.2
    refine ⟨fun n => (hg.reg n).mulB (RegI.sc isCompact_Icc hf.reg), _, fun t ht => ?_, (ih h2 hg.pred).add (ih hf.pred h4)⟩
    exact (hf.hasDerivAt_mulB h1 h2.reg ht).clm_apply (h3 t ht)

end NoFeller.Spectral
