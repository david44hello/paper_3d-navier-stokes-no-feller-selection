-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Words
import Mathlib

@[expose] public section

/-!
# Compactness of curves of smooth functions in every `H^k`, and a uniform lower bound on a ball
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### Multilinear maps are controlled by their values on the basis -/

theorem sum_basis3 (v : E3) : v = ∑ k, v k • basis3 k := by
  ext i; simp [basis3, Fin.sum_univ_three]; fin_cases i <;> simp

theorem norm_multilinear_le {k : ℕ} (T : E3 [×k]→L[ℝ] E3) : ‖T‖ ≤ ∑ w : Fin k → Fin 3, ∑ i, |T (fun j => basis3 (w j)) i| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have h1 : T m = ∑ w : Fin k → Fin 3, (∏ j, m j (w j)) • T fun j => basis3 (w j) := by
    conv_lhs => rw [show m = fun j => ∑ l, m j l • basis3 l from funext fun j => sum_basis3 (m j)]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun w _ => T.map_smul_univ _ _
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · set u := T fun j => basis3 (w j)
    conv_lhs => rw [sum_basis3 u]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, norm_basis3, mul_one, Real.norm_eq_abs]
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    gcongr with j _
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _

theorem exists_word {k : ℕ} (w : Fin k → Fin 3) : ∃ l : List (Fin 3), ∀ (g : E3 → E3), ContDiff ℝ ∞ g → ∀ x i,
    (iteratedFDeriv ℝ k g x fun j => basis3 (w j)) i = pdw l (fun y => g y i) x := by
  obtain ⟨l, hl, hw⟩ : ∃ (l : List (Fin 3)) (h : l.length = k), w = fun j => l.get (Fin.cast h.symm j) :=
    ⟨List.ofFn w, List.length_ofFn, by funext j; simp⟩
  subst hl
  refine ⟨l, fun g hg x i => ?_⟩
  rw [hw]; exact iteratedFDeriv_word hg i l x

/-! ### Curves of smooth functions -/

/-- A curve of smooth functions whose derivatives are continuous curves in `L²`. -/
structure SmC (β : ℝ → E3 → E3) (I : Set ℝ) : Prop where
  smooth : ∀ t ∈ I, ContDiff ℝ ∞ (β t)
  word : ∀ i w, ∃ D : ℝ → L2Scalar, ContinuousOn D I ∧ ∀ t ∈ I, D t =ᵐ[volume] pdw w fun y => β t y i

variable {β : ℝ → E3 → E3} {I : Set ℝ}

theorem continuous_iter {g : E3 → E3} (hg : ContDiff ℝ ∞ g) (k : ℕ) : Continuous (iteratedFDeriv ℝ k g) :=
  hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)

theorem SmC.memLp (h : SmC β I) {t : ℝ} (ht : t ∈ I) (k : ℕ) : MemLp (iteratedFDeriv ℝ k (β t)) 2 (volume : Measure E3) := by
  choose l hl using fun w : Fin k → Fin 3 => exists_word w
  have h1 : MemLp (fun x => ∑ w : Fin k → Fin 3, ∑ i, |pdw (l w) (fun y => β t y i) x|) 2 (volume : Measure E3) := by
    refine memLp_finsetSum _ fun w _ => memLp_finsetSum _ fun i _ => ?_
    obtain ⟨D, -, hD⟩ := h.word i (l w)
    exact ((memLp_congr_ae (hD t ht)).1 (Lp.memLp _)).abs
  refine h1.mono' (continuous_iter (h.smooth t ht) k).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  refine (norm_multilinear_le _).trans (le_of_eq ?_)
  simp only [hl _ _ (h.smooth t ht)]

open Classical in
/-- The class of a derivative. -/
noncomputable def clK (k : ℕ) (g : E3 → E3) : Lp (E3 [×k]→L[ℝ] E3) 2 (volume : Measure E3) :=
  if h : MemLp (iteratedFDeriv ℝ k g) 2 (volume : Measure E3) then h.toLp _ else 0

theorem clK_ae {k : ℕ} {g : E3 → E3} (h : MemLp (iteratedFDeriv ℝ k g) 2 (volume : Measure E3)) : clK k g =ᵐ[volume] iteratedFDeriv ℝ k g := by
  rw [clK, dite_eq_left h]; exact h.coeFn_toLp

theorem SmC.dist_le (h : SmC β I) (k : ℕ) : ∃ (n : ℕ) (D : Fin n → ℝ → L2Scalar), (∀ m, ContinuousOn (D m) I) ∧
    ∀ t ∈ I, ∀ s ∈ I, ‖clK k (β t) - clK k (β s)‖ ≤ ∑ m, ‖D m t - D m s‖ := by
  choose l hl using fun w : Fin k → Fin 3 => exists_word w
  choose D hDc hD using fun (q : (Fin k → Fin 3) × Fin 3) => h.word q.2 (l q.1)
  let e := Fintype.equivFin ((Fin k → Fin 3) × Fin 3)
  refine ⟨_, fun m => D (e.symm m), fun m => hDc _, fun t ht s hs => ?_⟩
  rw [Equiv.sum_comp e.symm fun q => ‖D q t - D q s‖]
  have hp : ∀ᵐ x, ‖(clK k (β t) - clK k (β s) : Lp (E3 [×k]→L[ℝ] E3) 2 (volume : Measure E3)) x‖ ≤ ‖∑ q, ‖(D q t - D q s : L2Scalar) x‖‖ := by
    filter_upwards [Lp.coeFn_sub (clK k (β t)) (clK k (β s)), clK_ae (h.memLp ht k), clK_ae (h.memLp hs k), eventually_all.2 fun q => hD q t ht,
      eventually_all.2 fun q => hD q s hs, eventually_all.2 fun q => Lp.coeFn_sub (D q t) (D q s)] with x a b c d e' g
    rw [a, Pi.sub_apply, b, c, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine (norm_multilinear_le _).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
    rw [g (w, i), Pi.sub_apply, d (w, i), e' (w, i), Real.norm_eq_abs, ← hl w _ (h.smooth t ht), ← hl w _ (h.smooth s hs)]; rfl
  have h1 : MemLp (fun x => ∑ q, ‖(D q t - D q s : L2Scalar) x‖) 2 (volume : Measure E3) := memLp_finsetSum _ fun q _ => (Lp.memLp _).norm
  have h2 : ‖clK k (β t) - clK k (β s)‖ ≤ ‖h1.toLp _‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hp, h1.coeFn_toLp] with x a b; rw [b]; exact a)
  refine h2.trans ?_
  have h3 : h1.toLp _ = ∑ q, ((Lp.memLp (D q t - D q s)).norm).toLp _ := by
    refine Lp.ext (h1.coeFn_toLp.trans ?_)
    have h4 := Lp.coeFn_finsetSum Finset.univ fun q => ((Lp.memLp (D q t - D q s)).norm).toLp _
    filter_upwards [h4, eventually_all.2 fun q => ((Lp.memLp (D q t - D q s)).norm).coeFn_toLp] with x a b
    rw [a, Finset.sum_apply]; exact Finset.sum_congr rfl fun q _ => (b q).symm
  rw [h3]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [Lp.norm_toLp, eLpNorm_norm]
  · exact le_of_eq rfl
  · exact Lp.aestronglyMeasurable _

theorem SmC.continuousOn_clK (h : SmC β I) (k : ℕ) : ContinuousOn (fun t => clK k (β t)) I := by
  obtain ⟨n, D, hD, h1⟩ := h.dist_le k
  intro t ht
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun s => ∑ m, ‖D m s - D m t‖) (𝓝[I] t) (𝓝 (∑ _m : Fin n, (0 : ℝ))) :=
    tendsto_finsetSum _ fun m _ => tendsto_iff_norm_sub_tendsto_zero.1 (hD m t ht)
  rw [Finset.sum_const_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with s hs using h1 s hs t ht

/-- The derivatives of a linear combination. -/
theorem iter_comb {g g' : E3 → E3} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (a b : ℝ) (k : ℕ) (x : E3) :
    iteratedFDeriv ℝ k (fun y => a • g y + b • g' y) x = a • iteratedFDeriv ℝ k g x + b • iteratedFDeriv ℝ k g' x := by
  have h1 : ContDiffAt ℝ k g x := (hg.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ k g' x := (hg'.of_le (by exact_mod_cast le_top)).contDiffAt
  have e1 : iteratedFDeriv ℝ k (a • g + b • g') x = iteratedFDeriv ℝ k (a • g) x + iteratedFDeriv ℝ k (b • g') x :=
    iteratedFDeriv_add_apply (h1.const_smul a) (h2.const_smul b)
  have e2 := iteratedFDeriv_const_smul_apply (a := a) h1
  have e3 := iteratedFDeriv_const_smul_apply (a := b) h2
  have e4 : iteratedFDeriv ℝ k (fun y => a • g y + b • g' y) x = iteratedFDeriv ℝ k (a • g + b • g') x := rfl
  rw [e4, e1, e2, e3]

/-- A curve that runs in a compact set of combinations of two regular curves has a compact range. -/
theorem compactRange_of {β₁ β₂ : ℝ → E3 → E3} (h₁ : SmC β₁ I) (h₂ : SmC β₂ I) (hI : IsCompact I) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {B : ℝ → E3 → E3} (hB : ∀ τ, ∃ c ∈ S, ∃ t ∈ I, B τ = fun y => c.1 • β₁ t y + c.2 • β₂ t y) : CompactRange B := by
  intro k
  have e : ∀ c : ℝ × ℝ, ∀ t ∈ I, (c.1 • clK k (β₁ t) + c.2 • clK k (β₂ t) : Lp (E3 [×k]→L[ℝ] E3) 2 (volume : Measure E3)) =ᵐ[volume]
      iteratedFDeriv ℝ k fun y => c.1 • β₁ t y + c.2 • β₂ t y := fun c t ht => by
    filter_upwards [Lp.coeFn_add (c.1 • clK k (β₁ t)) (c.2 • clK k (β₂ t)), Lp.coeFn_smul c.1 (clK k (β₁ t)), Lp.coeFn_smul c.2 (clK k (β₂ t)),
      clK_ae (h₁.memLp ht k), clK_ae (h₂.memLp ht k)] with x a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4, a5, iter_comb (h₁.smooth t ht) (h₂.smooth t ht)]
  refine ⟨fun τ => ?_, ?_⟩
  · obtain ⟨c, -, t, ht, h⟩ := hB τ
    rw [h]; exact (memLp_congr_ae (e c t ht)).1 (Lp.memLp _)
  · have hK : IsCompact ((fun q : (ℝ × ℝ) × ℝ => q.1.1 • clK k (β₁ q.2) + q.1.2 • clK k (β₂ q.2)) '' (S ×ˢ I)) := by
      refine (hS.prod hI).image_of_continuousOn (ContinuousOn.add ?_ ?_)
      · exact (continuous_fst.comp continuous_fst).continuousOn.smul ((h₁.continuousOn_clK k).comp continuousOn_snd fun q hq => hq.2)
      · exact (continuous_snd.comp continuous_fst).continuousOn.smul ((h₂.continuousOn_clK k).comp continuousOn_snd fun q hq => hq.2)
    refine hK.totallyBounded.subset ?_
    rintro F ⟨τ, hF⟩
    obtain ⟨c, hc, t, ht, h⟩ := hB τ
    refine ⟨(c, t), ⟨hc, ht⟩, Lp.ext ((e c t ht).trans ?_)⟩
    rw [h] at hF; exact hF.symm

/-! ### The lower bound -/

/-- A compact set of nonzero fields has a uniform amount of mass in one ball. -/
theorem exists_ball {K : Set L2Field} (hK : IsCompact K) (h0 : (0 : L2Field) ∉ K) :
    ∃ R > 0, ∃ c > 0, ∀ u ∈ K, c ≤ ∫ y in Metric.ball (0 : E3) R, ‖u y‖ ^ 2 := by
  set r : ℕ → L2Field → ℝ := fun n u => ‖LpToLpRestrictCLM E3 E3 ℝ (volume : Measure E3) 2 (Metric.ball 0 ((n : ℝ) + 1)) u‖ with hr
  have hrc : ∀ n, Continuous (r n) := fun n => (LpToLpRestrictCLM E3 E3 ℝ (volume : Measure E3) 2 _).continuous.norm
  have hr2 : ∀ n (u : L2Field), r n u ^ 2 = ∫ y in Metric.ball (0 : E3) ((n : ℝ) + 1), ‖u y‖ ^ 2 := fun n u => by
    rw [hr]; simp only
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Metric.ball (0 : E3) ((n : ℝ) + 1)) u] with y hy
    rw [hy, real_inner_self_eq_norm_sq]
  have hint : ∀ u : L2Field, Integrable fun y => ‖u y‖ ^ 2 := fun u => (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hmono : ∀ u : L2Field, Monotone fun n => r n u ^ 2 := fun u m n hmn => by
    simp only [hr2]
    refine setIntegral_mono_set (hint u).integrableOn (Eventually.of_forall fun _ => by positivity) (Metric.ball_subset_ball ?_).eventuallyLE
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hpos : ∀ u ∈ K, ∃ n, 0 < r n u := fun u hu => by
    by_contra hcon
    push Not at hcon
    refine h0 ?_
    have h1 : ∀ n : ℕ, ∀ᵐ y, y ∈ Metric.ball (0 : E3) ((n : ℝ) + 1) → u y = 0 := fun n => by
      have h2 : LpToLpRestrictCLM E3 E3 ℝ (volume : Measure E3) 2 (Metric.ball 0 ((n : ℝ) + 1)) u = 0 := norm_le_zero_iff.1 (hcon n)
      have h3 := LpToLpRestrictCLM_coeFn ℝ (Metric.ball (0 : E3) ((n : ℝ) + 1)) u
      rw [h2] at h3
      rw [← ae_restrict_iff' measurableSet_ball]
      filter_upwards [h3, Lp.coeFn_zero E3 2 ((volume : Measure E3).restrict (Metric.ball 0 ((n : ℝ) + 1)))] with y a b
      rw [← a, b]; rfl
    have h2 : u = 0 := by
      refine Lp.ext ?_
      filter_upwards [ae_all_iff.2 h1, Lp.coeFn_zero E3 2 (volume : Measure E3)] with y a b
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      rw [b, a n (by rw [Metric.mem_ball, dist_zero_right]; linarith)]; rfl
    rw [← h2]; exact hu
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n => {u | 0 < r n u}) (fun n => isOpen_lt continuous_const (hrc n)) fun u hu => mem_iUnion.2 (hpos u hu)
  set N := s.sup id with hN
  have hN' : ∀ u ∈ K, 0 < r N u ^ 2 := fun u hu => by
    obtain ⟨n, hn, h1⟩ := mem_iUnion₂.1 (hs hu)
    have h2 : 0 < r n u := h1
    exact (pow_pos h2 2).trans_le (hmono u (Finset.le_sup (f := id) hn))
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  rcases K.eq_empty_or_nonempty with h1 | h1
  · exact ⟨1, one_pos, fun u hu => absurd hu (by rw [h1]; simp)⟩
  · obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn h1 ((hrc N).pow 2).continuousOn
    exact ⟨r N u₀ ^ 2, hN' u₀ hu₀, fun u hu => by rw [← hr2]; exact hmin hu⟩

end NoFeller.Spectral
