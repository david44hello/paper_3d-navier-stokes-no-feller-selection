-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Mild
import Mathlib

@[expose] public section

/-!
# The evolution of the linearized equation

The evolution minus the free semigroup is compact and depends on parameters continuously in norm.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence.HeatDrift
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

namespace FreeSys

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : FreeSys H T}

/-- Composition on the left as an operator on operators. -/
noncomputable def lmul (B : H →L[ℝ] H) : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) := ContinuousLinearMap.compL ℝ H H H B

@[simp] theorem lmul_apply (B C : H →L[ℝ] H) : lmul B C = B.comp C := rfl

theorem norm_lmul_le (B : H →L[ℝ] H) : ‖lmul B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun C => ContinuousLinearMap.opNorm_comp_le B C

theorem continuous_lmul : Continuous (lmul : (H →L[ℝ] H) → _) := (ContinuousLinearMap.compL ℝ H H H).continuous

section Param
variable {X : Type*} [TopologicalSpace X]

/-- The kernel of the equation with the time scaled to `[0, 1]`. -/
noncomputable def scaledK (F : FreeSys H T) (A : X → ℝ → H →L[ℝ] T) (l : X → ℝ) (p : X) (t s : ℝ) : H →L[ℝ] H :=
  -(l p) • (F.K (l p * (t - s))).comp (A p (l p * s))

variable {A : X → ℝ → H →L[ℝ] T} {a lm : ℝ} {l : X → ℝ}

theorem norm_scaledK_le (hA : ∀ p, F.Good (A p) a) (hl0 : ∀ p, 0 < l p) (hlm : ∀ p, l p ≤ lm) (ha : 0 < a) (p : X)
    {t s : ℝ} (hst : s < t) : ‖scaledK F A l p t s‖ ≤ F.C * a * Real.sqrt lm * (t - s) ^ (-(1 / 2) : ℝ) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have h1 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hts.le _
  have hC := F.C_pos
  have h2 : l p * (l p * (t - s)) ^ (-(1 / 2) : ℝ) = Real.sqrt (l p) * (t - s) ^ (-(1 / 2) : ℝ) := by
    rw [Real.mul_rpow (hl0 p).le hts.le, ← mul_assoc, Real.sqrt_eq_rpow]
    congr 1
    nth_rewrite 1 [← Real.rpow_one (l p)]
    rw [← Real.rpow_add (hl0 p)]; norm_num
  unfold scaledK
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (hl0 p).le]
  calc l p * ‖(F.K (l p * (t - s))).comp (A p (l p * s))‖
      ≤ l p * (F.C * (l p * (t - s)) ^ (-(1 / 2) : ℝ) * a) := by
        refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (hl0 p).le
        exact mul_le_mul (F.K_norm _) ((hA p).bound _) (norm_nonneg _) (F.K_rpow_nonneg _)
    _ = F.C * a * (l p * (l p * (t - s)) ^ (-(1 / 2) : ℝ)) := by ring
    _ = F.C * a * Real.sqrt (l p) * (t - s) ^ (-(1 / 2) : ℝ) := by rw [h2]; ring
    _ ≤ _ := by gcongr; exact hlm p

/-- The evolution on a time interval of variable length `l p`, for coefficients that depend on a parameter `p` in a compact
space: it is the free semigroup plus a compact part that is jointly continuous in norm. -/
theorem exists_param [FirstCountableTopology X] [CompactSpace X] (hA : ∀ p, F.Good (A p) a) (ha : 0 < a)
    (hAc : Continuous fun q : X × ℝ => A q.1 q.2)
    (hl : Continuous l) (hl0 : ∀ p, 0 < l p) (hlm : ∀ p, l p ≤ lm) :
    ∃ W : X → ℝ → H →L[ℝ] H, ContinuousOn (fun q : X × ℝ => W q.1 q.2) (univ ×ˢ Icc 0 1) ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, IsCompactOperator (W p t)) ∧ (∀ p, W p 0 = 0) ∧
      ∀ p x, F.Mild (fun r => A p r (F.S r x + W p (r / l p) x)) 0 (l p) (fun t => F.S t x + W p (t / l p) x) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p₁⟩⟩
  · exact ⟨fun p => isEmptyElim p, fun q => isEmptyElim q.1, fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  have hlm0 : 0 < lm := (hl0 p₁).trans_le (hlm p₁)
  set c := F.C * a * Real.sqrt lm with hc
  have hc0 : 0 < c := mul_pos (mul_pos F.C_pos ha) (Real.sqrt_pos.2 hlm0)
  have hkb := fun (p : X) (t s : ℝ) (_ : 0 ≤ s) (h2 : s < t) (_ : t ≤ 1) => norm_scaledK_le (F := F) hA hl0 hlm ha p h2
  have hAt : ∀ q : X × ℝ × ℝ, Tendsto (fun q : X × ℝ × ℝ => A q.1 (l q.1 * q.2.2)) (𝓝 q) (𝓝 (A q.1 (l q.1 * q.2.2))) := fun q =>
    (hAc.comp (f := fun q : X × ℝ × ℝ => (q.1, l q.1 * q.2.2)) (by fun_prop)).tendsto q
  have hlt : ∀ q : X × ℝ × ℝ, Tendsto (fun q : X × ℝ × ℝ => l q.1 * (q.2.1 - q.2.2)) (𝓝 q) (𝓝 (l q.1 * (q.2.1 - q.2.2))) := fun q =>
    (by fun_prop : Continuous fun q : X × ℝ × ℝ => l q.1 * (q.2.1 - q.2.2)).tendsto q
  have hlc : ∀ q : X × ℝ × ℝ, Tendsto (fun q : X × ℝ × ℝ => -(l q.1)) (𝓝 q) (𝓝 (-(l q.1))) := fun q =>
    (by fun_prop : Continuous fun q : X × ℝ × ℝ => -(l q.1)).tendsto q
  have hkc : ContinuousOn (fun q : X × ℝ × ℝ => scaledK F A l q.1 q.2.1 q.2.2) (tri X) := by
    intro q hq
    have h1 := F.tendsto_KA (hAt q) ((hA q.1).compact _) (mul_pos (hl0 q.1) (sub_pos.2 hq.2.1)) (hlt q)
    exact ((hlc q).smul h1).mono_left nhdsWithin_le_nhds
  -- the first Duhamel term
  set Z : X → ℝ → ℝ → H →L[ℝ] H := fun p t s => (scaledK F A l p t s).comp (F.S (l p * s)) with hZ
  have hZb : ∀ p t s, 0 ≤ s → s < t → t ≤ 1 → ‖Z p t s‖ ≤ c * (t - s) ^ (-(1 / 2) : ℝ) := fun p t s h1 h2 h3 =>
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (F.S_norm_one (mul_nonneg (hl0 p).le h1)))).trans (hkb p t s h1 h2 h3)
  have hZc : ContinuousOn (fun q : X × ℝ × ℝ => Z q.1 q.2.1 q.2.2) (tri X) := by
    intro q hq
    have h1 := F.tendsto_KA_S (l := 𝓝[tri X] q) ((hAt q).mono_left nhdsWithin_le_nhds) ((hA q.1).compact _)
      (mul_pos (hl0 q.1) (sub_pos.2 hq.2.1)) ((hlt q).mono_left nhdsWithin_le_nhds)
      (s := fun q : X × ℝ × ℝ => l q.1 * q.2.2) (s₀ := l q.1 * q.2.2)
      (by filter_upwards [self_mem_nhdsWithin] with q' hq'; exact mul_nonneg (hl0 _).le hq'.1)
      (mul_nonneg (hl0 _).le hq.1)
      (((by fun_prop : Continuous fun q : X × ℝ × ℝ => l q.1 * q.2.2).tendsto q).mono_left nhdsWithin_le_nhds)
    have h2 := ((hlc q).mono_left (nhdsWithin_le_nhds (s := tri X))).smul h1
    refine h2.congr fun q' => ?_
    simp only [hZ, scaledK, ContinuousLinearMap.smul_comp]
  have hsing : IntegrableOn (fun h : ℝ => c * h ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have h1 := (integrableOn_reflect (a := 0) (t := 1)).1 (integrableOn_sing zero_le_one c)
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hgc := continuousOn_sing_integral hsing hZb hZc
  -- the compact part
  obtain ⟨W, hW1, hW2⟩ := volterra_param (E := H →L[ℝ] H) (k := fun p t s => lmul (scaledK F A l p t s)) (C := c) hc0
    (fun p t s h1 h2 h3 => (norm_lmul_le _).trans (hkb p t s h1 h2 h3))
    (continuous_lmul.comp_continuousOn hkc) (g := fun p t => ∫ s in Ioo 0 t, Z p t s) hgc
  have hWp : ∀ p, ContinuousOn (W p) (Icc 0 1) := fun p =>
    hW1.comp (f := fun t : ℝ => (p, t)) (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩
  have hi1 : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, IntegrableOn (fun s => Z p t s) (Ioo 0 t) := by
    intro p t ht
    refine Integrable.mono' (integrableOn_sing ht.1 c) ?_ ?_
    · exact (hZc.comp (f := fun s : ℝ => (p, t, s)) (by fun_prop) fun s hs => ⟨hs.1.le, hs.2, ht.2⟩).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hZb p t s hs.1.le hs.2 ht.2
  have hi2 : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, IntegrableOn (fun s => (scaledK F A l p t s).comp (W p s)) (Ioo 0 t) := by
    intro p t ht
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hWp p)
    refine Integrable.mono' ((integrableOn_sing ht.1 c).mul_const M) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.clm_comp ?_ ?_) measurableSet_Ioo
      · exact hkc.comp (f := fun s : ℝ => (p, t, s)) (by fun_prop) fun s hs => ⟨hs.1.le, hs.2, ht.2⟩
      · exact (hWp p).mono fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h2 := hkb p t s hs.1.le hs.2 ht.2
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h2 (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg _) ((norm_nonneg _).trans h2))
  have hW3 : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, W p t = ∫ s in Ioo 0 t, (scaledK F A l p t s).comp (F.S (l p * s) + W p s) := by
    intro p t ht
    rw [hW2 p t ht]
    simp only [lmul_apply]
    rw [← integral_add (hi1 p t ht) (hi2 p t ht)]
    simp only [ContinuousLinearMap.comp_add, hZ]
  have hcomp : ∀ p t s, IsCompactOperator (scaledK F A l p t s) := fun p t s => by
    have h1 := ((hA p).compact' (l p * s) (l p * (t - s))).smul (-(l p))
    exact h1
  have hW0 : ∀ p, W p 0 = 0 := fun p => by rw [hW3 p 0 ⟨le_rfl, zero_le_one⟩, Ioo_self]; simp
  refine ⟨W, hW1, fun p t ht => ?_, hW0, fun p x => ?_⟩
  · rw [hW3 p t ht]
    exact integral_mem_of_isClosed (p := compactOperator (RingHom.id ℝ) H H) isClosed_setOfPred_isCompactOperator
      fun s => (hcomp p t s).comp_clm _
  · have hl0p := hl0 p
    have hdiv : ∀ t ∈ Icc 0 (l p), t / l p ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨div_nonneg ht.1 hl0p.le, (div_le_one hl0p).2 ht.2⟩
    refine ⟨?_, fun t ht => ?_⟩
    · refine ((F.S_cont x).mono fun t ht => ht.1).add ?_
      refine ContinuousOn.clm_apply ?_ continuousOn_const
      exact (hWp p).comp (by fun_prop) hdiv
    · have hθ := hdiv t ht
      have e0 : l p * (t / l p) = t := by field_simp
      simp only [zero_div, hW0, zero_apply, add_zero, sub_zero]
      rw [hW3 p _ hθ]
      have hi3 : IntegrableOn (fun s => (scaledK F A l p (t / l p) s).comp (F.S (l p * s) + W p s)) (Ioo 0 (t / l p)) := by
        refine ((hi1 p _ hθ).add (hi2 p _ hθ)).congr (Eventually.of_forall fun s => ?_)
        simp only [ContinuousLinearMap.comp_add, hZ, Pi.add_apply]
      rw [ContinuousLinearMap.integral_apply hi3, sub_eq_add_neg, ← integral_neg]
      have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t / l p)
        (fun r => -(F.K (t - r) (A p r (F.S r x + W p (r / l p) x)))) (l p)
      rw [mul_zero, e0, intervalIntegral.integral_of_le hθ.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_smul] at h1
      rw [F.S_zero, ContinuousLinearMap.id_apply, ← h1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      have e1 : l p * (t / l p - s) = t - l p * s := by field_simp
      have e2 : l p * s / l p = s := by field_simp
      simp only [scaledK, ContinuousLinearMap.comp_apply, smul_apply, add_apply, e1, e2, neg_smul, smul_neg]
      rfl

end Param

/-! ### The evolution operator -/

section Evo
variable {A : ℝ → H →L[ℝ] T} {a : ℝ}

theorem Good.exists_evo (hA : F.Good A a) {σ τ : ℝ} (h : σ ≤ τ) : ∃ E : H →L[ℝ] H, ∀ x, ∃ f,
    F.Mild (fun r => A r (f r)) σ τ f ∧ f σ = x ∧ f τ = E x := by
  rcases h.eq_or_lt with rfl | hlt
  · refine ⟨ContinuousLinearMap.id ℝ H, fun x => ⟨fun _ => x, ⟨continuousOn_const, fun t ht => ?_⟩, rfl, rfl⟩⟩
    have : t = σ := le_antisymm ht.2 ht.1
    rw [this, sub_self, Ioo_self, F.S_zero]; simp
  · obtain ⟨W, -, -, hW0, hW⟩ := exists_param (X := Unit) (F := F) (A := fun _ r => A (r + σ)) (a := a)
      (l := fun _ => τ - σ) (lm := τ - σ) (fun _ => hA.shift σ) hA.pos
      (hA.cont.comp (by fun_prop : Continuous fun q : Unit × ℝ => q.2 + σ)) continuous_const (fun _ => sub_pos.2 hlt) fun _ => le_rfl
    refine ⟨F.S (τ - σ) + W () 1, fun x => ?_⟩
    have h1 := (hW () x).shift (c := -σ)
    simp only [sub_neg_eq_add, zero_add, sub_add_cancel, neg_add_cancel_right] at h1
    refine ⟨_, h1, ?_, ?_⟩
    · simp only [add_neg_cancel, zero_div, hW0, F.S_zero, ContinuousLinearMap.id_apply, zero_apply, add_zero]
    · rw [← sub_eq_add_neg, div_self (sub_pos.2 hlt).ne', add_apply]

open Classical in
/-- The evolution operator from time `σ` to time `τ`. -/
noncomputable def evo (F : FreeSys H T) (A : ℝ → H →L[ℝ] T) (σ τ : ℝ) : H →L[ℝ] H :=
  if h : ∃ E : H →L[ℝ] H, ∀ x, ∃ f, F.Mild (fun r => A r (f r)) σ τ f ∧ f σ = x ∧ f τ = E x then h.choose else 0

theorem Good.evo_spec (hA : F.Good A a) {σ τ : ℝ} (h : σ ≤ τ) (x : H) :
    ∃ f, F.Mild (fun r => A r (f r)) σ τ f ∧ f σ = x ∧ f τ = F.evo A σ τ x := by
  have h1 := hA.exists_evo h
  rw [evo, dite_eq_left h1]; exact h1.choose_spec x

theorem Good.mild_eq_evo (hA : F.Good A a) {σ τ : ℝ} {f : ℝ → H} (h : F.Mild (fun r => A r (f r)) σ τ f) :
    ∀ t ∈ Icc σ τ, f t = F.evo A σ t (f σ) := by
  intro t ht
  obtain ⟨g, hg, hg0, hg1⟩ := hA.evo_spec ht.1 (f σ)
  rw [← hg1]
  exact hA.mild_unique (h.restrictRight ht.2) hg hg0.symm t ⟨ht.1, le_rfl⟩

theorem Good.evo_self (hA : F.Good A a) (σ : ℝ) (x : H) : F.evo A σ σ x = x := by
  obtain ⟨g, -, hg0, hg1⟩ := hA.evo_spec (le_refl σ) x
  rw [← hg1, hg0]

theorem Good.evo_comp (hA : F.Good A a) {σ c τ : ℝ} (h1 : σ ≤ c) (h2 : c ≤ τ) (x : H) :
    F.evo A σ τ x = F.evo A c τ (F.evo A σ c x) := by
  obtain ⟨g, hg, hg0, hg1⟩ := hA.evo_spec (h1.trans h2) x
  have h3 := hA.mild_eq_evo hg c ⟨h1, h2⟩
  have h4 := hA.mild_eq_evo (hg.restrictLeft (hA.continuousOn_source hg.cont) h1) τ ⟨h2, le_rfl⟩
  rw [← hg1, h4, h3, hg0]

theorem Good.norm_evo_le (hA : F.Good A a) {σ τ : ℝ} (h : σ ≤ τ) :
    ‖F.evo A σ τ‖ ≤ 2 * Real.exp (vRate (F.C * a) * (τ - σ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  obtain ⟨g, hg, hg0, hg1⟩ := hA.evo_spec h x
  have h1 := hA.bound_mild hg τ ⟨h, le_rfl⟩
  rw [hg1, hg0] at h1
  linarith

/-- The curve `τ ↦ evo σ τ x` is the mild solution for all times. -/
theorem Good.mild_evo (hA : F.Good A a) (σ : ℝ) (x : H) {τ : ℝ} (h : σ ≤ τ) :
    F.Mild (fun r => A r (F.evo A σ r x)) σ τ fun t => F.evo A σ t x := by
  obtain ⟨g, hg, hg0, -⟩ := hA.evo_spec h x
  have h1 := hA.mild_eq_evo hg
  rw [hg0] at h1
  exact hg.congr (fun t ht => (h1 t ht).symm) (fun t ht => by simp only [h1 t (Ioo_subset_Icc_self ht)]) h

theorem Good.evo_shift (hA : F.Good A a) (c : ℝ) {σ τ : ℝ} (h : σ ≤ τ) (x : H) :
    F.evo A (σ + c) (τ + c) x = F.evo (fun r => A (r + c)) σ τ x := by
  obtain ⟨g, hg, hg0, hg1⟩ := hA.evo_spec (show σ + c ≤ τ + c by linarith) x
  have h1 := hg.shift (c := c)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h1
  have h2 := (hA.shift c).mild_eq_evo h1 τ ⟨h, le_rfl⟩
  rw [← hg1, h2, hg0]

theorem Good.evo_periodic (hA : F.Good A a) {P : ℝ} (hP : ∀ r, A (r + P) = A r) {σ τ : ℝ} (h : σ ≤ τ) (x : H) :
    F.evo A (σ + P) (τ + P) x = F.evo A σ τ x := by
  rw [hA.evo_shift P h]; simp only [hP]

end Evo

end FreeSys

end NoFeller.Spectral
