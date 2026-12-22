-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.Chain
public import NoFeller.LawsScheme.ElemIto
public import NoFeller.LawsScheme.Small
import Mathlib

@[expose] public section

/-!
# Moments of the scheme on `[0, T]`

Fourth moments of the energies at the grid times, of the kicks, and of the supremum in time of the energy
together with the dissipation. The bounds of the first energy do not depend on the parameters.
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- The assumptions on the parameters. -/
structure Good (D : Dom) (q : Par ι) : Prop where
  small : 2 * q.τ * cK D q ≤ 1
  le_one : q.τ ≤ 1

/-- The number of steps that cover `[0, T]`. -/
noncomputable def nst (q : Par ι) (T : ℝ≥0) : ℕ := idx q.τ T + 1

theorem le_nst (q : Par ι) (T : ℝ≥0) : T ≤ gt q.τ (nst q T) := (lt_gt_idx q.hτ T).le

theorem gt_le_of_lt_nst (q : Par ι) {T : ℝ≥0} {k : ℕ} (hk : k < nst q T) : gt q.τ k ≤ T :=
  (gt_mono q.τ (Nat.lt_succ_iff.1 hk)).trans (gt_idx_le q.hτ T)

theorem nst_mul_le {q : Par ι} (h1 : q.τ ≤ 1) (T : ℝ≥0) : gt q.τ (nst q T) ≤ T + 1 := by
  rw [nst, gt_succ]; exact add_le_add (gt_idx_le q.hτ T) h1

theorem gt_le_of_le_nst {q : Par ι} (h1 : q.τ ≤ 1) {T : ℝ≥0} {k : ℕ} (hk : k ≤ nst q T) : gt q.τ k ≤ T + 1 :=
  (gt_mono q.τ hk).trans (nst_mul_le h1 T)

theorem nst_tau {q : Par ι} (h1 : q.τ ≤ 1) (T : ℝ≥0) : (nst q T : ℝ≥0∞) * q.τ ≤ (T + 1 : ℝ≥0) := by
  have := nst_mul_le h1 T
  unfold gt at this
  exact_mod_cast this

/-- The bound of the first moment. -/
noncomputable def C1 (Φ : Diffusion D ι) (h : D.H) (T : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.exp (c1 Φ * (T + 1)) * (1 + ‖h‖ ^ 2)) ^ 4)

/-- The bound of the second moment, which depends on the parameters except the time step. -/
noncomputable def C2 (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (T : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.exp (c2 Φ q * (T + 1)) * (1 + ‖h‖ ^ 2 + cM D q.n * ‖h‖ ^ 2)) ^ 4)

theorem pow_le_exp {C : ℝ} (hC : 0 ≤ C) {q : Par ι} (h1 : q.τ ≤ 1) {T : ℝ≥0} {k : ℕ} (hk : k ≤ nst q T) :
    (1 + C * q.τ) ^ k ≤ Real.exp (C * (T + 1)) := by
  have h2 : 1 + C * (q.τ : ℝ) ≤ Real.exp (C * q.τ) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) h2 k).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h3 : (gt q.τ k : ℝ) ≤ T + 1 := by exact_mod_cast gt_le_of_le_nst h1 hk
  have h4 : (gt q.τ k : ℝ) = k * q.τ := by unfold gt; push_cast; ring
  rw [h4] at h3
  calc _ = C * (k * q.τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hC

section

variable [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) {q : Par ι}
  (hq : Good D q) (h : D.H)
include hW hq

theorem en1_moment (T : ℝ≥0) {k : ℕ} (hk : k ≤ nst q T) :
    ∫⁻ ω, ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ^ 4 ∂P ≤ C1 Φ h T := by
  have h1 := chain_moment hW Φ q h (cont_en1 q).measurable (en1_nonneg q) (c1_nonneg Φ)
    (fun k z => en1_step hW Φ q hq.small k z) k
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [ENNReal.ofReal_pow (en1_nonneg _ _)]
  · have h2 := pow_le_exp (c1_nonneg Φ) hq.le_one hk
    have h3 := en1_start q h
    have h4 := en1_nonneg q (mollH D q.n h)
    have h5 := c1_nonneg Φ
    gcongr

theorem en2_moment (T : ℝ≥0) {k : ℕ} (hk : k ≤ nst q T) :
    ∫⁻ ω, ENNReal.ofReal (en2 q (zz Φ q h W k ω)) ^ 4 ∂P ≤ C2 Φ q h T := by
  have h1 := chain_moment hW Φ q h (cont_en2 q).measurable (en2_nonneg q) (c2_nonneg Φ q)
    (fun k z => en2_step hW Φ q hq.small k z) k
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [ENNReal.ofReal_pow (en2_nonneg _ _)]
  · have h2 := pow_le_exp (c2_nonneg Φ q) hq.le_one hk
    have h3 : en2 q (mollH D q.n h) ≤ 1 + ‖h‖ ^ 2 + cM D q.n * ‖h‖ ^ 2 := add_le_add (en1_start q h) (ds_start q h)
    have h4 := en2_nonneg q (mollH D q.n h)
    have h5 := c2_nonneg Φ q
    gcongr

theorem en1_aemeas (k : ℕ) : Measurable fun ω => ENNReal.ofReal (en1 q (zz Φ q h W k ω)) :=
  ((cont_en1 q).measurable.comp (zz_meas' hW Φ q h k)).ennreal_ofReal

omit hq in
theorem jmp_meas (k : ℕ) : Measurable fun ω => jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω) := by
  have h1 : Measurable fun ω => (zz Φ q h W k ω, dW W q.τ k ω) := (zz_meas' hW Φ q h k).prodMk (dW_meas' hW q.τ k)
  have h2 : Measurable fun p : D.H × (ι → ℝ) => jmp Φ q p.1 p.2 := (cont_jmp Φ q).measurable
  intro S hS
  exact h1 (h2 hS)

omit [Countable ι] hq in
/-- The eighth moment of a kick from a given state. -/
theorem jmp_moment_state (k : ℕ) (z : D.H) :
    ∫⁻ ω', ENNReal.ofReal (‖jmp Φ q z (dW W q.τ k ω')‖ ^ 2) ^ 4 ∂P
      ≤ ENNReal.ofReal (cG * cA Φ) ^ 4 * (q.τ : ℝ≥0∞) ^ 4 * ENNReal.ofReal (en1 q z) ^ 4 := by
  have hG := zero_le_one.trans one_le_cG
  have hA := cA_nonneg Φ
  have h5 := en1_nonneg q z
  have h2 := gauss_dW hW q.τ k (fun j => mollH D q.n (Φ.G (vel q z) j)) q.F le_rfl (0 : D.H)
  have h3 : ∑ j ∈ q.F, ‖mollH D q.n (Φ.G (vel q z) j)‖ ^ 2 ≤ cA Φ * en1 q z := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le q.n _) 2).trans ?_
    exact (sum_G_le Φ q.F (vel q z)).trans (mul_le_mul_of_nonneg_left (one_le_en1 q z) hA)
  have h4 : 0 + ‖(0 : D.H)‖ ^ 2 + cG * q.τ * ∑ j ∈ q.F, ‖mollH D q.n (Φ.G (vel q z) j)‖ ^ 2
      ≤ (cG * cA Φ) * q.τ * en1 q z := by
    rw [norm_zero]
    calc _ ≤ 0 + 0 ^ 2 + cG * q.τ * (cA Φ * en1 q z) := by gcongr
      _ = _ := by ring
  have h6 : ENNReal.ofReal (((cG * cA Φ) * q.τ * en1 q z) ^ 4)
      = ENNReal.ofReal (cG * cA Φ) ^ 4 * (q.τ : ℝ≥0∞) ^ 4 * ENNReal.ofReal (en1 q z) ^ 4 := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, mul_pow, mul_pow]
  have h7 : ∀ ω, ENNReal.ofReal (‖jmp Φ q z (dW W q.τ k ω)‖ ^ 2) ^ 4
      = ENNReal.ofReal ((0 + ‖(0 : D.H) + ∑ j ∈ q.F, dW W q.τ k ω j • mollH D q.n (Φ.G (vel q z) j)‖ ^ 2) ^ 4) := fun ω => by
    rw [zero_add, zero_add, ENNReal.ofReal_pow (sq_nonneg _)]; rfl
  rw [lintegral_congr h7, ← h6]
  exact h2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h4 4))

omit [IsProbabilityMeasure P] hW hq in
theorem jmp_fun_meas : Measurable fun p : D.H × (ι → ℝ) => ENNReal.ofReal (‖jmp Φ q p.1 p.2‖ ^ 2) ^ 4 := by
  have h1 : Measurable fun p : D.H × (ι → ℝ) => ‖jmp Φ q p.1 p.2‖ := (cont_jmp Φ q).norm.measurable
  exact (h1.pow_const 2).ennreal_ofReal.pow_const 4

/-- The eighth moment of a kick. -/
theorem jmp_moment (T : ℝ≥0) {k : ℕ} (hk : k ≤ nst q T) :
    ∫⁻ ω, ENNReal.ofReal (‖jmp Φ q (zz Φ q h W k ω) (dW W q.τ k ω)‖ ^ 2) ^ 4 ∂P
      ≤ ENNReal.ofReal (cG * cA Φ) ^ 4 * (q.τ : ℝ≥0∞) ^ 4 * C1 Φ h T := by
  have h0 := law_step hW Φ q h k (jmp_fun_meas Φ (q := q))
  refine (le_of_eq h0).trans ((lintegral_mono fun ω => jmp_moment_state hW Φ k (zz Φ q h W k ω)).trans ?_)
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_right (en1_moment hW Φ hq h T hk) _

/-! ### The noise of the energy -/

omit [Countable ι] [IsProbabilityMeasure P] hW hq in
/-- The coefficients of the noise in the global energy. -/
noncomputable def aE (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (j : ι) (k : ℕ) (ω : Ω) : ℝ :=
  inner ℝ (uu Φ q h W k ω) (mollH D q.n (Φ.G (uu Φ q h W k ω) j))

omit [Countable ι] [IsProbabilityMeasure P] hW hq in
theorem lt_top_C1 (T : ℝ≥0) : C1 Φ h T < ⊤ := ENNReal.ofReal_lt_top

omit hq [IsProbabilityMeasure P] in
/-- Continuous functions of the state at the time `k` are known at that time. -/
theorem known {β : D.H → ℝ} (hβ : Continuous β) (k : ℕ) :
    StronglyMeasurable[ℱ (gt q.τ k)] fun ω => β (uu Φ q h W k ω) :=
  (hβ.measurable.comp ((cont_vel q).measurable.comp (zz_meas hW Φ q h k))).stronglyMeasurable

/-- Functions of quadratic growth of the velocity have fourth moments. -/
theorem quad_memLp {β : D.H → ℝ} (hβ : Continuous β) {C : ℝ} (hC : ∀ u, |β u| ≤ C * (1 + ‖u‖ ^ 2)) (k : ℕ) :
    MemLp (fun ω => β (uu Φ q h W k ω)) 4 P := by
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  have hm : Measurable fun ω => β (uu Φ q h W k ω) := (known hW Φ (q := q) h hβ k).measurable.mono (ℱ.le _) le_rfl
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) hm.aestronglyMeasurable).2 ?_
  have h1 := en1_moment hW Φ hq h (gt q.τ k) (k := k) (by rw [nst, idx_gt q.hτ]; exact k.le_succ)
  have h2 : ∀ ω, ‖β (uu Φ q h W k ω)‖ₑ ^ (4 : ℝ≥0∞).toReal ≤ ENNReal.ofReal C ^ 4 * ENNReal.ofReal (en1 q (zz Φ q h W k ω)) ^ 4 := by
    intro ω
    have e : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [e, ENNReal.rpow_natCast, ← mul_pow, ← ENNReal.ofReal_mul hC0, Real.enorm_eq_ofReal_abs]
    gcongr
    exact (hC _).trans (mul_le_mul_of_nonneg_left (one_le_en1 q _) hC0)
  refine (lintegral_mono h2).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_lt_top (by finiteness) (h1.trans_lt (lt_top_C1 Φ h _))

omit [Countable ι] [IsProbabilityMeasure P] hW hq in
theorem G_coord_le (u : D.H) (j : ι) : ‖Φ.G u j‖ ^ 2 ≤ cA Φ * (1 + ‖u‖ ^ 2) := by
  have := sum_G_le Φ {j} u
  simpa using this

omit [Countable ι] [IsProbabilityMeasure P] hW hq in
/-- Pairings with the noise coefficient grow at most quadratically. -/
theorem inner_G_le {w : D.H → D.H} {B : ℝ} (hw : ∀ u, ‖w u‖ ≤ B * (1 + ‖u‖)) (j : ι) (u : D.H) :
    |(inner ℝ (w u) (Φ.G u j) : ℝ)| ≤ (B ^ 2 + cA Φ) * (1 + ‖u‖ ^ 2) := by
  have h1 := (abs_real_inner_le_norm (w u) (Φ.G u j))
  have h2 := G_coord_le Φ u j
  have h3 : ‖w u‖ ^ 2 ≤ 2 * B ^ 2 * (1 + ‖u‖ ^ 2) := by
    calc _ ≤ (B * (1 + ‖u‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw u) 2
      _ = B ^ 2 * (1 + ‖u‖) ^ 2 := by ring
      _ ≤ B ^ 2 * (2 * (1 + ‖u‖ ^ 2)) := by gcongr; nlinarith [sq_nonneg (1 - ‖u‖)]
      _ = _ := by ring
  have h4 : 0 ≤ cA Φ * (1 + ‖u‖ ^ 2) := mul_nonneg (cA_nonneg Φ) (by positivity)
  nlinarith [sq_nonneg (‖w u‖ - ‖Φ.G u j‖)]

theorem aE_memLp (j : ι) (k : ℕ) : MemLp (aE Φ q h W j k) 4 P := by
  refine quad_memLp hW Φ hq h (β := fun u => inner ℝ u (mollH D q.n (Φ.G u j))) ?_ (C := 1 ^ 2 + cA Φ) (fun u => ?_) k
  · exact continuous_id.inner ((mollH D q.n).continuous.comp (cont_G Φ j))
  · have e : (inner ℝ u (mollH D q.n (Φ.G u j)) : ℝ) = inner ℝ (mollH D q.n u) (Φ.G u j) := (mollL_symm q.n u.1 (Φ.G u j).1).symm
    rw [e]
    exact inner_G_le Φ (w := mollH D q.n) (fun u => (norm_mollH_le q.n u).trans (by linarith [norm_nonneg u])) j u

omit hq [IsProbabilityMeasure P] in
theorem aE_known (j : ι) (k : ℕ) : StronglyMeasurable[ℱ (gt q.τ k)] (aE Φ q h W j k) :=
  known hW Φ (q := q) h (β := fun u => inner ℝ u (mollH D q.n (Φ.G u j)))
    (continuous_id.inner ((mollH D q.n).continuous.comp (cont_G Φ j))) k

omit [Countable ι] [IsProbabilityMeasure P] hW hq in
/-- The squares of the coefficients of a pairing with the noise. -/
theorem sum_inner_sq_le (F : Finset ι) (w u : D.H) :
    ∑ j ∈ F, ‖(inner ℝ w (Φ.G u j) : ℝ)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖w‖ ^ 2 * (cA Φ * (1 + ‖u‖ ^ 2))) := by
  have h1 : ∀ j, ‖(inner ℝ w (Φ.G u j) : ℝ)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖w‖ ^ 2 * ‖Φ.G u j‖ ^ 2) := fun j => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_G_le Φ F u) (sq_nonneg _))

/-- A progressive integrand for given coefficients. -/
theorem exists_integrand {a : ι → ℕ → Ω → ℝ} (F : Finset ι) (ham : ∀ j k, StronglyMeasurable[ℱ (gt q.τ k)] (a j k)) :
    ∃ f : ι → ℝ≥0 → Ω → ℝ, (∀ j, IsProgressive ℱ (f j)) ∧ IsStep q.τ F a f := by
  classical
  refine ⟨fun j r ω => if j ∈ F then a j (idx q.τ r) ω else 0, fun j s => ?_, fun r _ j ω => rfl⟩
  by_cases hj : j ∈ F
  · simp only [hj, if_true]
    -- on the step `k` the integrand is the coefficient `k`
    letI : MeasurableSpace Ω := ℱ s
    have h1 : Measurable fun p : Iic s × Ω => idx q.τ p.1.1 := by
      have : Measurable (idx q.τ) := (Nat.measurable_floor (R := ℝ≥0)).comp (measurable_id.div_const q.τ)
      exact this.comp (measurable_subtype_coe.comp measurable_fst)
    refine measurable_of_restrict_of_restrict_countable (g := fun k (p : Iic s × Ω) => a j k p.2) h1 fun k => ?_
    intro hne
    obtain ⟨p, hp⟩ := hne
    have hk : gt q.τ k ≤ s := by
      have := gt_idx_le q.hτ p.1.1
      rw [show idx q.τ p.1.1 = k from hp] at this
      exact this.trans p.1.2
    exact (((ham j k).mono (ℱ.mono hk)).measurable).comp measurable_snd
  · simp only [hj, if_false]; exact measurable_const
where
  measurable_of_restrict_of_restrict_countable {X : Type} {mX : MeasurableSpace X} {N : X → ℕ} {g : ℕ → X → ℝ}
      (hN : Measurable N) (hg : ∀ k, (N ⁻¹' {k}).Nonempty → Measurable (g k)) : Measurable fun x => g (N x) x := by
    intro S hS
    have e : (fun x => g (N x) x) ⁻¹' S = ⋃ k, (N ⁻¹' {k}) ∩ (g k ⁻¹' S) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hx => ⟨N x, rfl, hx⟩, fun ⟨k, hk, hx⟩ => by rw [hk]; exact hx⟩
    rw [e]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hne : (N ⁻¹' {k}).Nonempty
    · exact (hN (measurableSet_singleton k)).inter (hg k hne hS)
    · rw [not_nonempty_iff_eq_empty.1 hne, empty_inter]; exact MeasurableSet.empty

/-- **The maximal inequality with moments of the coefficients.** -/
theorem elem_max' {a : ι → ℕ → Ω → ℝ} (F : Finset ι) (ham : ∀ j k, StronglyMeasurable[ℱ (gt q.τ k)] (a j k))
    (ha : ∀ j k, MemLp (a j k) 4 P) (T : ℝ≥0) {B : ℝ≥0∞}
    (hB : ∀ k < nst q T, ∫⁻ ω, (∑ j ∈ F, ‖a j k ω‖ₑ ^ 2) ^ 2 ∂P ≤ B) :
    AEMeasurable (absSup (elN W a F q.τ) fun _ => T) P ∧
    ∫⁻ ω, absSup (elN W a F q.τ) (fun _ => T) ω ^ 4 ∂P ≤ 2 ^ 16 * ((T + 1 : ℝ≥0) ^ 2 * B) := by
  obtain ⟨f, hfp, hf⟩ := exists_integrand hW hq F ham
  obtain ⟨h1, h2⟩ := elem_max hW q.hτ ham ha hfp hf T (le_nst q T)
  refine ⟨h1, h2.trans ?_⟩
  gcongr
  have hm : ∀ k, Measurable fun ω => ∑ j ∈ F, ‖a j k ω‖ₑ ^ 2 := fun k =>
    Finset.measurable_fun_sum _ fun j _ => ((((ham j k).measurable.mono (ℱ.le _) le_rfl)).enorm.pow_const 2)
  have h3 : ∀ k < nst q T, ∫⁻ ω, ((∑ j ∈ F, ‖a j k ω‖ₑ ^ 2) * (len q.τ k T : ℝ≥0∞)) ^ 2 ∂P ≤ (q.τ : ℝ≥0∞) ^ 2 * B := by
    intro k hk
    calc _ ≤ ∫⁻ ω, (q.τ : ℝ≥0∞) ^ 2 * (∑ j ∈ F, ‖a j k ω‖ₑ ^ 2) ^ 2 ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [mul_comm, mul_pow]
          gcongr
          exact_mod_cast len_le k T
      _ = _ := lintegral_const_mul' _ _ (by finiteness)
      _ ≤ _ := by gcongr; exact hB k hk
  refine (lint_sum_pow one_le_two (fun k => ((hm k).mul_const _).aemeasurable) h3).trans ?_
  rw [← mul_assoc, ← mul_pow]
  gcongr
  exact nst_tau hq.le_one T

end

end NoFeller.Sch
