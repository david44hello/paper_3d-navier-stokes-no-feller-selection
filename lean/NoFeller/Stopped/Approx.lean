-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.Basic
public import NoFeller.Stopped.ApproxTests
public import NoFeller.Stopped.ApproxUniq
public import NoFeller.Stopped.ApproxTorus

@[expose] public section

/-!
# Section 6: smooth solenoidal tests are dense in the solenoidal fields with a gradient
-/

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- Tests are dense in `L²`: an element that is orthogonal to all tests is zero. -/
theorem eq_zero_of_tests (D : Dom) (v : D.L2)
    (h : ∀ φ : E3 → E3, D.IsTest φ → ∫ x, inner ℝ (v x) (φ x) ∂D.vol = 0) : v = 0 := by
  refine Lp.ext ?_
  filter_upwards [ae_eq_zero_of_tests D ((Lp.memLp v).locallyIntegrable (by norm_num)) h,
    Lp.coeFn_zero E3 2 D.vol] with x h1 h2
  rw [h1, h2, Pi.zero_apply]

/-- A field that is orthogonal to the gradients of tests, with `w = Δw` tested on solenoidal
fields, is zero. -/
theorem helmholtz (D : Dom) (w : D.L2)
    (hw : ∀ q : E3 → ℝ, D.IsTest q → ∫ x, inner ℝ (w x) (gradient q x) ∂D.vol = 0)
    (h : ∀ φ : E3 → E3, D.IsSolTest φ →
      ∫ x, (inner ℝ (w x) (lap3 φ x) : ℝ) ∂D.vol = ∫ x, (inner ℝ (w x) (φ x) : ℝ) ∂D.vol) :
    w = 0 := by
  cases D
  · refine helmholtz_space w (fun q hq => ?_) fun φ hφ => h φ (isSolTest_space.2 hφ)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (hw q (isTest_space_scalar.2 hq))
    simp only [gradScalar_eq]
    rfl
  · exact helmholtz_torus (by simp) w hw h
  · exact helmholtz_torus (by simp) w hw h

/-! ## The Hilbert space of the pairs (field, gradient) -/

/-- Pairs of a field and three derivatives. -/
abbrev Jet (D : Dom) : Type := WithLp 2 (D.L2 × PiLp 2 fun _ : Fin 3 => D.L2)

/-- The pair of a field and its derivatives. -/
noncomputable def jet {D : Dom} (u : D.L2) (g : Fin 3 → D.L2) : Jet D :=
  WithLp.toLp 2 (u, WithLp.toLp 2 g)

theorem inner_jet {D : Dom} (u v : D.L2) (g k : Fin 3 → D.L2) :
    (inner ℝ (jet u g) (jet v k) : ℝ) = inner ℝ u v + ∑ i, inner ℝ (g i) (k i) := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  rfl

theorem jet_surj {D : Dom} (x : Jet D) : ∃ u g, x = jet u g := ⟨x.fst, x.snd.ofLp, rfl⟩

/-- The pairs of the solenoidal tests. -/
def testJets (D : Dom) : Set (Jet D) :=
  {x | ∃ (φ : E3 → E3) (h : D.IsSolTest φ),
    x = jet (tL h.1) fun i => tL (isTest_fderiv h.1 (EuclideanSpace.single i 1))}

/-- The relations that define the solenoidal fields with a gradient. -/
def relJets (D : Dom) : Set (Jet D) :=
  {x | ∃ (q : E3 → ℝ) (f : D.L2), D.IsTest q ∧ f =ᵐ[D.vol] gradient q ∧ x = jet f 0}
    ∪ {x | ∃ (ψ : E3 → E3) (h : D.IsTest ψ) (i : Fin 3),
      x = jet (tL (isTest_fderiv h (EuclideanSpace.single i 1))) (Pi.single i (tL h))}

theorem inner_rel (D : Dom) (u : D.L2) (g : Fin 3 → D.L2) {ψ : E3 → E3} (h : D.IsTest ψ)
    (i : Fin 3) : (inner ℝ (jet (tL (isTest_fderiv h (EuclideanSpace.single i 1)))
      (Pi.single i (tL h))) (jet u g) : ℝ)
      = ∫ x, inner ℝ (u x) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol
        + ∫ x, inner ℝ (g i x) (ψ x) ∂D.vol := by
  rw [inner_jet, real_inner_comm, inner_tL, Finset.sum_eq_single i, Pi.single_eq_same,
    real_inner_comm, inner_tL]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, inner_zero_left]
  · simp

theorem inner_grad {D : Dom} (u : D.L2) {q : E3 → ℝ} {f : D.L2} (hf : f =ᵐ[D.vol] gradient q) :
    (inner ℝ f u : ℝ) = ∫ x, inner ℝ (u x) (gradient q x) ∂D.vol := by
  rw [real_inner_comm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [hx]

theorem gradient_memLp {D : Dom} {q : E3 → ℝ} (hq : D.IsTest q) : MemLp (gradient q) 2 D.vol := by
  have hc : Continuous (gradient q) := by
    have : gradient q = gradScalar q := funext fun x => (gradScalar_eq q x).symm
    rw [this]
    exact continuous_gradScalar_of_smooth hq.smooth
  have h1 : ∀ x, ‖gradient q x‖ = ‖fderiv ℝ q x‖ := fun x => by simp [gradient]
  exact (isTest_memLp (D := D) (φ := fderiv ℝ q)
    ⟨hq.smooth.fderiv_right (by simp), fun hD => (hq.support hD).fderiv ℝ,
      fun hD k x => fderiv_periodic (hq.periodic hD k) x⟩ 2).of_le hc.aestronglyMeasurable
    (Eventually.of_forall fun x => (h1 x).le)

theorem edist_fst_le_jet {D : Dom} (u v : D.L2) (g k : Fin 3 → D.L2) :
    edist u v ≤ edist (jet u g) (jet v k) :=
  WithLp.edist_fst_le (p := 2) (jet u g) (jet v k)

theorem edist_snd_le_jet {D : Dom} (u v : D.L2) (g k : Fin 3 → D.L2) (i : Fin 3) :
    edist (g i) (k i) ≤ edist (jet u g) (jet v k) :=
  (PiLp.edist_apply_le (p := 2) (jet u g).snd (jet v k).snd i).trans
    (WithLp.edist_snd_le (p := 2) (jet u g) (jet v k))

/-- The relations in words. -/
theorem mem_rel_orthogonal (D : Dom) (u : D.L2) (g : Fin 3 → D.L2) :
    jet u g ∈ (Submodule.span ℝ (relJets D))ᗮ ↔
      (∀ q : E3 → ℝ, D.IsTest q → ∫ x, inner ℝ (u x) (gradient q x) ∂D.vol = 0)
        ∧ D.IsWeakGrad u g := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    refine ⟨fun q hq => ?_, fun ψ hψ i => ?_⟩
    · have hm := gradient_memLp hq
      have h2 := h (jet (hm.toLp _) 0)
        (Submodule.subset_span (Or.inl ⟨q, _, hq, hm.coeFn_toLp, rfl⟩))
      rw [inner_jet, inner_grad u hm.coeFn_toLp] at h2
      simpa using h2
    · have h2 := h _ (Submodule.subset_span (Or.inr ⟨ψ, hψ, i, rfl⟩))
      rw [inner_rel] at h2
      linarith
  · rintro ⟨h1, h2⟩ x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨q, f, hq, hf, rfl⟩ | ⟨ψ, hψ, i, rfl⟩
      · rw [inner_jet, inner_grad u hf, h1 q hq]
        simp
      · rw [inner_rel, h2 ψ hψ i, add_neg_cancel]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

theorem testJets_subset (D : Dom) :
    Submodule.span ℝ (testJets D) ≤ (Submodule.span ℝ (relJets D))ᗮ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  refine (mem_rel_orthogonal D _ _).2 ⟨fun q hq => ?_, fun ψ hψ i => ?_⟩
  · refine Eq.trans (integral_congr_ae ?_) (integral_inner_gradient hφ hq)
    filter_upwards [tL_ae hφ.1] with x hx
    rw [hx]
  · have h1 : ∫ x, (inner ℝ (tL (isTest_fderiv hφ.1 (EuclideanSpace.single i 1)) x) (ψ x) : ℝ)
        ∂D.vol = ∫ x, inner ℝ (fderiv ℝ φ x (EuclideanSpace.single i 1)) (ψ x) ∂D.vol := by
      refine integral_congr_ae ?_
      filter_upwards [tL_ae (isTest_fderiv hφ.1 (EuclideanSpace.single i 1))] with x hx
      rw [hx]
    have h2 : ∫ x, (inner ℝ (tL hφ.1 x) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) : ℝ) ∂D.vol
        = ∫ x, inner ℝ (φ x) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol := by
      refine integral_congr_ae ?_
      filter_upwards [tL_ae hφ.1] with x hx
      rw [hx]
    rw [h1, h2, integral_inner_fderiv hφ.1 hψ]

/-- A pair with the relations that is orthogonal to the solenoidal tests is zero. -/
theorem jet_eq_zero (D : Dom) (u : D.L2) (g : Fin 3 → D.L2)
    (h1 : jet u g ∈ (Submodule.span ℝ (relJets D))ᗮ)
    (h2 : jet u g ∈ (Submodule.span ℝ (testJets D))ᗮ) : jet u g = 0 := by
  obtain ⟨hdiv, hgrad⟩ := (mem_rel_orthogonal D u g).1 h1
  have hu : u = 0 := by
    refine helmholtz D u hdiv fun φ hφ => ?_
    have h3 := (Submodule.mem_orthogonal _ _).1 h2 _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)
    rw [inner_jet, real_inner_comm, inner_tL] at h3
    have h4 : ∀ i : Fin 3, (inner ℝ (tL (isTest_fderiv hφ.1 (EuclideanSpace.single i 1))) (g i) : ℝ)
        = -∫ x, inner ℝ (u x) (fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) ∂D.vol := fun i => by
      rw [real_inner_comm, inner_tL]
      exact hgrad _ (isTest_fderiv hφ.1 _) i
    have h5 : ∫ x, (inner ℝ (u x) (lap3 φ x) : ℝ) ∂D.vol
        = ∑ i, ∫ x, inner ℝ (u x) (fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) ∂D.vol := by
      simp only [lap3, inner_sum]
      exact integral_finsetSum _ fun i _ =>
        integrable_inner_test u (isTest_fderiv (isTest_fderiv hφ.1 _) _)
    simp only [h4, Finset.sum_neg_distrib] at h3
    rw [h5]
    linarith
  have hg : g = 0 := by
    funext i
    refine eq_zero_of_tests D (g i) fun φ hφ => ?_
    rw [hgrad φ hφ i, hu, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero E3 2 D.vol] with x hx
    rw [hx, Pi.zero_apply, inner_zero_left, Pi.zero_apply]
  rw [hu, hg]
  rfl

theorem span_testJets (D : Dom) : (Submodule.span ℝ (testJets D) : Set (Jet D)) = testJets D := by
  refine Subset.antisymm (fun x hx => ?_) Submodule.subset_span
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    have hz : ∀ x v, fderiv ℝ (fun _ : E3 => (0 : E3)) x v = 0 := fun x v => by
      rw [fderiv_fun_const]
      rfl
    refine ⟨fun _ => 0, ⟨isTest_zero, fun x => ?_⟩, ?_⟩
    · simp only [div3, hz]
      exact Finset.sum_const_zero
    have h0 : ∀ {φ : E3 → E3} (h : D.IsTest φ), (∀ x, φ x = 0) → tL h = 0 := fun h h' => by
      refine Lp.ext ?_
      filter_upwards [tL_ae h, Lp.coeFn_zero E3 2 D.vol] with x h1 h2
      rw [h1, h2, h', Pi.zero_apply]
    rw [h0 _ fun _ => rfl]
    simp only [h0 _ fun x => hz x _]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    obtain ⟨ψ, hψ, rfl⟩ := hy
    have hd : ∀ x v, fderiv ℝ (fun x => φ x + ψ x) x v = fderiv ℝ φ x v + fderiv ℝ ψ x v :=
      fun x v => by
        rw [fderiv_fun_add (isTest_differentiable hφ.1 x) (isTest_differentiable hψ.1 x)]
        rfl
    refine ⟨fun x => φ x + ψ x, ⟨isTest_add hφ.1 hψ.1, fun x => ?_⟩, ?_⟩
    · have h1 := hφ.2 x
      have h2 := hψ.2 x
      simp only [div3] at h1 h2 ⊢
      simp only [hd, PiLp.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
    · have h0 : ∀ {φ ψ χ : E3 → E3} (h : D.IsTest φ) (h' : D.IsTest ψ) (h'' : D.IsTest χ),
          (∀ x, χ x = φ x + ψ x) → tL h'' = tL h + tL h' := fun h h' h'' he => by
        refine Lp.ext ?_
        filter_upwards [tL_ae h, tL_ae h', tL_ae h'', Lp.coeFn_add (tL h) (tL h')]
          with x h1 h2 h3 h4
        rw [h3, h4, Pi.add_apply, h1, h2, he]
      rw [h0 hφ.1 hψ.1 _ fun _ => rfl]
      simp only [h0 (isTest_fderiv hφ.1 _) (isTest_fderiv hψ.1 _) _ fun x => hd x _]
      rfl
  | smul c x _ hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    have hd : ∀ x v, fderiv ℝ (fun x => c • φ x) x v = c • fderiv ℝ φ x v := fun x v => by
      rw [fderiv_fun_const_smul (isTest_differentiable hφ.1 x)]
      rfl
    refine ⟨fun x => c • φ x, ⟨isTest_const_smul c hφ.1, fun x => ?_⟩, ?_⟩
    · have h1 := hφ.2 x
      simp only [div3] at h1 ⊢
      simp only [hd, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]
    · have h0 : ∀ {φ χ : E3 → E3} (h : D.IsTest φ) (h'' : D.IsTest χ),
          (∀ x, χ x = c • φ x) → tL h'' = c • tL h := fun h h'' he => by
        refine Lp.ext ?_
        filter_upwards [tL_ae h, tL_ae h'', Lp.coeFn_smul c (tL h)] with x h1 h3 h4
        rw [h3, h4, Pi.smul_apply, h1, he]
      rw [h0 hφ.1 _ fun _ => rfl]
      simp only [h0 (isTest_fderiv hφ.1 _) _ fun x => hd x _]
      rfl

/-- The solenoidal tests are dense in the pairs with the relations. -/
theorem rel_le_closure (D : Dom) :
    (Submodule.span ℝ (relJets D))ᗮ ≤ (Submodule.span ℝ (testJets D)).topologicalClosure := by
  set S := Submodule.span ℝ (testJets D)
  have hS : S.topologicalClosure ≤ (Submodule.span ℝ (relJets D))ᗮ :=
    S.topologicalClosure_minimal (testJets_subset D) (Submodule.isClosed_orthogonal _)
  have : CompleteSpace S.topologicalClosure :=
    S.isClosed_topologicalClosure.completeSpace_coe
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := S.topologicalClosure.exists_add_mem_mem_orthogonal x
  obtain ⟨u, g, rfl⟩ := jet_surj z
  have h1 : jet u g ∈ (Submodule.span ℝ (relJets D))ᗮ := by
    have := Submodule.sub_mem _ hx (hS hy)
    rwa [add_sub_cancel_left] at this
  have h2 : jet u g ∈ Sᗮ := Submodule.orthogonal_le S.le_topologicalClosure hz
  rw [jet_eq_zero D u g h1 h2, add_zero]
  exact hy

/-- The smooth solenoidal tests are dense in `H¹ ∩ H`. -/
theorem exists_sol_approx (D : Dom) (w : D.H) (g : Fin 3 → D.L2) (hg : D.IsWeakGrad w.1 g)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ, D.IsSolTest φ ∧ eLpNorm (fun x => w.1 x - φ x) 2 D.vol < δ ∧
      ∀ i, eLpNorm (fun x => g i x - fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 D.vol < δ := by
  have h1 : jet w.1 g ∈ (Submodule.span ℝ (relJets D))ᗮ := by
    refine (mem_rel_orthogonal D _ _).2 ⟨fun q hq => ?_, hg⟩
    have hf := (gradient_memLp hq).coeFn_toLp
    rw [← inner_grad _ hf]
    exact (Submodule.mem_orthogonal _ _).1 w.2 _ (Submodule.subset_span (Or.inl ⟨q, hq, hf⟩))
  have h2 : jet w.1 g ∈ closure (testJets D) := by
    rw [← span_testJets]
    exact rel_le_closure D h1
  obtain ⟨_, ⟨φ, hφ, rfl⟩, h3⟩ := EMetric.mem_closure_iff.1 h2 δ hδ
  have h4 : ∀ (u : D.L2) {ψ : E3 → E3} (h : D.IsTest ψ),
      eLpNorm (fun x => u x - ψ x) 2 D.vol = edist u (tL h) := fun u ψ h => by
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [tL_ae h] with x hx
    rw [Pi.sub_apply, hx]
  refine ⟨φ, hφ, ?_, fun i => ?_⟩
  · rw [h4 _ hφ.1]
    exact (edist_fst_le_jet w.1 (tL hφ.1) g
      fun i => tL (isTest_fderiv hφ.1 (EuclideanSpace.single i 1))).trans_lt h3
  · rw [h4 _ (isTest_fderiv hφ.1 _)]
    exact (edist_snd_le_jet w.1 (tL hφ.1) g
      (fun i => tL (isTest_fderiv hφ.1 (EuclideanSpace.single i 1))) i).trans_lt h3

end NoFeller.Stp
