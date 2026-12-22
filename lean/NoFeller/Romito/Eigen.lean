-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.ApproxTorus
public import NoFeller.LocalEvent.Drive
public import NoFeller.Assembly.Density

@[expose] public section

/-!
# An orthonormal basis of eigenfunctions on the mean-zero torus
-/

namespace NoFeller.Rom

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt InnerProductSpace
open scoped ENNReal NNReal Topology Real

variable {D : Dom}

/-- An eigenfunction of the Laplacian among the solenoidal tests. -/
def IsEig (μ : ℝ) (t : testSpace D) : Prop := ∀ x, lap3 t.1 x = (-μ) • t.1 x

theorem IsEig.zero (μ : ℝ) : IsEig μ (0 : testSpace D) := fun x => by
  change lap3 (fun _ => (0 : E3)) x = (-μ) • (0 : E3)
  simp [lap3]

theorem IsEig.add {μ : ℝ} {s t : testSpace D} (hs : IsEig μ s) (ht : IsEig μ t) : IsEig μ (s + t) := fun x => by
  change lap3 (s.1 + t.1) x = (-μ) • (s.1 x + t.1 x)
  rw [lap3_add s.2.1 t.2.1, hs x, ht x, smul_add]

theorem IsEig.smul {μ : ℝ} {t : testSpace D} (ht : IsEig μ t) (c : ℝ) : IsEig μ (c • t) := fun x => by
  change lap3 (c • t.1) x = (-μ) • (c • t.1 x)
  rw [lap3_smul t.2.1, ht x, smul_comm]

theorem IsEig.sub {μ : ℝ} {s t : testSpace D} (hs : IsEig μ s) (ht : IsEig μ t) : IsEig μ (s - t) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ t]
  exact hs.add (ht.smul (-1))

theorem IsEig.sum {μ : ℝ} {J : Type*} (s : Finset J) {t : J → testSpace D} (h : ∀ i ∈ s, IsEig μ (t i)) :
    IsEig μ (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsEig.zero μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Integration by parts -/

theorem grad_parts {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : D.IsTest ψ) :
    ∑ i : Fin 3, ∫ x, inner ℝ (fderiv ℝ φ x (EuclideanSpace.single i 1))
        (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol = -∫ x, inner ℝ (φ x) (lap3 ψ x) ∂D.vol := by
  have h1 : ∀ i : Fin 3, ∫ x, inner ℝ (fderiv ℝ φ x (EuclideanSpace.single i 1))
        (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol
      = -∫ x, inner ℝ (φ x) (fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) ∂D.vol := fun i =>
    integral_inner_fderiv hφ (isTest_fderiv hψ _) i
  simp only [h1, Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum _ fun i _ =>
    isTest_integrable (isTest_inner hφ (isTest_fderiv (isTest_fderiv hψ _) _))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [lap3, inner_sum]

theorem lap_symm {φ ψ : E3 → E3} (hφ : D.IsTest φ) (hψ : D.IsTest ψ) :
    ∫ x, inner ℝ (lap3 φ x) (ψ x) ∂D.vol = ∫ x, inner ℝ (φ x) (lap3 ψ x) ∂D.vol := by
  have h1 := grad_parts hφ hψ
  have h2 := grad_parts hψ hφ
  have h3 : ∀ i : Fin 3, ∫ x, inner ℝ (fderiv ℝ φ x (EuclideanSpace.single i 1))
        (fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∂D.vol
      = ∫ x, inner ℝ (fderiv ℝ ψ x (EuclideanSpace.single i 1))
        (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol := fun i =>
    integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  simp only [h3] at h1
  rw [h1] at h2
  have h4 : ∫ x, inner ℝ (lap3 φ x) (ψ x) ∂D.vol = ∫ x, inner ℝ (ψ x) (lap3 φ x) ∂D.vol :=
    integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  rw [h4]
  linarith

/-- An eigenfunction with a nonzero eigenvalue is its own solenoidal part. -/
theorem qt_eig (hD : D ≠ .space) {μ : ℝ} (hμ : μ ≠ 0) {t : testSpace D} (h : IsEig μ t) :
    (qt t).1 = tL t.2.1 := by
  have hmem : tL t.2.1 ∈ D.sol := by
    rw [Dom.mem_sol]
    rintro f (⟨g, hg, hf⟩ | ⟨-, c, hf⟩)
    · rw [real_inner_comm, L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (integral_inner_gradient t.2 hg)
      filter_upwards [hf, tL_ae t.2.1] with x h1 h2
      rw [h1, h2]
    · have h3 := lap_symm t.2.1 (isTest_const hD c)
      have h4 : ∀ x, lap3 (fun _ => c) x = 0 := fun x => by simp [lap3]
      have h6 : ∀ x, lap3 t.1 x = (-μ) • t.1 x := h
      simp only [h6, h4, inner_zero_right, integral_zero, real_inner_smul_left, integral_const_mul] at h3
      have h5 : ∫ x, inner ℝ (t.1 x) c ∂D.vol = 0 := (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 hμ)
      rw [real_inner_comm, L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) h5
      filter_upwards [hf, tL_ae t.2.1] with x h1 h2
      rw [h1, h2]
  exact congrArg Subtype.val (D.sol.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)

theorem inner_eig (hD : D ≠ .space) {μ ν : ℝ} (hμ : μ ≠ 0) {s t : testSpace D} (hs : IsEig μ s) (ht : IsEig ν t)
    (hμν : μ ≠ ν) : (inner ℝ (qt s) (qt t) : ℝ) = 0 := by
  have h0 : (inner ℝ (qt s) (qt t) : ℝ) = ∫ x, inner ℝ (s.1 x) (t.1 x) ∂D.vol := by
    rw [← pair_eq_qt, Dom.pair]
    refine integral_congr_ae ?_
    filter_upwards [tL_ae s.2.1] with x hx
    rw [qt_eig hD hμ hs, hx]
  have h1 := lap_symm s.2.1 t.2.1
  simp only [hs _, ht _, real_inner_smul_left, real_inner_smul_right, integral_const_mul] at h1
  rw [h0]
  have h2 : (ν - μ) * ∫ x, inner ℝ (s.1 x) (t.1 x) ∂D.vol = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hμν.symm)

/-! ### Gram-Schmidt stays in the eigenspaces -/

theorem gs_eig (hD : D ≠ .space) {φ : ℕ → testSpace D} {μ : ℕ → ℝ} (hμ : ∀ n, 0 < μ n)
    (h : ∀ n, IsEig (μ n) (φ n)) : ∀ n, ∃ t : testSpace D, IsEig (μ n) t ∧
      qt t = gramSchmidt ℝ (fun n => qt (φ n)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set f : ℕ → D.H := fun n => qt (φ n) with hf
    choose! t ht1 ht2 using ih
    set c : ℕ → ℝ := fun i => (inner ℝ (gramSchmidt ℝ f i) (f n) : ℝ) / ‖gramSchmidt ℝ f i‖ ^ 2 with hc
    refine ⟨φ n - ∑ i ∈ Finset.Iio n, c i • t i, (h n).sub (IsEig.sum _ fun i hi => ?_), ?_⟩
    · have hi' : i < n := Finset.mem_Iio.1 hi
      by_cases h1 : μ i = μ n
      · rw [← h1]; exact (ht1 i hi').smul _
      · have h2 : c i = 0 := by
          have h9 := inner_eig hD (hμ i).ne' (ht1 i hi') (h n) h1
          rw [ht2 i hi'] at h9
          simp only [hc]
          rw [h9, zero_div]
        rw [h2, zero_smul]; exact IsEig.zero _
    · have h3 := gramSchmidt_def'' ℝ f n
      rw [map_sub, map_sum]
      have h4 : ∑ i ∈ Finset.Iio n, qt (c i • t i) = ∑ i ∈ Finset.Iio n, c i • gramSchmidt ℝ f i :=
        Finset.sum_congr rfl fun i hi => by rw [map_smul, ht2 i (Finset.mem_Iio.1 hi)]
      rw [h4, sub_eq_iff_eq_add]
      exact h3

/-! ### The plane waves -/

/-- The part of the unit vector `i` orthogonal to the frequency `a`. -/
noncomputable def perp (a : E3) (i : Fin 3) : E3 :=
  EuclideanSpace.single i 1 - ((inner ℝ a (EuclideanSpace.single i 1) : ℝ) / ‖a‖ ^ 2) • a

theorem inner_perp {a : E3} (ha : a ≠ 0) (i : Fin 3) : (inner ℝ a (perp a i) : ℝ) = 0 := by
  have ha' : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  rw [perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ ha', sub_self]

open Classical in
/-- The eigenfunctions, zero for the frequency zero. -/
noncomputable def pw (hD : D ≠ .space) (p : (Fin 3 → ℤ) × Bool × Fin 3) : testSpace D :=
  if h : freq p.1 = 0 then 0 else
    ⟨fun x => wave (freq p.1) (if p.2.1 then 0 else -(π / 2)) x • perp (freq p.1) p.2.2,
      isTest_wave_smul hD _ _ _, fun x => by rw [div3_wave_smul, inner_perp h, mul_zero]⟩

open Classical in
/-- The eigenvalues. -/
noncomputable def ev (p : (Fin 3 → ℤ) × Bool × Fin 3) : ℝ := if freq p.1 = 0 then 1 else ‖freq p.1‖ ^ 2

theorem ev_pos (p : (Fin 3 → ℤ) × Bool × Fin 3) : 0 < ev p := by
  unfold ev
  split_ifs with h
  · exact one_pos
  · exact pow_pos (norm_pos_iff.2 h) 2

theorem pw_eig (hD : D ≠ .space) (p : (Fin 3 → ℤ) × Bool × Fin 3) : IsEig (ev p) (pw hD p) := by
  by_cases h : freq p.1 = 0
  · rw [pw, ev, dite_eq_left h, ite_eq_left h]; exact IsEig.zero _
  · rw [pw, ev, dite_eq_right h, ite_eq_right h]
    exact fun x => lap3_wave_smul _ _ _ x

theorem wave_phase (a : E3) (b : ℝ) (x : E3) :
    wave a b x = Real.cos b * wave a 0 x - Real.sin b * wave a (-(π / 2)) x := by
  unfold wave
  rw [add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.cos_add]
  ring

/-- A field in `H` on the mean-zero torus that is orthogonal to all eigenfunctions is zero. -/
theorem complete (hD0 : D = .torusZero) (hD : D ≠ .space) (w : D.H)
    (h : ∀ p, (inner ℝ w (qt (pw hD p)) : ℝ) = 0) : w = 0 := by
  have hfin := isFiniteMeasure_vol hD
  have hwi : Integrable w.1 D.vol := (Lp.memLp w.1).integrable (by norm_num)
  have hsol := (Dom.mem_sol D w.1).1 w.2
  -- gradients and constants
  have hgr : ∀ q : E3 → ℝ, D.IsTest q → ∫ x, inner ℝ (w.1 x) (gradient q x) ∂D.vol = 0 := by
    intro q hq
    have hf := (gradient_memLp hq).coeFn_toLp
    have h1 := hsol _ (Or.inl ⟨q, hq, hf⟩)
    rw [real_inner_comm, L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have hcst : ∀ c : E3, ∫ x, inner ℝ (w.1 x) c ∂D.vol = 0 := by
    intro c
    have hf := (memLp_const (p := 2) (μ := D.vol) c).coeFn_toLp
    have h1 := hsol _ (Or.inr ⟨hD0, c, hf⟩)
    rw [real_inner_comm, L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  -- all plane waves
  have hi : ∀ k b (v : E3), Integrable (fun x => (inner ℝ (w.1 x) (wave (freq k) b x • v) : ℝ)) D.vol :=
    fun k b v => integrable_inner_test w.1 (isTest_wave_smul hD k b v)
  have h2 : ∀ (k : Fin 3 → ℤ) (s : Bool) (j : Fin 3),
      ∫ x, inner ℝ (w.1 x) (wave (freq k) (if s then 0 else -(π / 2)) x • EuclideanSpace.single j (1 : ℝ)) ∂D.vol
        = 0 := by
    intro k s j
    set b : ℝ := if s then 0 else -(π / 2) with hb
    by_cases hk : freq k = 0
    · have h3 := hcst (Real.cos b • EuclideanSpace.single j (1 : ℝ))
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h3
      simp only [wave, hk, inner_zero_left, zero_add]
    · have h3 := h (k, s, j)
      rw [← pair_eq_qt, Dom.pair, pw, dite_eq_right hk] at h3
      simp only at h3
      have h4 : ∫ x, (inner ℝ (w.1 x) (wave (freq k) b x • freq k) : ℝ) ∂D.vol = 0 := by
        have h5 := hgr _ (isTest_wave hD k (b - π / 2))
        simpa only [gradient_wave, sub_add_cancel] using h5
      set c : ℝ := (inner ℝ (freq k) (EuclideanSpace.single j 1) : ℝ) / ‖freq k‖ ^ 2 with hc
      have h6 : ∀ x, (inner ℝ (w.1 x) (wave (freq k) b x • EuclideanSpace.single j (1 : ℝ)) : ℝ)
          = inner ℝ (w.1 x) (wave (freq k) b x • perp (freq k) j)
            + c * inner ℝ (w.1 x) (wave (freq k) b x • freq k) := fun x => by
        rw [perp]
        simp only [inner_sub_right, real_inner_smul_right]
        ring
      simp only [h6]
      rw [integral_add (hi k b _) ((hi k b _).const_mul c), integral_const_mul, h4, h3]
      simp
  have h7 : ∀ (k : Fin 3 → ℤ) (b : ℝ) (j : Fin 3),
      ∫ x, inner ℝ (w.1 x) (wave (freq k) b x • EuclideanSpace.single j (1 : ℝ)) ∂D.vol = 0 := by
    intro k b j
    have h8 : ∀ x, (inner ℝ (w.1 x) (wave (freq k) b x • EuclideanSpace.single j (1 : ℝ)) : ℝ)
        = Real.cos b * inner ℝ (w.1 x) (wave (freq k) 0 x • EuclideanSpace.single j (1 : ℝ))
          - Real.sin b * inner ℝ (w.1 x) (wave (freq k) (-(π / 2)) x • EuclideanSpace.single j (1 : ℝ)) :=
      fun x => by
        rw [wave_phase]
        simp only [real_inner_smul_right]
        ring
    simp only [h8]
    rw [integral_sub ((hi k _ _).const_mul _) ((hi k _ _).const_mul _), integral_const_mul, integral_const_mul]
    have h9 := h2 k true j
    have h10 := h2 k false j
    simp only [ite_true, Bool.false_eq_true, ite_false] at h9 h10
    rw [h9, h10]; simp
  have hu : ∀ j : Fin 3, Integrable (fun x => w.1 x j) D.vol := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).integrable_comp hwi
  have h0 : ∀ᵐ x ∂D.vol, w.1 x = 0 := by
    refine ae_eq_zero_of_tests D (hwi.locallyIntegrable) fun φ hφ => ?_
    have h1 : ∀ j : Fin 3, ∫ x, w.1 x j * φ x j ∂D.vol = 0 := fun j => by
      refine integral_mul_periodic (hu j) (fun k b => ?_) (isTest_coord hφ j).smooth.continuous
        ((isTest_coord hφ j).periodic hD)
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h7 k b j)
      simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    have h3 : ∀ x, (inner ℝ (w.1 x) (φ x) : ℝ) = ∑ j, w.1 x j * φ x j := fun x => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    simp only [h3]
    have h4 : ∀ j : Fin 3, Integrable (fun x => w.1 x j * φ x j) D.vol := fun j => by
      refine (integrable_inner_test w.1
        (isTest_smul (isTest_coord hφ j) (isTest_const hD (EuclideanSpace.single j 1)))).congr
        (Eventually.of_forall fun x => ?_)
      simp only [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    rw [integral_finsetSum _ fun j _ => h4 j]
    exact Finset.sum_eq_zero fun j _ => h1 j
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h0, Lp.coeFn_zero E3 2 D.vol] with x h1 h2
  rw [h1]
  exact h2.symm

/-- **The basis.** -/
theorem exists_eigenbasis : ∃ (J : Set ℕ) (e : J → Dom.torusZero.H) (τ : J → testSpace Dom.torusZero) (μ : J → ℝ),
    Orthonormal ℝ e ∧ (∀ i, qt (τ i) = e i) ∧ (∀ i, IsEig (μ i) (τ i)) ∧ (∀ i, 0 < μ i) ∧
      (Submodule.span ℝ (range e))ᗮ = ⊥ := by
  have hD : Dom.torusZero ≠ .space := by simp
  obtain ⟨num, hnum⟩ := exists_surjective_nat ((Fin 3 → ℤ) × Bool × Fin 3)
  set f : ℕ → Dom.torusZero.H := fun n => qt (pw hD (num n)) with hf
  choose t ht1 ht2 using gs_eig hD (φ := fun n => pw hD (num n)) (μ := fun n => ev (num n))
    (fun n => ev_pos _) (fun n => pw_eig hD _)
  refine ⟨{i | gramSchmidtNormed ℝ f i ≠ 0}, fun i => gramSchmidtNormed ℝ f i,
    fun i => (‖gramSchmidt ℝ f i‖)⁻¹ • t i, fun i => ev (num i), gramSchmidtNormed_orthonormal' f, fun i => ?_,
    fun i => (ht1 i).smul _, fun i => ev_pos _, ?_⟩
  · rw [map_smul, ht2]; rfl
  · rw [Submodule.eq_bot_iff]
    intro w hw
    refine complete rfl hD w fun p => ?_
    obtain ⟨n, rfl⟩ := hnum p
    have h3 : f n ∈ Submodule.span ℝ (range (gramSchmidtNormed ℝ f)) := by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.subset_span (mem_range_self n)
    have h4 : f n ∈ Submodule.span ℝ (range fun i : {i | gramSchmidtNormed ℝ f i ≠ 0} =>
        gramSchmidtNormed ℝ f i) := by
      refine Submodule.span_le.2 ?_ h3
      rintro _ ⟨i, rfl⟩
      by_cases h5 : gramSchmidtNormed ℝ f i = 0
      · rw [h5]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, h5⟩, rfl⟩
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hw _ h4

end NoFeller.Rom
