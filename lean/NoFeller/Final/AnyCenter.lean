-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Final.Continuum
public import NoFeller.Center
public import NoFeller.Assembly.Agree

@[expose] public section

/-!
# Assertions (i) and (ii) of Theorem 1.1 at every point of the prevalent set
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

/-! ### Translation on `H` -/

theorem Dom.sobNorm_trH (D : Dom) (s : ℝ) (y : E3) (u : D.H) : D.sobNorm s (D.trH y u) = D.sobNorm s u := by
  have norm_eq : ∀ v : D.L2, ‖D.tr y v‖ₑ = ‖v‖ₑ := fun v => by
    rw [← ofReal_norm_eq_enorm, (D.tr y).norm_map, ofReal_norm_eq_enorm]
  rw [D.sobNorm_eq, D.sobNorm_eq]
  congr 1
  change ‖D.tr y u.1‖ₑ ^ 2 + D.sobSemi s ⇑(D.tr y u.1) = ‖u.1‖ₑ ^ 2 + D.sobSemi s ⇑u.1
  rw [norm_eq, D.sobSemi_eq', D.sobSemi_eq']
  congr 1
  refine lintegral_congr fun z => ?_
  have e : D.tr z (D.tr y u.1) - D.tr y u.1 = D.tr y (D.tr z u.1 - u.1) := by
    rw [map_sub, D.tr_tr, D.tr_tr, add_comm]
  rw [e, norm_eq]

theorem Dom.Hs.trH {s : ℝ} {u : D.H} (hu : u ∈ D.Hs s) (y : E3) : D.trH y u ∈ D.Hs s := by
  change D.sobNorm s _ < ⊤
  rw [D.sobNorm_trH]; exact hu

theorem Dom.sobNorm_neg (D : Dom) (s : ℝ) (u : D.H) : D.sobNorm s (-u) = D.sobNorm s u := by
  rw [D.sobNorm_eq, D.sobNorm_eq]
  congr 1
  change ‖-u.1‖ₑ ^ 2 + D.sobSemi s ⇑(-u.1) = ‖u.1‖ₑ ^ 2 + D.sobSemi s ⇑u.1
  rw [enorm_neg, D.sobSemi_eq', D.sobSemi_eq']
  congr 1
  refine lintegral_congr fun z => ?_
  have e : D.tr z (-u.1) - -u.1 = -(D.tr z u.1 - u.1) := by rw [map_neg]; abel
  rw [e, enorm_neg]

theorem Dom.Hs.sub {s : ℝ} {u v : D.H} (hu : u ∈ D.Hs s) (hv : v ∈ D.Hs s) : u - v ∈ D.Hs s := by
  rw [sub_eq_add_neg]
  refine Dom.Hs.add hu ?_
  change D.sobNorm s _ < ⊤
  rw [D.sobNorm_neg]; exact hv

theorem Dom.HasSmoothRep.trH {h : D.H} (hh : D.HasSmoothRep h) (y : E3) : D.HasSmoothRep (D.trH y h) := by
  obtain ⟨f, f1, f2, f3⟩ := hh
  refine ⟨fun x => f (x + y), f1.comp (contDiff_id.add contDiff_const), fun hD k x => ?_, ?_⟩
  · change f (x + latt k + y) = f (x + y)
    rw [show x + latt k + y = x + y + latt k by abel]; exact f2 hD k _
  · have per : ∀ x, f (D.shift y x) = f (x + y) := by
      intro x
      have tor : ∀ (hD : D ≠ .space), f (wrap3 (x + y)) = f (x + y) := fun hD => by
        obtain ⟨k, hk⟩ := wrap3_eq (x + y)
        rw [hk, f2 hD]
      cases D
      · rfl
      · exact tor (by simp)
      · exact tor (by simp)
    have h1 := Lp.coeFn_compMeasurePreserving h.1 (D.measurePreserving_shift y)
    have h2 := (D.measurePreserving_shift y).quasiMeasurePreserving.ae f3
    filter_upwards [h1, h2] with x a b
    exact a.trans (b.trans (per x))

/-! ### Assertion (ii) -/

/-- The times `2/(n + k + 3)`, for which `J_ε` is the mollifier with index `n + k`. -/
noncomputable def times (k n : ℕ) : ℝ≥0 := ⟨2 / ((n + k : ℕ) + 3), by positivity⟩

theorem times_pos (k n : ℕ) : 0 < times k n := by
  change (0 : ℝ) < 2 / ((n + k : ℕ) + 3); positivity

theorem tendsto_times (k : ℕ) : Tendsto (times k) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat (k + 3))
  refine h1.congr fun n => ?_
  change 2 / ((n + (k + 3) : ℕ) : ℝ) = 2 / (((n + k : ℕ) : ℝ) + 3)
  push_cast; ring

theorem kernelBump_times (k n : ℕ) : kernelBump (times k n) (times_pos k n) = bump (n + k) := by
  have e1 : (times k n : ℝ) / 4 = 1 / (2 * (((n + k : ℕ) : ℝ) + 3)) := by
    change 2 / (((n + k : ℕ) : ℝ) + 3) / 4 = _
    field_simp; norm_num
  have e2 : (times k n : ℝ) / 2 = 1 / (((n + k : ℕ) : ℝ) + 3) := by
    change 2 / (((n + k : ℕ) : ℝ) + 3) / 2 = _
    field_simp
  simp only [kernelBump, bump, e1, e2]

theorem Dom.mollH_times (D : Dom) (k n : ℕ) (g : D.H) :
    (D.mollH (times k n) (times_pos k n) g).1 = D.moll (bump (n + k)) g.1 := by
  rw [← kernelBump_times]; rfl

/-- The two sequences of smooth data that converge to `ψ + g`. -/
theorem local_sequences (hρ : ρ < 1 / 8) (F : CutFamily Q D ρ) {s : ℝ} {g : D.H} (hψ : F.ψ ∈ D.Hs s)
    (hgs : g ∈ D.Hs s)
    (htr : ∀ b ∈ Icc (0 : ℝ) 1, Tendsto (fun t => D.sobNorm s (F.VH b t - F.ψ)) (𝓝[>] 0) (𝓝 0)) :
    ∃ k, Approximate D s (F.ψ + g)
      (fun n => F.VH 0 (times k n) + D.mollH (times k n) (times_pos k n) g)
      (fun n => F.VH 1 (times k n) + D.mollH (times k n) (times_pos k n) g) := by
  have lim : ∀ b ∈ Icc (0 : ℝ) 1, Tendsto (fun n => D.sobNorm s
      (F.VH b (times 0 n) + D.mollH (times 0 n) (times_pos 0 n) g - (F.ψ + g))) atTop (𝓝 0) := by
    intro b hb
    have h1 : Tendsto (fun n => D.sobNorm s (F.VH b (times 0 n) - F.ψ)) atTop (𝓝 0) :=
      (htr b hb).comp (tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (tendsto_times 0),
        Eventually.of_forall fun n => times_pos 0 n⟩)
    have h2 : Tendsto (fun n => D.sobNorm s (D.mollH (times 0 n) (times_pos 0 n) g - g)) atTop (𝓝 0) := by
      have hg' : D.sobSq s g.1 < ⊤ := by
        rw [← D.sobNorm_sq]; exact ENNReal.pow_lt_top hgs
      have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞)).comp
        (D.tendsto_sobSq_moll s g.1 hg')
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      refine h3.congr fun n => ?_
      rw [D.sobNorm_eq, Submodule.coe_sub, D.mollH_times, add_zero]; rfl
    have h3 := ENNReal.Tendsto.const_mul (a := 2) (h1.add h2) (Or.inr (by simp))
    rw [add_zero, mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => ?_
    have e : F.VH b (times 0 n) + D.mollH (times 0 n) (times_pos 0 n) g - (F.ψ + g)
        = (F.VH b (times 0 n) - F.ψ) + (D.mollH (times 0 n) (times_pos 0 n) g - g) := by abel
    simp only [e]
    exact D.sobNorm_add_le s _ _
  have ev : ∀ b ∈ Icc (0 : ℝ) 1, ∀ᶠ n in atTop, D.sobNorm s
      (F.VH b (times 0 n) + D.mollH (times 0 n) (times_pos 0 n) g - (F.ψ + g)) < ⊤ := fun b hb =>
    (lim b hb).eventually (gt_mem_nhds (by simp))
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((ev 0 (by simp)).and (ev 1 (by simp)))
  have shift : ∀ n, times k n = times 0 (n + k) := fun n => by
    apply NNReal.eq
    change 2 / (((n + k : ℕ) : ℝ) + 3) = 2 / (((n + k + 0 : ℕ) : ℝ) + 3)
    rw [add_zero]
  have data_eq : ∀ b n, F.VH b (times k n) + D.mollH (times k n) (times_pos k n) g
      = F.VH b (times 0 (n + k)) + D.mollH (times 0 (n + k)) (times_pos 0 (n + k)) g := by
    intro b n; simp only [shift]
  have sm : ∀ b ∈ Icc (0 : ℝ) 1, ∀ n, D.HasSmoothRep
      (F.VH b (times k n) + D.mollH (times k n) (times_pos k n) g) := fun b hb n => by
    have ht : (times k n : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨times_pos k n, by
      change 2 / (((n + k : ℕ) : ℝ) + 3) ≤ 1
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (n + k) : (0 : ℝ) ≤ _)]⟩
    refine (D.hasSmoothRep_of_support (F.smooth_at hb ht) hρ (F.support b hb _ ht)
      (F.VH_eq b hb _ ht)).add ⟨D.mollRep (bump (n + k)) g.1, D.mollRep_contDiff _ _,
        fun hD => D.mollRep_periodic hD _ _, ?_⟩
    rw [D.mollH_times]; exact D.moll_ae (bump_lt _) _
  have mem : ∀ b n, D.sobNorm s
      (F.VH b (times 0 (n + k)) + D.mollH (times 0 (n + k)) (times_pos 0 (n + k)) g - (F.ψ + g)) < ⊤ →
      F.VH b (times k n) + D.mollH (times k n) (times_pos k n) g ∈ D.Hs s := fun b n h1 => by
    rw [data_eq]
    have h2 := Dom.Hs.add h1 (Dom.Hs.add hψ hgs)
    rwa [sub_add_cancel] at h2
  refine ⟨k, fun n => ⟨sm 0 (by simp) n, sm 1 (by simp) n, mem 0 n (hk (n + k) (by omega)).1,
    mem 1 n (hk (n + k) (by omega)).2⟩, ?_, ?_⟩
  · simp only [data_eq]; exact (lim 0 (by simp)).comp (tendsto_add_atTop_nat k)
  · simp only [data_eq]; exact (lim 1 (by simp)).comp (tendsto_add_atTop_nat k)

/-- Separation for suitable solutions, center at the origin. -/
theorem local_separated (h0 : 0 < lam) (h8 : lam < 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 8)
    (F : CutFamily Q D ρ) {g : D.H} (hg : D.Centered g) (k : ℕ) {ι : Type} [Countable ι]
    (Φ : Diffusion D ι) : Separated Φ (fun X => X.InSuitable)
      (fun n => F.VH 0 (times k n) + D.mollH (times k n) (times_pos k n) g)
      (fun n => F.VH 1 (times k n) + D.mollH (times k n) (times_pos k n) g) := by
  refine separated_of_near h0 hρ0 hρ F (a := 3 / 2 * lam) (by linarith) (fun X => X.InSuitable)
    (data := fun b n => F.VH b (times k n) + D.mollH (times k n) (times_pos k n) g) (g := 0)
    (tendsto_times k) fun R hR => ?_
  obtain ⟨T, hT0, hT1, est⟩ := local_estimate h0 (by linarith) Q D hρ0 hρ F (a := 3 / 2 * lam)
    (by linarith) (by linarith) (by linarith) hg Φ (η := 1 / 4) (by norm_num)
  obtain ⟨C, est⟩ := est R hR
  refine ⟨√|C|, T, Real.sqrt_nonneg _, hT0, fun b hb n t hnt htT Ω X hX => ?_⟩
  obtain ⟨Y, rfl, hY⟩ := hX
  obtain ⟨S, hS, hPS, good⟩ := est b hb (times k n) (times_pos k n)
    (le_trans (by exact_mod_cast hnt) htT) Ω Y hY
  refine (measure_mono fun ω hω => ?_).trans hPS
  by_contra hno
  have h1 := good ω hno t hnt htT
  have t0 : (0 : ℝ) ≤ t := t.2
  refine absurd (show _ < _ from hω) (not_lt.2 ?_)
  have r2 : (t : ℝ) ^ ((1 / 2 + 2 * (3 / 2 * lam)) / 2) = √((t : ℝ) ^ (1 / 2 + 2 * (3 / 2 * lam))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul t0]; congr 1; ring
  rw [add_zero, r2, ← Real.sqrt_mul (abs_nonneg _)]
  exact Real.sqrt_le_sqrt (h1.trans (by gcongr; exact le_abs_self _))

/-! ### Transport along a translation -/

theorem exists_back {ι : Type} (Φ : Diffusion D ι) (y : E3) : ∃ Φ' : Diffusion D ι,
    (∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k)) ∧
    ∀ u k, Φ.G (D.trH (-y) u) k = D.trH (-y) (Φ'.G u k) := by
  obtain ⟨Φ', h⟩ := exists_translate Φ y
  refine ⟨Φ', h, fun u k => ?_⟩
  have h1 := h (D.trH (-y) u) k
  rw [D.trH_self_neg] at h1
  rw [h1, D.trH_neg_self]

/-- Assertion (ii) for a datum with center `y`. -/
theorem separated_translate {ι : Type} [Countable ι] (Φ Φ' : Diffusion D ι) {y : E3}
    (hΦ : ∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k)) {h₀ h₁ : ℕ → D.H}
    (h : Separated Φ' (fun X => X.InSuitable) h₀ h₁) :
    Separated Φ (fun X => X.InSuitable) (fun n => D.trH (-y) (h₀ n)) (fun n => D.trH (-y) (h₁ n)) := by
  obtain ⟨T, hT, h⟩ := h
  refine ⟨T, hT, fun t ht htT => ?_⟩
  obtain ⟨ℓ, θ, hθ, hθ2, N, h⟩ := h t ht htT
  have mean : ∀ {h : D.H} {Ω : Type} (X : MartSol Φ (D.trH (-y) h) Ω), X.IsSuitable →
      ∃ Y : MartSol Φ' h Ω, Y.IsSuitable ∧ Y.toWeakSol.mean θ ℓ t = X.toWeakSol.mean θ (D.trH (-y) ℓ) t := by
    intro h Ω X hX
    obtain ⟨Y, hY, hu, hP⟩ := translate_suitable hΦ (h' := h) (D.trH_self_neg y h).symm X hX
    refine ⟨Y, hY, ?_⟩
    have m : Measurable[X.mΩ] fun ω => θ (inner ℝ (D.trH (-y) ℓ) (X.u t ω)) :=
      (hθ.comp (continuous_const.inner continuous_id)).measurable.comp (X.toWeakSol.measurable_u t)
    have h1 := integral_of_agree hP m
    unfold WeakSol.mean
    simp only [hu, ← D.inner_trH_neg]
    exact h1
  refine ⟨D.trH (-y) ℓ, θ, hθ, hθ2, N, fun n hn m hm Ω₀ Ω₁ X₀ X₁ hX₀ hX₁ => ?_⟩
  obtain ⟨X₀, rfl, hX₀⟩ := hX₀
  obtain ⟨X₁, rfl, hX₁⟩ := hX₁
  obtain ⟨Y₀, hY₀, e₀⟩ := mean X₀ hX₀
  obtain ⟨Y₁, hY₁, e₁⟩ := mean X₁ hX₁
  have := h n hn m hm Ω₀ Ω₁ Y₀.toWeakSol Y₁.toWeakSol ⟨Y₀, rfl, hY₀⟩ ⟨Y₁, rfl, hY₁⟩
  rwa [e₀, e₁] at this

/-! ### Assertion (i) -/

theorem WeakSol.law_apply {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type} (X : WeakSol Φ h Ω)
    (T : ℝ≥0) {E : Set (Iic T → D.H)} (hE : MeasurableSet E) :
    X.law T E = X.P {ω | (fun t : Iic T => X.u t ω) ∈ E} := by
  letI := X.mΩ
  have m : Measurable fun ω => fun t : Iic T => X.u t ω := measurable_pi_iff.2 fun t => X.measurable_u t
  unfold WeakSol.law
  exact Measure.map_apply m hE

/-- Solutions with different almost sure limits of the same observations have mutually singular laws. -/
theorem law_singular {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω Ω' : Type} (X : WeakSol Φ h Ω)
    (X' : WeakSol Φ h Ω') {f : ℕ → D.H → ℝ} (hf : ∀ j, Continuous (f j)) {q : ℕ → ℝ≥0}
    (hq : Tendsto q atTop (𝓝 0)) {b b' : ℝ} (hb : b ≠ b')
    (h1 : X.P {ω | ¬ Tendsto (fun j => f j (X.u (q j) ω)) atTop (𝓝 b)} = 0)
    (h2 : X'.P {ω | ¬ Tendsto (fun j => f j (X'.u (q j) ω)) atTop (𝓝 b')} = 0) {T : ℝ≥0}
    (hT : 0 < T) : X.law T ⟂ₘ X'.law T := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hq.eventually (gt_mem_nhds hT))
  set r : ℕ → Iic T := fun j => ⟨q (j + J), (hJ (j + J) (by omega)).le⟩ with hr
  set E : Set (Iic T → D.H) := {x | Tendsto (fun j => f (j + J) (x (r j))) atTop (𝓝 b')} with hE
  have mE : MeasurableSet E := measurableSet_tendsto (𝓝 b') fun j =>
    (hf (j + J)).measurable.comp (measurable_pi_apply (r j))
  refine ⟨E, mE, ?_, ?_⟩
  · rw [X.law_apply T mE]
    refine measure_mono_null (t := {ω | ¬ Tendsto (fun j => f j (X.u (q j) ω)) atTop (𝓝 b)}) ?_ h1
    intro ω hω hlim
    exact hb (tendsto_nhds_unique ((tendsto_add_atTop_iff_nat J).2 hlim) hω)
  · rw [X'.law_apply T mE.compl]
    refine measure_mono_null (t := {ω | ¬ Tendsto (fun j => f j (X'.u (q j) ω)) atTop (𝓝 b')}) ?_ h2
    intro ω hω hlim
    exact hω ((tendsto_add_atTop_iff_nat J).2 hlim)

/-- Assertion (i), center at the origin. -/
theorem singular_continuum_center (h0 : 0 < lam) (h8 : lam < 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 8)
    (F : CutFamily Q D ρ) {g : D.H} (hg : D.Centered g) {ι : Type} [Countable ι] (Φ : Diffusion D ι) :
    ∃ (f : ℕ → D.H → ℝ) (q : ℕ → ℝ≥0), (∀ j, Continuous (f j)) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ b ∈ Icc (0 : ℝ) 1, ∃ (Ω : Type) (X : MartSol Φ (F.ψ + g) Ω), X.IsSuitable ∧
        X.P {ω | ¬ Tendsto (fun j => f j (X.u (q j) ω)) atTop (𝓝 b)} = 0 := by
  obtain ⟨R, hR1, c, hc, hB⟩ := Q.lower_ball
  have hR : 0 < R := by linarith
  set m : ℝ := min (1 / 2) ((ρ / (4 * R)) ^ 2) with hm
  have mpos : 0 < m := by positivity
  let q : ℕ → ℝ≥0 := fun j => ⟨m / ((j : ℝ) + 1), by positivity⟩
  have q0 : ∀ j, 0 < q j := fun j => by change (0 : ℝ) < m / ((j : ℝ) + 1); positivity
  have qm : ∀ j, (q j : ℝ) ≤ m := fun j => by
    change m / ((j : ℝ) + 1) ≤ m
    exact div_le_self mpos.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have qlim : Tendsto q atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat m).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n => ?_
    change m / ((n + 1 : ℕ) : ℝ) = m / ((n : ℝ) + 1)
    push_cast; rfl
  have q1 : ∀ j, (q j : ℝ) < 1 := fun j =>
    lt_of_le_of_lt ((qm j).trans (min_le_left _ _)) (by norm_num)
  have qR : ∀ j, R * √(q j : ℝ) ≤ ρ / 4 := fun j => by
    have h1 : √(q j : ℝ) ≤ ρ / (4 * R) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ / (4 * R))]
      exact Real.sqrt_le_sqrt ((qm j).trans (min_le_right _ _))
    calc _ ≤ R * (ρ / (4 * R)) := by gcongr
      _ = _ := by field_simp
  choose ℓ hℓ hℓ2 using fun j => F.exists_separator hρ hc hB (q0 j : (0 : ℝ) < q j) (q1 j).le (qR j)
  refine ⟨fun j v => inner ℝ (ℓ j) (v - F.VH 0 (q j)), q, fun j => by fun_prop, qlim, fun b hb => ?_⟩
  exact exists_limit_solution h0 h8 hρ0 hρ F hg Φ hR1 hc q0 q1 qlim hℓ hℓ2 hb

/-- Assertion (i) for a datum with center `y`. -/
theorem singular_continuum (h0 : 0 < lam) (h8 : lam < 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 8)
    (F : CutFamily Q D ρ) {h : D.H} {y : E3} (hg : D.Centered (D.trH y h - F.ψ)) {ι : Type}
    [Countable ι] (Φ : Diffusion D ι) : SingularContinuum Φ h := by
  obtain ⟨Φ', hΦ, hback⟩ := exists_back Φ y
  obtain ⟨f, q, hf, hq, sol⟩ := singular_continuum_center h0 h8 hρ0 hρ F hg Φ'
  have sol2 : ∀ b : Icc (0 : ℝ) 1, ∃ (Ω : Type) (X : MartSol Φ h Ω), X.IsSuitable ∧
      X.P {ω | ¬ Tendsto (fun j => f j (D.trH y (X.u (q j) ω))) atTop (𝓝 (b : ℝ))} = 0 := by
    intro b
    obtain ⟨Ω, X, hX, hlim⟩ := sol b b.2
    have e : h = D.trH (-y) (F.ψ + (D.trH y h - F.ψ)) := by
      rw [add_sub_cancel, D.trH_neg_self]
    obtain ⟨Y, hY, hu, hP⟩ := translate_suitable hback e X hX
    refine ⟨Ω, Y, hY, ?_⟩
    simp only [hu, D.trH_self_neg]
    letI := X.mΩ
    have mS : MeasurableSet {ω | ¬ Tendsto (fun j => f j (X.u (q j) ω)) atTop (𝓝 (b : ℝ))} :=
      (measurableSet_tendsto (𝓝 (b : ℝ)) fun j =>
        (hf j).measurable.comp (X.toWeakSol.measurable_u (q j))).compl
    rw [(hP _ mS).2]; exact hlim
  choose Ω X hX hlim using sol2
  refine ⟨Ω, X, hX, fun b b' hb T hT => ?_⟩
  exact law_singular (X b).toWeakSol (X b').toWeakSol (f := fun j v => f j (D.trH y v))
    (fun j => (hf j).comp (D.continuous_trH y)) hq (fun h => hb (Subtype.ext h)) (hlim b) (hlim b') hT

/-- Theorem 1.1 (i) and (ii) from a profile. -/
theorem prevalent_of_profile (h0 : 0 < lam) (h8 : lam < 1 / 16) (Q : Profile lam) (D : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ S : Set D.H, D.Prevalent s S ∧ ∀ h ∈ S,
      (∀ (ι : Type) [Countable ι] (Φ : Diffusion D ι), SingularContinuum Φ h) ∧
      ∃ h₀ h₁ : ℕ → D.H, Approximate D s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion D ι), Separated Φ (fun X => X.InSuitable) h₀ h₁ := by
  obtain ⟨ρ₀, hρ₀, hF⟩ := prop_3_1 h0 (by linarith) Q D hs hs' one_pos
  obtain ⟨F, hψ1, htr⟩ := hF (min ρ₀ (1 / 8) / 2) (by positivity) (by
    linarith [min_le_left ρ₀ (1 / 8), lt_min hρ₀ (by norm_num : (0 : ℝ) < 1 / 8)])
  have hρ0 : 0 < min ρ₀ (1 / 8) / 2 := by positivity
  have hρ : min ρ₀ (1 / 8) / 2 < 1 / 8 := by linarith [min_le_right ρ₀ (1 / 8)]
  have hψ : F.ψ ∈ D.Hs s := hψ1.trans ENNReal.one_lt_top
  refine ⟨centeredData D s F.ψ, centered_prevalent D hψ, fun h hh => ?_⟩
  obtain ⟨hhs, y, _, hg⟩ := hh
  refine ⟨fun ι _ Φ => singular_continuum h0 h8 hρ0 hρ F hg Φ, ?_⟩
  have hgs : D.trH y h - F.ψ ∈ D.Hs s := Dom.Hs.sub (Dom.Hs.trH hhs y) hψ
  obtain ⟨k, happ⟩ := local_sequences hρ F hψ hgs htr
  refine ⟨fun n => D.trH (-y) (F.VH 0 (times k n) + D.mollH (times k n) (times_pos k n) (D.trH y h - F.ψ)),
    fun n => D.trH (-y) (F.VH 1 (times k n) + D.mollH (times k n) (times_pos k n) (D.trH y h - F.ψ)),
    ?_, fun ι _ Φ => ?_⟩
  swap
  · obtain ⟨Φ', hΦ, _⟩ := exists_back Φ y
    exact separated_translate Φ Φ' hΦ (local_separated h0 h8 hρ0 hρ F hg k Φ')
  · obtain ⟨a, b, c⟩ := happ
    have e : ∀ v : D.H, D.sobNorm s (D.trH (-y) v - h)
        = D.sobNorm s (v - (F.ψ + (D.trH y h - F.ψ))) := fun v => by
      rw [add_sub_cancel, ← D.sobNorm_trH s y, D.trH_sub, D.trH_self_neg]
    refine ⟨fun n => ⟨(a n).1.trH _, (a n).2.1.trH _, Dom.Hs.trH (a n).2.2.1 _,
      Dom.Hs.trH (a n).2.2.2 _⟩, ?_, ?_⟩
    · simp only [e]; exact b
    · simp only [e]; exact c

end NoFeller
