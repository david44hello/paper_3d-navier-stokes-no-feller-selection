-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.Laws.Approx
public import NoFeller.LocalPath.L4Dom
public import NoFeller.LocalEvent.CrossV
public import NoFeller.LocalEvent.Tests

@[expose] public section

/-!
# Fields at one time: interpolation, weighted squares, weighted dissipation
-/

namespace NoFeller.Lim

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal ContDiff Topology

variable {D : Dom}

/-! ### The interpolation inequality in linear form -/

/-- `∫ |u|⁴`, square root. -/
noncomputable def h4 (D : Dom) (u : D.L2) : ℝ≥0∞ := (∫⁻ x, ‖u x‖ₑ ^ 4 ∂D.vol) ^ (1 / 2 : ℝ)

/-- `‖u‖² + ‖∇u‖²`. -/
noncomputable def q1 (D : Dom) (u : D.H) : ℝ≥0∞ := ‖u‖ₑ ^ 2 + D.dissip u

theorem h4_pow (u : D.L2) : h4 D u ^ 4 = (∫⁻ x, ‖u x‖ₑ ^ 4 ∂D.vol) ^ 2 := by
  rw [h4, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num

theorem h4_sq (u : D.L2) : h4 D u ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 4 ∂D.vol := by
  rw [h4, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Interpolation with a small constant.** -/
theorem h4_le (D : Dom) : ∀ η : ℝ≥0, 0 < η → ∃ K : ℝ≥0, ∀ u : D.H, h4 D u.1 ≤ η * q1 D u + K * ‖u‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := Pth.l4_dom D
  intro η hη
  refine ⟨C ^ 2 / (4 * η ^ 3), fun u => ?_⟩
  rcases eq_or_ne (D.dissip u) ⊤ with hD | hD
  · have : q1 D u = ⊤ := by rw [q1, hD]; simp
    rw [this, ENNReal.mul_top (by exact_mod_cast hη.ne'), top_add]; exact le_top
  obtain ⟨g, hg, hgd⟩ := exists_weakGrad (lt_top_iff_ne_top.2 hD)
  have h1 := hC u.1 g hg
  rw [← hgd] at h1
  have hu : ‖u.1‖ₑ = ‖u‖ₑ := rfl
  rw [hu, add_comm (D.dissip u)] at h1
  set K : ℝ≥0 := C ^ 2 / (4 * η ^ 3) with hK
  have hK' : (4 * η ^ 3) * K = C ^ 2 := by rw [hK]; field_simp
  suffices h : h4 D u.1 ^ 4 ≤ (η * q1 D u + K * ‖u‖ₑ ^ 2) ^ 4 by
    by_contra hlt
    exact absurd h (not_le.2 (ENNReal.pow_lt_pow_left (by norm_num) (not_le.1 hlt)))
  rw [h4_pow]
  calc (∫⁻ x, ‖u.1 x‖ₑ ^ 4 ∂D.vol) ^ 2 ≤ (C * ‖u‖ₑ * (‖u‖ₑ ^ 2 + D.dissip u) ^ (3 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (C : ℝ≥0∞) ^ 2 * ‖u‖ₑ ^ 2 * q1 D u ^ 3 := by
        rw [mul_pow, mul_pow, q1]
        congr 1
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num
    _ = 4 * (η * q1 D u) ^ 3 * (K * ‖u‖ₑ ^ 2) := by
        have : (C : ℝ≥0∞) ^ 2 = 4 * (η : ℝ≥0∞) ^ 3 * K := by exact_mod_cast hK'.symm
        rw [this]; ring
    _ ≤ (η * q1 D u + K * ‖u‖ₑ ^ 2) ^ 4 := by
        set a := (η : ℝ≥0∞) * q1 D u
        set b := (K : ℝ≥0∞) * ‖u‖ₑ ^ 2
        calc 4 * a ^ 3 * b ≤ 4 * a ^ 3 * b + (a ^ 4 + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4) := le_self_add
          _ = (a + b) ^ 4 := by ring

theorem q1_lt {u : D.H} (h : D.dissip u < ⊤) : q1 D u < ⊤ :=
  ENNReal.add_lt_top.2 ⟨by simp, h⟩

theorem h4_lt {u : D.H} (h : D.dissip u < ⊤) : h4 D u.1 < ⊤ := by
  obtain ⟨K, hK⟩ := h4_le D 1 one_pos
  refine (hK u).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (q1_lt h),
    ENNReal.mul_lt_top (by simp) (by simp)⟩)

/-- The dissipation of a difference. -/
theorem dissip_sub_le (u v : D.H) : D.dissip (u - v) ≤ 2 * D.dissip u + 2 * D.dissip v := by
  rcases eq_or_ne (D.dissip u) ⊤ with h | hu
  · rw [h]; simp
  rcases eq_or_ne (D.dissip v) ⊤ with h | hv
  · rw [h]; simp
  obtain ⟨g, hg, hg'⟩ := exists_weakGrad hu.lt_top
  obtain ⟨k, hk, hk'⟩ := exists_weakGrad hv.lt_top
  have h1 : D.IsWeakGrad (u - v).1 fun i => g i - k i := fun φ hφ i => by
    have e1 : ∫ x, inner ℝ ((g i - k i : D.L2) x) (φ x) ∂D.vol = inner ℝ (g i - k i) (tL hφ) := (inner_tL _ hφ).symm
    have e2 : ∫ x, inner ℝ ((u - v).1 x) (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol
        = inner ℝ (u.1 - v.1) (tL (isTest_fderiv hφ (EuclideanSpace.single i 1))) := (inner_tL _ _).symm
    rw [e1, e2, inner_sub_left, inner_sub_left, inner_tL, inner_tL, inner_tL, inner_tL, hg φ hφ i, hk φ hφ i]
    ring
  rw [dissip_eq h1, hg', hk', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := enorm_add_sq_le (g i) (-k i)
  rwa [← sub_eq_add_neg, enorm_neg] at this

theorem q1_sub_le (u v : D.H) : q1 D (u - v) ≤ 2 * q1 D u + 2 * q1 D v := by
  have h1 := enorm_add_sq_le u (-v)
  rw [← sub_eq_add_neg, enorm_neg] at h1
  unfold q1
  calc ‖u - v‖ₑ ^ 2 + D.dissip (u - v) ≤ (2 * ‖u‖ₑ ^ 2 + 2 * ‖v‖ₑ ^ 2) + (2 * D.dissip u + 2 * D.dissip v) :=
        add_le_add h1 (dissip_sub_le u v)
    _ = _ := by ring

theorem measurable_q1 (D : Dom) : Measurable (q1 D) :=
  (measurable_id.enorm.pow_const 2).add (measurable_dissip D)

/-! ### Weighted squares -/

/-- `∫ χ |g|²`. -/
noncomputable def wsq (D : Dom) (χ : E3 → ℝ) (g : D.L2) : ℝ := ∫ x, χ x * ‖g x‖ ^ 2 ∂D.vol

/-- Bounded continuous nonnegative weights. -/
structure Wt (χ : E3 → ℝ) (c : ℝ) : Prop where
  cont : Continuous χ
  nonneg : ∀ x, 0 ≤ χ x
  le : ∀ x, χ x ≤ c

variable {χ : E3 → ℝ} {c : ℝ}

theorem Wt.c0 (h : Wt χ c) : 0 ≤ c := (h.nonneg 0).trans (h.le 0)

theorem Wt.abs_le (h : Wt χ c) (x : E3) : ‖χ x‖ ≤ c := by
  rw [Real.norm_of_nonneg (h.nonneg x)]; exact h.le x

theorem Wt.memLp (h : Wt χ c) (g : D.L2) : MemLp (fun x => χ x • g x) 2 D.vol :=
  Pth.smul_memLp (Lp.memLp g) h.cont h.abs_le

/-- `χ g`. -/
noncomputable def Wt.mul (h : Wt χ c) (g : D.L2) : D.L2 := (h.memLp g).toLp

theorem Wt.integrable (h : Wt χ c) (g : D.L2) : Integrable (fun x => χ x * ‖g x‖ ^ 2) D.vol :=
  (integrable_norm_sq g).bdd_mul h.cont.aestronglyMeasurable (Eventually.of_forall h.abs_le)

theorem Wt.integrable_inner (h : Wt χ c) (g k : D.L2) :
    Integrable (fun x => χ x * inner ℝ (g x) (k x)) D.vol :=
  (integrable_inner_L2 g k).bdd_mul h.cont.aestronglyMeasurable (Eventually.of_forall h.abs_le)

theorem Wt.inner_mul (h : Wt χ c) (g k : D.L2) :
    (inner ℝ g (h.mul k) : ℝ) = ∫ x, χ x * inner ℝ (g x) (k x) ∂D.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp k).coeFn_toLp] with x hx
  rw [Wt.mul, hx, real_inner_smul_right]

theorem wsq_nonneg (h : ∀ x, 0 ≤ χ x) (g : D.L2) : 0 ≤ wsq D χ g :=
  integral_nonneg fun x => mul_nonneg (h x) (sq_nonneg _)

theorem Wt.wsq_le (h : Wt χ c) (g : D.L2) : wsq D χ g ≤ c * ‖g‖ ^ 2 := by
  rw [← integral_norm_sq, ← integral_const_mul]
  exact integral_mono (h.integrable g) ((integrable_norm_sq g).const_mul c)
    fun x => mul_le_mul_of_nonneg_right (h.le x) (sq_nonneg _)

/-- The expansion of a weighted square. -/
theorem Wt.wsq_expand (h : Wt χ c) (g k : D.L2) :
    wsq D χ g = wsq D χ (g - k) + 2 * inner ℝ g (h.mul k) - wsq D χ k := by
  have i1 := h.integrable (g - k)
  have i2 : Integrable (fun x => 2 * (χ x * inner ℝ (g x) (k x))) D.vol := (h.integrable_inner g k).const_mul 2
  have i3 : Integrable (fun x => χ x * ‖(g - k : D.L2) x‖ ^ 2 + 2 * (χ x * inner ℝ (g x) (k x))) D.vol := i1.add i2
  rw [h.inner_mul, wsq, wsq, wsq, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i3 (h.integrable k)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g k] with x hx
  rw [hx, Pi.sub_apply, norm_sub_sq_real]
  ring

theorem Wt.lower (h : Wt χ c) (g k : D.L2) : 2 * inner ℝ g (h.mul k) - wsq D χ k ≤ wsq D χ g := by
  rw [h.wsq_expand g k]
  linarith [wsq_nonneg h.nonneg (g - k)]

/-- Weighted squares are weakly lower semicontinuous. -/
theorem Wt.wsq_lim (h : Wt χ c) {l : Filter ℕ} [l.NeBot] {g : ℕ → D.L2} {k : D.L2}
    (hw : ∀ e : D.L2, Tendsto (fun n => (inner ℝ (g n) e : ℝ)) l (𝓝 (inner ℝ k e))) {a : ℕ → ℝ} {b : ℝ}
    (ha : ∀ᶠ n in l, wsq D χ (g n) ≤ a n) (hb : Tendsto a l (𝓝 b)) : wsq D χ k ≤ b := by
  have h1 := ((hw (h.mul k)).const_mul 2).sub_const (wsq D χ k)
  have h2 := le_of_tendsto_of_tendsto h1 hb (ha.mono fun n hn => (h.lower (g n) k).trans hn)
  have h3 := h.wsq_expand k k
  have h4 : wsq D χ (k - k) = 0 := by
    rw [sub_self, wsq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero E3 2 D.vol] with x hx
    rw [hx]; simp
  linarith

/-- The difference of two weighted squares. -/
theorem Wt.abs_wsq_sub_le (h : Wt χ c) {η : ℝ} (hη : 0 < η) (g k : D.L2) :
    |wsq D χ g - wsq D χ k| ≤ c * (η * ‖k‖ ^ 2 + (1 + 1 / η) * ‖g - k‖ ^ 2) := by
  have hp : ∀ x, |χ x * ‖g x‖ ^ 2 - χ x * ‖k x‖ ^ 2| ≤ c * (η * ‖k x‖ ^ 2 + (1 + 1 / η) * ‖g x - k x‖ ^ 2) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (h.nonneg x)]
    refine mul_le_mul (h.le x) ?_ (abs_nonneg _) h.c0
    have h1 : |‖g x‖ - ‖k x‖| ≤ ‖g x - k x‖ := abs_norm_sub_norm_le _ _
    have h2 : 2 * (‖k x‖ * ‖g x - k x‖) ≤ η * ‖k x‖ ^ 2 + 1 / η * ‖g x - k x‖ ^ 2 := by
      have h3 : 0 ≤ (η * ‖k x‖ - ‖g x - k x‖) ^ 2 / η := by positivity
      have h4 : (η * ‖k x‖ - ‖g x - k x‖) ^ 2 / η = η * ‖k x‖ ^ 2 + 1 / η * ‖g x - k x‖ ^ 2
          - 2 * (‖k x‖ * ‖g x - k x‖) := by field_simp; ring
      linarith
    have h5 : ‖g x‖ ^ 2 - ‖k x‖ ^ 2 = (‖g x‖ - ‖k x‖) ^ 2 + 2 * (‖k x‖ * (‖g x‖ - ‖k x‖)) := by ring
    have h6 : (‖g x‖ - ‖k x‖) ^ 2 ≤ ‖g x - k x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h7 : |‖k x‖ * (‖g x‖ - ‖k x‖)| ≤ ‖k x‖ * ‖g x - k x‖ := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]; gcongr
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg (‖g x‖ - ‖k x‖)), abs_mul, abs_two]
    linarith
  have hi : Integrable (fun x => c * (η * ‖k x‖ ^ 2 + (1 + 1 / η) * ‖(g - k : D.L2) x‖ ^ 2)) D.vol :=
    (((integrable_norm_sq k).const_mul η).add ((integrable_norm_sq (g - k)).const_mul _)).const_mul c
  rw [wsq, wsq, ← integral_sub (h.integrable g) (h.integrable k)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |χ x * ‖g x‖ ^ 2 - χ x * ‖k x‖ ^ 2| ∂D.vol
      ≤ ∫ x, c * (η * ‖k x‖ ^ 2 + (1 + 1 / η) * ‖(g - k : D.L2) x‖ ^ 2) ∂D.vol := by
        refine integral_mono_ae ((h.integrable g).sub (h.integrable k)).abs hi ?_
        filter_upwards [Lp.coeFn_sub g k] with x hx
        rw [hx]; exact hp x
    _ = _ := by
        rw [integral_const_mul, integral_add ((integrable_norm_sq k).const_mul η)
          ((integrable_norm_sq (g - k)).const_mul _), integral_const_mul, integral_const_mul, integral_norm_sq,
          integral_norm_sq]

theorem energyOn_eq (χ : E3 → ℝ) (u : D.H) : D.energyOn χ u = wsq D χ u.1 / 2 := by
  rw [Dom.energyOn, wsq, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem energyOn_nonneg (h : ∀ x, 0 ≤ χ x) (u : D.H) : 0 ≤ D.energyOn χ u := by
  rw [energyOn_eq]; exact div_nonneg (wsq_nonneg h _) (by norm_num)

theorem Wt.energyOn_le (h : Wt χ c) (u : D.H) : D.energyOn χ u ≤ c * ‖u‖ ^ 2 := by
  rw [energyOn_eq]
  have := h.wsq_le u.1
  have h1 : ‖u.1‖ = ‖u‖ := rfl
  rw [h1] at this
  nlinarith [mul_nonneg h.c0 (sq_nonneg ‖u‖)]

theorem Wt.abs_energyOn_sub_le (h : Wt χ c) {η : ℝ} (hη : 0 < η) (u v : D.H) :
    |D.energyOn χ u - D.energyOn χ v| ≤ c * (η * ‖v‖ ^ 2 + (1 + 1 / η) * ‖u - v‖ ^ 2) := by
  rw [energyOn_eq, energyOn_eq, ← sub_div, abs_div, abs_two]
  have h1 := h.abs_wsq_sub_le hη u.1 v.1
  have h2 : ‖u.1 - v.1‖ = ‖u - v‖ := rfl
  have h3 : ‖v.1‖ = ‖v‖ := rfl
  rw [h2, h3] at h1
  have h4 : 0 ≤ c * (η * ‖v‖ ^ 2 + (1 + 1 / η) * ‖u - v‖ ^ 2) := mul_nonneg h.c0 (by positivity)
  rw [div_le_iff₀ two_pos]; linarith

theorem Wt.continuous_energyOn (h : Wt χ c) : Continuous fun u : D.H => D.energyOn χ u := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- a small coefficient
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ c * (η * ‖v‖ ^ 2) ≤ ε / 2 := by
    refine ⟨ε / 2 / (c * ‖v‖ ^ 2 + 1), by have := h.c0; positivity, ?_⟩
    have h1 : 0 ≤ c * ‖v‖ ^ 2 := mul_nonneg h.c0 (sq_nonneg _)
    have h2 : c * (ε / 2 / (c * ‖v‖ ^ 2 + 1) * ‖v‖ ^ 2) = ε / 2 * ((c * ‖v‖ ^ 2) / (c * ‖v‖ ^ 2 + 1)) := by ring
    rw [h2]
    have h3 : (c * ‖v‖ ^ 2) / (c * ‖v‖ ^ 2 + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  have h1 : Tendsto (fun u : D.H => c * ((1 + 1 / η) * ‖u - v‖ ^ 2)) (𝓝 v) (𝓝 0) := by
    have : Continuous fun u : D.H => c * ((1 + 1 / η) * ‖u - v‖ ^ 2) := by fun_prop
    simpa using this.tendsto v
  filter_upwards [(tendsto_order.1 h1).2 (ε / 2) (by positivity)] with u hu
  rw [Real.dist_eq]
  have := h.abs_energyOn_sub_le hη u v
  rw [mul_add] at this
  linarith

/-! ### Weighted dissipation -/

theorem wgrad_eq {u : D.L2} {g : Fin 3 → D.L2} (h : D.IsWeakGrad u g) : D.wgrad u = g := by
  have hex : ∃ g, D.IsWeakGrad u g := ⟨g, h⟩
  rw [Dom.wgrad, dite_eq_left hex]
  exact weakGrad_unique hex.choose_spec h

theorem Wt.dissipOn_eq (h : Wt χ c) {u : D.H} {g : Fin 3 → D.L2} (hg : D.IsWeakGrad u.1 g) :
    D.dissipOn χ u = ∑ i, wsq D χ (g i) := by
  rw [Dom.dissipOn, wgrad_eq hg]
  simp only [wsq, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => h.integrable (g i)

theorem dissipOn_top {u : D.H} (hu : D.dissip u = ⊤) : D.dissipOn χ u = 0 := by
  have hex : ¬∃ g, D.IsWeakGrad u.1 g := fun ⟨g, hg⟩ => by
    rw [dissip_eq hg] at hu
    exact absurd hu (ENNReal.sum_lt_top.2 fun i _ => by simp).ne
  rw [Dom.dissipOn, Dom.wgrad, dite_eq_right hex]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E3 2 D.vol] with x hx
  have h1 : ∀ i, (0 : Fin 3 → D.L2) i x = 0 := fun i => hx
  simp only [h1]
  simp

theorem Wt.dissipOn_nonneg (h : ∀ x, 0 ≤ χ x) (u : D.H) : 0 ≤ D.dissipOn χ u :=
  integral_nonneg fun x => mul_nonneg (h x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The weighted dissipation, with the value `∞` when there is no gradient. -/
noncomputable def eD (D : Dom) (χ : E3 → ℝ) (u : D.H) : ℝ≥0∞ :=
  open Classical in if D.dissip u < ⊤ then ENNReal.ofReal (D.dissipOn χ u) else ⊤

theorem toReal_eD (h : ∀ x, 0 ≤ χ x) (u : D.H) : (eD D χ u).toReal = D.dissipOn χ u := by
  rw [eD]
  split_ifs with hu
  · exact ENNReal.toReal_ofReal (Wt.dissipOn_nonneg h u)
  · rw [dissipOn_top (not_lt_top_iff.1 hu)]; simp

theorem sum_sq_eq (g : Fin 3 → D.L2) : ∑ i, ‖g i‖ₑ ^ 2 = ENNReal.ofReal (∑ i, ‖g i‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem Wt.eD_le (h : Wt χ c) (u : D.H) (hu : D.dissip u < ⊤) : eD D χ u ≤ ENNReal.ofReal c * D.dissip u := by
  obtain ⟨g, hg, hgd⟩ := exists_weakGrad hu
  rw [eD, ite_eq_left hu, h.dissipOn_eq hg, hgd, sum_sq_eq, ← ENNReal.ofReal_mul h.c0, Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => h.wsq_le _)

/-- Lower semicontinuity along weakly convergent sequences, for weights with a positive lower bound. -/
theorem Wt.eD_lsc (h : Wt χ c) {δ : ℝ} (hδ : 0 < δ) (hδ' : ∀ x, δ ≤ χ x) {u : ℕ → D.H} {v : D.H}
    (hw : ∀ w : D.H, Tendsto (fun n => (inner ℝ (u n) w : ℝ)) atTop (𝓝 (inner ℝ v w))) :
    eD D χ v ≤ liminf (fun n => eD D χ (u n)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  rcases eq_or_ne a ⊤ with rfl | hat
  · exact le_top
  obtain ⟨φ, hφ, hφa⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) ha)
  have hfin : ∀ n, D.dissip (u (φ n)) < ⊤ := fun n => by
    by_contra hn
    have := hφa n
    rw [eD, ite_eq_right hn] at this
    exact absurd this (not_lt.2 le_top)
  choose g hg hgd using fun n => exists_weakGrad (hfin n)
  have hsum : ∀ n, ∑ i, wsq D χ (g n i) ≤ a.toReal := fun n => by
    have h1 := (hφa n).le
    rw [eD, ite_eq_left (hfin n), h.dissipOn_eq (hg n)] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hat).1 h1
  have hlow : ∀ k : D.L2, δ * ‖k‖ ^ 2 ≤ wsq D χ k := fun k => by
    rw [← integral_norm_sq, ← integral_const_mul]
    exact integral_mono ((integrable_norm_sq k).const_mul δ) (h.integrable k)
      fun x => mul_le_mul_of_nonneg_right (hδ' x) (sq_nonneg _)
  set M : ℝ := √(a.toReal / δ) with hM
  have hb : ∀ n, ‖(WithLp.toLp 2 (g n) : PiLp 2 fun _ : Fin 3 => D.L2)‖ ≤ M := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2, le_div_iff₀ hδ, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => hlow (g n i)).trans (hsum n)
  haveI := separable_L2 D
  haveI : SecondCountableTopology (PiLp 2 fun _ : Fin 3 => D.L2) := PiLp.secondCountableTopology 2 _
  haveI : TopologicalSpace.SeparableSpace (PiLp 2 fun _ : Fin 3 => D.L2) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨s, hs, G, -, hlim⟩ := NavierStokesPrevalence.AubinLions.exists_subseq_weak (ι := Unit)
    (fun n _ => (WithLp.toLp 2 (g n) : PiLp 2 fun _ : Fin 3 => D.L2)) (fun n _ => hb n)
  have hlim' : ∀ i (e : D.L2), Tendsto (fun n => (inner ℝ (g (s n) i) e : ℝ)) atTop
      (𝓝 (inner ℝ ((G ()).ofLp i) e)) := fun i e => by
    have := hlim () (WithLp.toLp 2 (Pi.single i e))
    simp only [PiLp.inner_apply] at this
    have h2 : ∀ a : Fin 3 → D.L2, ∑ j, (inner ℝ (a j) ((Pi.single i e : Fin 3 → D.L2) j) : ℝ)
        = inner ℝ (a i) e := fun a => by
      rw [Finset.sum_eq_single i, Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, inner_zero_right]
      · simp
    simp only [h2] at this
    exact this
  have hwg : D.IsWeakGrad v.1 (G ()).ofLp := fun φ' hφ' i => by
    have ht := isTest_fderiv hφ' (EuclideanSpace.single i 1)
    rw [← inner_tL _ hφ']
    refine tendsto_nhds_unique (hlim' i (tL hφ')) ?_
    have h1 : ∀ w : D.H, ∫ x, inner ℝ (w.1 x) (fderiv ℝ φ' x (EuclideanSpace.single i 1)) ∂D.vol
        = inner ℝ w (toH D fun x => fderiv ℝ φ' x (EuclideanSpace.single i 1)) := fun w =>
      pair_toH (isTest_memLp ht 2) w
    rw [h1]
    refine (((hw _).comp hφ.tendsto_atTop).comp hs.tendsto_atTop).neg.congr fun n => ?_
    simp only [Function.comp]
    rw [inner_tL, hg (s n) φ' hφ' i, h1]
  have hvf : D.dissip v < ⊤ := by rw [dissip_eq hwg]; exact ENNReal.sum_lt_top.2 fun i _ => by simp
  rw [eD, ite_eq_left hvf, h.dissipOn_eq hwg]
  refine (ENNReal.ofReal_le_iff_le_toReal hat).2 ?_
  have h1 : Tendsto (fun n => ∑ i, (2 * inner ℝ (g (s n) i) (h.mul ((G ()).ofLp i)) - wsq D χ ((G ()).ofLp i)))
      atTop (𝓝 (∑ i, (2 * inner ℝ ((G ()).ofLp i) (h.mul ((G ()).ofLp i)) - wsq D χ ((G ()).ofLp i)))) :=
    tendsto_finsetSum _ fun i _ => ((hlim' i _).const_mul 2).sub_const _
  have h2 := le_of_tendsto' h1 fun n =>
    (Finset.sum_le_sum fun i _ => h.lower (g (s n) i) _).trans (hsum (s n))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h2
  have h3 : inner ℝ ((G ()).ofLp i) (h.mul ((G ()).ofLp i)) = wsq D χ ((G ()).ofLp i) := by
    rw [h.inner_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_self_eq_norm_sq])
  rw [h3]; linarith

/-- The weighted dissipation is Borel measurable. -/
theorem Wt.measurable_eD (h : Wt χ c) : Measurable (eD D χ) := by
  -- positive weights first
  have key : ∀ {χ : E3 → ℝ} {c δ : ℝ}, Wt χ c → 0 < δ → (∀ x, δ ≤ χ x) → Measurable (eD D χ) := by
    intro χ c δ h hδ hδ'
    refine LowerSemicontinuous.measurable ?_
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    refine IsSeqClosed.isClosed fun u v hu hv => ?_
    refine (h.eD_lsc hδ hδ' fun w => hv.inner (𝕜 := ℝ) tendsto_const_nhds).trans ?_
    have h1 : ∀ n, eD D χ (u n) ≤ a := hu
    exact (liminf_le_liminf (Eventually.of_forall h1)).trans (by simp)
  have hsum : ∀ m : ℕ, Wt (fun x => χ x + 1 / ((m : ℝ) + 1)) (c + 1) := fun m =>
    ⟨h.cont.add continuous_const, fun x => add_nonneg (h.nonneg x) (by positivity), fun x => by
      have : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith [h.le x]⟩
  have hme : ∀ m : ℕ, Measurable (eD D fun x => χ x + 1 / ((m : ℝ) + 1)) := fun m =>
    key (hsum m) (δ := 1 / ((m : ℝ) + 1)) (by positivity) fun x => le_add_of_nonneg_left (h.nonneg x)
  refine measurable_of_tendsto_metrizable hme (tendsto_pi_nhds.2 fun u => ?_)
  by_cases hu : D.dissip u < ⊤
  · obtain ⟨g, hg, hgd⟩ := exists_weakGrad hu
    simp only [eD, ite_eq_left hu]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : ∀ m : ℕ, D.dissipOn (fun x => χ x + 1 / ((m : ℝ) + 1)) u
        = D.dissipOn χ u + 1 / ((m : ℝ) + 1) * ∑ i, ‖g i‖ ^ 2 := fun m => by
      rw [(hsum m).dissipOn_eq hg, h.dissipOn_eq hg, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wsq, wsq, ← integral_norm_sq, ← integral_const_mul, ← integral_add (h.integrable _)
        ((integrable_norm_sq _).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    simp only [h1]
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∑ i, ‖g i‖ ^ 2)
    simpa using h2.const_add (D.dissipOn χ u)
  · simp only [eD, ite_eq_right hu]
    exact tendsto_const_nhds

theorem Wt.measurable_dissipOn (h : Wt χ c) : Measurable (D.dissipOn χ) := by
  have h1 : D.dissipOn χ = fun u => (eD D χ u).toReal := funext fun u => (toReal_eD h.nonneg u).symm
  rw [h1]; exact h.measurable_eD.ennreal_toReal

theorem Wt.eD_add (h : Wt χ c) {δ : ℝ} (hδ : 0 ≤ δ) (u : D.H) :
    eD D (fun x => χ x + δ) u = eD D χ u + ENNReal.ofReal δ * D.dissip u := by
  by_cases hu : D.dissip u < ⊤
  · obtain ⟨g, hg, hgd⟩ := exists_weakGrad hu
    have h' : Wt (fun x => χ x + δ) (c + δ) :=
      ⟨h.cont.add continuous_const, fun x => add_nonneg (h.nonneg x) hδ, fun x => by linarith [h.le x]⟩
    rw [eD, eD, ite_eq_left hu, ite_eq_left hu, h'.dissipOn_eq hg, h.dissipOn_eq hg, hgd, sum_sq_eq,
      ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => wsq_nonneg h.nonneg _)
      (by positivity), Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wsq, wsq, ← integral_norm_sq, ← integral_const_mul, ← integral_add (h.integrable _)
      ((integrable_norm_sq _).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  · rw [eD, eD, ite_eq_right hu, ite_eq_right hu, top_add]

end NoFeller.Lim
