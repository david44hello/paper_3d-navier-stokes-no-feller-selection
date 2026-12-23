-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.RemWeight
import Mathlib

@[expose] public section

/-!
# The heat flow of a datum below a multiple of `1/ρ`
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {VV : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV]

/-- The heat kernel. -/
noncomputable def hk (t : ℝ) (u : E3) : ℝ := (√t)⁻¹ ^ 3 * gs ((√t)⁻¹ • u)

theorem continuous_hk (t : ℝ) : Continuous (hk t) :=
  continuous_const.mul (continuous_gs.comp (by fun_prop : Continuous fun u : E3 => (√t)⁻¹ • u))

theorem hk_nonneg {t : ℝ} (u : E3) : 0 ≤ hk t u := mul_nonneg (by positivity) (gs_pos _).le

/-- The kernel form of the heat flow, for every function. -/
theorem ht_kernel {t : ℝ} (ht0 : 0 < t) (ff : E3 → VV) (x : E3) : ht t ff x = ∫ y, hk t (x - y) • ff y := by
  have s0 : 0 < (√t)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ht0)
  have h1 := Measure.integral_comp_smul volume (fun z : E3 => gs z • ff (x - √t • z)) (√t)⁻¹
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
  have e1 : |((√t)⁻¹ ^ 3)⁻¹| = ((√t)⁻¹ ^ 3)⁻¹ := abs_of_pos (by positivity)
  have h2 : ht t ff x = (√t)⁻¹ ^ 3 • ∫ z : E3, gs ((√t)⁻¹ • z) • ff (x - √t • (√t)⁻¹ • z) := by
    rw [h1, e1, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; rfl
  rw [h2, ← integral_smul, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 ht0).ne', sub_sub_cancel, smul_smul]; rfl

/-- The constant of the kernel. -/
noncomputable def ck (s0 : ℝ) : ℝ := (√s0)⁻¹ ^ 3 * (4 * Real.pi) ^ (-(3 / 2) : ℝ)

theorem ck_pos {s0 : ℝ} (h : 0 < s0) : 0 < ck s0 := by
  have := Real.sqrt_pos.2 h
  unfold ck; positivity

theorem hk_eq {t : ℝ} (h : 0 < t) (u : E3) : hk t u = ck t * Real.exp (-(4 * t)⁻¹ * ‖u‖ ^ 2) := by
  have e1 : ‖(√t)⁻¹ • u‖ ^ 2 = t⁻¹ * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow (√t) 2, Real.sq_sqrt h.le]
  rw [hk, gs, ck, e1, ← mul_assoc]
  congr 2
  rw [mul_inv]; ring

theorem hk_le {s0 t : ℝ} (h0 : 0 < s0) (h1 : s0 ≤ t) (h2 : t ≤ 1) (u : E3) :
    hk t u ≤ ck s0 * Real.exp (-(1 / 4) * ‖u‖ ^ 2) := by
  have t0 : 0 < t := h0.trans_le h1
  rw [hk_eq t0]
  have a1 : (√t)⁻¹ ≤ (√s0)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 h0) (Real.sqrt_le_sqrt h1)
  have a2 : ck t ≤ ck s0 := by unfold ck; gcongr
  have a3 : 1 / 4 ≤ (4 * t)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
  have := (ck_pos h0).le
  gcongr

/-- A datum below a multiple of `1/ρ`. -/
structure Sg (ff : E3 → VV) (C : ℝ) : Prop where
  sm : AEStronglyMeasurable ff volume
  nonneg : 0 ≤ C
  le : ∀ᵐ x : E3, ‖ff x‖ ≤ C * (cylRad x)⁻¹

theorem ae_cylRad : ∀ᵐ z : E3, 0 < cylRad z := by
  have h1 : ∀ᵐ z : Fin 3 → ℝ, z 0 ≠ 0 := Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
  have h2 : ∀ᵐ z : E3, z 0 ≠ 0 := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with z hz
  have : 0 < z 0 ^ 2 := by positivity
  exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg (z 1)])

theorem Sg.of_mul {ff : E3 → VV} {C : ℝ} (hm : AEStronglyMeasurable ff volume) (h0 : 0 ≤ C)
    (h : ∀ᵐ x : E3, ‖ff x‖ * cylRad x ≤ C) : Sg ff C := by
  refine ⟨hm, h0, ?_⟩
  filter_upwards [h, ae_cylRad] with x h1 h2
  rw [← div_eq_mul_inv]; exact (le_div_iff₀ h2).2 h1

/-- The constant of the Gaussian averages. -/
noncomputable def cw (a : ℝ) (ha : 0 < a) : ℝ := (exists_weight ha).choose

theorem cw_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ cw a ha := (exists_weight ha).choose_spec.1

theorem cw_int {a : ℝ} (ha : 0 < a) (x : E3) : Integrable (fun z : E3 => Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹) :=
  ((exists_weight ha).choose_spec.2 x).1

theorem cw_le {a : ℝ} (ha : 0 < a) (x : E3) : ∫ z : E3, Real.exp (-a * ‖x - z‖ ^ 2) * (cylRad z)⁻¹ ≤ cw a ha :=
  ((exists_weight ha).choose_spec.2 x).2

variable {ff : E3 → VV} {C : ℝ}

theorem Sg.dom (h : Sg ff C) {s0 t : ℝ} (h0 : 0 < s0) (h1 : s0 ≤ t) (h2 : t ≤ 1) (x : E3) :
    ∀ᵐ y : E3, ‖hk t (x - y) • ff y‖ ≤ (ck s0 * C) * (Real.exp (-(1 / 4) * ‖x - y‖ ^ 2) * (cylRad y)⁻¹) := by
  filter_upwards [h.le] with y hy
  rw [norm_smul, Real.norm_of_nonneg (hk_nonneg _)]
  have := h.nonneg
  have := (ck_pos h0).le
  calc _ ≤ (ck s0 * Real.exp (-(1 / 4) * ‖x - y‖ ^ 2)) * (C * (cylRad y)⁻¹) :=
        mul_le_mul (hk_le h0 h1 h2 _) hy (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem Sg.sm_kernel (h : Sg ff C) (t : ℝ) (x : E3) : AEStronglyMeasurable (fun y => hk t (x - y) • ff y) volume :=
  ((continuous_hk t).comp (by fun_prop : Continuous fun y : E3 => x - y)).aestronglyMeasurable.smul h.sm

theorem Sg.integrable (h : Sg ff C) {t : ℝ} (h0 : 0 < t) (h2 : t ≤ 1) (x : E3) : Integrable fun y => hk t (x - y) • ff y :=
  ((cw_int (by norm_num : (0 : ℝ) < 1 / 4) x).const_mul (ck t * C)).mono' (h.sm_kernel t x) (h.dom h0 le_rfl h2 x)

/-- The heat flow is bounded after a positive time. -/
theorem Sg.ht_le (h : Sg ff C) {s0 t : ℝ} (h0 : 0 < s0) (h1 : s0 ≤ t) (h2 : t ≤ 1) (x : E3) :
    ‖ht t ff x‖ ≤ (ck s0 * C) * cw (1 / 4) (by norm_num) := by
  rw [ht_kernel (h0.trans_le h1)]
  have i1 := (cw_int (by norm_num : (0 : ℝ) < 1 / 4) x).const_mul (ck s0 * C)
  refine (norm_integral_le_of_norm_le i1 (h.dom h0 h1 h2 x)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (cw_le _ x) (mul_nonneg (ck_pos h0).le h.nonneg)

/-- The heat flow is continuous in space. -/
theorem Sg.continuous (h : Sg ff C) {t : ℝ} (h0 : 0 < t) (h2 : t ≤ 1) : Continuous (ht t ff) := by
  have e : ht t ff = fun x => ∫ y, hk t (x - y) • ff y := funext fun x => ht_kernel h0 ff x
  rw [e, continuous_iff_continuousAt]
  intro x0
  refine continuousAt_of_dominated (bound := fun y => (ck t * C * Real.exp (1 / 2)) * (Real.exp (-(1 / 8) * ‖x0 - y‖ ^ 2) * (cylRad y)⁻¹))
    (Eventually.of_forall fun x => h.sm_kernel t x) ?_ ((cw_int (by norm_num) x0).const_mul _) (ae_of_all _ fun y => ?_)
  · filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
    filter_upwards [h.dom h0 le_rfl h2 x] with y hy
    refine hy.trans ?_
    have a1 : ‖x0 - x‖ < 1 := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hx
    have a2 : ‖x0 - y‖ ≤ 1 + ‖x - y‖ := by
      calc _ = ‖(x0 - x) + (x - y)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have a3 : ‖x0 - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 := by nlinarith [norm_nonneg (x0 - y), sq_nonneg (‖x - y‖ - 1)]
    have a4 : Real.exp (-(1 / 4) * ‖x - y‖ ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 8) * ‖x0 - y‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have a5 : 0 ≤ (cylRad y)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have a6 := mul_nonneg (ck_pos h0).le h.nonneg
    calc _ ≤ (ck t * C) * ((Real.exp (1 / 2) * Real.exp (-(1 / 8) * ‖x0 - y‖ ^ 2)) * (cylRad y)⁻¹) := by gcongr
      _ = _ := by ring
  · exact (((continuous_hk t).comp (by fun_prop : Continuous fun x : E3 => x - y)).smul continuous_const).continuousAt

theorem Sg.cb (h : Sg ff C) {t : ℝ} (h0 : 0 < t) (h2 : t ≤ 1) : CB (ht t ff) ((ck t * C) * cw (1 / 4) (by norm_num)) :=
  ⟨h.continuous h0 h2, h.ht_le h0 le_rfl h2⟩

/-- **Convergence** of the heat flows of data that converge almost everywhere below one multiple of `1/ρ`. -/
theorem tendsto_ht_start {FF : ℕ → E3 → VV} (hF : ∀ n, Sg (FF n) C) {sn : ℕ → ℝ} (hs : Tendsto sn atTop (𝓝 0))
    (hs0 : ∀ n, 0 ≤ sn n) (hl : ∀ᵐ x : E3, Tendsto (fun n => FF n x) atTop (𝓝 (ff x))) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (x : E3) :
    Tendsto (fun n => ht (t - sn n) (FF n) x) atTop (𝓝 (ht t ff x)) := by
  have ev : ∀ᶠ n in atTop, t / 2 < t - sn n := by
    filter_upwards [hs.eventually_lt_const (show (0 : ℝ) < t / 2 by linarith)] with n hn using by linarith
  have h2 : Tendsto (fun n => ∫ y, hk (t - sn n) (x - y) • FF n y) atTop (𝓝 (∫ y, hk t (x - y) • ff y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (ck (t / 2) * C) * (Real.exp (-(1 / 4) * ‖x - y‖ ^ 2) * (cylRad y)⁻¹))
      (Eventually.of_forall fun n => (hF n).sm_kernel _ x) ?_ ((cw_int (by norm_num) x).const_mul _) ?_
    · filter_upwards [ev] with n hn
      exact (hF n).dom (by linarith) hn.le (by linarith [hs0 n]) x
    · filter_upwards [hl] with y hy
      refine Tendsto.smul ?_ hy
      have ct : ContinuousAt (fun r : ℝ => hk r (x - y)) t := by
        unfold hk
        have c1 : ContinuousAt (fun r : ℝ => (√r)⁻¹) t := Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.2 h0).ne'
        exact (c1.pow 3).mul (continuous_gs.continuousAt.comp (c1.smul continuousAt_const))
      have h3 : Tendsto (fun n => t - sn n) atTop (𝓝 t) := by simpa using hs.const_sub t
      exact ct.tendsto.comp h3
  rw [ht_kernel h0]
  refine h2.congr' ?_
  filter_upwards [ev] with n hn
  rw [ht_kernel (by linarith)]

/-! ### The semigroup law -/

theorem rpow_three_half {y : ℝ} (hy : 0 ≤ y) : y ^ (3 / 2 : ℝ) = √y ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

theorem hk_conv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : E3) : ∫ z, hk a (v - z) * hk b z = hk (a + b) v := by
  have hab : 0 < a + b := by linarith
  set c := (a + b) / (4 * a * b) with hc
  have c0 : 0 < c := by positivity
  set m : E3 := (b / (a + b)) • v with hm
  have e : ∀ z, hk a (v - z) * hk b z = (ck a * ck b * Real.exp (-(4 * (a + b))⁻¹ * ‖v‖ ^ 2)) * Real.exp (-c * ‖z - m‖ ^ 2) := fun z => by
    rw [hk_eq ha, hk_eq hb]
    have q : -(4 * a)⁻¹ * ‖v - z‖ ^ 2 + -(4 * b)⁻¹ * ‖z‖ ^ 2 = -(4 * (a + b))⁻¹ * ‖v‖ ^ 2 + -c * ‖z - m‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, hm, norm_smul, inner_smul_right, Real.norm_of_nonneg (by positivity),
        real_inner_comm v z, hc]
      field_simp
      ring
    calc _ = ck a * ck b * Real.exp (-(4 * a)⁻¹ * ‖v - z‖ ^ 2 + -(4 * b)⁻¹ * ‖z‖ ^ 2) := by rw [Real.exp_add]; ring
      _ = _ := by rw [q, Real.exp_add]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : E3 => Real.exp (-c * ‖z‖ ^ 2)) m,
    GaussianFourier.integral_rexp_neg_mul_sq_norm c0, hk_eq hab]
  have f1 : ((Module.finrank ℝ E3 : ℝ) / 2) = 3 / 2 := by simp
  have f2 : Real.pi / c = (4 * Real.pi) * (a * b / (a + b)) := by rw [hc]; field_simp
  have p4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have sab := Real.sqrt_pos.2 hab
  have f3 : ck a * ck b * (Real.pi / c) ^ (3 / 2 : ℝ) = ck (a + b) := by
    rw [f2, Real.mul_rpow p4.le (by positivity), rpow_three_half (y := a * b / (a + b)) (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul ha.le]
    unfold ck
    have g : (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (4 * Real.pi) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add p4]; norm_num
    calc _ = ((√a)⁻¹ ^ 3 * (√b)⁻¹ ^ 3 * (√a * √b / √(a + b)) ^ 3) * (4 * Real.pi) ^ (-(3 / 2) : ℝ)
          * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * (4 * Real.pi) ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [g, mul_one]; congr 1; field_simp
  rw [f1, ← f3]; ring

theorem integrable_hk {a : ℝ} (ha : 0 < a) (x : E3) : Integrable fun z => hk a (x - z) := by
  have h1 : Integrable fun z : E3 => hk a z := by
    have : (hk a : E3 → ℝ) = fun u => ck a * Real.exp (-(4 * a)⁻¹ * ‖u‖ ^ 2) := funext (hk_eq ha)
    rw [this]; exact (integrable_gauss (by positivity)).const_mul _
  exact h1.comp_sub_left x

/-- **The semigroup law.** -/
theorem Sg.semigroup [CompleteSpace VV] (h : Sg ff C) {s t : ℝ} (h0 : 0 < s) (h1 : s < t) (h2 : t ≤ 1) (x : E3) :
    ht (t - s) (ht s ff) x = ht t ff x := by
  have a0 : 0 < t - s := by linarith
  have s1 : s ≤ 1 := by linarith
  rw [ht_kernel a0, ht_kernel (h0.trans h1)]
  have e1 : ∀ z, hk (t - s) (x - z) • ht s ff z = ∫ y, hk (t - s) (x - z) • hk s (z - y) • ff y := fun z => by
    rw [ht_kernel h0, integral_smul]
  simp only [e1]
  have sm : AEStronglyMeasurable (Function.uncurry fun (z y : E3) => hk (t - s) (x - z) • hk s (z - y) • ff y) (volume.prod volume) := by
    have m1 : Continuous fun p : E3 × E3 => hk (t - s) (x - p.1) := (continuous_hk _).comp (by fun_prop)
    have m2 : Continuous fun p : E3 × E3 => hk s (p.1 - p.2) := (continuous_hk _).comp (by fun_prop)
    exact m1.aestronglyMeasurable.smul (m2.aestronglyMeasurable.smul h.sm.comp_snd)
  have int : Integrable (Function.uncurry fun (z y : E3) => hk (t - s) (x - z) • hk s (z - y) • ff y) (volume.prod volume) := by
    refine (integrable_prod_iff sm).2 ⟨ae_of_all _ fun z => ?_, ?_⟩
    · exact (h.integrable h0 s1 z).smul (hk (t - s) (x - z))
    refine Integrable.mono' ((integrable_hk a0 x).mul_const ((ck s * C) * cw (1 / 4) (by norm_num))) sm.norm.integral_prod_right' (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_smul (hk (t - s) (x - z)), Real.norm_of_nonneg (hk_nonneg (t := t - s) (x - z))]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hk_nonneg _)
    refine (integral_mono_ae (h.integrable h0 s1 z).norm ((cw_int (by norm_num : (0 : ℝ) < 1 / 4) z).const_mul (ck s * C))
      (h.dom h0 le_rfl s1 z)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cw_le _ z) (mul_nonneg (ck_pos h0).le h.nonneg)
  rw [integral_integral_swap int]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_smul]
  rw [integral_smul_const]
  congr 1
  have e2 := hk_conv a0 h0 (x - y)
  rw [sub_add_cancel] at e2
  rw [← e2, ← integral_sub_right_eq_self (fun z : E3 => hk (t - s) (x - y - z) * hk s z) y]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  congr 2; abel

/-- The heat flow is continuous in time and space at positive times. -/
theorem Sg.cont_heat [CompleteSpace VV] (h : Sg ff C) {s0 : ℝ} (h0 : 0 < s0) :
    ContinuousOn (fun p : ℝ × E3 => ht p.1 ff p.2) (Ioo s0 1 ×ˢ univ) := by
  rcases le_or_gt 1 s0 with h1 | h1
  · intro p hp
    exact absurd (hp.1.1.trans hp.1.2) (not_lt.2 h1)
  have h2 : 0 < s0 / 2 := by linarith
  obtain ⟨gg, hg⟩ : ∃ gg, gg = ht (s0 / 2) ff := ⟨_, rfl⟩
  have c1 := h.cb h2 (by linarith)
  rw [← hg] at c1
  have c2 : Continuous fun p : ℝ × E3 => ht (p.1 - s0 / 2) gg p.2 :=
    (continuous_ht c1).comp (g := fun pp : ℝ × E3 => ht pp.1 gg pp.2) ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  refine c2.continuousOn.congr fun p hp => ?_
  have p1 : s0 < p.1 := hp.1.1
  have p2 : p.1 < 1 := hp.1.2
  have h3 := h.semigroup h2 (by linarith : s0 / 2 < p.1) p2.le p.2
  rw [← hg] at h3
  exact h3.symm

end NoFeller.Ray
