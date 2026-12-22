-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.AsmOne
public import NoFeller.RawCont.Rings

@[expose] public section

/-!
# The assembly of the ray

`Parts` collects what the chart gives about the raw field `raw e` and the rest `g e` (inlets and corrector) for all
`0 < e ≤ e0`. From it the ray of backgrounds is built with `R = 1 / e`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The measure on space-time. -/
noncomputable abbrev stM : Measure (ℝ × E3) := (volume : Measure ℝ).prod (volume : Measure E3)

/-- What is needed for the ray. -/
structure Parts (nu c e0 MM M2 : ℝ) (raw g : ℝ → ℝ → E3 → E3) : Prop where
  hn : 0 < nu
  hc : 0 < c
  he0 : 0 < e0
  heh : e0 ≤ 1 / 2
  hper : 2 * e0 * c ≤ 1
  hM : 0 ≤ MM
  sol : ∀ e ∈ Ioc 0 e0, ∃ UU, SimWeak nu (2 * e * c) MM UU ∧
    ∀ᵐ p ∂stM, ∀ i, UU i p.1 p.2 = (raw e p.1 p.2 + g e p.1 p.2) i
  raw_s : ∀ e ∈ Ioc 0 e0, ContDiff ℝ ∞ (Function.uncurry (raw e))
  raw_2 : ∀ e ∈ Ioc 0 e0, ∀ tau y, ‖iteratedFDeriv ℝ 2 (raw e tau) y‖ ≤ M2
  raw_c : ∀ e ∈ Ioc 0 e0, ∀ r > 0, ∃ d > 0, ∀ e' ∈ Ioc 0 e0, |e' - e| < d → ∀ th y,
    ‖raw e' (2 * e' * c * th) y - raw e (2 * e * c * th) y‖ ≤ r
  raw_r : ∀ r > 0, ∃ L ≥ 1, ∃ e1 > 0, ∀ e ∈ Ioc 0 e0, e ≤ e1 → ∀ tau y,
    (e * cylRad y < 1 / L ∨ L < e * cylRad y) → ‖fderiv ℝ (raw e tau) y‖ ≤ r
  small : ∀ r > 0, ∃ e1 > 0, ∀ e ∈ Ioc 0 e0, e ≤ e1 → ∀ᵐ p ∂stM, ‖g e p.1 p.2‖ ≤ r
  g_c : ∀ e ∈ Ioc 0 e0, ∀ r > 0, ∃ d > 0, ∀ e' ∈ Ioc 0 e0, |e' - e| < d → ∀ᵐ p ∂stM,
    ‖g e' (2 * e' * c * p.1) p.2 - g e (2 * e * c * p.1) p.2‖ ≤ r
  dat : ∀ e ∈ Ioc 0 e0, ∀ (Us : ℝ → E3 → E3) (M' : ℝ), ContDiff ℝ ∞ (Function.uncurry Us) →
    (∀ tau, Us (tau + 2 * e * c) = Us tau) → SimWeak nu (2 * e * c) M' (fun i t y => Us t y i) →
    (∀ᵐ p ∂stM, Us p.1 p.2 = raw e p.1 p.2 + g e p.1 p.2) → ∃ A : E3 → E3,
      ContDiffOn ℝ ∞ A {0}ᶜ ∧
      (∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ j A x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ)) ∧
      (∀ x, A (Real.exp (e * c) • x) = Real.exp (-(e * c)) • A x) ∧
      (∃ x, x ≠ 0 ∧ A x ≠ 0) ∧
      ∀ k ≤ 2, (∀ tau, MemLp (iteratedFDeriv ℝ k fun y => Us tau y - heatVisc nu (zoom A tau) y) 2 (volume : Measure E3)) ∧
        ∀ tau0, Tendsto (fun tau => eLpNorm (fun y =>
          iteratedFDeriv ℝ k (fun z => Us tau z - heatVisc nu (zoom A tau) z) y
            - iteratedFDeriv ℝ k (fun z => Us tau0 z - heatVisc nu (zoom A tau0) z) y) 2 (volume : Measure E3)) (𝓝 tau0) (𝓝 0)
  mode : ∃ sg, 0 < sg ∧ sg < 1 / 4 ∧ ∃ b, IsEnergyMode nu (2 * e0 * c) sg (fun tau y => raw e0 tau y + g e0 tau y) b

/-! ### Tools -/

theorem two_inf : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top

/-- An almost everywhere bound of a continuous function holds everywhere. -/
theorem le_of_ae {f : ℝ × E3 → ℝ} (hf : Continuous f) {r : ℝ} (h : ∀ᵐ p ∂stM, f p ≤ r) (p : ℝ × E3) : f p ≤ r := by
  by_contra h1
  have h2 : IsOpen {p | r < f p} := isOpen_lt continuous_const hf
  have h3 : stM {p | r < f p} = 0 := by
    have := ae_iff.1 h
    simpa only [not_le] using this
  have h4 : {p | r < f p} = ∅ := (h2.measure_eq_zero_iff stM).1 h3
  have h5 : p ∈ {p | r < f p} := not_le.1 h1
  rw [h4] at h5
  exact h5

/-- A property of almost every point holds after a dilation of the time. -/
theorem ae_dil {a : ℝ} (ha : a ≠ 0) {Q : ℝ × E3 → Prop} (h : ∀ᵐ p ∂stM, Q p) : ∀ᵐ p ∂stM, Q (a * p.1, p.2) := by
  have h1 : QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
    ⟨measurable_const_mul a, by
      rw [Real.map_volume_mul_left ha]
      exact Measure.smul_absolutelyContinuous⟩
  exact (h1.prodMap (QuasiMeasurePreserving.id (volume : Measure E3))).ae h

/-- The mode does not see a change of the background on a null set. -/
theorem mode_congr {nu P sg : ℝ} {U U' b : ℝ → E3 → E3} (h : IsEnergyMode nu P sg U b)
    (he : ∀ᵐ p ∂stM, U p.1 p.2 = U' p.1 p.2) : IsEnergyMode nu P sg U' b := by
  refine ⟨h.periodic, h.square_integrable, h.gradient, h.ne_zero, h.div_free, fun φ hφ hd => ?_⟩
  have h1 : ∀ᵐ t : ℝ, ∀ᵐ y : E3, U t y = U' t y := Measure.ae_ae_of_ae_prod he
  refine Eq.trans (integral_congr_ae ?_) (h.equation φ hφ hd)
  filter_upwards [ae_restrict_of_ae h1] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ht] with y hy
  simp only [hy]

/-! ### The ray -/

namespace Parts

variable {nu c e0 MM M2 : ℝ} {raw g : ℝ → ℝ → E3 → E3}

/-- The smooth representatives. -/
structure Rep (nu c : ℝ) (raw g : ℝ → ℝ → E3 → E3) (CC : ℕ → ℝ) (e : ℝ) (Us : ℝ → E3 → E3) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry Us)
  periodic : ∀ tau, Us (tau + 2 * e * c) = Us tau
  ae : ∀ᵐ p ∂stM, Us p.1 p.2 = raw e p.1 p.2 + g e p.1 p.2
  bd : ∀ k tau y, ‖iteratedFDeriv ℝ k (Us tau) y‖ ≤ CC k
  weak : SimWeak nu (2 * e * c) (CC 0) (fun i t y => Us t y i)
  div : ∀ tau y, div3 (Us tau) y = 0
  eqn : ∀ tau phi, Dom.space.IsSolTest phi →
    ∫ y, inner ℝ (deriv (fun r => Us r y) tau - nu • lap3 (Us tau) y
        - (2⁻¹ : ℝ) • (fderiv ℝ (Us tau) y y + Us tau y)) (phi y)
      = ∫ y, inner ℝ (Us tau y) (fderiv ℝ phi y (Us tau y))
  far : ∀ r > 0, ∃ L, ∀ tau y, L ≤ ‖y‖ → ‖Us tau y‖ ≤ r

theorem exists_rep (h : Parts nu c e0 MM M2 raw g) : ∃ (CC : ℕ → ℝ) (Us : ℝ → ℝ → E3 → E3),
    ∀ e ∈ Ioc 0 e0, Rep nu c raw g CC e (Us e) := by
  obtain ⟨CC, hC⟩ := one_radius h.hn h.hM
  have h1 : ∀ e, ∃ Us : ℝ → E3 → E3, e ∈ Ioc 0 e0 → Rep nu c raw g CC e Us := fun e => by
    by_cases he : e ∈ Ioc 0 e0
    · obtain ⟨UU, hU, ha⟩ := h.sol e he
      have hp : 0 < 2 * e * c := by have := he.1; have := h.hc; positivity
      have hp1 : 2 * e * c ≤ 1 := le_trans (by have := h.hc; have := he.2; gcongr) h.hper
      obtain ⟨Us, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hC _ hp hp1 UU hU
      refine ⟨Us, fun _ => ⟨s1, s2, ?_, s4, s5, s6, s7, s8⟩⟩
      filter_upwards [s3, ha] with p a1 a2
      ext i
      rw [a1, a2]
    · exact ⟨fun _ _ => 0, fun h2 => absurd h2 he⟩
  choose Us hU using h1
  exact ⟨CC, Us, hU⟩

variable {CC : ℕ → ℝ} {Us : ℝ → ℝ → E3 → E3}

/-- The difference from the raw field is uniformly small for large radii. -/
theorem close (h : Parts nu c e0 MM M2 raw g) (hU : ∀ e ∈ Ioc 0 e0, Rep nu c raw g CC e (Us e)) {r : ℝ} (hr : 0 < r) :
    ∃ e1 > 0, ∀ e ∈ Ioc 0 e0, e ≤ e1 → ∀ tau y, ‖Us e tau y - raw e tau y‖ ≤ r := by
  obtain ⟨e1, h1, h2⟩ := h.small r hr
  refine ⟨e1, h1, fun e he hle tau y => ?_⟩
  refine le_of_ae (f := fun p => ‖Us e p.1 p.2 - raw e p.1 p.2‖)
    (((hU e he).smooth.continuous.sub (h.raw_s e he).continuous).norm) ?_ (tau, y)
  filter_upwards [(hU e he).ae, h2 e he hle] with p a1 a2
  rw [a1, add_sub_cancel_left]
  exact a2

/-- The gradient is small outside the rings. -/
theorem rings (h : Parts nu c e0 MM M2 raw g) (hU : ∀ e ∈ Ioc 0 e0, Rep nu c raw g CC e (Us e)) {r : ℝ} (hr : 0 < r) :
    ∃ L ≥ 1, ∃ e1 > 0, ∀ e ∈ Ioc 0 e0, e ≤ e1 → ∀ tau y,
      (e * cylRad y < 1 / L ∨ L < e * cylRad y) → ‖fderiv ℝ (Us e tau) y‖ ≤ r := by
  have hm : e0 ∈ Ioc 0 e0 := ⟨h.he0, le_rfl⟩
  have b1 : 0 ≤ CC 2 := (norm_nonneg _).trans ((hU e0 hm).bd 2 0 0)
  have b2 : 0 ≤ M2 := (norm_nonneg _).trans (h.raw_2 e0 hm 0 0)
  set M := CC 2 + M2 with hM
  have M0 : 0 ≤ M := add_nonneg b1 b2
  set s := r / (4 * (M + 1)) with hs
  have s0 : 0 < s := by positivity
  have s2 : M * s ≤ r / 4 := by
    calc M * s ≤ (M + 1) * s := by gcongr; linarith
      _ = r / 4 := by rw [hs]; field_simp
  obtain ⟨L, hL, e1, he1, R1⟩ := h.raw_r (r / 2) (half_pos hr)
  obtain ⟨e2, he2, R2⟩ := h.close hU (r := r * s / 8) (by positivity)
  refine ⟨L, hL, min e1 e2, lt_min he1 he2, fun e he hle tau y hy => ?_⟩
  have a1 : ContDiff ℝ ∞ (Us e tau) := (hU e he).smooth.comp (contDiff_const.prodMk contDiff_id)
  have a2 : ContDiff ℝ ∞ (raw e tau) := (h.raw_s e he).comp (contDiff_const.prodMk contDiff_id)
  have a3 := RawC.grad_interp (f := fun z => Us e tau z - raw e tau z) (a1.sub a2) (M := M) (κ := r * s / 8) (h := s)
    (fun z => by
      have e1 : iteratedFDeriv ℝ 2 (fun z => Us e tau z - raw e tau z) z
          = iteratedFDeriv ℝ 2 (Us e tau) z - iteratedFDeriv ℝ 2 (raw e tau) z :=
        iteratedFDeriv_sub_apply (a1.contDiffAt.of_le two_inf) (a2.contDiffAt.of_le two_inf)
      rw [e1]
      exact (norm_sub_le _ _).trans (add_le_add ((hU e he).bd 2 tau z) (h.raw_2 e he tau z)))
    s0 y fun w _ => R2 e he (hle.trans (min_le_right _ _)) tau (y + w)
  have a4 : fderiv ℝ (fun z => Us e tau z - raw e tau z) y = fderiv ℝ (Us e tau) y - fderiv ℝ (raw e tau) y :=
    fderiv_fun_sub (a1.differentiable (by simp) y) (a2.differentiable (by simp) y)
  rw [a4] at a3
  have a5 : 2 * (r * s / 8) / s = r / 4 := by field_simp; ring
  rw [a5] at a3
  calc ‖fderiv ℝ (Us e tau) y‖ = ‖(fderiv ℝ (Us e tau) y - fderiv ℝ (raw e tau) y) + fderiv ℝ (raw e tau) y‖ := by
        rw [sub_add_cancel]
    _ ≤ (r / 4 + M * s) + r / 2 := (norm_add_le _ _).trans (add_le_add a3 (R1 e he (hle.trans (min_le_left _ _)) tau y hy))
    _ ≤ r := by linarith

/-- Continuity in the radius, with normalized phase. -/
theorem cont (h : Parts nu c e0 MM M2 raw g) (hU : ∀ e ∈ Ioc 0 e0, Rep nu c raw g CC e (Us e)) {e : ℝ}
    (he : e ∈ Ioc 0 e0) {r : ℝ} (hr : 0 < r) : ∃ d > 0, ∀ e' ∈ Ioc 0 e0, |e' - e| < d → ∀ th y,
      ‖Us e' (2 * e' * c * th) y - Us e (2 * e * c * th) y‖ ≤ r := by
  obtain ⟨d1, hd1, D1⟩ := h.raw_c e he (r / 2) (half_pos hr)
  obtain ⟨d2, hd2, D2⟩ := h.g_c e he (r / 2) (half_pos hr)
  refine ⟨min d1 d2, lt_min hd1 hd2, fun e' he' hd th y => ?_⟩
  have hsc : ∀ a : ℝ, Continuous fun p : ℝ × E3 => (a * p.1, p.2) := fun a => by fun_prop
  have hne : ∀ a ∈ Ioc 0 e0, 2 * a * c ≠ 0 := fun a ha => by have := ha.1; have := h.hc; positivity
  refine le_of_ae (f := fun p => ‖Us e' (2 * e' * c * p.1) p.2 - Us e (2 * e * c * p.1) p.2‖)
    ((((hU e' he').smooth.continuous.comp (hsc _)).sub ((hU e he).smooth.continuous.comp (hsc _))).norm) ?_ (th, y)
  filter_upwards [ae_dil (hne e' he') (hU e' he').ae, ae_dil (hne e he) (hU e he).ae, D2 e' he' (hd.trans_le (min_le_right _ _))]
    with p a1 a2 a3
  rw [a1, a2, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (D1 e' he' (hd.trans_le (min_le_left _ _)) p.1 p.2) a3).trans ?_)
  linarith

/-- **The ray of backgrounds.** -/
theorem ray (h : Parts nu c e0 MM M2 raw g) : Nonempty BackgroundRay := by
  obtain ⟨CC, Us, hU⟩ := h.exists_rep
  have h0 := h.he0
  have hc := h.hc
  have hm : ∀ R, e0⁻¹ ≤ R → R⁻¹ ∈ Ioc 0 e0 := fun R hR => by
    have hR0 : 0 < R := (inv_pos.2 h0).trans_le hR
    exact ⟨inv_pos.2 hR0, inv_le_of_inv_le₀ h0 hR⟩
  have hp : ∀ R : ℝ, 2 * R⁻¹ * c = 2 * c / R := fun R => by ring
  have hA : ∀ R, ∃ A : E3 → E3, e0⁻¹ ≤ R → _ := fun R => by
    by_cases hR : e0⁻¹ ≤ R
    · have a := hU _ (hm R hR)
      obtain ⟨A, hA⟩ := h.dat _ (hm R hR) _ _ a.smooth a.periodic a.weak a.ae
      exact ⟨A, fun _ => hA⟩
    · exact ⟨fun _ => 0, fun h2 => absurd h2 hR⟩
  choose A hA using hA
  obtain ⟨sg, m1, m2, b, m3⟩ := h.mode
  exact ⟨{
    ν := nu
    c := c
    R₀ := e0⁻¹
    U := fun R => Us R⁻¹
    A := A
    ν_pos := h.hn
    c_pos := hc
    R₀_pos := inv_pos.2 h0
    per_le := by
      rw [← hp, inv_inv]; exact h.hper
    smooth := fun R hR => (hU _ (hm R hR)).smooth
    periodic := fun R hR tau => by
      rw [← hp]; exact (hU _ (hm R hR)).periodic tau
    div_free := fun R hR => (hU _ (hm R hR)).div
    equation := fun R hR => (hU _ (hm R hR)).eqn
    bounded := fun R hR k => ⟨CC k, (hU _ (hm R hR)).bd k⟩
    vanishing := fun R hR => (hU _ (hm R hR)).far
    continuous := fun R hR r hr => by
      obtain ⟨d, hd, D⟩ := h.cont hU (hm R hR) hr
      refine ⟨d, hd, fun R' hR' hdd th y => ?_⟩
      rw [← hp, ← hp]
      refine D _ (hm R' hR') (lt_of_le_of_lt ?_ hdd) th y
      have r1 : 0 < R := (inv_pos.2 h0).trans_le hR
      have r2 : 0 < R' := (inv_pos.2 h0).trans_le hR'
      have r3 : R'⁻¹ - R⁻¹ = (R - R') * (R'⁻¹ * R⁻¹) := by field_simp
      have r4 := (hm R hR).2.trans (h.heh.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have r5 := (hm R' hR').2.trans (h.heh.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      rw [r3, abs_mul, abs_sub_comm R R', abs_of_pos (by positivity : 0 < R'⁻¹ * R⁻¹)]
      have r6 : R'⁻¹ * R⁻¹ ≤ 1 * 1 := mul_le_mul r5 r4 (inv_pos.2 r1).le zero_le_one
      exact mul_le_of_le_one_right (abs_nonneg _) (r6.trans (one_mul 1).le)
    uniform := ⟨max (CC 0) (CC 1), fun R hR tau y => ⟨by
        have := (hU _ (hm R hR)).bd 0 tau y
        rw [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _), by
        have := (hU _ (hm R hR)).bd 1 tau y
        rw [norm_iteratedFDeriv_one] at this
        exact this.trans (le_max_right _ _)⟩⟩
    rings := fun r hr => by
      obtain ⟨L, hL, e1, he1, H⟩ := h.rings hU hr
      refine ⟨L, hL, max e0⁻¹ e1⁻¹, le_max_left _ _, fun R hR tau y hy => ?_⟩
      have r0 := (le_max_left _ _).trans hR
      have r1 : 0 < R := (inv_pos.2 h0).trans_le r0
      refine H _ (hm R r0) (inv_le_of_inv_le₀ he1 ((le_max_right _ _).trans hR)) tau y ?_
      have L0 : 0 < L := by linarith
      rcases hy with hy | hy
      · left
        rw [inv_mul_lt_iff₀ r1]
        simpa [div_eq_mul_inv] using hy
      · right
        rw [lt_inv_mul_iff₀ r1, mul_comm]
        exact hy
    A_smooth := fun R hR => (hA R hR).1
    A_bound := fun R hR => (hA R hR).2.1
    A_homogeneous := fun R hR x => by
      have := (hA R hR).2.2.1 x
      rw [show R⁻¹ * c = c / R by ring] at this
      rw [neg_div]
      exact this
    A_ne_zero := fun R hR => (hA R hR).2.2.2.1
    remainder := fun R hR => (hA R hR).2.2.2.2
    σ := sg
    σ_pos := m1
    σ_lt := m2
    mode := by
      refine ⟨b, ?_⟩
      rw [← hp, inv_inv]
      refine mode_congr m3 ?_
      filter_upwards [(hU e0 ⟨h0, le_rfl⟩).ae] with p hp'
      exact hp'.symm }⟩

end Parts

end NoFeller.Ray
