-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Family
public import NoFeller.RayExists.PressCut

@[expose] public section

/-!
# The lift of an inlet velocity is a smooth field
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The components of the lift of the velocity of a stream. -/
noncomputable def ilf (nu e : ℝ) (ph : Pt → ℝ) (i : Fin 3) (q : ℝ × E3) : ℝ := lift nu e (pr (vel e ph)) q.1 q.2 i

theorem vel_per {nu e : ℝ} {ph : Pt → ℝ} (hp : ∀ x ∈ ages, ph (x.1 + cell nu, x.2) = ph x) (i : Fin 2) :
    ∀ x ∈ ages, vel e ph i (x.1 + cell nu, x.2) = vel e ph i x := by
  intro x hx
  have h := fun j => pds_shift_ages hp [j] x hx
  simp only [pds] at h
  fin_cases i
  · change -pd 1 ph (x.1 + cell nu, x.2) = -pd 1 ph x
    rw [h]
  · change pd 0 ph (x.1 + cell nu, x.2) + e * (ph (x.1 + cell nu, x.2) - dil ph (x.1 + cell nu, x.2)) = _
    rw [dil, h, h, h, hp x hx]; rfl

section
variable {nu e S0 : ℝ} {ph : Pt → ℝ}

theorem ilf_eq (hn : 0 < nu) (he : 0 < e) (hp : ∀ x ∈ ages, ph (x.1 + cell nu, x.2) = ph x) {q : ℝ × E3} (hq : q ∈ OffAx)
    (i : Fin 3) : ilf nu e ph i q = lcp e (vel e ph) i q := lift_eq_lcp hn he (fun i => vel_per hp i) hq i

/-- A stream that vanishes at old ages has a velocity that vanishes at old ages. -/
theorem vel_old (hz : ∀ x : Pt, S0 < x.2.2 → ph x = 0) {x : Pt} (hx : S0 < x.2.2) (i : Fin 2) : vel e ph i x = 0 := by
  have hv : ph =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds hx] with z hz2 using hz z hz2
  have h1 : ∀ j, pd j ph x = 0 := fun j => by rw [pd, hv.fderiv_eq]; simp
  fin_cases i
  · change -pd 1 ph x = 0
    rw [h1, neg_zero]
  · change pd 0 ph x + e * (ph x - dil ph x) = 0
    rw [dil, h1, h1, h1, hz x hx]; ring

/-- Near the axis the lift vanishes. -/
theorem ilf_near (he : 0 < e) (hS : 0 < S0) (hz : ∀ x : Pt, S0 < x.2.2 → ph x = 0) {q : ℝ × E3}
    (hq : (e * cylRad q.2) ^ 2 * S0 < 1) (i : Fin 3) : ilf nu e ph i q = 0 := by
  by_cases h0 : cylRad q.2 = 0
  · simp [ilf, lift, h0]
  · have hr := cylRad_pos h0
    have h1 : S0 < (chartOf nu e q.1 q.2).2.2 := by
      change S0 < ((e * cylRad q.2) ^ 2)⁻¹
      rw [lt_inv_comm₀ hS (by positivity), ← one_div, lt_div_iff₀ hS]; exact hq
    have h2 : pr (vel e ph) (chartOf nu e q.1 q.2) = 0 := by
      ext i; exact vel_old hz h1 i
    simp only [ilf, lift, h2]
    fin_cases i <;> simp

theorem ilf_near_ev (he : 0 < e) (hS : 0 < S0) (hz : ∀ x : Pt, S0 < x.2.2 → ph x = 0) {q : ℝ × E3} (hq : q ∉ OffAx) (i : Fin 3) :
    ilf nu e ph i =ᶠ[𝓝 q] fun _ => 0 := by
  have h0 : cylRad q.2 = 0 := not_not.1 hq
  have hc : Continuous fun q : ℝ × E3 => (e * cylRad q.2) ^ 2 * S0 :=
    ((continuous_const.mul (continuous_cylRad.comp continuous_snd)).pow 2).mul continuous_const
  have h1 : (e * cylRad q.2) ^ 2 * S0 < 1 := by rw [h0]; norm_num
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h1] with z hz2 using ilf_near he hS hz hz2 i

/-- **The lift of an inlet velocity is smooth and periodic.** -/
theorem ilf_sp (hn : 0 < nu) (he : 0 < e) (hp : ∀ x ∈ ages, ph (x.1 + cell nu, x.2) = ph x) (h : Sm ph) (hS : 0 < S0)
    (hz : ∀ x : Pt, S0 < x.2.2 → ph x = 0) (i : Fin 3) : SP1 (period nu e) (ilf nu e ph i) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, fun q => ?_⟩
  · by_cases hq : q ∈ OffAx
    · refine (contDiffAt_lcp he (fun i => (pf_vel h i).sm e) hq i).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_offAx.mem_nhds hq] with z hz2 using ilf_eq hn he hp hz2 i
    · exact contDiffAt_const.congr_of_eventuallyEq (ilf_near_ev he hS hz hq i)
  · simp only [ilf, lift_period hn he]

theorem ilf_div (hn : 0 < nu) (he : 0 < e) (hp : ∀ x ∈ ages, ph (x.1 + cell nu, x.2) = ph x) (h : Sm ph) (hS : 0 < S0)
    (hz : ∀ x : Pt, S0 < x.2.2 → ph x = 0) (q : ℝ × E3) : ∑ k, dX k (ilf nu e ph k) q = 0 := by
  by_cases hq : q ∈ OffAx
  · rw [← div_lcp_vel he h hq]
    exact Finset.sum_congr rfl fun k _ => dX_congr_off (fun z hz2 => ilf_eq hn he hp hz2 k) hq k
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [dX, (ilf_near_ev he hS hz hq k).fderiv_eq]; simp

end

/-- The bound for a component of a lift. -/
theorem lift_abs_le {nu e : ℝ} (he : 0 < e) {bb : Pt → V2} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ ages, √x.2.2 * ‖bb x‖ ≤ B) (q : ℝ × E3) :
    ‖lift nu e bb q.1 q.2‖ ≤ B := by
  by_cases h0 : cylRad q.2 = 0
  · have : lift nu e bb q.1 q.2 = 0 := by simp [lift, h0]
    rw [this, norm_zero]; exact hB
  · rw [norm_lift he _ _ h0]
    have hr := cylRad_pos h0
    have hx : chartOf nu e q.1 q.2 ∈ ages := by
      change 0 < ((e * cylRad q.2) ^ 2)⁻¹; positivity
    have h1 : √(chartOf nu e q.1 q.2).2.2 = (e * cylRad q.2)⁻¹ := by
      change √((e * cylRad q.2) ^ 2)⁻¹ = _
      rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]
    rw [← h1]; exact h _ hx

/-- The inlet streams vanish at old ages. -/
theorem inlet_old {D : Train} {E : FreeResponse} (Z : FlatInverse D E) {m nu : ℝ} (hm : 0 < m) (hn : 0 < nu) (l : Fin 2) :
    ∀ x : Pt, Z.Sig m / nu < x.2.2 → Z.inlet m nu l x = 0 := by
  intro x hx
  have hs := Z.Sig_pos m hm
  have : Z.cut (nu / Z.Sig m * x.2.2) = 0 := by
    refine Z.cut_old _ ?_
    rw [div_lt_iff₀ hn] at hx
    have : 1 ≤ nu / Z.Sig m * x.2.2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
    linarith
  simp only [FlatInverse.inlet, inletOf, this, zero_mul]

end NoFeller.Ray
