-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.ChartHeat

@[expose] public section

/-!
# The equation of a smooth lifted pair, off the axis
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The Cartesian components of the lift of a pair, in terms of the unwrapped chart point. -/
noncomputable def lcp (ep : ℝ) (ee : Fin 2 → Pt → ℝ) : Fin 3 → ℝ × E3 → ℝ :=
  ![fun p => er 0 p * pul ep (rt (ee 0)) p, fun p => er 1 p * pul ep (rt (ee 0)) p, pul ep (rt (ee 1))]

/-- A pair of functions as a function with values in `V2`. -/
noncomputable def pr (ee : Fin 2 → Pt → ℝ) (x : Pt) : V2 := WithLp.toLp 2 fun i => ee i x

theorem lcp_hz (ep : ℝ) (ee : Fin 2 → Pt → ℝ) (i : Fin 2) :
    lcp ep ee (hz i) = fun p => er (hz i) p * pul ep (rt (ee 0)) p := by fin_cases i <;> rfl

theorem lcp_ax (ep : ℝ) (ee : Fin 2 → Pt → ℝ) : lcp ep ee 2 = pul ep (rt (ee 1)) := rfl

/-- Off the axis `lcp` gives the components of `lift`. -/
theorem lift_eq_lcp {nu ep : ℝ} (hn : 0 < nu) (he : 0 < ep) {ee : Fin 2 → Pt → ℝ}
    (hp : ∀ i, ∀ x ∈ ages, ee i (x.1 + cell nu, x.2) = ee i x) {p : ℝ × E3} (h : p ∈ OffAx) (i : Fin 3) :
    lift nu ep (pr ee) p.1 p.2 i = lcp ep ee i p := by
  have h1 : ∀ i, ee i (chartOf nu ep p.1 p.2) = pul ep (ee i) p := fun i => pul_eq (hp i) hn he h
  have h2 := sqrt_chU he h
  fin_cases i
  · simp only [lift, pr, h1, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    simp only [lcp, Matrix.cons_val_zero, pul, rt, h2, er]; ring
  · simp only [lift, pr, h1, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [lcp, Matrix.cons_val_one, Matrix.cons_val_zero, pul, rt, h2, er]; ring
  · simp only [lift, pr, h1, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    simp only [lcp, Matrix.cons_val, pul, rt, h2]

section
variable {ep : ℝ} {p : ℝ × E3}

theorem contDiffAt_lcp (he : 0 < ep) {ee : Fin 2 → Pt → ℝ} (h : ∀ i, Sm (ee i)) (hp : p ∈ OffAx) (i : Fin 3) :
    ContDiffAt ℝ ∞ (lcp ep ee i) p := by
  fin_cases i
  · exact (contDiffAt_er 0 hp).mul (contDiffAt_pul he (h 0).rt hp)
  · exact (contDiffAt_er 1 hp).mul (contDiffAt_pul he (h 0).rt hp)
  · exact contDiffAt_pul he (h 1).rt hp

/-- `y₃ = η / √s` and `ρ = 1 / (ε √s)`. -/
theorem ax_coord (he : 0 < ep) (hp : p ∈ OffAx) : p.2 2 * √(chU ep p).2.2 = (chU ep p).2.1 := by
  have := cylRad_pos hp
  rw [sqrt_chU he hp]; simp only [chU]; field_simp

theorem cyl_coord (he : 0 < ep) (hp : p ∈ OffAx) : ep * cylRad p.2 * √(chU ep p).2.2 = 1 := by
  have := cylRad_pos hp
  rw [sqrt_chU he hp]; field_simp

theorem coord_er (hp : p ∈ OffAx) (k : Fin 2) : p.2 (hz k) = cylRad p.2 * er (hz k) p := by
  have := cylRad_pos hp
  simp only [er]; field_simp

/-- `∂_τ - y·∇/2` is `s ∂_s` on functions of the chart point. -/
theorem drift_pul (he : 0 < ep) {GG : Pt → ℝ} (hG : Sm GG) (hp : p ∈ OffAx) :
    dT (pul ep GG) p - 1 / 2 * ∑ k, p.2 k * dX k (pul ep GG) p = pul ep (fun x => x.2.2 * pd 2 GG x) p := by
  have h3 := sum_er_sq hp
  have h4 := ax_coord he hp
  have h5 := cyl_coord he hp
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, dT_pul he hG hp]
  have e0 := dX_pul he hG hp 0
  have e1 := dX_pul he hG hp 1
  have c0 := coord_er hp 0
  have c1 := coord_er hp 1
  simp only [hz] at e0 e1 h3 c0 c1
  rw [e0, e1, show Fin.last 2 = (2 : Fin 3) from rfl, dX_pul_ax he hG hp, c0, c1]
  simp only [pul, Dr, Da, dil]
  generalize pd 0 GG (chU ep p) = a0
  generalize pd 1 GG (chU ep p) = a1
  generalize pd 2 GG (chU ep p) = a2
  set r := √(chU ep p).2.2
  set et := (chU ep p).2.1
  set s := (chU ep p).2.2
  have h6 : cylRad p.2 * r = ep⁻¹ := by field_simp; linarith
  rw [mul_inv]
  have h7 : ep⁻¹ * ep = 1 := inv_mul_cancel₀ he.ne'
  linear_combination (-(1 / 2) * cylRad p.2 * r * (a0 - ep * (et * a1 + 2 * s * a2))) * h3
    - (1 / 2) * (a0 - ep * (et * a1 + 2 * s * a2)) * h6 - (1 / 2) * a1 * h4 + (1 / 2) * (et * a1 + 2 * s * a2) * h7

theorem drift_er_pul (he : 0 < ep) {GG : Pt → ℝ} (hG : Sm GG) (hp : p ∈ OffAx) (i : Fin 2) :
    dT (fun q => er (hz i) q * pul ep GG q) p - 1 / 2 * ∑ k, p.2 k * dX k (fun q => er (hz i) q * pul ep GG q) p
      = er (hz i) p * pul ep (fun x => x.2.2 * pd 2 GG x) p := by
  have h0 := cylRad_pos hp
  have c1 := contDiffAt_er (hz i) hp
  have c2 := contDiffAt_pul he hG hp
  rw [← drift_pul he hG hp, dT_mulA c1 c2, dT_er hp]
  simp only [dX_mulA c1 c2]
  have h1 : ∑ k, p.2 k * dX k (er (hz i)) p = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
    have e0 := dX_er hp i 0
    have e1 := dX_er hp i 1
    have c0 := coord_er hp 0
    have c1 := coord_er hp 1
    have h3 := sum_er_sq hp
    simp only [hz] at e0 e1 c0 c1 h3 ⊢
    have e2 := dX_er_ax hp i
    simp only [hz] at e2
    rw [e0, e1, c0, c1, show Fin.last 2 = (2 : Fin 3) from rfl, e2]
    field_simp
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, if_true, zero_ne_one, if_false]
      linear_combination -(er (Fin.castSucc 0) p) * h3
    · simp only [Fin.mk_one, Fin.isValue, if_true, one_ne_zero, if_false]
      linear_combination -(er (Fin.castSucc 1) p) * h3
  have h2 : ∑ k, p.2 k * (dX k (er (hz i)) p * pul ep GG p + er (hz i) p * dX k (pul ep GG) p)
      = (∑ k, p.2 k * dX k (er (hz i)) p) * pul ep GG p + er (hz i) p * ∑ k, p.2 k * dX k (pul ep GG) p := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, h1]
  ring

/-- **The linear part of the equation on a lifted pair.** -/
theorem Fwd_lcp (nu : ℝ) (he : 0 < ep) {ee : Fin 2 → Pt → ℝ} (h : ∀ i, Sm (ee i)) (hp : p ∈ OffAx) (i : Fin 3) :
    Fwd nu (lcp ep ee i) p = lcp ep (fun i x => x.2.2 * chartHeat nu ep ee i x) i p := by
  have hx := chU_age he hp
  have h1 := sq_rt hx
  have r0 : 0 < √(chU ep p).2.2 := Real.sqrt_pos.2 hx
  have ch0 := chartHeat_eq nu ep h 0 hx
  have ch1 := chartHeat_eq nu ep h 1 hx
  simp only [if_true, one_ne_zero, if_false] at ch0 ch1
  -- the second derivatives on the chart
  have key : ∀ j, Dr ep (Dr ep (rt (ee j))) (chU ep p) + ep * √(chU ep p).2.2 * Dr ep (rt (ee j)) (chU ep p)
      + Da (Da (rt (ee j))) (chU ep p) = √(chU ep p).2.2 * (chU ep p).2.2
        * (radial ep (radial ep (ee j)) (chU ep p) + pd 1 (pd 1 (ee j)) (chU ep p)) := by
    intro j
    rw [Dr_congr (fun x hx => Dr_rt (h j) ep hx) ep _ hx, Da_congr (fun x hx => Da_rt (h j) hx) _ hx,
      Dr_age ((h j).radial ep) ep hx, Da_age ((h j).pd 1) hx, Dr_rt (h j) ep hx]
    ring
  have key2 : ∀ j, (chU ep p).2.2 * pd 2 (rt (ee j)) (chU ep p) - 1 / 2 * rt (ee j) (chU ep p)
      = √(chU ep p).2.2 * ((chU ep p).2.2 * pd 2 (ee j) (chU ep p)) := by
    intro j
    rw [pd_rt (h j) 2 hx, rt]
    simp only [if_true]
    have h3 : √(chU ep p).2.2 * (2 * √(chU ep p).2.2)⁻¹ = 1 / 2 := by field_simp
    have h4 : (chU ep p).2.2 * (2 * √(chU ep p).2.2)⁻¹ = √(chU ep p).2.2 / 2 := by
      calc (chU ep p).2.2 * (2 * √(chU ep p).2.2)⁻¹
          = (√(chU ep p).2.2 * √(chU ep p).2.2) * (2 * √(chU ep p).2.2)⁻¹ := by rw [h1]
        _ = _ := by field_simp
    linear_combination (ee j (chU ep p)) * h4
  have hzc : ∀ i : Fin 2, Fwd nu (lcp ep ee (hz i)) p
      = lcp ep (fun i x => x.2.2 * chartHeat nu ep ee i x) (hz i) p := by
    intro i
    have d1 := drift_er_pul he (h 0).rt hp i
    have d2 := lap_er_pul he (h 0).rt hp i
    rw [Fwd, lcp_hz, lcp_hz, d2]
    simp only [pul] at d1 ⊢
    have k1 := key 0
    have k2 := key2 0
    have e : rt (fun x => x.2.2 * chartHeat nu ep ee 0 x) (chU ep p)
        = √(chU ep p).2.2 * ((chU ep p).2.2 * chartHeat nu ep ee 0 (chU ep p)) := rfl
    rw [e, ch0]
    have k3 : rt (ee 0) (chU ep p) = √(chU ep p).2.2 * ee 0 (chU ep p) := rfl
    simp only [k3] at k2 d1 ⊢
    linear_combination d1 + er (hz i) p * k2 - nu * er (hz i) p * k1
  fin_cases i
  · exact hzc 0
  · exact hzc 1
  · change Fwd nu (lcp ep ee 2) p = lcp ep _ 2 p
    have d1 := drift_pul he (h 1).rt hp
    have d2 := lap_pul he (h 1).rt hp
    rw [Fwd, lcp_ax, lcp_ax, d2]
    simp only [pul] at d1 ⊢
    have e : rt (fun x => x.2.2 * chartHeat nu ep ee 1 x) (chU ep p)
        = √(chU ep p).2.2 * ((chU ep p).2.2 * chartHeat nu ep ee 1 (chU ep p)) := rfl
    rw [e, ch1]
    linear_combination d1 + key2 1 - nu * key 1

/-- The convective derivative of a lifted pair along a lifted pair. -/
theorem adv_lcp (he : 0 < ep) (aa : Fin 2 → Pt → ℝ) {bb : Fin 2 → Pt → ℝ} (h : ∀ i, Sm (bb i)) (hp : p ∈ OffAx)
    (j : Fin 3) : ∑ k, lcp ep aa k p * dX k (lcp ep bb j) p
      = lcp ep (fun i x => x.2.2 * (aa 0 x * radial ep (bb i) x + aa 1 x * pd 1 (bb i) x)) j p := by
  have hx := chU_age he hp
  have h0 := cylRad_pos hp
  have h3 := sum_er_sq hp
  have h1 := sq_rt hx
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, show Fin.last 2 = (2 : Fin 3) from rfl]
  have c0 : lcp ep aa (Fin.castSucc 0) p = er (hz 0) p * (√(chU ep p).2.2 * aa 0 (chU ep p)) := rfl
  have c1 : lcp ep aa (Fin.castSucc 1) p = er (hz 1) p * (√(chU ep p).2.2 * aa 0 (chU ep p)) := rfl
  have c2 : lcp ep aa 2 p = √(chU ep p).2.2 * aa 1 (chU ep p) := rfl
  rw [c0, c1, c2]
  have hzc : ∀ i : Fin 2, er (hz 0) p * (√(chU ep p).2.2 * aa 0 (chU ep p)) * dX (hz 0) (lcp ep bb (hz i)) p
      + er (hz 1) p * (√(chU ep p).2.2 * aa 0 (chU ep p)) * dX (hz 1) (lcp ep bb (hz i)) p
      + √(chU ep p).2.2 * aa 1 (chU ep p) * dX 2 (lcp ep bb (hz i)) p
      = lcp ep (fun i x => x.2.2 * (aa 0 x * radial ep (bb i) x + aa 1 x * pd 1 (bb i) x)) (hz i) p := by
    intro i
    have q1 := contDiffAt_er (hz i) hp
    have q2 := contDiffAt_pul he (h 0).rt hp
    simp only [lcp_hz, dX_mulA q1 q2, dX_er hp, dX_er_ax hp, dX_pul he (h 0).rt hp, dX_pul_ax he (h 0).rt hp]
    simp only [pul, Dr_rt (h 0) ep hx, Da_rt (h 0) hx, rt]
    set r := √(chU ep p).2.2
    set R := radial ep (bb 0) (chU ep p)
    field_simp
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false]
      linear_combination (r * aa 0 (chU ep p) * er (hz 0) p * (cylRad p.2 * (chU ep p).2.2 * R
        - r * bb 0 (chU ep p))) * h3
    · simp only [Fin.mk_one, Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false]
      linear_combination (r * aa 0 (chU ep p) * er (hz 1) p * (cylRad p.2 * (chU ep p).2.2 * R
        - r * bb 0 (chU ep p))) * h3
  fin_cases j
  · exact hzc 0
  · exact hzc 1
  · change er (hz 0) p * (√(chU ep p).2.2 * aa 0 (chU ep p)) * dX (hz 0) (lcp ep bb 2) p
      + er (hz 1) p * (√(chU ep p).2.2 * aa 0 (chU ep p)) * dX (hz 1) (lcp ep bb 2) p
      + √(chU ep p).2.2 * aa 1 (chU ep p) * dX 2 (lcp ep bb 2) p = lcp ep _ 2 p
    simp only [lcp_ax, dX_pul he (h 1).rt hp, dX_pul_ax he (h 1).rt hp]
    simp only [pul, Dr_rt (h 1) ep hx, Da_rt (h 1) hx, rt]
    linear_combination (√(chU ep p).2.2 * aa 0 (chU ep p) * ((chU ep p).2.2 * radial ep (bb 1) (chU ep p))) * h3

/-- The gradient of the lifted pressure `s p`. -/
theorem grad_pres (he : 0 < ep) {pp : Pt → ℝ} (h : Sm pp) (hp : p ∈ OffAx) (k : Fin 3) :
    dX k (pul ep fun x => x.2.2 * pp x) p
      = lcp ep (fun i x => x.2.2 * ![pd 0 pp x - ep * (dil pp x + 2 * pp x), pd 1 pp x] i) k p := by
  have hx := chU_age he hp
  have s1 : Sm fun x => x.2.2 * pp x := sm_age.mul h
  have hzc : ∀ i : Fin 2, dX (hz i) (pul ep fun x => x.2.2 * pp x) p
      = lcp ep (fun i x => x.2.2 * ![pd 0 pp x - ep * (dil pp x + 2 * pp x), pd 1 pp x] i) (hz i) p := by
    intro i
    rw [dX_pul he s1 hp, lcp_hz]
    simp only [pul, Dr_age h ep hx, rt, Matrix.cons_val_zero, radial]
    ring
  fin_cases k
  · exact hzc 0
  · exact hzc 1
  · change dX 2 _ p = lcp ep _ 2 p
    rw [dX_pul_ax he s1 hp, lcp_ax]
    simp only [pul, Da_age h hx, rt, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- The lift of a stream velocity is divergence free off the axis. -/
theorem div_lcp_vel (he : 0 < ep) {ph : Pt → ℝ} (h : Sm ph) (hp : p ∈ OffAx) :
    ∑ k, dX k (lcp ep (vel ep ph) k) p = 0 := by
  have hx := chU_age he hp
  have h3 := sum_er_sq hp
  have s0 : Sm (vel ep ph 0) := (h.pd 1).neg
  have s1 : Sm (vel ep ph 1) := (h.pd 0).add (contDiffOn_const.mul (h.sub h.dil))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, show Fin.last 2 = (2 : Fin 3) from rfl]
  have hzc : ∀ i : Fin 2, dX (hz i) (lcp ep (vel ep ph) (hz i)) p
      = (1 - er (hz i) p ^ 2) * (ep * √(chU ep p).2.2) * rt (vel ep ph 0) (chU ep p)
        + er (hz i) p ^ 2 * ((chU ep p).2.2 * radial ep (vel ep ph 0) (chU ep p)) := by
    intro i
    rw [lcp_hz, dX_mulA (contDiffAt_er _ hp) (contDiffAt_pul he s0.rt hp), dX_er hp, dX_pul he s0.rt hp,
      div_eq_mul_inv, inv_cyl he hp]
    simp only [pul, Dr_rt s0 ep hx, if_true]
    ring
  have e0 := hzc 0
  have e1 := hzc 1
  simp only [hz] at e0 e1 h3
  rw [e0, e1, lcp_ax, dX_pul_ax he s1.rt hp]
  simp only [pul, Da_rt s1 hx, rt]
  have h1 := sq_rt hx
  have e2 : pd 1 (vel ep ph 1) (chU ep p) = pd 1 (pd 0 ph) (chU ep p)
      + ep * (pd 1 ph (chU ep p) - pd 1 (dil ph) (chU ep p)) := by
    have : vel ep ph 1 = fun y => pd 0 ph y + ep * (ph y + (-1) * dil ph y) := by
      funext y; simp only [vel, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [this, pd_add (h.pd 0) (contDiffOn_const.mul (h.add (contDiffOn_const.mul h.dil))) 1 hx,
      pd_const_mul (h.add (contDiffOn_const.mul h.dil)) ep 1 hx, pd_add h (contDiffOn_const.mul h.dil) 1 hx,
      pd_const_mul h.dil (-1) 1 hx]
    ring
  have e3 : ∀ j, pd j (vel ep ph 0) (chU ep p) = -pd j (pd 1 ph) (chU ep p) := by
    intro j
    have : vel ep ph 0 = fun y => (-1) * pd 1 ph y := by funext y; simp [vel]
    rw [this, pd_const_mul (h.pd 1) (-1) j hx]; ring
  have e4 : vel ep ph 0 (chU ep p) = -pd 1 ph (chU ep p) := rfl
  rw [e2, pd_dil h 1 hx]
  simp only [radial, dil, e3, e4, pd_comm h 1 0 hx, pd_comm h 1 2 hx]
  norm_num
  replace h3 : er 0 p ^ 2 + er 1 p ^ 2 = 1 := h3
  set r := √(chU ep p).2.2
  linear_combination (ep * r ^ 2 * pd 1 ph (chU ep p) - (chU ep p).2.2 * (pd 0 (pd 1 ph) (chU ep p)
    - ep * ((chU ep p).2.1 * pd 1 (pd 1 ph) (chU ep p) + 2 * (chU ep p).2.2 * pd 2 (pd 1 ph) (chU ep p)
      + pd 1 ph (chU ep p)))) * h3 - ep * pd 1 ph (chU ep p) * h1

end

end NoFeller.Ray
