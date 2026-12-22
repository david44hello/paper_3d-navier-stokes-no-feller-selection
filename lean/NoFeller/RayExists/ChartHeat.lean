-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.ChartCalc

@[expose] public section

/-!
# The heat operator in similarity variables on lifted pairs
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-! ### Calculus on the chart -/

theorem sm_sqrt : Sm fun x => √x.2.2 := fun x hx =>
  (sm_age x hx).sqrt (ne_of_gt hx)

theorem _root_.NoFeller.Sm.Dr {FF : Pt → ℝ} (h : Sm FF) (ep : ℝ) : Sm (Dr ep FF) :=
  sm_sqrt.mul ((h.pd 0).sub (contDiffOn_const.mul h.dil))

theorem _root_.NoFeller.Sm.Da {FF : Pt → ℝ} (h : Sm FF) : Sm (Da FF) := sm_sqrt.mul (h.pd 1)

theorem _root_.NoFeller.Sm.radial {FF : Pt → ℝ} (h : Sm FF) (ep : ℝ) : Sm (radial ep FF) :=
  (h.pd 0).sub (contDiffOn_const.mul (h.dil.add h))

theorem pd_comm {FF : Pt → ℝ} (h : Sm FF) (i j : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (pd j FF) x = pd j (pd i FF) x := by
  have h1 : ContDiffAt ℝ ∞ FF x := h.contDiffAt (isOpen_ages.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (fderiv ℝ FF) x :=
    (h1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have e : ∀ i j, pd i (pd j FF) x = fderiv ℝ (fderiv ℝ FF) x (dir i) (dir j) := by
    intro i j
    have : pd j FF = fun y => fderiv ℝ FF y (dir j) := rfl
    rw [pd, this, fderiv_clm_apply h2 (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (h1.isSymmSndFDerivAt (by simp)) (dir i) (dir j)

theorem pd_sqrt (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (fun y => √y.2.2) x = if i = 2 then (2 * √x.2.2)⁻¹ else 0 := by
  have h0 : x.2.2 ≠ 0 := ne_of_gt hx
  have h := ((hasFDerivAt_id x).snd.snd).sqrt h0
  have h1 : HasFDerivAt (fun y : Pt => √y.2.2) ((1 / (2 * √x.2.2)) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := x)).sqrt h0
  rw [pd, h1.fderiv]
  fin_cases i <;> simp [dir]

/-- `√s b` as a function. -/
noncomputable def rt (bb : Pt → ℝ) (x : Pt) : ℝ := √x.2.2 * bb x

theorem _root_.NoFeller.Sm.rt {bb : Pt → ℝ} (h : Sm bb) : Sm (rt bb) := sm_sqrt.mul h

theorem pd_rt {bb : Pt → ℝ} (h : Sm bb) (i : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (rt bb) x = (if i = 2 then (2 * √x.2.2)⁻¹ else 0) * bb x + √x.2.2 * pd i bb x := by
  have : pd i (rt bb) x = pd i (fun y => √y.2.2 * bb y) x := rfl
  rw [this, pd_mul sm_sqrt h i hx, pd_sqrt i hx]

theorem sq_rt {x : Pt} (hx : x ∈ ages) : √x.2.2 * √x.2.2 = x.2.2 := Real.mul_self_sqrt (le_of_lt hx)

theorem Dr_rt {bb : Pt → ℝ} (h : Sm bb) (ep : ℝ) {x : Pt} (hx : x ∈ ages) :
    Dr ep (rt bb) x = x.2.2 * radial ep bb x := by
  have h0 : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  have h1 := sq_rt hx
  simp only [Dr, dil, radial, pd_rt h _ hx]
  norm_num
  have h3 : √x.2.2 * ((√x.2.2)⁻¹ * 2⁻¹) = 2⁻¹ := by field_simp
  linear_combination (pd 0 bb x - ep * x.2.1 * pd 1 bb x - 2 * ep * x.2.2 * pd 2 bb x) * h1
    - 2 * ep * x.2.2 * bb x * h3

theorem Da_rt {bb : Pt → ℝ} (h : Sm bb) {x : Pt} (hx : x ∈ ages) : Da (rt bb) x = x.2.2 * pd 1 bb x := by
  have h1 := sq_rt hx
  simp only [Da, pd_rt h _ hx]
  norm_num
  rw [← mul_assoc, h1]

theorem Dr_congr {FF GG : Pt → ℝ} (h : ∀ x ∈ ages, FF x = GG x) (ep : ℝ) :
    ∀ x ∈ ages, Dr ep FF x = Dr ep GG x := by
  intro x hx
  simp only [Dr, dil, pd_congr h _ x hx]

theorem Da_congr {FF GG : Pt → ℝ} (h : ∀ x ∈ ages, FF x = GG x) : ∀ x ∈ ages, Da FF x = Da GG x := by
  intro x hx
  simp only [Da, pd_congr h _ x hx]

theorem Dr_age {bb : Pt → ℝ} (h : Sm bb) (ep : ℝ) {x : Pt} (hx : x ∈ ages) :
    Dr ep (fun y => y.2.2 * bb y) x = √x.2.2 * x.2.2 * (radial ep bb x - ep * bb x) := by
  simp only [Dr, dil, radial, pd_mul sm_age h _ hx, pd_age]
  norm_num
  ring

theorem Da_age {bb : Pt → ℝ} (h : Sm bb) {x : Pt} (hx : x ∈ ages) :
    Da (fun y => y.2.2 * bb y) x = √x.2.2 * x.2.2 * pd 1 bb x := by
  simp only [Da, pd_mul sm_age h _ hx, pd_age]
  norm_num
  ring

/-- The operator `L_ε` of `chartHeat` is `Q_ε² + ∂_η²` with one term of order zero. -/
theorem chartHeat_eq (nu ep : ℝ) {ee : Fin 2 → Pt → ℝ} (h : ∀ i, Sm (ee i)) (i : Fin 2) {x : Pt} (hx : x ∈ ages) :
    chartHeat nu ep ee i x = pd 2 (ee i) x - nu * (radial ep (radial ep (ee i)) x + pd 1 (pd 1 (ee i)) x
      - if i = 0 then ep ^ 2 * ee i x else 0) := by
  have hb := h i
  set bb := ee i
  have hK : Sm fun y => dil bb y + bb y := hb.dil.add hb
  have e1 : ∀ j, pd j (radial ep bb) x = pd j (pd 0 bb) x - ep * (pd j (dil bb) x + pd j bb x) := by
    intro j
    have : radial ep bb = fun y => pd 0 bb y + (-ep) * (dil bb y + bb y) := by funext y; simp only [radial]; ring
    rw [this, pd_add (hb.pd 0) (contDiffOn_const.mul hK) j hx, pd_const_mul hK _ j hx,
      pd_add hb.dil hb j hx]
    ring
  have e2 : radial ep (radial ep bb) x = pd 0 (radial ep bb) x
      - ep * (x.2.1 * pd 1 (radial ep bb) x + 2 * x.2.2 * pd 2 (radial ep bb) x + radial ep bb x) := rfl
  have e3 : dil (fun y => dil bb y + bb y) x = x.2.1 * (pd 1 (dil bb) x + pd 1 bb x)
      + 2 * x.2.2 * (pd 2 (dil bb) x + pd 2 bb x) := by
    simp only [dil]
    have := fun j => pd_add hb.dil hb j hx
    simp only [dil] at this
    rw [this 1, this 2]
  have e4 : pd 0 (dil bb) x = dil (pd 0 bb) x := by
    rw [pd_dil hb 0 hx, dil, pd_comm hb 0 1 hx, pd_comm hb 0 2 hx]
    norm_num
  rw [chartHeat, e2, e1, e1, e1, e3, e4]
  simp only [radial]
  have e5 : dil (pd 0 bb) x = x.2.1 * pd 1 (pd 0 bb) x + 2 * x.2.2 * pd 2 (pd 0 bb) x := rfl
  rw [e5]
  split_ifs <;> ring

/-! ### Second derivatives of lifted functions -/

theorem dX_mulA {FF GG : ℝ × E3 → ℝ} {p : ℝ × E3} (hF : ContDiffAt ℝ ∞ FF p) (hG : ContDiffAt ℝ ∞ GG p) (k : Fin 3) :
    dX k (fun q => FF q * GG q) p = dX k FF p * GG p + FF p * dX k GG p := by
  simp only [dX]
  rw [fderiv_fun_mul (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))]
  simp [mul_comm, add_comm]

theorem dT_mulA {FF GG : ℝ × E3 → ℝ} {p : ℝ × E3} (hF : ContDiffAt ℝ ∞ FF p) (hG : ContDiffAt ℝ ∞ GG p) :
    dT (fun q => FF q * GG q) p = dT FF p * GG p + FF p * dT GG p := by
  simp only [dT]
  rw [fderiv_fun_mul (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))]
  simp [mul_comm, add_comm]

theorem dX_addA {FF GG : ℝ × E3 → ℝ} {p : ℝ × E3} (hF : ContDiffAt ℝ ∞ FF p) (hG : ContDiffAt ℝ ∞ GG p) (k : Fin 3) :
    dX k (fun q => FF q + GG q) p = dX k FF p + dX k GG p := by
  simp only [dX]
  rw [fderiv_fun_add (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))]; rfl

theorem dX_congr_off {FF GG : ℝ × E3 → ℝ} (h : ∀ q ∈ OffAx, FF q = GG q) {p : ℝ × E3} (hp : p ∈ OffAx)
    (k : Fin 3) : dX k FF p = dX k GG p := by
  have : FF =ᶠ[𝓝 p] GG := by filter_upwards [isOpen_offAx.mem_nhds hp] with q hq using h q hq
  simp only [dX, this.fderiv_eq]

theorem dT_congr_off {FF GG : ℝ × E3 → ℝ} (h : ∀ q ∈ OffAx, FF q = GG q) {p : ℝ × E3} (hp : p ∈ OffAx) :
    dT FF p = dT GG p := by
  have : FF =ᶠ[𝓝 p] GG := by filter_upwards [isOpen_offAx.mem_nhds hp] with q hq using h q hq
  simp only [dT, this.fderiv_eq]

section
variable {ep : ℝ} {GG : Pt → ℝ} {p : ℝ × E3}

theorem inv_cyl (he : 0 < ep) (hp : p ∈ OffAx) : (cylRad p.2)⁻¹ = ep * √(chU ep p).2.2 := by
  have := cylRad_pos hp
  rw [sqrt_chU he hp]; field_simp

/-- The Laplacian on scalar functions of the chart point. -/
theorem lap_pul (he : 0 < ep) (hG : Sm GG) (hp : p ∈ OffAx) :
    ∑ k, dX k (dX k (pul ep GG)) p
      = pul ep (fun x => Dr ep (Dr ep GG) x + ep * √x.2.2 * Dr ep GG x + Da (Da GG) x) p := by
  have h1 : ∀ k : Fin 2, dX (hz k) (dX (hz k) (pul ep GG)) p
      = (1 - er (hz k) p ^ 2) * (ep * √(chU ep p).2.2) * pul ep (Dr ep GG) p
        + er (hz k) p ^ 2 * pul ep (Dr ep (Dr ep GG)) p := by
    intro k
    rw [dX_congr_off (fun q hq => dX_pul he hG hq k) hp, dX_mulA (contDiffAt_er _ hp)
      (contDiffAt_pul he (hG.Dr ep) hp), dX_er hp, dX_pul he (hG.Dr ep) hp, ← inv_cyl he hp]
    simp only [if_true]
    ring
  have h2 : dX 2 (dX 2 (pul ep GG)) p = pul ep (Da (Da GG)) p := by
    rw [dX_congr_off (fun q hq => dX_pul_ax he hG hq) hp, dX_pul_ax he hG.Da hp]
  have h3 := sum_er_sq hp
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  have e0 := h1 0
  have e1 := h1 1
  simp only [hz] at e0 e1 h3
  rw [e0, e1, show Fin.last 2 = (2 : Fin 3) from rfl, h2]
  simp only [pul]
  linear_combination (-(ep * √(chU ep p).2.2) * Dr ep GG (chU ep p) + Dr ep (Dr ep GG) (chU ep p)) * h3

/-- The Laplacian on the horizontal components. -/
theorem lap_er_pul (he : 0 < ep) (hG : Sm GG) (hp : p ∈ OffAx) (i : Fin 2) :
    ∑ k, dX k (dX k fun q => er (hz i) q * pul ep GG q) p
      = er (hz i) p * pul ep (fun x => Dr ep (Dr ep GG) x + ep * √x.2.2 * Dr ep GG x + Da (Da GG) x
          - ep ^ 2 * x.2.2 * GG x) p := by
  -- `A = ε √s G`, `B = D G - A`
  set A : Pt → ℝ := fun x => ep * √x.2.2 * GG x with hA
  set B : Pt → ℝ := fun x => Dr ep GG x - A x with hB
  have sA : Sm A := (contDiffOn_const.mul sm_sqrt).mul hG
  have sB : Sm B := (hG.Dr ep).sub sA
  have h1 : ∀ k : Fin 2, ∀ q ∈ OffAx, dX (hz k) (fun q => er (hz i) q * pul ep GG q) q
      = (if i = k then 1 else 0) * pul ep A q + er (hz i) q * (er (hz k) q * pul ep B q) := by
    intro k q hq
    rw [dX_mulA (contDiffAt_er _ hq) (contDiffAt_pul he hG hq), dX_er hq, dX_pul he hG hq, div_eq_mul_inv,
      inv_cyl he hq]
    simp only [pul, hA, hB]
    ring
  have h2 : ∀ k : Fin 2, dX (hz k) (dX (hz k) fun q => er (hz i) q * pul ep GG q) p
      = (if i = k then 1 else 0) * (er (hz k) p * pul ep (Dr ep A) p)
        + (((if i = k then 1 else 0) - er (hz i) p * er (hz k) p) * er (hz k) p
          + er (hz i) p * (1 - er (hz k) p ^ 2)) * (ep * √(chU ep p).2.2) * pul ep B p
        + er (hz i) p * er (hz k) p ^ 2 * pul ep (Dr ep B) p := by
    intro k
    have cA := contDiffAt_pul he sA hp
    have cB := contDiffAt_pul he sB hp
    have c1 := contDiffAt_er (hz i) hp
    have c2 := contDiffAt_er (hz k) hp
    rw [dX_congr_off (h1 k) hp, dX_addA (contDiffAt_const.mul cA) (c1.mul (c2.mul cB)),
      dX_mulA contDiffAt_const cA, dX_mulA c1 (c2.mul cB), dX_mulA c2 cB, dX_er hp, dX_er hp,
      dX_pul he sA hp, dX_pul he sB hp, ← inv_cyl he hp]
    have : dX (hz k) (fun _ : ℝ × E3 => if i = k then (1 : ℝ) else 0) p = 0 := by simp [dX]
    rw [this]
    simp only [if_true]
    ring
  have h3 : dX 2 (dX 2 fun q => er (hz i) q * pul ep GG q) p = er (hz i) p * pul ep (Da (Da GG)) p := by
    have e : ∀ q ∈ OffAx, dX 2 (fun q => er (hz i) q * pul ep GG q) q = er (hz i) q * pul ep (Da GG) q := by
      intro q hq
      rw [dX_mulA (contDiffAt_er _ hq) (contDiffAt_pul he hG hq), dX_er_ax hq, dX_pul_ax he hG hq]
      ring
    rw [dX_congr_off e hp, dX_mulA (contDiffAt_er _ hp) (contDiffAt_pul he hG.Da hp), dX_er_ax hp,
      dX_pul_ax he hG.Da hp]
    ring
  have h4 := sum_er_sq hp
  have h5 : ∀ x ∈ ages, Dr ep (Dr ep GG) x = Dr ep A x + Dr ep B x := by
    intro x hx
    have : ∀ y ∈ ages, Dr ep GG y = A y + B y := fun y _ => by simp only [hB]; ring
    rw [Dr_congr this ep x hx]
    simp only [Dr, dil, pd_add sA sB _ hx]
    ring
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  have e0 := h2 0
  have e1 := h2 1
  simp only [hz] at e0 e1 h3 h4 ⊢
  rw [e0, e1, show Fin.last 2 = (2 : Fin 3) from rfl, h3]
  simp only [pul]
  rw [h5 _ (chU_age he hp)]
  have h6 : ep ^ 2 * (chU ep p).2.2 * GG (chU ep p) = ep * √(chU ep p).2.2 * A (chU ep p) := by
    simp only [hA]
    rw [← sq_rt (chU_age he hp)]
    ring_nf
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have h7 : Dr ep GG (chU ep p) = A (chU ep p) + B (chU ep p) := by simp only [hB]; ring
  rw [h6, h7]
  generalize A (chU ep p) = a0
  generalize B (chU ep p) = b0
  generalize Dr ep A (chU ep p) = a1
  generalize Dr ep B (chU ep p) = b1
  generalize ep * √(chU ep p).2.2 = w
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, if_true, zero_ne_one, if_false]
    linear_combination (er (Fin.castSucc 0) p * b1 - 2 * w * b0 * er (Fin.castSucc 0) p) * h4
  · simp only [Fin.mk_one, Fin.isValue, if_true, one_ne_zero, if_false]
    linear_combination (er (Fin.castSucc 1) p * b1 - 2 * w * b0 * er (Fin.castSucc 1) p) * h4

end

end NoFeller.Ray
