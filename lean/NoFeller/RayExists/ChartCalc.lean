-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.LiftNorm
public import NoFeller.RayExists.Bridge
public import NoFeller.Flat.TrainBounds

@[expose] public section

/-!
# Derivatives of functions of the chart point

A function `F` on the chart gives the function `pul ε F` of `(τ, y)`. Off the axis its derivatives
are again such functions, up to the factors `y_i / ρ`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The chart point of `(τ, y)` before `q` is reduced to one cell. -/
noncomputable def chU (ep : ℝ) (p : ℝ × E3) : Pt :=
  (Real.log (ep * cylRad p.2) / ep + p.1 / (2 * ep), p.2 2 / (ep * cylRad p.2), ((ep * cylRad p.2) ^ 2)⁻¹)

/-- A function on the chart as a function of `(τ, y)`. -/
noncomputable def pul (ep : ℝ) (FF : Pt → ℝ) (p : ℝ × E3) : ℝ := FF (chU ep p)

/-- The points off the axis. -/
def OffAx : Set (ℝ × E3) := {p | cylRad p.2 ≠ 0}

/-- The components of the radial unit vector. -/
noncomputable def er (i : Fin 3) (p : ℝ × E3) : ℝ := p.2 i / cylRad p.2

/-- `√s (∂_q - ε K)`: the radial derivative on the chart. -/
noncomputable def Dr (ep : ℝ) (FF : Pt → ℝ) (x : Pt) : ℝ := √x.2.2 * (pd 0 FF x - ep * dil FF x)

/-- `√s ∂_η`: the axial derivative on the chart. -/
noncomputable def Da (FF : Pt → ℝ) (x : Pt) : ℝ := √x.2.2 * pd 1 FF x

theorem continuous_cylRad : Continuous cylRad := by
  unfold cylRad; fun_prop

theorem isOpen_offAx : IsOpen OffAx := isOpen_ne_fun (continuous_cylRad.comp continuous_snd) continuous_const

theorem cylRad_pos {y : E3} (hy : cylRad y ≠ 0) : 0 < cylRad y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)

theorem cylRad_sq (y : E3) : cylRad y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)

theorem contDiffAt_cylRad {y : E3} (hy : cylRad y ≠ 0) : ContDiffAt ℝ ∞ cylRad y := by
  have h0 : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
    rw [← cylRad_sq]; exact pow_ne_zero 2 hy
  unfold cylRad
  refine ContDiffAt.sqrt ?_ h0
  exact (((contDiff_coord3 0).pow 2).add ((contDiff_coord3 1).pow 2)).contDiffAt

theorem chU_age {ep : ℝ} (he : 0 < ep) {p : ℝ × E3} (hp : p ∈ OffAx) : chU ep p ∈ ages := by
  have := cylRad_pos hp
  change 0 < ((ep * cylRad p.2) ^ 2)⁻¹
  positivity

theorem sqrt_chU {ep : ℝ} (he : 0 < ep) {p : ℝ × E3} (hp : p ∈ OffAx) :
    √(chU ep p).2.2 = (ep * cylRad p.2)⁻¹ := by
  have := cylRad_pos hp
  change √((ep * cylRad p.2) ^ 2)⁻¹ = _
  rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]

theorem contDiffAt_chU {ep : ℝ} (he : 0 < ep) {p : ℝ × E3} (hp : p ∈ OffAx) : ContDiffAt ℝ ∞ (chU ep) p := by
  have h0 := cylRad_pos hp
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => ep * cylRad p.2) p :=
    contDiffAt_const.mul ((contDiffAt_cylRad hp).comp p contDiffAt_snd)
  have h2 : ep * cylRad p.2 ≠ 0 := by positivity
  refine ContDiffAt.prodMk (((h1.log h2).div_const _).add (contDiffAt_fst.div_const _)) (ContDiffAt.prodMk ?_ ?_)
  · exact (((contDiff_coord3 2).comp contDiff_snd).contDiffAt).div h1 h2
  · exact (h1.pow 2).inv (pow_ne_zero 2 h2)

theorem contDiffAt_er (i : Fin 3) {p : ℝ × E3} (hp : p ∈ OffAx) : ContDiffAt ℝ ∞ (er i) p :=
  (((contDiff_coord3 i).comp contDiff_snd).contDiffAt).div ((contDiffAt_cylRad hp).comp p contDiffAt_snd) hp

theorem contDiffAt_pul {ep : ℝ} (he : 0 < ep) {FF : Pt → ℝ} (hF : Sm FF) {p : ℝ × E3} (hp : p ∈ OffAx) :
    ContDiffAt ℝ ∞ (pul ep FF) p :=
  (hF.contDiffAt (isOpen_ages.mem_nhds (chU_age he hp))).comp p (contDiffAt_chU he hp)

/-- A periodic function does not see the reduction of `q`. -/
theorem pul_eq {nu ep : ℝ} {FF : Pt → ℝ} (hF : ∀ x ∈ ages, FF (x.1 + cell nu, x.2) = FF x) (hn : 0 < nu)
    (he : 0 < ep) {p : ℝ × E3} (hp : p ∈ OffAx) : FF (chartOf nu ep p.1 p.2) = pul ep FF p := by
  have hc := cell_pos hn
  have key : ∀ (n : ℤ) (x : Pt), x ∈ ages → FF (x.1 + n * cell nu, x.2) = FF x := by
    intro n x hx
    have hper : Function.Periodic (fun q => FF (q, x.2)) (cell nu) := fun q => hF (q, x.2) hx
    exact hper.int_mul n x.1
  have h1 := chU_age he hp
  have h2 : chartOf nu ep p.1 p.2 = ((chU ep p).1 + ((-⌊(chU ep p).1 / cell nu⌋ : ℤ) : ℝ) * cell nu, (chU ep p).2) := by
    refine Prod.ext ?_ rfl
    simp only [chartOf, chU, wrap, Int.fract]
    push_cast
    field_simp
    ring
  rw [h2, key _ _ h1]; rfl

/-! ### First derivatives -/

theorem fderiv_pt (FF : Pt → ℝ) (x : Pt) (a b c : ℝ) :
    fderiv ℝ FF x (a, b, c) = a * pd 0 FF x + b * pd 1 FF x + c * pd 2 FF x := by
  have : ((a, b, c) : Pt) = a • dir 0 + b • dir 1 + c • dir 2 := by
    simp [dir]
  rw [this, map_add, map_add, map_smul, map_smul, map_smul]; rfl

theorem dX_of_line {GG : ℝ × E3 → ℝ} {p : ℝ × E3} (hd : DifferentiableAt ℝ GG p) {k : Fin 3} {w : ℝ}
    (h : HasDerivAt (fun t : ℝ => GG (p.1, p.2 + t • ue k)) w 0) : dX k GG p = w := by
  have h1 : HasDerivAt (fun t : ℝ => ((p.1, p.2 + t • ue k) : ℝ × E3)) (0, ue k) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ue k)).const_add p.2
  have h2 : HasFDerivAt GG (fderiv ℝ GG p) ((p.1, p.2 + (0 : ℝ) • ue k) : ℝ × E3) := by
    simpa using hd.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

theorem dT_of_line {GG : ℝ × E3 → ℝ} {p : ℝ × E3} (hd : DifferentiableAt ℝ GG p) {w : ℝ}
    (h : HasDerivAt (fun t : ℝ => GG (p.1 + t, p.2)) w 0) : dT GG p = w := by
  have h1 : HasDerivAt (fun t : ℝ => ((p.1 + t, p.2) : ℝ × E3)) (1, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
  have h2 : HasFDerivAt GG (fderiv ℝ GG p) ((p.1 + (0 : ℝ), p.2) : ℝ × E3) := by
    simpa using hd.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

/-- The horizontal directions. -/
def hz (k : Fin 2) : Fin 3 := Fin.castSucc k

theorem line_cyl {y : E3} (hy : cylRad y ≠ 0) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => cylRad (y + t • ue (hz k))) (y (hz k) / cylRad y) 0 := by
  have h0 : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by rw [← cylRad_sq]; exact pow_ne_zero 2 hy
  have hl : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (y + t • ue (hz k)) i) (ue (hz k) i) 0 := fun i => by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (ue (hz k) i)).const_add (y i)
    simpa using this
  have h1 := ((hl 0).pow 2).add ((hl 1).pow 2)
  have h2 := h1.sqrt (by simpa using h0)
  refine h2.congr_deriv ?_
  have h3 : √(y 0 ^ 2 + y 1 ^ 2) = cylRad y := rfl
  have h4 := cylRad_pos hy
  fin_cases k <;> simp [ue, hz, h3] <;> field_simp

theorem line_cyl_ax (y : E3) (t : ℝ) : cylRad (y + t • ue 2) = cylRad y := by
  simp [cylRad, ue]

section
variable {ep : ℝ} {FF : Pt → ℝ} {p : ℝ × E3}

theorem dX_pul (he : 0 < ep) (hF : Sm FF) (hp : p ∈ OffAx) (k : Fin 2) :
    dX (hz k) (pul ep FF) p = er (hz k) p * pul ep (Dr ep FF) p := by
  have h0 := cylRad_pos hp
  refine dX_of_line ((contDiffAt_pul he hF hp).differentiableAt (by simp)) ?_
  have hr := line_cyl hp k
  have e0 : cylRad (p.2 + (0 : ℝ) • ue (hz k)) = cylRad p.2 := by simp
  have hr1 := hr.const_mul ep
  have n1 : ep * cylRad (p.2 + (0 : ℝ) • ue (hz k)) ≠ 0 := by rw [e0]; positivity
  have hq := ((hr1.log n1).div_const ep).add_const (p.1 / (2 * ep))
  have hz2 : HasDerivAt (fun t : ℝ => (p.2 + t • ue (hz k)) 2) 0 0 := by
    have : (fun t : ℝ => (p.2 + t • ue (hz k)) 2) = fun _ => p.2 2 := by
      funext t; fin_cases k <;> simp [ue, hz]
    rw [this]; exact hasDerivAt_const _ _
  have he1 := hz2.div hr1 n1
  have hs := (hr1.pow 2).inv (pow_ne_zero 2 n1)
  have hc := hq.prodMk (he1.prodMk hs)
  have hF1 := (hF.diffAt (chU_age he hp)).hasFDerivAt
  have e1 : chU ep (p.1, p.2 + (0 : ℝ) • ue (hz k)) = chU ep p := by simp
  rw [← e1] at hF1
  have key := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF1 hc
  refine key.congr_deriv ?_
  rw [e1, fderiv_pt]
  have hs1 := sqrt_chU he hp
  simp only [pul, Dr, dil, hs1, er, e0, Pi.pow_apply]
  generalize pd 0 FF (chU ep p) = a0
  generalize pd 1 FF (chU ep p) = a1
  generalize pd 2 FF (chU ep p) = a2
  simp only [chU, e0, zero_smul, add_zero]
  field_simp
  ring

theorem dX_pul_ax (he : 0 < ep) (hF : Sm FF) (hp : p ∈ OffAx) : dX 2 (pul ep FF) p = pul ep (Da FF) p := by
  have h0 := cylRad_pos hp
  refine dX_of_line ((contDiffAt_pul he hF hp).differentiableAt (by simp)) ?_
  have hc : HasDerivAt (fun t : ℝ => chU ep (p.1, p.2 + t • ue 2)) (0, 1 / (ep * cylRad p.2), 0) 0 := by
    simp only [chU, line_cyl_ax]
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    refine HasDerivAt.div_const ?_ _
    simpa [ue] using (hasDerivAt_id (0 : ℝ)).const_add (p.2 2)
  have hF1 := (hF.diffAt (chU_age he hp)).hasFDerivAt
  have e1 : chU ep (p.1, p.2 + (0 : ℝ) • ue 2) = chU ep p := by simp
  rw [← e1] at hF1
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF1 hc).congr_deriv ?_
  rw [e1, fderiv_pt]
  simp only [pul, Da, sqrt_chU he hp]
  ring

theorem dT_pul (he : 0 < ep) (hF : Sm FF) (hp : p ∈ OffAx) :
    dT (pul ep FF) p = (2 * ep)⁻¹ * pul ep (pd 0 FF) p := by
  refine dT_of_line ((contDiffAt_pul he hF hp).differentiableAt (by simp)) ?_
  have hc : HasDerivAt (fun t : ℝ => chU ep (p.1 + t, p.2)) (1 / (2 * ep), 0, 0) 0 := by
    simp only [chU]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    refine HasDerivAt.const_add _ (HasDerivAt.div_const ?_ _)
    simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
  have hF1 := (hF.diffAt (chU_age he hp)).hasFDerivAt
  have e1 : chU ep (p.1 + (0 : ℝ), p.2) = chU ep p := by simp
  rw [← e1] at hF1
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF1 hc).congr_deriv ?_
  rw [e1, fderiv_pt]
  simp only [pul]
  ring

/-- Derivatives of the radial unit vector. -/
theorem dX_er (hp : p ∈ OffAx) (i k : Fin 2) :
    dX (hz k) (er (hz i)) p = ((if i = k then 1 else 0) - er (hz i) p * er (hz k) p) / cylRad p.2 := by
  have h0 := cylRad_pos hp
  refine dX_of_line ((contDiffAt_er _ hp).differentiableAt (by simp)) ?_
  have hl : HasDerivAt (fun t : ℝ => (p.2 + t • ue (hz k)) (hz i)) (if i = k then 1 else 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (ue (hz k) (hz i))).const_add (p.2 (hz i))
    refine HasDerivAt.congr_deriv (by simpa using this) ?_
    fin_cases i <;> fin_cases k <;> simp [ue, hz]
  have h2 := hl.div (line_cyl hp k) (by simpa using h0.ne')
  refine h2.congr_deriv ?_
  simp only [er, zero_smul, add_zero]
  field_simp

theorem dX_er_ax (hp : p ∈ OffAx) (i : Fin 2) : dX 2 (er (hz i)) p = 0 := by
  refine dX_of_line ((contDiffAt_er _ hp).differentiableAt (by simp)) ?_
  have : (fun t : ℝ => er (hz i) (p.1, p.2 + t • ue 2)) = fun _ => er (hz i) p := by
    funext t
    simp only [er, line_cyl_ax]
    congr 1
    fin_cases i <;> simp [ue, hz]
  rw [this]; exact hasDerivAt_const _ _

theorem dT_er (hp : p ∈ OffAx) (i : Fin 3) : dT (er i) p = 0 := by
  refine dT_of_line ((contDiffAt_er _ hp).differentiableAt (by simp)) ?_
  exact hasDerivAt_const (0 : ℝ) (er i p)

theorem sum_er_sq (hp : p ∈ OffAx) : er (hz 0) p ^ 2 + er (hz 1) p ^ 2 = 1 := by
  have h0 := cylRad_pos hp
  have h1 := cylRad_sq p.2
  have e0 : er (hz 0) p = p.2 0 / cylRad p.2 := rfl
  have e1 : er (hz 1) p = p.2 1 / cylRad p.2 := rfl
  rw [e0, e1]
  field_simp
  linarith

end

end NoFeller.Ray
