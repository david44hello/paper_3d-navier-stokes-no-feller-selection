-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.Phys
public import NoFeller.Flat.TrainBounds

@[expose] public section

/-!
# The residual identity off the axis

For a chart velocity `V` let `U = σ (V₀ u + V₁ e₃)` be its lift. Then
`∂_τ U - y·∇U/2 - U/2 - ν ΔU + U·∇U + ∇(s p)` is the lift of the raw source (BCL Proposition 5.1).
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

/-! ### Chart identities -/

theorem pd_comm {f : Pt → ℝ} (hf : Sm f) (i j : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt (isOpen_ages.mem_nhds hx)
  have hs : IsSymmSndFDerivAt ℝ f x := hc.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e : ∀ k l : Fin 3, pd k (pd l f) x = fderiv ℝ (fderiv ℝ f) x (dir k) (dir l) := by
    intro k l
    have h1 : pd l f = fun y => fderiv ℝ f y (dir l) := rfl
    rw [pd, h1, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]; exact hs _ _

theorem dil_pd_zero {f : Pt → ℝ} (hf : Sm f) {x : Pt} (hx : x ∈ ages) :
    pd 0 (dil f) x = dil (pd 0 f) x := by
  rw [pd_dil hf 0 hx, dil, pd_comm hf 0 1 hx, pd_comm hf 0 2 hx]
  simp

theorem sm_radial {f : Pt → ℝ} (hf : Sm f) (ε : ℝ) : Sm (radial ε f) :=
  (hf.pd 0).sub (contDiffOn_const.mul (hf.dil.add hf))

theorem radial_radial {f : Pt → ℝ} (hf : Sm f) (ε : ℝ) {x : Pt} (hx : x ∈ ages) :
    radial ε (radial ε f) x = pd 0 (pd 0 f) x - 2 * ε * (dil (pd 0 f) x + pd 0 f x)
      + ε ^ 2 * (dil (fun y => dil f y + f y) x + (dil f x + f x)) := by
  have hg : Sm fun y => dil f y + f y := hf.dil.add hf
  have e : ∀ j, pd j (radial ε f) x = pd j (pd 0 f) x + -ε * pd j (fun y => dil f y + f y) x := by
    intro j
    have e1 : ∀ y ∈ ages, radial ε f y = pd 0 f y + -ε * (dil f y + f y) := fun y _ => by
      rw [radial]; ring
    rw [pd_congr e1 j x hx, pd_add (hf.pd 0) (contDiffOn_const.mul hg) j hx,
      pd_const_mul hg (-ε) j hx]
  have e0 : pd 0 (fun y => dil f y + f y) x = dil (pd 0 f) x + pd 0 f x := by
    rw [pd_add hf.dil hf 0 hx, dil_pd_zero hf hx]
  rw [radial, dil, e 0, e 1, e 2, e0]
  rw [show dil (fun y => dil f y + f y) x = x.2.1 * pd 1 (fun y => dil f y + f y) x
    + 2 * x.2.2 * pd 2 (fun y => dil f y + f y) x from rfl]
  rw [show dil (pd 0 f) x = x.2.1 * pd 1 (pd 0 f) x + 2 * x.2.2 * pd 2 (pd 0 f) x from rfl, radial]
  ring

/-! ### The lift in Cartesian components -/

/-- The Cartesian component `i` of the lift of the pair `b`. -/
noncomputable def cart (ε : ℝ) (b : Fin 2 → Pt → ℝ) (i : Fin 3) (x : TY) : ℝ :=
  sg ε x * (un i x * b 0 (ch ε x) + (if i = 2 then 1 else 0) * b 1 (ch ε x))

theorem lift_cart {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) {b : Fin 2 → Pt → ℝ}
    (hb : ∀ i, PerA (cell ν) (b i)) (i : Fin 3) {x : TY} (hx : x ∈ off) :
    lift ν ε (fun z => WithLp.toLp 2 fun j => b j z) x.1 x.2 i = cart ε b i x := by
  have hc : cell ν ≠ 0 := (inv_pos.2 (by positivity)).ne'
  have h : ∀ j, b j (chartOf ν ε x.1 x.2) = b j (ch ε x) := fun j =>
    (hb j).wrap hc (ch_mem hε hx)
  simp only [lift, h, cart, sg, un, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [mul_comm]

variable {ε : ℝ} {b : Fin 2 → Pt → ℝ}

theorem smooth_lift (hε : 0 < ε) {f : Pt → ℝ} (hf : Sm f) :
    ContDiffOn ℝ ∞ (fun y => f (ch ε y)) off :=
  hf.comp (smooth_ch hε) fun _ hx => ch_mem hε hx

theorem smooth_cart (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (cart ε b i) off :=
  (smooth_sg hε).mul (((smooth_un i).mul (smooth_lift hε (hb 0))).add
    (contDiffOn_const.mul (smooth_lift hε (hb 1))))

theorem dd_lift' (hε : 0 < ε) {f : Pt → ℝ} (hf : Sm f) (j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (fun y => f (ch ε y)) x
      = sg ε x * un j x * (radial ε f (ch ε x) + ε * f (ch ε x))
      + (if j = 2 then 1 else 0) * (sg ε x * pd 1 f (ch ε x)) := by
  rw [dd_lift hε hf j hx, drad, radial]
  split_ifs <;> ring

/-- The first derivatives of a lift. -/
theorem dd_cart (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (cart ε b i) x = sg ε x ^ 2 * (
      un i x * un j x * (radial ε (b 0) (ch ε x) - ε * b 0 (ch ε x))
      + ε * (if i = j ∧ i ≠ 2 then 1 else 0) * b 0 (ch ε x)
      + (if j = 2 then 1 else 0) * un i x * pd 1 (b 0) (ch ε x)
      + (if i = 2 then 1 else 0) * un j x * radial ε (b 1) (ch ε x)
      + (if i = 2 then 1 else 0) * (if j = 2 then 1 else 0) * pd 1 (b 1) (ch ε x)) := by
  have h1 := line_dd (smooth_sg hε) hx (ey j)
  have h2 := line_dd (smooth_un i) hx (ey j)
  have h3 := line_dd (smooth_lift hε (hb 0)) hx (ey j)
  have h4 := line_dd (smooth_lift hε (hb 1)) hx (ey j)
  rw [dd_sg hε j hx] at h1
  rw [dd_un hε i j hx] at h2
  rw [dd_lift' hε (hb 0) j hx] at h3
  rw [dd_lift' hε (hb 1) j hx] at h4
  have h := h1.mul ((h2.mul h3).add (h4.const_mul (if i = 2 then (1 : ℝ) else 0)))
  refine (dd_eq (smooth_cart hε hb i) hx h).trans ?_
  simp only [zero_smul, add_zero, Pi.mul_apply, Pi.add_apply]
  ring

theorem dd_cart_time (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i : Fin 3) {x : TY} (hx : x ∈ off) :
    dd et (cart ε b i) x = (2 * ε)⁻¹ * cart ε (fun l => pd 0 (b l)) i x := by
  have h1 := line_dd (smooth_sg hε) hx et
  have h2 := line_dd (smooth_un i) hx et
  have h3 := line_dd (smooth_lift hε (hb 0)) hx et
  have h4 := line_dd (smooth_lift hε (hb 1)) hx et
  rw [dd_sg_time hε hx] at h1
  rw [dd_un_time i hx] at h2
  rw [dd_lift_time hε (hb 0) hx] at h3
  rw [dd_lift_time hε (hb 1) hx] at h4
  have h := h1.mul ((h2.mul h3).add (h4.const_mul (if i = 2 then (1 : ℝ) else 0)))
  refine (dd_eq (smooth_cart hε hb i) hx h).trans ?_
  simp only [zero_smul, add_zero, Pi.mul_apply, Pi.add_apply, cart]
  ring

/-- The pure second derivatives of a lift. -/
theorem dd_dd_cart (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i j : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey j) (dd (ey j) (cart ε b i)) x =
      -2 * ε * sg ε x * un j x * dd (ey j) (cart ε b i) x
      + sg ε x ^ 2 * (
        ε * sg ε x * ((if i = j ∧ i ≠ 2 then 1 else 0) - un i x * un j x) * un j x
            * (radial ε (b 0) (ch ε x) - ε * b 0 (ch ε x))
        + un i x * (ε * sg ε x * ((if j = j ∧ j ≠ 2 then 1 else 0) - un j x * un j x))
            * (radial ε (b 0) (ch ε x) - ε * b 0 (ch ε x))
        + un i x * un j x * (dd (ey j) (fun y => radial ε (b 0) (ch ε y)) x
            - ε * dd (ey j) (fun y => b 0 (ch ε y)) x)
        + ε * (if i = j ∧ i ≠ 2 then 1 else 0) * dd (ey j) (fun y => b 0 (ch ε y)) x
        + (if j = 2 then 1 else 0) * (ε * sg ε x * ((if i = j ∧ i ≠ 2 then 1 else 0)
            - un i x * un j x) * pd 1 (b 0) (ch ε x)
            + un i x * dd (ey j) (fun y => pd 1 (b 0) (ch ε y)) x)
        + (if i = 2 then 1 else 0) * (ε * sg ε x * ((if j = j ∧ j ≠ 2 then 1 else 0)
            - un j x * un j x) * radial ε (b 1) (ch ε x)
            + un j x * dd (ey j) (fun y => radial ε (b 1) (ch ε y)) x)
        + (if i = 2 then 1 else 0) * (if j = 2 then 1 else 0)
            * dd (ey j) (fun y => pd 1 (b 1) (ch ε y)) x) := by
  have h1 := line_dd (smooth_sg hε) hx (ey j)
  have h2 := line_dd (smooth_un i) hx (ey j)
  have h2' := line_dd (smooth_un j) hx (ey j)
  have h3 := line_dd (smooth_lift hε (hb 0)) hx (ey j)
  have h4 := line_dd (smooth_lift hε (sm_radial (hb 0) ε)) hx (ey j)
  have h5 := line_dd (smooth_lift hε ((hb 0).pd 1)) hx (ey j)
  have h6 := line_dd (smooth_lift hε (sm_radial (hb 1) ε)) hx (ey j)
  have h7 := line_dd (smooth_lift hε ((hb 1).pd 1)) hx (ey j)
  rw [dd_sg hε j hx] at h1
  rw [dd_un hε i j hx] at h2
  rw [dd_un hε j j hx] at h2'
  have e : EqOn (dd (ey j) (cart ε b i)) (fun x => sg ε x ^ 2 * (
      un i x * un j x * (radial ε (b 0) (ch ε x) - ε * b 0 (ch ε x))
      + ε * (if i = j ∧ i ≠ 2 then 1 else 0) * b 0 (ch ε x)
      + (if j = 2 then 1 else 0) * un i x * pd 1 (b 0) (ch ε x)
      + (if i = 2 then 1 else 0) * un j x * radial ε (b 1) (ch ε x)
      + (if i = 2 then 1 else 0) * (if j = 2 then 1 else 0) * pd 1 (b 1) (ch ε x))) off :=
    fun y hy => dd_cart hε hb i j hy
  have hs := (smooth_dd isOpen_off (smooth_cart hε hb i) (ey j)).congr fun y hy => (e hy).symm
  have h := (h1.pow 2).mul (((((h2.mul h2').mul (h4.sub (h3.const_mul ε))).add
    (h3.const_mul (ε * (if i = j ∧ i ≠ 2 then (1 : ℝ) else 0)))).add
    ((h2.const_mul (if j = 2 then (1 : ℝ) else 0)).mul h5)).add
    ((h2'.const_mul (if i = 2 then (1 : ℝ) else 0)).mul h6) |>.add
    (h7.const_mul ((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then 1 else 0))))
  rw [dd_congr isOpen_off e (ey j) hx, dd_eq hs hx h, e hx]
  simp only [zero_smul, add_zero, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  generalize (if i = j ∧ i ≠ 2 then (1 : ℝ) else 0) = d1
  generalize (if j = j ∧ j ≠ 2 then (1 : ℝ) else 0) = d2
  generalize (if i = 2 then (1 : ℝ) else 0) = d3
  generalize (if j = 2 then (1 : ℝ) else 0) = d4
  push_cast
  ring

/-- The Laplacian of a lift. -/
theorem lap_cart (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i : Fin 3) {x : TY} (hx : x ∈ off) :
    ∑ j, dd (ey j) (dd (ey j) (cart ε b i)) x = sg ε x ^ 3 * (
      un i x * (radial ε (radial ε (b 0)) (ch ε x) - ε ^ 2 * b 0 (ch ε x)
        + pd 1 (pd 1 (b 0)) (ch ε x))
      + (if i = 2 then 1 else 0) * (radial ε (radial ε (b 1)) (ch ε x)
        + pd 1 (pd 1 (b 1)) (ch ε x))) := by
  have hu := un_sq hx
  simp only [dd_dd_cart hε hb i _ hx, dd_cart hε hb i _ hx, dd_lift' hε (hb 0) _ hx,
    dd_lift' hε (sm_radial (hb 0) ε) _ hx, dd_lift' hε ((hb 0).pd 1) _ hx,
    dd_lift' hε (sm_radial (hb 1) ε) _ hx, dd_lift' hε ((hb 1).pd 1) _ hx, Fin.sum_univ_three,
    un_two]
  generalize sg ε x = σ
  have hu1 : un 1 x ^ 2 = 1 - un 0 x ^ 2 := by linarith
  fin_cases i
  · simp
    ring_nf
    simp only [hu1]
    ring
  · simp
    have hu0 : un 0 x ^ 2 = 1 - un 1 x ^ 2 := by linarith
    ring_nf
    simp only [hu0]
    ring
  · simp [un_two]
    ring_nf
    simp only [hu1]
    ring

/-- The transport term of a lift. -/
theorem adv_cart (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i : Fin 3) {x : TY} (hx : x ∈ off) :
    ∑ j, cart ε b j x * dd (ey j) (cart ε b i) x = sg ε x ^ 3 * (
      un i x * (b 0 (ch ε x) * radial ε (b 0) (ch ε x) + b 1 (ch ε x) * pd 1 (b 0) (ch ε x))
      + (if i = 2 then 1 else 0) * (b 0 (ch ε x) * radial ε (b 1) (ch ε x)
        + b 1 (ch ε x) * pd 1 (b 1) (ch ε x))) := by
  have hu := un_sq hx
  simp only [dd_cart hε hb i _ hx, cart, Fin.sum_univ_three, un_two]
  fin_cases i
  · simp
    linear_combination sg ε x ^ 3 * un 0 x * b 0 (ch ε x)
      * (radial ε (b 0) (ch ε x) - ε * b 0 (ch ε x)) * hu
  · simp
    linear_combination sg ε x ^ 3 * un 1 x * b 0 (ch ε x)
      * (radial ε (b 0) (ch ε x) - ε * b 0 (ch ε x)) * hu
  · simp [un_two]
    linear_combination sg ε x ^ 3 * b 0 (ch ε x) * radial ε (b 1) (ch ε x) * hu

theorem coord_un (hε : 0 < ε) {x : TY} (hx : x ∈ off) :
    x.2 0 = un 0 x / (ε * sg ε x) ∧ x.2 1 = un 1 x / (ε * sg ε x)
      ∧ x.2 2 = (ch ε x).2.1 / sg ε x := by
  have h := cylRad_pos hx
  refine ⟨?_, ?_, ?_⟩
  · simp [un, sg]; field_simp
  · simp [un, sg]; field_simp
  · rw [ch_eta]; field_simp [(sg_pos hε hx).ne']

/-- The time derivative with the scaling terms. -/
theorem time_cart (hε : 0 < ε) (hb : ∀ i, Sm (b i)) (i : Fin 3) {x : TY} (hx : x ∈ off) :
    dd et (cart ε b i) x - (∑ j, x.2 j * dd (ey j) (cart ε b i) x) / 2 - cart ε b i x / 2
      = sg ε x ^ 3 * (un i x * pd 2 (b 0) (ch ε x)
        + (if i = 2 then 1 else 0) * pd 2 (b 1) (ch ε x)) := by
  have hu := un_sq hx
  obtain ⟨c0, c1, c2⟩ := coord_un hε hx
  have hs := (sg_pos hε hx).ne'
  have ha := ch_age (ε := ε) x
  rw [dd_cart_time hε hb i hx]
  simp only [dd_cart hε hb i _ hx, cart, Fin.sum_univ_three, un_two, c0, c1, c2]
  have r : ∀ l, radial ε (b l) (ch ε x) = pd 0 (b l) (ch ε x) - ε * ((ch ε x).2.1 * pd 1 (b l) (ch ε x)
      + 2 * sg ε x ^ 2 * pd 2 (b l) (ch ε x) + b l (ch ε x)) := fun l => by
    rw [radial, dil, ha]
  fin_cases i
  · simp only [Fin.zero_eta, r]
    simp
    field_simp
    linear_combination -(un 0 x * (pd 0 (b 0) (ch ε x) - ε * (ch ε x).2.1 * pd 1 (b 0) (ch ε x)
      - 2 * ε * sg ε x ^ 2 * pd 2 (b 0) (ch ε x) - 2 * ε * b 0 (ch ε x))) * hu
  · simp only [Fin.mk_one, r]
    simp
    field_simp
    linear_combination -(un 1 x * (pd 0 (b 0) (ch ε x) - ε * (ch ε x).2.1 * pd 1 (b 0) (ch ε x)
      - 2 * ε * sg ε x ^ 2 * pd 2 (b 0) (ch ε x) - 2 * ε * b 0 (ch ε x))) * hu
  · simp only [Fin.reduceFinMk, r]
    simp [un_two]
    field_simp
    linear_combination -(pd 0 (b 1) (ch ε x) - ε * (ch ε x).2.1 * pd 1 (b 1) (ch ε x)
      - 2 * ε * sg ε x ^ 2 * pd 2 (b 1) (ch ε x) - ε * b 1 (ch ε x)) * hu

/-- The gradient of the lifted pressure `s p`. -/
theorem press_cart (hε : 0 < ε) {p : Pt → ℝ} (hp : Sm p) (i : Fin 3) {x : TY} (hx : x ∈ off) :
    dd (ey i) (fun x => sg ε x ^ 2 * p (ch ε x)) x = sg ε x ^ 3 * (
      un i x * (pd 0 p (ch ε x) - ε * (dil p (ch ε x) + 2 * p (ch ε x)))
      + (if i = 2 then 1 else 0) * pd 1 p (ch ε x)) := by
  have h1 := line_dd (smooth_sg hε) hx (ey i)
  have h3 := line_dd (smooth_lift hε hp) hx (ey i)
  rw [dd_sg hε i hx] at h1
  rw [dd_lift hε hp i hx] at h3
  refine (dd_eq (((smooth_sg hε).pow 2).mul (smooth_lift hε hp)) hx ((h1.pow 2).mul h3)).trans ?_
  simp only [zero_smul, add_zero, Pi.pow_apply, drad]
  split_ifs <;> · push_cast; ring

/-- The residual of the raw field is the lift of the raw source. -/
theorem residual_cart (hε : 0 < ε) (ν : ℝ) {ψ p : Pt → ℝ} (hψ : Sm ψ) (hp : Sm p) (i : Fin 3)
    {x : TY} (hx : x ∈ off) :
    cart ε (rawSource ν ε ψ p) i x
      = dd et (cart ε (vel ε ψ) i) x - (∑ j, x.2 j * dd (ey j) (cart ε (vel ε ψ) i) x) / 2
        - cart ε (vel ε ψ) i x / 2 - ν * ∑ j, dd (ey j) (dd (ey j) (cart ε (vel ε ψ) i)) x
        + ∑ j, cart ε (vel ε ψ) j x * dd (ey j) (cart ε (vel ε ψ) i) x
        + dd (ey i) (fun x => sg ε x ^ 2 * p (ch ε x)) x := by
  have hb : ∀ i, Sm (vel ε ψ i) := fun i => by
    fin_cases i
    · exact (hψ.pd 1).neg
    · exact (hψ.pd 0).add (contDiffOn_const.mul (hψ.sub hψ.dil))
  have ha := ch_mem hε hx
  rw [time_cart hε hb i hx, lap_cart hε hb i hx, adv_cart hε hb i hx, press_cart hε hp i hx,
    radial_radial (hb 0) ε ha, radial_radial (hb 1) ε ha]
  simp only [cart, rawSource, chartHeat, ch_age]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false]
  ring

end NoFeller.RawSob
