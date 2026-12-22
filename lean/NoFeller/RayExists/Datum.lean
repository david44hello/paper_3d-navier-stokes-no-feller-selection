-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Ray
public import NoFeller.RayExists.DatumZoom
public import NoFeller.RayExists.DatumNonzero

@[expose] public section

/-!
# The datum of the exact background at one radius

The background is `U = V + w`. This file is about the smooth part `V`, written `smV Z W m nu e al`: the raw
field `W.raw nu e` plus the lifts of the two inlet velocities with the amplitudes `al` (the second component of
the correction `zz e` of `exists_family`). Off the axis `V` is the lift of the velocity of the stream
`D.ψ nu + ∑ l, al l * Z.inlet m nu l` (`smV_eq_lift`), and its components are the functions `Sf` of
`weak_eq` (`smV_apply`). The corrector `w` is not part of the statement.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- **The smooth part `V(τ, y)` of the background**: the raw field plus the lifts of the inlet velocities. -/
noncomputable def smV {D : Train} {E : FreeResponse} {Y : TrainPressure D} (Z : FlatInverse D E) (W : RawLift D Y)
    (m nu e : ℝ) (al : V2) (tau : ℝ) (y : E3) : E3 :=
  W.raw nu e tau y + ∑ l, al l • lift nu e (pr (vel e (Z.inlet m nu l))) tau y

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} (Z : FlatInverse D E) (W : RawLift D Y)

/-- The components of `V`, in terms of the smooth periodic functions `ilf` of `ilf_sp`. -/
theorem smV_apply (m nu e : ℝ) (al : V2) (tau : ℝ) (y : E3) (i : Fin 3) :
    smV Z W m nu e al tau y i = W.raw nu e tau y i + ∑ l, al l * ilf nu e (Z.inlet m nu l) i (tau, y) := by
  simp only [smV, ilf, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

/-- Off the axis `V` is the lift of the chart velocity of the train plus the inlets. -/
theorem smV_eq_lift {m nu e : ℝ} (hn : 0 < nu) (hnR : nu < W.νR) (he : 0 < e) (he2 : e ≤ 1 / 2) (al : V2) (tau : ℝ)
    {y : E3} (hy : cylRad y ≠ 0) : smV Z W m nu e al tau y
      = lift nu e (pr fun i x => vel e (D.ψ nu) i x + ∑ l, al l * vel e (Z.inlet m nu l) i x) tau y := by
  rw [smV, W.raw_eq nu e hn hnR he he2 tau y hy]
  ext i
  fin_cases i <;>
  simp [lift, pr, Fin.sum_univ_two] <;> ring

/-! ### The pieces -/

/-- The rate for a lifted pair, off the axis. -/
theorem Dat.lift_rate {nu e : ℝ} (hn : 0 < nu) (he : 0 < e) (he1 : e ≤ 1) {bb b0 : Fin 2 → Pt → ℝ}
    (hp : ∀ i, ∀ x ∈ ages, bb i (x.1 + cell nu, x.2) = bb i x) (h : ∀ j, Dat.RateC (bb j) (b0 j)) (h0 : Dat.NoAge b0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ tau y, cylRad y ≠ 0 → ‖lift nu e (pr bb) tau y - zoom (Dat.dtm e b0) tau y‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
  obtain ⟨C, c0, hC⟩ := Dat.lcp_rate he he1 h
  refine ⟨3 * C, by positivity, fun tau y hy => ?_⟩
  have ny : 0 < ‖y‖ := (cylRad_pos hy).trans_le (Dat.cylRad_le_norm y)
  refine (Dat.norm_le_three _).trans ?_
  have key : ∀ i : Fin 3, |(lift nu e (pr bb) tau y - zoom (Dat.dtm e b0) tau y) i| ≤ C * ‖y‖ ^ (-3 : ℝ) := fun i => by
    have h1 := hC (tau, y) hy i
    rw [PiLp.sub_apply, Dat.zoom_dtm he h0, lift_eq_lcp hn he hp (p := (tau, y)) hy i, Dat.rpow_neg_three,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h1
  calc _ ≤ ∑ _i : Fin 3, C * ‖y‖ ^ (-3 : ℝ) := Finset.sum_le_sum fun i _ => key i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Off the axis the datum of the raw lift has chart components `b0`. -/
theorem Dat.raw_datum {nu e : ℝ} (hn : 0 < nu) (hnR : nu < W.νR) (he : 0 < e) (he2 : e ≤ 1 / 2) {b0 : Fin 2 → Pt → ℝ} {C : ℝ}
    (h : ∀ tau y, cylRad y ≠ 0 → ‖W.raw nu e tau y - zoom (Dat.dtm e b0) tau y‖ ≤ C * ‖y‖ ^ (-3 : ℝ))
    {x : E3} (hx : cylRad x ≠ 0) : W.datum nu e x = Dat.dtm e b0 x := by
  refine tendsto_nhds_unique (W.datum_initial nu e hn hnR he he2 x hx) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ => C * t * ‖x‖ ^ (-3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => C * t * ‖x‖ ^ (-3 : ℝ)) (𝓝 0) (𝓝 (C * 0 * ‖x‖ ^ (-3 : ℝ))) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
    rw [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) < t := ht
  have hs : 0 < (√t)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 t0)
  refine Dat.phys_of_rate t0 (h _ _ ?_)
  rw [Dat.cylRad_smul hs.le]
  exact mul_ne_zero hs.ne' hx

theorem Dat.zoom_add (A B : E3 → E3) (tau : ℝ) (y : E3) :
    zoom (fun x => A x + B x) tau y = zoom A tau y + zoom B tau y := by simp only [zoom, smul_add]

/-- The bound `C / (1 + |y|)` from a bound, a rate and a homogeneous datum. -/
theorem Dat.size_of_rate {VV : ℝ → E3 → E3} {A : E3 → E3} {M C CA : ℝ} (hM : ∀ tau y, ‖VV tau y‖ ≤ M) (hC : 0 ≤ C)
    (hA : ∀ x, x ≠ 0 → ‖A x‖ ≤ CA * ‖x‖⁻¹) (h : ∀ tau y, y ≠ 0 → ‖VV tau y - zoom A tau y‖ ≤ C * ‖y‖ ^ (-3 : ℝ)) :
    ∃ K : ℝ, ∀ tau y, ‖VV tau y‖ ≤ K / (1 + ‖y‖) := by
  refine ⟨2 * M + 2 * (|CA| + C), fun tau y => ?_⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have n0 := norm_nonneg y
  rw [le_div_iff₀ (by positivity)]
  rcases le_total ‖y‖ 1 with h1 | h1
  · calc _ ≤ M * 2 := mul_le_mul (hM tau y) (by linarith) (by positivity) M0
      _ ≤ _ := by have := abs_nonneg CA; linarith
  · have ny : 0 < ‖y‖ := by linarith
    have hy : y ≠ 0 := norm_pos_iff.1 ny
    have hE := Real.exp_pos (tau / 2)
    have a1 : ‖zoom A tau y‖ ≤ |CA| * ‖y‖⁻¹ := by
      rw [zoom, norm_smul, Real.norm_of_nonneg hE.le]
      calc _ ≤ Real.exp (tau / 2) * (CA * ‖Real.exp (tau / 2) • y‖⁻¹) := by
            gcongr; exact hA _ (smul_ne_zero hE.ne' hy)
        _ = CA * ‖y‖⁻¹ := by rw [norm_smul, Real.norm_of_nonneg hE.le]; field_simp
        _ ≤ _ := by gcongr; exact le_abs_self CA
    have a2 : C * ‖y‖ ^ (-3 : ℝ) ≤ C * ‖y‖⁻¹ := by
      rw [Dat.rpow_neg_three]
      gcongr
      exact le_self_pow₀ h1 (by norm_num)
    have a3 : ‖VV tau y‖ ≤ (|CA| + C) * ‖y‖⁻¹ := by
      have e1 : VV tau y = (VV tau y - zoom A tau y) + zoom A tau y := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith [h tau y hy]
    calc _ ≤ (|CA| + C) * ‖y‖⁻¹ * (2 * ‖y‖) := by gcongr; linarith
      _ = 2 * (|CA| + C) := by field_simp
      _ ≤ _ := by linarith

/-- If the datum were zero, the inlets would cancel the train at age zero. -/
theorem Dat.ne_zero_of_rate {m nu e : ℝ} (hm : 0 < m) (hn : 0 < nu) (hnR : nu < W.νR) (he : 0 < e) (he2 : e ≤ 1 / 2)
    (hd : ∀ l, Dat.Dk (Dat.stm Z nu l) ∧ ∀ x : Pt, Dat.stm Z nu l (x.1 + cell nu, x.2) = Dat.stm Z nu l x) (al : V2)
    (hal : ∑ l, |al l| * |Z.stream nu l (0, 0)| < 2) {A : E3 → E3} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ tau y, y ≠ 0 → ‖smV Z W m nu e al tau y - zoom A tau y‖ ≤ C * ‖y‖ ^ (-3 : ℝ)) : ∃ x, x ≠ 0 ∧ A x ≠ 0 := by
  by_contra hA
  push Not at hA
  have hnT := hnR.trans_le W.νR_le
  have rg := fun l => Dat.inlet_reg Z (m := m) (hd l)
  have hper := D.ψ_periodic nu hn hnT
  refine Dat.no_cancel Z hm hn hnT (fun l => (hd l).1) al hal (C := C * e ^ 3) fun s et hs _ => ?_
  -- the point with chart coordinates `(0, et, s)`
  have r0 : 0 < √s := Real.sqrt_pos.2 hs
  set rr := (e * √s)⁻¹ with hrr
  have hr : 0 < rr := by positivity
  set y : E3 := WithLp.toLp 2 ![rr, 0, et * (e * rr)] with hy
  have hc : cylRad y = rr := by
    have : cylRad y = √(rr ^ 2) := by simp [cylRad, hy]
    rw [this, Real.sqrt_sq hr.le]
  have hoff : cylRad y ≠ 0 := by rw [hc]; exact hr.ne'
  have er1 : e * rr = (√s)⁻¹ := by rw [hrr]; field_simp
  have hch : chU e (Real.log s, y) = (0, et, s) := by
    simp only [chU, hc, er1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      rw [Real.log_inv, Real.log_sqrt hs.le]; field_simp; ring
    · simp only
      have : y 2 = et * (e * rr) := by simp [hy]
      rw [this, er1]; field_simp
    · simp only
      rw [inv_pow, inv_inv, Real.sq_sqrt hs.le]
  have ny : y ≠ 0 := fun h0 => hoff (by rw [h0]; simp [cylRad])
  have k1 := h (Real.log s) y ny
  have k2 : zoom A (Real.log s) y = 0 := by
    rw [zoom, hA _ (smul_ne_zero (Real.exp_pos _).ne' ny), smul_zero]
  rw [k2, sub_zero] at k1
  have k3 : smV Z W m nu e al (Real.log s) y 0
      = -(√s * (pd 1 (D.ψ nu) (0, et, s) + ∑ l, al l * pd 1 (Z.inlet m nu l) (0, et, s))) := by
    rw [smV_eq_lift Z W hn hnR he he2 al _ hoff]
    have pv : ∀ i, ∀ x ∈ ages, vel e (D.ψ nu) i (x.1 + cell nu, x.2) + ∑ l, al l * vel e (Z.inlet m nu l) i (x.1 + cell nu, x.2)
        = vel e (D.ψ nu) i x + ∑ l, al l * vel e (Z.inlet m nu l) i x := fun i x hx => by
      have u1 := vel_per (e := e) hper i x hx
      have u2 := fun l => vel_per (e := e) (rg l).2 i x hx
      simp only [u1, u2]
    rw [lift_eq_lcp hn he pv (p := (Real.log s, y)) hoff 0]
    have er0 : er 0 ((Real.log s, y) : ℝ × E3) = 1 := by
      have : y 0 = rr := by simp [hy]
      simp only [er, hc, this]; exact div_self hr.ne'
    simp only [lcp, Matrix.cons_val_zero, er0, pul, hch, rt, vel, Fin.sum_univ_two]
    ring
  have k4 : |smV Z W m nu e al (Real.log s) y 0| ≤ ‖smV Z W m nu e al (Real.log s) y‖ :=
    PiLp.norm_apply_le (smV Z W m nu e al (Real.log s) y) (0 : Fin 3)
  rw [k3, abs_neg, abs_mul, abs_of_pos r0] at k4
  have k5 : C * ‖y‖ ^ (-3 : ℝ) ≤ C * (e * √s) ^ 3 := by
    rw [Dat.rpow_neg_three, ← inv_pow]
    gcongr
    rw [show e * √s = rr⁻¹ by rw [hrr, inv_inv]]
    refine inv_anti₀ hr ?_
    rw [← hc]; exact Dat.cylRad_le_norm y
  have k6 := (k4.trans k1).trans k5
  have k7 : C * (e * √s) ^ 3 = √s * (C * e ^ 3 * s) := by
    have : √s * √s = s := Real.mul_self_sqrt hs.le
    calc _ = √s * (C * e ^ 3 * (√s * √s)) := by ring
      _ = _ := by rw [this]
  rw [k7] at k6
  exact le_of_mul_le_mul_left k6 r0

/-- **The datum at one radius** `R = 1/e` (the fields `A_smooth`, `A_bound`, `A_homogeneous`, `A_ne_zero` of
`BackgroundRay` with `c = cell nu`), for the amplitudes `al` of the inlets.

* `V = smV Z W m nu e al` is the raw field plus the inlet lifts, see `smV_apply` and `smV_eq_lift`.
* `|V(τ, y)| ≤ C / (1 + |y|)`.
* The physical field `t^{-1/2} V(log t, x/√t)` converges to `A` as `t → 0+`, uniformly on `|x| ≥ r` for every `r > 0`.
* The rate: `|V(τ, y) - e^{τ/2} A(e^{τ/2} y)| ≤ C |y|⁻³` for every `y ≠ 0`.

The amplitudes must be small only for `A ≠ 0`: the initial stream of the train is at most `-2` at the point `(0, 0)`, and the
inlets must not cancel it there. -/
theorem exists_datum {m : ℝ} (hm : 0 < m) : ∃ nd > 0, ∀ nu, 0 < nu → nu < nd → ∀ e R : ℝ, 0 < e → e ≤ 1 / 2 → e * R = 1 →
    ∀ al : V2, ∑ l, |al l| * |Z.stream nu l (0, 0)| < 2 → ∃ A : E3 → E3,
      ContDiffOn ℝ ∞ A {0}ᶜ ∧
      (∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ j A x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ)) ∧
      (∀ x, A (Real.exp (cell nu / R) • x) = Real.exp (-cell nu / R) • A x) ∧
      (∃ x, x ≠ 0 ∧ A x ≠ 0) ∧
      (∃ C, ∀ tau y, ‖smV Z W m nu e al tau y‖ ≤ C / (1 + ‖y‖)) ∧
      (∀ r > 0, TendstoUniformlyOn (fun (t : ℝ) x => (√t)⁻¹ • smV Z W m nu e al (Real.log t) ((√t)⁻¹ • x)) A (𝓝[>] 0)
        {x | r ≤ ‖x‖}) ∧
      ∃ C, ∀ tau y, y ≠ 0 → ‖smV Z W m nu e al tau y - zoom A tau y‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
  obtain ⟨n1, a1, h1⟩ := Dat.stm_ok Z
  obtain ⟨n2, a2, h2⟩ := Dat.inlet_rate Z hm
  obtain ⟨n3, a3, h3⟩ := Dat.inlet_size Z hm
  refine ⟨min W.νR (min n1 (min n2 n3)), by have := W.νR_pos; positivity, fun nu hn hnu e R he he2 heR al hal => ?_⟩
  simp only [lt_min_iff] at hnu
  obtain ⟨hnR, g1, g2, g3⟩ := hnu
  have hnT := hnR.trans_le W.νR_le
  have he1 : e ≤ 1 := by linarith
  have hd := h1 nu hn g1
  have rg := fun l => Dat.inlet_reg Z (m := m) (hd l)
  -- the train
  choose b0 hb0 using fun i => Dat.train_rate D hn hnT e i
  obtain ⟨C1, c1, r1⟩ := Dat.lift_rate (b0 := fun i x => b0 i (x.1, x.2.1)) hn he he1 (fun i => vel_per (D.ψ_periodic nu hn hnT) i) hb0
    fun _ _ _ => rfl
  replace r1 : ∀ tau y, cylRad y ≠ 0 → ‖W.raw nu e tau y - zoom (Dat.dtm e fun i x => b0 i (x.1, x.2.1)) tau y‖ ≤ C1 * ‖y‖ ^ (-3 : ℝ) :=
    fun tau y hy => by rw [W.raw_eq nu e hn hnR he he2 tau y hy]; exact r1 tau y hy
  -- the inlets
  set cc : Fin 2 → Pt → ℝ := fun i x => al 0 * vel e (Z.inlet m nu 0) i x + al 1 * vel e (Z.inlet m nu 1) i x with hcc
  set c0 : Fin 2 → Pt → ℝ := fun i x => al 0 * vel e (Dat.stm Z nu 0) i x + al 1 * vel e (Dat.stm Z nu 1) i x with hc0
  have kc0 : ∀ i, Dat.Dk (c0 i) := fun i => (((hd 0).1.vel e i).cmul (al 0)).add (((hd 1).1.vel e i).cmul (al 1))
  have nc0 : Dat.NoAge c0 := fun i x s => by
    simp only [hc0]
    rw [Dat.vel_noage (fun _ _ => rfl) e i x s, Dat.vel_noage (fun _ _ => rfl) e i x s]
  have pc0 : ∀ i, ∀ x : Pt, c0 i (x.1 + cell nu, x.2) = c0 i x := fun i x => by
    simp only [hc0]
    rw [Dat.vel_per_all (hd 0).2 e i x, Dat.vel_per_all (hd 1).2 e i x]
  obtain ⟨C2, c2, r2⟩ := Dat.lift_rate (bb := cc) (b0 := c0) hn he he1 (fun i x hx => by
      simp only [hcc]
      rw [vel_per (rg 0).2 i x hx, vel_per (rg 1).2 i x hx])
    (fun j => ((h2 nu hn g2 e he.le he1 0 j).cmul (al 0)).add ((h2 nu hn g2 e he.le he1 1 j).cmul (al 1))) nc0
  have lin : ∀ tau y, ∑ l, al l • lift nu e (pr (vel e (Z.inlet m nu l))) tau y = lift nu e (pr cc) tau y := fun tau y => by
    ext i
    fin_cases i <;> simp [lift, pr, hcc, Fin.sum_univ_two] <;> ring
  -- the datum
  set A : E3 → E3 := fun x => W.datum nu e x + Dat.dtm e c0 x with hA
  have sA : ContDiffOn ℝ ∞ A {0}ᶜ := (W.datum_smooth nu e hn hnR he he2).add (Dat.dtm_smooth he kc0)
  have bA : ∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ j A x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ) := fun j => by
    obtain ⟨C, hC⟩ := W.datum_bound nu e hn hnR he he2 j
    obtain ⟨C', c0', hC'⟩ := Dat.dtm_bound he kc0 j
    refine ⟨C + C', fun x hx => ?_⟩
    have ho : {(0 : E3)}ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
    have e1 : A = W.datum nu e + Dat.dtm e c0 := rfl
    have e2 : ‖x‖⁻¹ ^ (1 + j) = ‖x‖ ^ (-(1 + j) : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _), inv_pow, ← Real.rpow_natCast]; push_cast; rfl
    rw [e1, iteratedFDeriv_add_apply (((W.datum_smooth nu e hn hnR he he2).contDiffAt ho).of_le (by exact_mod_cast le_top))
      (((Dat.dtm_smooth he kc0).contDiffAt ho).of_le (by exact_mod_cast le_top)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x hx) (by rw [← e2]; exact hC' x hx))
  -- the rate
  have rate : ∀ tau y, y ≠ 0 → ‖smV Z W m nu e al tau y - zoom A tau y‖ ≤ (C1 + C2) * ‖y‖ ^ (-3 : ℝ) := by
    intro tau
    have hE := Real.exp_pos (tau / 2)
    refine Dat.rate_closure ?_ fun y hy => ?_
    · have q1 : Continuous fun y => W.raw nu e tau y :=
        (W.raw_smooth nu e hn hnR he he2).continuous.comp (continuous_const.prodMk continuous_id)
      have q2 : ∀ l, Continuous fun y => lift nu e (pr (vel e (Z.inlet m nu l))) tau y := fun l => by
        have q4 : Continuous fun y : E3 => (WithLp.toLp 2 fun i => ilf nu e (Z.inlet m nu l) i (tau, y) : E3) :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
            (ilf_sp hn he (rg l).2 (rg l).1 (div_pos (Z.Sig_pos m hm) hn) (inlet_old Z hm hn l) i).smooth.continuous.comp
              (continuous_const.prodMk continuous_id))
        exact q4.congr fun y => by ext i; rfl
      have q3 : Continuous fun y => smV Z W m nu e al tau y := q1.add (continuous_finset_sum _ fun l _ => (q2 l).const_smul (al l))
      have q5 : ContinuousOn (fun y => A (Real.exp (tau / 2) • y)) {0}ᶜ :=
        sA.continuousOn.comp (continuous_const_smul _).continuousOn fun y hy => smul_ne_zero hE.ne' hy
      have q6 : ContinuousOn (fun y => zoom A tau y) {0}ᶜ := q5.const_smul (Real.exp (tau / 2))
      exact q3.continuousOn.sub q6
    · have hy2 : cylRad (Real.exp (tau / 2) • y) ≠ 0 := by
        rw [Dat.cylRad_smul hE.le]; exact mul_ne_zero hE.ne' hy
      have e1 : zoom (W.datum nu e) tau y = zoom (Dat.dtm e fun i x => b0 i (x.1, x.2.1)) tau y := by
        rw [zoom, zoom, Dat.raw_datum W hn hnR he he2 r1 hy2]
      have e2 : smV Z W m nu e al tau y - zoom A tau y
          = (W.raw nu e tau y - zoom (Dat.dtm e fun i x => b0 i (x.1, x.2.1)) tau y) + (lift nu e (pr cc) tau y - zoom (Dat.dtm e c0) tau y) := by
        rw [smV, lin, hA, Dat.zoom_add, e1]; abel
      rw [e2, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (r1 tau y hy) (r2 tau y hy))
  refine ⟨A, sA, bA, fun x => ?_, ?_, ?_, fun r hr => Dat.uniform_of_rate rate hr, C1 + C2, rate⟩
  · -- homogeneity
    have hR : cell nu / R = e * cell nu := by
      have : R ≠ 0 := fun h0 => by rw [h0, mul_zero] at heR; exact zero_ne_one heR
      rw [div_eq_iff this]; linear_combination -(cell nu) * heR
    rw [neg_div, hR]
    simp only [hA]
    rw [W.datum_homogeneous nu e hn hnR he he2 x, Dat.dtm_homogeneous he nc0 pc0 x, smul_add]
  · exact Dat.ne_zero_of_rate Z W hm hn hnR he he2 hd al hal (by positivity) rate
  · -- the size
    obtain ⟨M1, hM1⟩ := W.raw_bounded_fixed nu hn hnR 0
    choose S hS using h3 nu hn g3 e he.le he1
    have hS2 : ∀ l tau y, ‖lift nu e (pr (vel e (Z.inlet m nu l))) tau y‖ ≤ |S l 0| + |S l 1| := fun l tau y => by
      refine lift_abs_le he (by positivity) (fun x hx => ?_) (tau, y)
      have v1 : ‖pr (vel e (Z.inlet m nu l)) x‖ ≤ |vel e (Z.inlet m nu l) 0 x| + |vel e (Z.inlet m nu l) 1 x| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        simp only [Real.norm_eq_abs, pr]
        nlinarith [mul_nonneg (abs_nonneg (vel e (Z.inlet m nu l) 0 x)) (abs_nonneg (vel e (Z.inlet m nu l) 1 x))]
      calc _ ≤ √x.2.2 * (|vel e (Z.inlet m nu l) 0 x| + |vel e (Z.inlet m nu l) 1 x|) := by gcongr
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add ((hS l 0 x hx).trans (le_abs_self _)) ((hS l 1 x hx).trans (le_abs_self _))
    obtain ⟨CA, hCA⟩ := bA 0
    refine Dat.size_of_rate (M := M1 + ∑ l, |al l| * (|S l 0| + |S l 1|)) (CA := CA) (C := C1 + C2) (fun tau y => ?_) (by positivity)
      (fun x hx => ?_) rate
    · refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
      · have := hM1 e he he2 tau y
        rwa [norm_iteratedFDeriv_zero] at this
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hS2 l tau y) (abs_nonneg _)
    · have := hCA x hx
      rw [norm_iteratedFDeriv_zero] at this
      simpa [Real.rpow_neg_one] using this

end

end NoFeller.Ray
