-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.InletLift

@[expose] public section

/-!
# The row equation as a pointwise equation in the chart
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Everything that is known at one viscosity, uniformly for `0 < ε ≤ ε₀`. -/
structure FixNu {D : Train} {E : FreeResponse} {Y : TrainPressure D} (Z : FlatInverse D E) (W : RawLift D Y)
    (m nu e0 K : ℝ) (zz : ℝ → Src nu × V2) (C0 Ki Kd Cs Cr Cv : ℝ) : Prop where
  hm : 0 < m
  hn : 0 < nu
  hn1 : nu ≤ 1
  hR : nu < W.νR
  he0 : 0 < e0
  heh : e0 ≤ 1 / 2
  hper : 2 * e0 * cell nu ≤ 1
  hK : 0 ≤ K
  sq : SqC C0
  okI : InOk nu (Z.inlet m nu) Ki
  hKd : 0 ≤ Kd
  hCs : 0 ≤ Cs
  okT : ∀ e, e ∈ Eok nu → RespOk (E.T nu e) Kd (Cs * e ^ (-(8 / 11) : ℝ))
  adv : ∃ A : ℝ, ∀ e, 0 ≤ e → e ≤ 1 → (∀ j, Coef (diag fun x => √x.2.2 * vel e (D.ψ nu) j x) A) ∧
    Coef (fun i j x => x.2.2 * ![radial e (vel e (D.ψ nu) i) x, pd 1 (vel e (D.ψ nu) i) x] j) A
  rawm : ∀ e, MemLp (pr (rawSource nu e (D.ψ nu) (Y.p nu))) pX (chartMeasure nu)
  inm : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l, MemLp (pr (inletSource nu e (D.ψ nu) (Z.inlet m nu l))) pX (chartMeasure nu)
  rawb : ∀ e, 0 < e → e ≤ 1 / 2 → ∀ t y, ‖W.raw nu e t y‖ ≤ Cr
  veld : ∀ e, 0 ≤ e → e ≤ 1 → ∀ i, ∀ x ∈ ages, |vel e (D.ψ nu) i x| ≤ Cv ∧ |x.2.1 * vel e (D.ψ nu) i x| ≤ Cv
  ind : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l i, ∀ x ∈ ages, |vel e (Z.inlet m nu l) i x| ≤ Cv ∧ |x.2.1 * vel e (Z.inlet m nu l) i x| ≤ Cv
  fam : ∀ e ∈ Ioc 0 e0, ‖zz e‖ ≤ K * e ∧ row nu e (D.ψ nu) (Z.inlet m nu) (E.T nu e) (zz e) = Gsrc Z Y m nu e (zz e)
  cont : ∀ e ∈ Ioc 0 e0, Tendsto zz (𝓝[Ioc 0 e0] e) (𝓝 (zz e))
  ring : ∀ e, 0 ≤ e → e ≤ 1 → ∀ i, ∀ x ∈ ages, √x.2.2 * |vel e (D.ψ nu) i x| ≤ Cv * (√x.2.2 * (1 + x.2.2)⁻¹ + e)
  small : ∃ Ct, (∀ l, ∀ x ∈ ages, |Z.inlet m nu l x| ≤ Ct) ∧ 4 * K * e0 * Ct ≤ 1 / 2

/-- The smooth part of the velocity in the chart. -/
noncomputable def vSm {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (m nu e : ℝ) (al : V2) (i : Fin 2) (x : Pt) : ℝ :=
  vel e (D.ψ nu) i x + ∑ l, al l * vel e (Z.inlet m nu l) i x

section
variable {D : Train} {E : FreeResponse} {Z : FlatInverse D E}

theorem lin_pd {f0 : Pt → ℝ} {f1 : Fin 2 → Pt → ℝ} (h0 : Sm f0) (h1 : ∀ l, Sm (f1 l)) (al : V2) (j : Fin 3) {x : Pt} (hx : x ∈ ages) :
    pd j (fun y => f0 y + ∑ l, al l * f1 l y) x = pd j f0 x + ∑ l, al l * pd j (f1 l) x := by
  have hs : ∀ l, Sm fun y => al l * f1 l y := fun l => (contDiffOn_const (c := al l)).mul (h1 l)
  rw [pd_add h0 (ContDiffOn.sum fun l _ => hs l) j hx, pd_sum _ hs j hx]
  congr 1
  exact Finset.sum_congr rfl fun l _ => pd_const_mul (h1 l) _ j hx

theorem lin_dil {f0 : Pt → ℝ} {f1 : Fin 2 → Pt → ℝ} (h0 : Sm f0) (h1 : ∀ l, Sm (f1 l)) (al : V2) {x : Pt} (hx : x ∈ ages) :
    dil (fun y => f0 y + ∑ l, al l * f1 l y) x = dil f0 x + ∑ l, al l * dil (f1 l) x := by
  rw [dil, lin_pd h0 h1 al 1 hx, lin_pd h0 h1 al 2 hx]
  simp only [dil, Fin.sum_univ_two]; ring

theorem lin_radial {f0 : Pt → ℝ} {f1 : Fin 2 → Pt → ℝ} (h0 : Sm f0) (h1 : ∀ l, Sm (f1 l)) (al : V2) (e : ℝ) {x : Pt} (hx : x ∈ ages) :
    radial e (fun y => f0 y + ∑ l, al l * f1 l y) x = radial e f0 x + ∑ l, al l * radial e (f1 l) x := by
  rw [radial, lin_pd h0 h1 al 0 hx, lin_dil h0 h1 al hx]
  simp only [radial, Fin.sum_univ_two]; ring

theorem radial_congr {f g : Pt → ℝ} (h : ∀ x ∈ ages, f x = g x) (e : ℝ) : ∀ x ∈ ages, radial e f x = radial e g x := by
  intro x hx
  simp only [radial, dil, pd_congr h _ x hx, h x hx]

theorem lin_heat {f0 : Fin 2 → Pt → ℝ} {f1 : Fin 2 → Fin 2 → Pt → ℝ} (h0 : ∀ i, Sm (f0 i)) (h1 : ∀ l i, Sm (f1 l i)) (al : V2)
    (nu e : ℝ) (i : Fin 2) {x : Pt} (hx : x ∈ ages) :
    chartHeat nu e (fun i y => f0 i y + ∑ l, al l * f1 l i y) i x = chartHeat nu e f0 i x + ∑ l, al l * chartHeat nu e (f1 l) i x := by
  have hs : ∀ i, Sm fun y => f0 i y + ∑ l, al l * f1 l i y := fun i =>
    (h0 i).add (ContDiffOn.sum fun l _ => (contDiffOn_const (c := al l)).mul (h1 l i))
  rw [chartHeat_eq nu e hs i hx, chartHeat_eq nu e h0 i hx]
  simp only [chartHeat_eq nu e (h1 _) i hx]
  have r1 : radial e (radial e fun y => f0 i y + ∑ l, al l * f1 l i y) x
      = radial e (radial e (f0 i)) x + ∑ l, al l * radial e (radial e (f1 l i)) x := by
    rw [radial_congr (fun y hy => lin_radial (h0 i) (fun l => h1 l i) al e hy) e x hx]
    exact lin_radial ((h0 i).radial e) (fun l => (h1 l i).radial e) al e hx
  have r2 : pd 1 (pd 1 fun y => f0 i y + ∑ l, al l * f1 l i y) x
      = pd 1 (pd 1 (f0 i)) x + ∑ l, al l * pd 1 (pd 1 (f1 l i)) x := by
    rw [pd_congr (fun y hy => lin_pd (h0 i) (fun l => h1 l i) al 1 hy) 1 x hx]
    exact lin_pd ((h0 i).pd 1) (fun l => (h1 l i).pd 1) al 1 hx
  rw [r1, r2, lin_pd (h0 i) (fun l => h1 l i) al 2 hx]
  simp only [Fin.sum_univ_two]
  split_ifs <;> ring

end

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} {Z : FlatInverse D E} {W : RawLift D Y}
  {m nu e0 K C0 Ki Kd Cs Cr Cv : ℝ} {zz : ℝ → Src nu × V2}

theorem FixNu.eok (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) : e ∈ Eok nu := by
  have hc := cell_pos h.hn
  exact ⟨he.1, (by gcongr; exact he.2 : 2 * e * cell nu ≤ 2 * e0 * cell nu).trans h.hper⟩

theorem FixNu.e1 (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) : e ≤ 1 :=
  he.2.trans (h.heh.trans (by norm_num))

theorem FixNu.smP (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) : Sm (D.ψ nu) :=
  D.ψ_smooth nu h.hn (h.hR.trans_le W.νR_le)

theorem FixNu.perP (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) : ∀ x ∈ ages, D.ψ nu (x.1 + cell nu, x.2) = D.ψ nu x :=
  D.ψ_periodic nu h.hn (h.hR.trans_le W.νR_le)

/-- **The row equation at a point of the chart.** -/
theorem FixNu.row_ae (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ x ∂chartMeasure nu, ∀ i, (zz e).1 x i = -(x.2.2 * chartHeat nu e (vSm Z m nu e (zz e).2) i x
      + x.2.2 * ((vSm Z m nu e (zz e).2 0 x + (E.T nu e).val (zz e).1 x 0)
          * (radial e (vSm Z m nu e (zz e).2 i) x + (E.T nu e).rad (zz e).1 x i / √x.2.2)
        + (vSm Z m nu e (zz e).2 1 x + (E.T nu e).val (zz e).1 x 1)
          * (pd 1 (vSm Z m nu e (zz e).2 i) x + (E.T nu e).ax (zz e).1 x i / √x.2.2))
      + x.2.2 * ![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] i) := by
  obtain ⟨A, hA⟩ := h.adv
  have e0' : 0 ≤ e := he.1.le
  have e1' := h.e1 he
  obtain ⟨A1, A2⟩ := hA e e0' e1'
  set ps := D.ψ nu
  set ph := Z.inlet m nu
  set f := (zz e).1
  set al := (zz e).2
  set T := E.T nu e
  have req := (h.fam e he).2
  -- the parts of the row
  have b1 := mulOp_coeFn ((A1 0).memLp nu) (T.rad f)
  have b2 := mulOp_coeFn ((A1 1).memLp nu) (T.ax f)
  have b3 := mulOp_coeFn (A2.memLp nu) (T.val f)
  have sp : (0 : ℝ) ≤ Cs * e ^ (-(8 / 11) : ℝ) := mul_nonneg h.hCs (Real.rpow_nonneg e0' _)
  have b4 := QQ_coe h.sq h.hn h.okI (h.okT e (h.eok he)) sp e0' e1' (zz e)
  have b5 := srcOf_coe (h.rawm e)
  have b6 : ∀ᵐ x ∂chartMeasure nu, ∀ l i, srcOf nu (inletSource nu e ps (ph l)) x i = inletSource nu e ps (ph l) i x :=
    ae_all_iff.2 fun l => srcOf_coe (h.inm e e0' e1' l)
  set M0 := mulOp nu (matOf (diag fun x => √x.2.2 * vel e ps 0 x)) (T.rad f)
  set M1 := mulOp nu (matOf (diag fun x => √x.2.2 * vel e ps 1 x)) (T.ax f)
  set M2 := mulOp nu (matOf fun i j x => x.2.2 * ![radial e (vel e ps i) x, pd 1 (vel e ps i) x] j) (T.val f)
  have rw1 : row nu e ps ph T (zz e) = (f + ((M0 + M1) + M2)) + ∑ l, al l • srcOf nu (inletSource nu e ps (ph l)) := by
    have : inletCol nu e ps ph al = ∑ l, al l • srcOf nu (inletSource nu e ps (ph l)) := by
      simp [inletCol, ContinuousLinearMap.sum_apply]
    rw [← this]; rfl
  rw [rw1] at req
  have c1 := Lp.coeFn_add (f + ((M0 + M1) + M2)) (∑ l, al l • srcOf nu (inletSource nu e ps (ph l)))
  have c2 := Lp.coeFn_add f ((M0 + M1) + M2)
  have c3 := Lp.coeFn_add (M0 + M1) M2
  have c4 := Lp.coeFn_add M0 M1
  have c5 := Lp.coeFn_finsetSum Finset.univ fun l => al l • srcOf nu (inletSource nu e ps (ph l))
  have c6 : ∀ᵐ x ∂chartMeasure nu, ∀ l, (al l • srcOf nu (inletSource nu e ps (ph l)) : Src nu) x
      = al l • srcOf nu (inletSource nu e ps (ph l)) x := ae_all_iff.2 fun l => Lp.coeFn_smul _ _
  have c7 := Lp.coeFn_neg (Rraw Y nu e + QQ e ph T (zz e) (zz e))
  have c8 := Lp.coeFn_add (Rraw Y nu e) (QQ e ph T (zz e) (zz e))
  have req2 : ∀ᵐ x ∂chartMeasure nu, ((f + ((M0 + M1) + M2)) + ∑ l, al l • srcOf nu (inletSource nu e ps (ph l)) : Src nu) x
      = (-(Rraw Y nu e + QQ e ph T (zz e) (zz e)) : Src nu) x := Eventually.of_forall fun x => by rw [req]; rfl
  have sV : ∀ i, Sm (vel e ps i) := fun i => (pf_vel h.smP i).sm e
  have sE : ∀ l i, Sm (vel e (ph l) i) := fun l i => (pf_vel (h.okI.sm l) i).sm e
  filter_upwards [b1, b2, b3, b4, b5, b6, c1, c2, c3, c4, c5, c6, c7, c8, req2, ae_ages nu] with
    x d1 d2 d3 d4 d5 d6 g1 g2 g3 g4 g5 g6 g7 g8 rq hx i
  have hs : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  have hh := sq_rt hx
  rw [g1, Pi.add_apply, g2, Pi.add_apply, g3, Pi.add_apply, g4, Pi.add_apply, g5, Finset.sum_apply, g7, Pi.neg_apply, g8,
    Pi.add_apply, d1, d2, d3] at rq
  have q1 := congrArg (fun v : V2 => v i) rq
  simp only [PiLp.add_apply, PiLp.neg_apply, g6, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, d6, matOf_apply] at q1
  have q2 : Rraw Y nu e x i = rawSource nu e ps (Y.p nu) i x := d5 i
  have q3 : QQ e ph T (zz e) (zz e) x i = corrQuad e ph T (zz e) i x := d4 i
  rw [q2, q3] at q1
  have dg : ∀ (g : Pt → ℝ) (v : V2), diag g i 0 x * v 0 + diag g i 1 x * v 1 = g x * v i := by
    intro g v
    fin_cases i <;> simp [diag]
  rw [dg, dg] at q1
  -- the linear combinations
  have l1 := lin_heat sV sE al nu e i hx
  have l2 := lin_radial (sV i) (fun l => sE l i) al e hx
  have l3 := lin_pd (sV i) (fun l => sE l i) al 1 hx
  have v1 : chartHeat nu e (vSm Z m nu e al) i x = chartHeat nu e (vel e ps) i x + ∑ l, al l * chartHeat nu e (vel e (ph l)) i x := l1
  have v2 : radial e (vSm Z m nu e al i) x = radial e (vel e ps i) x + ∑ l, al l * radial e (vel e (ph l) i) x := l2
  have v3 : pd 1 (vSm Z m nu e al i) x = pd 1 (vel e ps i) x + ∑ l, al l * pd 1 (vel e (ph l) i) x := l3
  rw [v1, v2, v3]
  have n1 : ∀ l, inletSource nu e ps (ph l) i x = x.2.2 * (chartHeat nu e (vel e (ph l)) i x
      + (vel e ps 0 x * radial e (vel e (ph l) i) x + vel e ps 1 x * pd 1 (vel e (ph l) i) x
        + vel e (ph l) 0 x * radial e (vel e ps i) x + vel e (ph l) 1 x * pd 1 (vel e ps i) x)) := fun l => rfl
  simp only [n1, rawSource, corrQuad, corrVal, Fin.sum_univ_two] at q1
  have hph : Z.inlet m nu = ph := rfl
  have hps : D.ψ nu = ps := rfl
  have hal : (zz e).2 = al := rfl
  have hf : (zz e).1 = f := rfl
  simp only [vSm, Fin.sum_univ_two, hph, hps]
  have k0 : ∀ a : ℝ, √x.2.2 * a = x.2.2 * (a / √x.2.2) := fun a => by
    rw [mul_div_assoc', eq_div_iff hs.ne']; linear_combination a * hh
  have k1 := k0 (vel e ps 0 x * T.rad f x i)
  have k2 := k0 (vel e ps 1 x * T.ax f x i)
  have mc : ∀ j : Fin 2, ![radial e (vel e ps i) x, pd 1 (vel e ps i) x] j = ![radial e (vel e ps i) x, pd 1 (vel e ps i) x] j := fun _ => rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at q1
  have k3 : √x.2.2 * vel e ps 0 x * T.rad f x i = x.2.2 * (vel e ps 0 x * (T.rad f x i / √x.2.2)) := by
    rw [mul_assoc, k1]; ring
  have k4 : √x.2.2 * vel e ps 1 x * T.ax f x i = x.2.2 * (vel e ps 1 x * (T.ax f x i / √x.2.2)) := by
    rw [mul_assoc, k2]; ring
  rw [k3, k4] at q1
  linear_combination q1

end

end NoFeller.Ray
