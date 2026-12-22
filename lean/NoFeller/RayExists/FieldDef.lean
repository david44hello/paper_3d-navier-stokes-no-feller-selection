-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.ChartRow

@[expose] public section

/-!
# The background field: smooth part and corrector
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The smooth part of the background: the raw field and the inlets. -/
noncomputable def Sfd {D : Train} {E : FreeResponse} {Y : TrainPressure D} (Z : FlatInverse D E) (W : RawLift D Y)
    (m nu e : ℝ) (al : V2) (i : Fin 3) (q : ℝ × E3) : ℝ :=
  W.raw nu e q.1 q.2 i + ∑ l, al l * ilf nu e (Z.inlet m nu l) i q

open Classical in
/-- A representative of a source with `√s |w| ≤ B` everywhere. -/
noncomputable def wrp (nu B : ℝ) (w : Src nu) (x : Pt) : V2 := if √x.2.2 * ‖w x‖ ≤ B then w x else 0

/-- The corrector. -/
noncomputable def Wfd (nu e B : ℝ) (w : Src nu) (i : Fin 3) (q : ℝ × E3) : ℝ := lift nu e (wrp nu B w) q.1 q.2 i

theorem wrp_meas (nu B : ℝ) (w : Src nu) : Measurable (wrp nu B w) := by
  classical
  have mw : Measurable w := (Lp.stronglyMeasurable w).measurable
  unfold wrp
  refine Measurable.ite ?_ mw measurable_const
  exact measurableSet_le ((by fun_prop : Measurable fun x : Pt => √x.2.2).mul mw.norm) measurable_const

theorem wrp_ae {nu B : ℝ} {w : Src nu} (h : ∀ᵐ x ∂chartMeasure nu, √x.2.2 * ‖w x‖ ≤ B) : wrp nu B w =ᵐ[chartMeasure nu] w := by
  filter_upwards [h] with x hx
  exact if_pos hx

theorem wrp_le {nu B : ℝ} (hB : 0 ≤ B) (w : Src nu) (x : Pt) : √x.2.2 * ‖wrp nu B w x‖ ≤ B := by
  unfold wrp
  split_ifs with h
  · exact h
  · rw [norm_zero, mul_zero]; exact hB

/-! ### Factors of the components -/

/-- The direction factor of a component. -/
noncomputable def fk (q : ℝ × E3) (j : Fin 3) : ℝ := ![er 0 q, er 1 q, 1] j

theorem lcp_fac (e : ℝ) (aa : Fin 2 → Pt → ℝ) (j : Fin 3) (q : ℝ × E3) :
    lcp e aa j q = fk q j * (√(chU e q).2.2 * aa (ci j) (chU e q)) := by
  fin_cases j <;> simp [lcp, fk, ci, pul, rt]

theorem lift_fac {nu e : ℝ} (he : 0 < e) (bb : Pt → V2) {q : ℝ × E3} (hq : q ∈ OffAx) (j : Fin 3) :
    lift nu e bb q.1 q.2 j = fk q j * (√(chU e q).2.2 * bb (chartOf nu e q.1 q.2) (ci j)) := by
  rw [sqrt_chU he hq]
  simp only [lift]
  fin_cases j <;> simp [fk, ci, er] <;> ring

theorem lcp_lin (e : ℝ) (f0 : Fin 2 → Pt → ℝ) (f1 : Fin 2 → Fin 2 → Pt → ℝ) (al : V2) (j : Fin 3) (q : ℝ × E3) :
    lcp e (fun i x => f0 i x + ∑ l, al l * f1 l i x) j q = lcp e f0 j q + ∑ l, al l * lcp e (f1 l) j q := by
  simp only [lcp_fac, Fin.sum_univ_two]; ring

/-! ### Periodic functions on the chart -/

/-- Periodic in `q` at positive ages. -/
def PerC (nu : ℝ) (F : Pt → ℝ) : Prop := ∀ x ∈ ages, F (x.1 + cell nu, x.2) = F x

section
variable {nu : ℝ} {F G : Pt → ℝ}

theorem PerC.pd (h : PerC nu F) (j : Fin 3) : PerC nu (pd j F) := fun x hx => pds_shift_ages h [j] x hx
theorem PerC.dil (h : PerC nu F) : PerC nu (dil F) := fun x hx => by
  have h1 := h.pd 1 x hx
  have h2 := h.pd 2 x hx
  rw [NoFeller.dil, NoFeller.dil, h1, h2]
theorem PerC.radial (h : PerC nu F) (e : ℝ) : PerC nu (radial e F) := fun x hx => by
  have h1 := h.pd 0 x hx
  have h2 := h.dil x hx
  rw [NoFeller.radial, NoFeller.radial, h1, h2, h x hx]
theorem PerC.at (h : PerC nu F) (hn : 0 < nu) {e : ℝ} (he : 0 < e) {q : ℝ × E3} (hq : q ∈ OffAx) :
    F (chartOf nu e q.1 q.2) = F (chU e q) := pul_eq h hn he hq

theorem PerC.heat {ee : Fin 2 → Pt → ℝ} (hs : ∀ i, Sm (ee i)) (h : ∀ i, PerC nu (ee i)) (e : ℝ) (i : Fin 2) :
    PerC nu (chartHeat nu e ee i) := fun x hx => by
  have hx' : ((x.1 + cell nu, x.2) : Pt) ∈ ages := hx
  have h1 := (h i).pd 2 x hx
  have h2 := (((h i).radial e).radial e) x hx
  have h3 := (((h i).pd 1).pd 1) x hx
  rw [chartHeat_eq nu e hs i hx', chartHeat_eq nu e hs i hx, h1, h2, h3, h i x hx]

end

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} {Z : FlatInverse D E} {W : RawLift D Y}
  {m nu e0 K C0 Ki Kd Cs Cr Cv : ℝ} {zz : ℝ → Src nu × V2}

theorem FixNu.S0 (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) : 0 < Z.Sig m / nu := div_pos (Z.Sig_pos m h.hm) h.hn

theorem FixNu.vSm_sm (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) (e : ℝ) (al : V2) (i : Fin 2) : Sm (vSm Z m nu e al i) :=
  ((pf_vel h.smP i).sm e).add (ContDiffOn.sum fun l _ => (contDiffOn_const (c := al l)).mul ((pf_vel (h.okI.sm l) i).sm e))

theorem FixNu.vSm_per (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) (e : ℝ) (al : V2) (i : Fin 2) : PerC nu (vSm Z m nu e al i) := by
  intro x hx
  have h1 := vel_per (e := e) h.perP i x hx
  have h2 := fun l => vel_per (e := e) (h.okI.per l) i x hx
  simp only [vSm, h1, h2]

theorem FixNu.ilfs (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (l : Fin 2) (i : Fin 3) :
    SP1 (period nu e) (ilf nu e (Z.inlet m nu l) i) :=
  ilf_sp h.hn he (h.okI.per l) (h.okI.sm l) h.S0 (inlet_old Z h.hm h.hn l) i

theorem raw_cmp_sp (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2) (i : Fin 3) :
    SP1 (period nu e) (fun q : ℝ × E3 => W.raw nu e q.1 q.2 i) :=
  ⟨contDiff_cmp3 (W.raw_smooth nu e h.hn h.hR he he2) i, fun p => by
    have := W.raw_periodic nu e h.hn h.hR he he2 p.1
    simp only [this]⟩

theorem FixNu.Sfd_sp (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2) (al : V2) (i : Fin 3) :
    SP1 (period nu e) (Sfd Z W m nu e al i) := by
  have h1 := raw_cmp_sp h he he2 i
  refine ⟨h1.smooth.add (ContDiff.sum fun l _ => contDiff_const.mul (h.ilfs he l i).smooth), fun p => ?_⟩
  have h2 := fun l => (h.ilfs he l i).periodic p
  have h3 := h1.periodic p
  simp only [Sfd, h2, h3]

/-- Off the axis the smooth part is the lift of `vSm`. -/
theorem FixNu.Sfd_lcp (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2) (al : V2) (i : Fin 3)
    {q : ℝ × E3} (hq : q ∈ OffAx) : Sfd Z W m nu e al i q = lcp e (vSm Z m nu e al) i q := by
  have h1 : W.raw nu e q.1 q.2 i = lcp e (vel e (D.ψ nu)) i q := by
    rw [W.raw_eq nu e h.hn h.hR he he2 q.1 q.2 hq]
    exact lift_eq_lcp h.hn he (fun i => vel_per h.perP i) hq i
  have h2 := fun l => ilf_eq (e := e) h.hn he (h.okI.per l) hq i
  have h3 : lcp e (vSm Z m nu e al) i q = lcp e (vel e (D.ψ nu)) i q + ∑ l, al l * lcp e (vel e (Z.inlet m nu l)) i q :=
    lcp_lin e (vel e (D.ψ nu)) (fun l => vel e (Z.inlet m nu l)) al i q
  rw [h3, Sfd, h1]
  simp only [h2]

theorem dX_lin3 {f0 : ℝ × E3 → ℝ} {f1 : Fin 2 → ℝ × E3 → ℝ} (h0 : ContDiff ℝ ∞ f0) (h1 : ∀ l, ContDiff ℝ ∞ (f1 l)) (al : V2)
    (k : Fin 3) (q : ℝ × E3) : dX k (fun q => f0 q + ∑ l, al l * f1 l q) q = dX k f0 q + ∑ l, al l * dX k (f1 l) q := by
  have hs : ∀ l, ContDiff ℝ ∞ fun q => al l * f1 l q := fun l => contDiff_const.mul (h1 l)
  have hm : ∀ l, dX k (fun q => al l * f1 l q) q = al l * dX k (f1 l) q := fun l => by
    rw [dX, fderiv_const_mul ((h1 l).differentiable (by simp) q)]; rfl
  simp only [Fin.sum_univ_two]
  rw [dX_addA h0.contDiffAt ((hs 0).add (hs 1)).contDiffAt, dX_addA (hs 0).contDiffAt (hs 1).contDiffAt, hm, hm]

theorem FixNu.Sfd_div (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2) (al : V2) (q : ℝ × E3) :
    ∑ k, dX k (Sfd Z W m nu e al k) q = 0 := by
  have h1 : ∑ k, dX k (fun q : ℝ × E3 => W.raw nu e q.1 q.2 k) q = 0 := by
    have := W.raw_div nu e h.hn h.hR he he2 q.1 q.2
    rw [bridge_div (W.raw_smooth nu e h.hn h.hR he he2)] at this
    exact this
  have h2 : ∀ l, ∑ k, dX k (ilf nu e (Z.inlet m nu l) k) q = 0 := fun l =>
    ilf_div h.hn he (h.okI.per l) (h.okI.sm l) h.S0 (inlet_old Z h.hm h.hn l) q
  have h3 : ∀ k, dX k (Sfd Z W m nu e al k) q = dX k (fun q : ℝ × E3 => W.raw nu e q.1 q.2 k) q
      + ∑ l, al l * dX k (ilf nu e (Z.inlet m nu l) k) q := fun k =>
    dX_lin3 (raw_cmp_sp h he he2 k).smooth (fun l => (h.ilfs he l k).smooth) al k q
  simp only [h3, Finset.sum_add_distrib, h1, zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h2, mul_zero, Finset.sum_const_zero]

theorem norm_pr_le (ee : Fin 2 → Pt → ℝ) (x : Pt) : ‖pr ee x‖ ≤ |ee 0 x| + |ee 1 x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [pr, Real.norm_eq_abs]
  nlinarith [abs_nonneg (ee 0 x), abs_nonneg (ee 1 x)]

theorem FixNu.ilf_bd (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (l : Fin 2) (i : Fin 3) (q : ℝ × E3) :
    |ilf nu e (Z.inlet m nu l) i q| ≤ 2 * Ki := by
  refine (PiLp.norm_apply_le (lift nu e (pr (vel e (Z.inlet m nu l))) q.1 q.2) i).trans ?_
  refine lift_abs_le he (by linarith [h.okI.nonneg]) (fun x hx => ?_) q
  have b0 := h.okI.vb e he.le he1 l 0 x hx
  have b1 := h.okI.vb e he.le he1 l 1 x hx
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at b0 b1
  refine (mul_le_mul_of_nonneg_left (norm_pr_le _ x) (Real.sqrt_nonneg _)).trans ?_
  linarith

theorem FixNu.Sfd_bd (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) (i : Fin 3) (q : ℝ × E3) :
    |Sfd Z W m nu e (zz e).2 i q| ≤ Cr + 4 * K * Ki := by
  have he1 := h.e1 he
  have h1 : |W.raw nu e q.1 q.2 i| ≤ Cr := (PiLp.norm_apply_le _ i).trans (h.rawb e he.1 (he.2.trans h.heh) q.1 q.2)
  have h2 : ∀ l, |(zz e).2 l * ilf nu e (Z.inlet m nu l) i q| ≤ K * (2 * Ki) := fun l => by
    rw [abs_mul]
    refine mul_le_mul ?_ (h.ilf_bd he.1 he1 l i q) (abs_nonneg _) h.hK
    exact (abs_coord_le (zz e) l).trans ((h.fam e he).1.trans (mul_le_of_le_one_right h.hK he1))
  rw [Sfd, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add h1 ((abs_add_le _ _).trans (add_le_add (h2 0) (h2 1)))).trans (le_of_eq ?_))
  ring

/-- The bound for the corrector. -/
theorem FixNu.sup_w (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ x ∂chartMeasure nu, √x.2.2 * ‖(E.T nu e).val (zz e).1 x‖ ≤ Cs * K * e ^ (3 / 11 : ℝ) := by
  filter_upwards [(h.okT e (h.eok he)).sup (zz e).1] with x hx
  refine hx.trans ?_
  have hp : (0 : ℝ) ≤ e ^ (-(8 / 11) : ℝ) := Real.rpow_nonneg he.1.le _
  have h1 : ‖(zz e).1‖ ≤ K * e := (norm_fst_le _).trans (h.fam e he).1
  have h2 : e ^ (-(8 / 11) : ℝ) * e = e ^ (3 / 11 : ℝ) := by
    conv_lhs => rw [show e ^ (-(8 / 11) : ℝ) * e = e ^ (-(8 / 11) : ℝ) * e ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add he.1]; norm_num
  calc Cs * e ^ (-(8 / 11) : ℝ) * ‖(zz e).1‖ ≤ Cs * e ^ (-(8 / 11) : ℝ) * (K * e) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg h.hCs hp)
    _ = Cs * K * (e ^ (-(8 / 11) : ℝ) * e) := by ring
    _ = _ := by rw [h2]

end

end NoFeller.Ray
