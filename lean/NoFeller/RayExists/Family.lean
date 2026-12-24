-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Contract

@[expose] public section

/-!
# The family of corrections for every larger lifting radius
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)

/-- The residual of the raw lift as a source. -/
noncomputable def Rraw (nu e : ℝ) : Src nu := srcOf nu (rawSource nu e (D.ψ nu) (Y.p nu))

/-- The source of the correction. -/
noncomputable def Gsrc (m nu e : ℝ) (z : Src nu × V2) : Src nu := -(Rraw Y nu e + QQ e (Z.inlet m nu) (E.T nu e) z z)

theorem resp_ok (E : FreeResponse) (H : FreeEquation E) : ∃ (Cb Cs : ℝ) (Ns : ℕ), 0 ≤ Cb ∧ 0 ≤ Cs ∧ ∀ nu e, 0 < nu → nu ≤ 1 → e ∈ Eok nu →
    RespOk (E.T nu e) (Cb * nu⁻¹) (Cs * nu⁻¹ ^ Ns * e ^ (-(8 / 11) : ℝ)) := by
  obtain ⟨Cb, hb⟩ := E.bound
  obtain ⟨Cs, Ns, hs⟩ := H.chart_sup
  refine ⟨|Cb|, |Cs|, Ns, abs_nonneg _, abs_nonneg _, fun nu e hn hn1 he => ?_⟩
  have sn : 0 < √nu := Real.sqrt_pos.2 hn
  have key : ∀ F : Src nu, ‖(E.T nu e).rad F‖ + ‖(E.T nu e).ax F‖ ≤ |Cb| * nu⁻¹ * ‖F‖ := by
    intro F
    have h1 := hb nu e hn hn1 he.1.le he.2 F
    have h2 : √nu * (‖(E.T nu e).rad F‖ + ‖(E.T nu e).ax F‖) ≤ |Cb| * ‖F‖ := by
      have := mul_le_mul_of_nonneg_right (le_abs_self Cb) (norm_nonneg F)
      linarith [norm_nonneg ((E.T nu e).val F), norm_nonneg ((E.T nu e).age F)]
    have h3 : (√nu)⁻¹ ≤ nu⁻¹ := by
      refine inv_anti₀ hn ?_
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    calc ‖(E.T nu e).rad F‖ + ‖(E.T nu e).ax F‖ = (√nu)⁻¹ * (√nu * (‖(E.T nu e).rad F‖ + ‖(E.T nu e).ax F‖)) := by
          rw [← mul_assoc, inv_mul_cancel₀ sn.ne', one_mul]
      _ ≤ (√nu)⁻¹ * (|Cb| * ‖F‖) := by gcongr
      _ ≤ nu⁻¹ * (|Cb| * ‖F‖) := by gcongr
      _ = _ := by ring
  refine ⟨fun F => by linarith [key F, norm_nonneg ((E.T nu e).ax F)], fun F => by linarith [key F, norm_nonneg ((E.T nu e).rad F)],
    fun F => ?_⟩
  filter_upwards [hs nu e hn hn1 he.1 he.2 F] with x hx
  refine hx.trans ?_
  have : (0 : ℝ) ≤ e ^ (-(8 / 11) : ℝ) := Real.rpow_nonneg he.1.le _
  gcongr
  exact le_abs_self Cs

set_option maxHeartbeats 4000000 in
/-- **The family of corrections.** -/
theorem exists_family (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) :
    ∃ m > 0, ∀ nn > 0, ∀ (CX : ℝ) (NX : ℕ), 0 ≤ CX → ∃ (nu e0 K : ℝ) (zz : ℝ → Src nu × V2),
      K * e0 * (CX * nu⁻¹ ^ NX) ≤ 1 / 2 ∧ 0 < nu ∧ nu < nn ∧ nu ≤ 1 ∧ 0 < e0 ∧ e0 ≤ 1 / 2 ∧ 2 * e0 * cell nu ≤ 1 ∧ 0 ≤ K ∧
      (∀ e ∈ Ioc 0 e0, ‖zz e‖ ≤ K * e ∧ row nu e (D.ψ nu) (Z.inlet m nu) (E.T nu e) (zz e) = Gsrc Z Y m nu e (zz e)) ∧
      (∀ e ∈ Ioc 0 e0, Tendsto zz (𝓝[Ioc 0 e0] e) (𝓝 (zz e))) ∧
      ∃ sg, 0 < sg ∧ sg < 1 / 4 ∧ ∃ b, IsEnergyMode nu (period nu e0) sg (Z.background m nu e0 (zz e0)) b := by
  -- the exponents
  set d := G.d₀ / 2
  have hd : 0 < d := by have := G.d₀_pos; positivity
  obtain ⟨m1, hm1, T1⟩ := Z.curved_right_inverse hd
  set m := min m1 (min (G.m₀ / 2) (3 * d / 44))
  have hm : 0 < m := lt_min hm1 (lt_min (by have := G.m₀_pos; positivity) (by positivity))
  have hm2 : m < G.m₀ := by
    have := G.m₀_pos
    have h1 : m ≤ G.m₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hm3 : m ≤ 3 * d / 44 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨m, hm, fun nn hnn CX NX hCX => ?_⟩
  -- the constants
  obtain ⟨n1, a1, T1⟩ := T1 m hm (min_le_left _ _)
  obtain ⟨CJ, NJ, n2, a2, T2⟩ := Z.bound m hm
  obtain ⟨CR, NR, n3, b3, a3, a3', a3'', T3⟩ := raw_src W
  obtain ⟨Ci, Ni, n4, b4, a4, a4', T4⟩ := inlet_ok Z hm
  obtain ⟨n5, a5, a5', a5'', T5⟩ := advect_ops D
  obtain ⟨n6, a6, a6', a6'', T6⟩ := inletCol_cont Z hm
  obtain ⟨C0, hC0, SC⟩ := srcOf_sqrt_bound
  obtain ⟨Cb, Cs, Ns, hCb, hCs, T7⟩ := resp_ok E H
  obtain ⟨CG, NG, T8⟩ := G.mode m hm hm2
  -- the functions of the viscosity
  set jn : ℝ → ℝ := fun nu => 2 * (|CJ| * nu⁻¹ ^ NJ) * Real.exp (-(-m) / nu)
  set kq : ℝ → ℝ := fun nu => 2 * ((2 * (Ci * nu⁻¹ ^ Ni) + Cs * nu⁻¹ ^ Ns) * (Cb * nu⁻¹ + 2 * (C0 * (Ci * nu⁻¹ ^ Ni))))
  set kk : ℝ → ℝ := fun nu => 2 * jn nu * (CR * nu⁻¹ ^ NR) + |CG| * nu⁻¹ ^ NG * Real.exp (-(-m) / nu)
  have ej : ExpLe (-m) jn := by
    have := (ExpLe.poly (C := 2 * |CJ|) (by positivity) NJ).mul (ExpLe.exp (-m))
    rw [zero_add] at this
    refine cast (congrArg (ExpLe (-m)) (funext fun nu => ?_)) this
    simp only [jn]; ring
  have ekq : ExpLe 0 kq := by
    have p1 := (ExpLe.poly (C := 2 * Ci) (by positivity) Ni).add (ExpLe.poly hCs Ns)
    have p2 := (ExpLe.poly hCb 1).add (ExpLe.poly (C := 2 * (C0 * Ci)) (by positivity) Ni)
    have p3 := (ExpLe.poly (C := 2) (by norm_num) 0).mul (p1.mul p2)
    simp only [add_zero] at p3
    refine cast (congrArg (ExpLe 0) (funext fun nu => ?_)) p3
    simp only [kq]; ring
  have ekk : ExpLe (-m) kk := by
    have p1 := (ej.mul (ExpLe.poly (C := 2 * CR) (by positivity) NR))
    have p2 := (ExpLe.poly (abs_nonneg CG) NG).mul (ExpLe.exp (-m))
    rw [add_zero] at p1
    rw [zero_add] at p2
    refine cast (congrArg (ExpLe (-m)) (funext fun nu => ?_)) (p1.add p2)
    simp only [kk]; ring
  have eF : ExpLe (3 * d / 11 - 2 * m) fun nu => 16 * jn nu * kq nu * kk nu * Real.exp (-(3 * d / 11) / nu) := by
    have p1 := (((ExpLe.poly (C := 16) (by norm_num) 0).mul ((ej.mul ekq).mul ekk)).mul (ExpLe.exp (3 * d / 11)))
    have e1 : (0 + (-m + 0 + -m) + 3 * d / 11 : ℝ) = 3 * d / 11 - 2 * m := by ring
    rw [e1] at p1
    refine cast (congrArg (ExpLe _) (funext fun nu => ?_)) p1
    simp only [pow_zero]; ring
  obtain ⟨n7, a7, a7', T9⟩ := eF.small (by linarith : 0 < 3 * d / 11 - 2 * m) one_pos
  have e8 : ExpLe d fun nu => 2 * nu⁻¹ ^ 2 * Real.exp (-d / nu) := by
    have := (ExpLe.poly (C := 2) (by norm_num) 2).mul (ExpLe.exp d)
    rwa [zero_add] at this
  obtain ⟨n8, a8, a8', T10⟩ := e8.small hd one_pos
  have e9 : ExpLe (d - m) fun nu => kk nu * (CX * nu⁻¹ ^ NX) * Real.exp (-d / nu) := by
    have := (ekk.mul (ExpLe.poly hCX NX)).mul (ExpLe.exp d)
    rwa [show (-m + 0 + d : ℝ) = d - m by ring] at this
  obtain ⟨n9, a9, a9', T11⟩ := e9.small (by linarith : 0 < d - m) (by norm_num : (0 : ℝ) < 1 / 2)
  -- the choice of the index
  set n0 := min nn (min n1 (min n2 (min n3 (min n4 (min n5 (min n6 (min n7 (min n8 n9))))))))
  have hn0 : 0 < n0 := lt_min hnn (lt_min a1 (lt_min a2 (lt_min a3 (lt_min a4 (lt_min a5 (lt_min a6 (lt_min a7 (lt_min a8 a9))))))))
  have rate : ∀ᶠ n in atTop, d < -G.ν n * Real.log (G.ε n) :=
    G.rate.eventually_const_lt (by have := G.d₀_pos; simp only [d]; linarith)
  obtain ⟨n, hz, hr, hsm⟩ := (T8.and (rate.and (G.ν_zero.eventually_lt_const hn0))).exists
  set nu := G.ν n
  set e0 := G.ε n
  have hn : 0 < nu := G.ν_pos n
  have he0 : 0 < e0 := G.ε_pos n
  simp only [n0, lt_min_iff] at hsm
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hsm
  have hn1 : nu ≤ 1 := (g7.le.trans a7')
  have hle : e0 ≤ Real.exp (-d / nu) := by
    rw [← Real.log_le_iff_le_exp he0, neg_div, le_neg, div_le_iff₀ hn]
    linarith
  have hcell := cell_pos hn
  have hc2 : cell nu = nu⁻¹ ^ 2 := by rw [cell, inv_pow]
  have t10 := T10 nu hn g8
  have he2 : 2 * e0 * cell nu ≤ 1 := by
    rw [hc2]
    calc 2 * e0 * nu⁻¹ ^ 2 ≤ 2 * Real.exp (-d / nu) * nu⁻¹ ^ 2 := by gcongr
      _ = 2 * nu⁻¹ ^ 2 * Real.exp (-d / nu) := by ring
      _ ≤ 1 := t10
  have heh : e0 ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ nu⁻¹ ^ 2 := one_le_inv_pow hn hn1 2
    rw [hc2] at he2
    nlinarith
  -- the data at this viscosity
  have okI := T4 nu hn g4
  obtain ⟨r1, r2, r3⟩ := T3 nu hn g3
  obtain ⟨c1, c2⟩ := T5 nu hn g5
  have c3 := T6 nu hn g6
  have hEok : Ioc 0 e0 ⊆ Eok nu := fun e he => ⟨he.1, (by gcongr; exact he.2 : 2 * e * cell nu ≤ 2 * e0 * cell nu).trans he2⟩
  have hexp : ∀ e ∈ Ioc 0 e0, e ≤ Real.exp (-d / nu) := fun e he => he.2.trans hle
  have curv := fun e (he : e ∈ Ioc 0 e0) => T1 nu hn g1 e he.1 (hexp e he)
  have jpos : 0 ≤ jn nu := by positivity
  have qpos : 0 ≤ kq nu := by
    simp only [kq]; positivity
  have kpos : 0 ≤ kk nu := by simp only [kk]; positivity
  have hJ : ∀ e ∈ Ioc 0 e0, ‖Z.curved m nu e‖ ≤ jn nu := fun e he => by
    refine (curv e he).2.2.trans ?_
    have h1 := T2 nu hn g2
    simp only [jn]
    have h2 : ‖Z.J m nu‖ ≤ |CJ| * nu⁻¹ ^ NJ * Real.exp (m / nu) := h1.trans (by gcongr; exact le_abs_self CJ)
    rw [neg_neg]; linarith
  -- the quadratic form
  have okT : ∀ e ∈ Ioc 0 e0, RespOk (E.T nu e) (Cb * nu⁻¹) (Cs * nu⁻¹ ^ Ns * e ^ (-(8 / 11) : ℝ)) := fun e he =>
    T7 nu e hn hn1 (hEok he)
  have e1 : ∀ e ∈ Ioc 0 e0, e ≤ 1 := fun e he => he.2.trans (heh.trans (by norm_num))
  have sp : ∀ e ∈ Ioc 0 e0, (0 : ℝ) ≤ Cs * nu⁻¹ ^ Ns * e ^ (-(8 / 11) : ℝ) := fun e he => by
    have : (0 : ℝ) ≤ e ^ (-(8 / 11) : ℝ) := Real.rpow_nonneg he.1.le _
    positivity
  have hQ : ∀ e ∈ Ioc 0 e0, ∀ z w, ‖QQ e (Z.inlet m nu) (E.T nu e) z w‖ ≤ kq nu * e ^ (-(8 / 11) : ℝ) * ‖z‖ * ‖w‖ := by
    intro e he z w
    have h1 := QQ_norm SC hn okI (okT e he) (by positivity) (sp e he) he.1.le (e1 e he) z w
    refine h1.trans ?_
    have h2 : 1 ≤ e ^ (-(8 / 11) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he.1 (e1 e he) (by norm_num)
    have h3 : 2 * (Ci * nu⁻¹ ^ Ni) + Cs * nu⁻¹ ^ Ns * e ^ (-(8 / 11) : ℝ)
        ≤ (2 * (Ci * nu⁻¹ ^ Ni) + Cs * nu⁻¹ ^ Ns) * e ^ (-(8 / 11) : ℝ) := by
      have : 0 ≤ 2 * (Ci * nu⁻¹ ^ Ni) := by positivity
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right this h2) le_rfl
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
    simp only [kq]
    calc 2 * ((2 * (Ci * nu⁻¹ ^ Ni) + Cs * nu⁻¹ ^ Ns * e ^ (-(8 / 11) : ℝ)) * (Cb * nu⁻¹ + 2 * (C0 * (Ci * nu⁻¹ ^ Ni))))
        ≤ 2 * (((2 * (Ci * nu⁻¹ ^ Ni) + Cs * nu⁻¹ ^ Ns) * e ^ (-(8 / 11) : ℝ)) * (Cb * nu⁻¹ + 2 * (C0 * (Ci * nu⁻¹ ^ Ni)))) := by
          gcongr
      _ = _ := by ring
  have qe : ∀ e ∈ Ioc 0 e0, 0 ≤ kq nu * e ^ (-(8 / 11) : ℝ) := fun e he => mul_nonneg qpos (Real.rpow_nonneg he.1.le _)
  have s1 : ∀ e ∈ Ioc 0 e0, ∀ z w u, QQ e (Z.inlet m nu) (E.T nu e) z (w - u)
      = QQ e (Z.inlet m nu) (E.T nu e) z w - QQ e (Z.inlet m nu) (E.T nu e) z u := fun e he =>
    QQ_sub_right okI (okT e he) (sp e he) he.1.le (e1 e he)
  have s2 : ∀ e ∈ Ioc 0 e0, ∀ z w u, QQ e (Z.inlet m nu) (E.T nu e) (z - w) u
      = QQ e (Z.inlet m nu) (E.T nu e) z u - QQ e (Z.inlet m nu) (E.T nu e) w u := fun e he =>
    QQ_sub_left okI (okT e he) (sp e he) he.1.le (e1 e he)
  -- smallness
  have small : ∀ e ∈ Ioc 0 e0, 8 * jn nu * (kq nu * e ^ (-(8 / 11) : ℝ)) * (2 * (kk nu * e)) ≤ 1 := by
    intro e he
    have h1 : e ^ (-(8 / 11) : ℝ) * e = e ^ (3 / 11 : ℝ) := by
      conv_lhs => rw [show e ^ (-(8 / 11) : ℝ) * e = e ^ (-(8 / 11) : ℝ) * e ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add he.1]; norm_num
    have h2 : e ^ (3 / 11 : ℝ) ≤ Real.exp (-(3 * d / 11) / nu) := by
      refine (Real.rpow_le_rpow he.1.le (hexp e he) (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.exp_mul]; congr 1; ring
    calc 8 * jn nu * (kq nu * e ^ (-(8 / 11) : ℝ)) * (2 * (kk nu * e))
        = 16 * jn nu * kq nu * kk nu * (e ^ (-(8 / 11) : ℝ) * e) := by ring
      _ ≤ 16 * jn nu * kq nu * kk nu * Real.exp (-(3 * d / 11) / nu) := by rw [h1]; gcongr
      _ ≤ 1 := T9 nu hn g7
  have hR : ∀ e ∈ Ioc 0 e0, 2 * jn nu * ‖Rraw Y nu e‖ ≤ kk nu * e := by
    intro e he
    have h1 := r1 e he.1 (he.2.trans heh)
    calc 2 * jn nu * ‖Rraw Y nu e‖ ≤ 2 * jn nu * (CR * nu⁻¹ ^ NR * e) := by gcongr; exact h1
      _ = (2 * jn nu * (CR * nu⁻¹ ^ NR)) * e := by ring
      _ ≤ kk nu * e := by
          refine mul_le_mul_of_nonneg_right ?_ he.1.le
          simp only [kk]
          have : 0 ≤ |CG| * nu⁻¹ ^ NG * Real.exp (-(-m) / nu) := by positivity
          linarith
  -- existence
  have ex : ∀ e, ∃ z : Src nu × V2, e ∈ Ioc 0 e0 → ‖z‖ ≤ kk nu * e ∧ Z.curved m nu e (Gsrc Z Y m nu e z) = z := by
    intro e
    by_cases he : e ∈ Ioc 0 e0
    · have hr0 : 0 ≤ kk nu * e := mul_nonneg kpos he.1.le
      have c : 8 * jn nu * (kq nu * e ^ (-(8 / 11) : ℝ)) * (kk nu * e) ≤ 1 := by
        have h1 := small e he
        have h2 : 0 ≤ 8 * jn nu * (kq nu * e ^ (-(8 / 11) : ℝ)) * (kk nu * e) :=
          mul_nonneg (mul_nonneg (by positivity) (qe e he)) hr0
        linarith
      obtain ⟨z, h1, h2⟩ := contr_exists (RR := Rraw Y nu e) (hJ e he) (qe e he) (hQ e he) (s1 e he) (s2 e he) hr0 c (hR e he)
      exact ⟨z, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose zz hzz using ex
  have lip : ∀ e ∈ Ioc 0 e0, ∀ z w : Src nu × V2, ‖z‖ ≤ 2 * (kk nu * e) → ‖w‖ ≤ 2 * (kk nu * e) →
      ‖Z.curved m nu e (Gsrc Z Y m nu e z) - Z.curved m nu e (Gsrc Z Y m nu e w)‖ ≤ 1 / 2 * ‖z - w‖ := fun e he z w h1 h2 =>
    contr_lip (RR := Rraw Y nu e) (hJ e he) (qe e he) (hQ e he) (s1 e he) (s2 e he) (small e he) h1 h2
  have kx : kk nu * e0 * (CX * nu⁻¹ ^ NX) ≤ 1 / 2 := by
    have h1 := T11 nu hn g9
    have h2 : 0 ≤ kk nu * (CX * nu⁻¹ ^ NX) := mul_nonneg kpos (by positivity)
    calc kk nu * e0 * (CX * nu⁻¹ ^ NX) = kk nu * (CX * nu⁻¹ ^ NX) * e0 := by ring
      _ ≤ kk nu * (CX * nu⁻¹ ^ NX) * Real.exp (-d / nu) := mul_le_mul_of_nonneg_left hle h2
      _ ≤ 1 / 2 := h1
  refine ⟨nu, e0, kk nu, zz, kx, hn, g0, hn1, he0, heh, he2, kpos, fun e he => ⟨(hzz e he).1, ?_⟩, fun e2 he2' => ?_, ?_⟩
  · -- the row
    have h1 := (curv e he).2.1
    have h2 := (hzz e he).2
    have h3 := congrArg (fun T : Src nu →L[ℝ] Src nu => T (Gsrc Z Y m nu e (zz e))) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
    rw [h2] at h3
    exact h3
  · -- continuity at `e2`
    set S : Set ℝ := Ioc 0 e0 ∩ Ioi (e2 / 2)
    have hSn : 𝓝[S] e2 = 𝓝[Ioc 0 e0] e2 := by
      have h0 : Ioi (e2 / 2) ∈ 𝓝 e2 := Ioi_mem_nhds (by linarith [he2'.1])
      exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h0)
    rw [← hSn]
    have hS1 : S ⊆ Eok nu := fun e he => hEok he.1
    have mS : e2 ∈ S := ⟨he2', by simp only [mem_Ioi]; linarith [he2'.1]⟩
    set Ks := Cs * nu⁻¹ ^ Ns * (e2 / 2) ^ (-(8 / 11) : ℝ)
    have hp : (0 : ℝ) ≤ (e2 / 2) ^ (-(8 / 11) : ℝ) := Real.rpow_nonneg (by linarith [he2'.1]) _
    have okT2 : ∀ e ∈ S, RespOk (E.T nu e) (Cb * nu⁻¹) Ks := fun e he => by
      have h1 := okT e he.1
      refine ⟨h1.rad, h1.ax, fun F => (h1.sup F).mono fun x hx => hx.trans ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by linarith [he2'.1]) (le_of_lt he.2) (by norm_num)
    obtain ⟨z2, hz2d⟩ : ∃ z2, z2 = zz e2 := ⟨_, rfl⟩
    rw [← hz2d]
    have t1 := QQ_tendsto (E := E) H SC hn hn1 okI hS1 mS (fun e he => e1 e he.1) (by positivity) okT2 z2
    have t2 : Tendsto (fun e => Gsrc Z Y m nu e z2) (𝓝[S] e2) (𝓝 (Gsrc Z Y m nu e2 z2)) := by
      have r3' : Tendsto (fun e => Rraw Y nu e) (𝓝[S] e2) (𝓝 (Rraw Y nu e2)) := cont_within r3 S e2
      exact (r3'.add t1).neg
    have t3 := curved_tendsto (Z := Z) (m := m) H hn hn1 c1 c2 c3 (hEok he2') hS1 mS (fun e he => (curv e he.1).1) t2
    have fx : Z.curved m nu e2 (Gsrc Z Y m nu e2 z2) = z2 := by rw [hz2d]; exact (hzz e2 he2').2
    rw [fx] at t3
    have t4 : Tendsto (fun e => 2 * ‖Z.curved m nu e (Gsrc Z Y m nu e z2) - z2‖) (𝓝[S] e2) (𝓝 0) := by
      have := ((t3.sub_const z2).norm).const_mul 2
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t4
    filter_upwards [self_mem_nhdsWithin] with e he
    have b1 := (hzz e he.1).1
    have b2 := (hzz e2 he2').1
    rw [← hz2d] at b2
    have b0 : 0 ≤ kk nu * e := mul_nonneg kpos he.1.1.le
    have b3 : ‖z2‖ ≤ 2 * (kk nu * e) := by
      refine b2.trans ?_
      have : e2 / 2 < e := he.2
      nlinarith
    have b4 := lip e he.1 (zz e) z2 (by linarith) b3
    rw [(hzz e he.1).2] at b4
    have b5 : ‖zz e - z2‖ ≤ ‖zz e - Z.curved m nu e (Gsrc Z Y m nu e z2)‖ + ‖Z.curved m nu e (Gsrc Z Y m nu e z2) - z2‖ := by
      have : zz e - z2 = (zz e - Z.curved m nu e (Gsrc Z Y m nu e z2)) + (Z.curved m nu e (Gsrc Z Y m nu e z2) - z2) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  · -- the mode
    obtain ⟨z, ⟨g, hg1, hg2⟩, hz2, sg, hsg, hsg2, b, hb⟩ := hz
    have me : e0 ∈ Ioc 0 e0 := ⟨he0, le_rfl⟩
    have eg : g = Gsrc Z Y m nu e0 z := by
      refine Lp.ext ?_
      have a1 := QQ_coe SC hn okI (okT e0 me) (sp e0 me) he0.le (e1 e0 me) z
      have a2 := srcOf_coe (r2 e0)
      have a3 := Lp.coeFn_neg (Rraw Y nu e0 + QQ e0 (Z.inlet m nu) (E.T nu e0) z z)
      have a4 := Lp.coeFn_add (Rraw Y nu e0) (QQ e0 (Z.inlet m nu) (E.T nu e0) z z)
      filter_upwards [hg1, a1, a2, a3, a4] with x b1 b2 b3 b4 b5
      ext i
      have b6 : Gsrc Z Y m nu e0 z x = (-(Rraw Y nu e0 + QQ e0 (Z.inlet m nu) (E.T nu e0) z z) : Src nu) x := rfl
      have b7 : Rraw Y nu e0 x i = rawSource nu e0 (D.ψ nu) (Y.p nu) i x := b3 i
      rw [b1 i, b6, b4, Pi.neg_apply, b5, Pi.add_apply, PiLp.neg_apply, PiLp.add_apply, b2 i, b7]
    rw [eg] at hg2
    have bz : ‖z‖ ≤ kk nu * e0 := by
      refine hz2.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ he0.le
      simp only [kk]
      have h1 : 0 ≤ 2 * jn nu * (CR * nu⁻¹ ^ NR) := by positivity
      have h2 : CG * nu⁻¹ ^ NG * Real.exp (m / nu) ≤ |CG| * nu⁻¹ ^ NG * Real.exp (-(-m) / nu) := by
        rw [neg_neg]; gcongr; exact le_abs_self CG
      linarith
    have b0 : 0 ≤ kk nu * e0 := mul_nonneg kpos he0.le
    have h3 := lip e0 me z (zz e0) (by linarith) (by linarith [(hzz e0 me).1])
    rw [hg2, (hzz e0 me).2] at h3
    have h4 : z = zz e0 := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      linarith [norm_nonneg (z - zz e0)]
    rw [h4] at hb
    exact ⟨sg, hsg, hsg2, b, hb⟩

end

end NoFeller.Ray
