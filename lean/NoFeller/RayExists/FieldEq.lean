-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.FieldGrad

@[expose] public section

/-!
# The background field solves the weak equation
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable {D : Train} {E : FreeResponse} {Y : TrainPressure D} {Z : FlatInverse D E} {W : RawLift D Y}
  {m nu e0 K C0 Ki Kd Cs Cr Cv : ℝ} {zz : ℝ → Src nu × V2}

/-- The corrector response at `ε`. -/
noncomputable def wv (E : FreeResponse) {nu : ℝ} (zz : ℝ → Src nu × V2) (e : ℝ) : Src nu := (E.T nu e).val (zz e).1

/-- The background field, by components. -/
noncomputable def Ufd (E : FreeResponse) (Z : FlatInverse D E) (W : RawLift D Y) (m nu B : ℝ) (zz : ℝ → Src nu × V2) (e : ℝ) (i : Fin 3) (t : ℝ) (y : E3) : ℝ :=
  Sfd Z W m nu e (zz e).2 i (t, y) + Wfd nu e B (wv E zz e) i (t, y)

theorem FixNu.sup_w1 (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ x ∂chartMeasure nu, √x.2.2 * ‖wv E zz e x‖ ≤ Cs * K := by
  filter_upwards [h.sup_w he] with x hx
  refine hx.trans (mul_le_of_le_one_right (mul_nonneg h.hCs h.hK) ?_)
  exact Real.rpow_le_one he.1.le (h.e1 he) (by norm_num)

theorem FixNu.Wfd_ae (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) :
    ∀ᵐ q ∂perMeas (period nu e), ∀ i, Wfd nu e (Cs * K) (wv E zz e) i q = lift nu e (wv E zz e) q.1 q.2 i := by
  filter_upwards [lift_congr h.hn he.1 (wrp_ae (h.sup_w1 he))] with q hq i
  exact congrArg (fun v : E3 => v i) hq

theorem Wfd_meas (nu e B : ℝ) (w : Src nu) (i : Fin 3) : Measurable (Wfd nu e B w i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_lift (wrp_meas nu B w))

theorem Wfd_per (hn : 0 < nu) {e : ℝ} (he : 0 < e) (B : ℝ) (w : Src nu) (i : Fin 3) (t : ℝ) (y : E3) :
    Wfd nu e B w i (t + period nu e, y) = Wfd nu e B w i (t, y) := by
  simp only [Wfd, lift_period hn he]

theorem Wfd_bd {e B : ℝ} (he : 0 < e) (hB : 0 ≤ B) (w : Src nu) (i : Fin 3) (q : ℝ × E3) : |Wfd nu e B w i q| ≤ B :=
  (PiLp.norm_apply_le (lift nu e (wrp nu B w) q.1 q.2) i).trans (lift_abs_le he hB (fun x _ => wrp_le hB w x) q)

theorem Wfd_lp (hn : 0 < nu) {e B : ℝ} (he : 0 < e) {w : Src nu} (hB : ∀ᵐ x ∂chartMeasure nu, √x.2.2 * ‖w x‖ ≤ B) (i : Fin 3) :
    MemLp (Wfd nu e B w i) pX (perMeas (period nu e)) := by
  refine (memLp_comp (memLp_lift hn he w) i).ae_eq ?_
  filter_upwards [lift_congr hn he (wrp_ae hB)] with q hq
  exact (congrArg (fun v : E3 => v i) hq).symm

/-- The equation of the source at almost every point. -/
theorem FixNu.eqn_ae (h : FixNu Z W m nu e0 K zz C0 Ki Kd Cs Cr Cv) {e : ℝ} (he : e ∈ Ioc 0 e0) {Gk : Fin 3 → Fin 3 → ℝ × E3 → ℝ}
    (mG : ∀ k j, MemLp (Gk k j) pX (perMeas (period nu e)))
    (hG : ∀ k j, WD (period nu e) k (fun q => lift nu e (wv E zz e) q.1 q.2 j) (Gk k j)) :
    ∀ᵐ q ∂perMeas (period nu e), ∀ j, lift nu e (zz e).1 q.1 q.2 j
      = -(Fwd nu (Sfd Z W m nu e (zz e).2 j) q
        + ∑ k, (Sfd Z W m nu e (zz e).2 k q + Wfd nu e (Cs * K) (wv E zz e) k q)
          * (dX k (Sfd Z W m nu e (zz e).2 j) q + Gk k j q)
        + lcp e (fun i x => x.2.2 * ![pd 0 (Y.p nu) x - e * (dil (Y.p nu) x + 2 * Y.p nu x), pd 1 (Y.p nu) x] i) j q) := by
  have he2 : e ≤ 1 / 2 := he.2.trans h.heh
  have hD : nu < D.νT := h.hR.trans_le W.νR_le
  have gr := E.graph nu e h.hn h.hn1 he.1.le (h.eok he).2 (zz e).1
  have g1 : ∀ᵐ q ∂perMeas (period nu e), ∀ j, er 0 q * Gk 0 j q + er 1 q * Gk 1 j q
      = lift nu e ((E.T nu e).rad (zz e).1) q.1 q.2 j ∧ Gk 2 j q = lift nu e ((E.T nu e).ax (zz e).1) q.1 q.2 j := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨a1, a2⟩ := grad_ae h.hn he.1 gr j (gg := fun k => Gk k j) (fun k => mG k j) (fun k => hG k j)
    filter_upwards [a1, a2] with q b1 b2 using ⟨b1, b2⟩
  have hp : Sm (Y.p nu) := Y.smooth nu h.hn hD
  have pp : PerC nu (Y.p nu) := Y.periodic nu h.hn hD
  filter_upwards [ae_chartOf h.hn he.1 (h.row_ae he), g1, h.Wfd_ae he, ae_offAx (period nu e)] with q hrow hg hW hq j
  set al := (zz e).2
  set x := chartOf nu e q.1 q.2
  set p := chU e q
  have hx : p ∈ ages := chU_age he.1 hq
  have hs : 0 < √p.2.2 := Real.sqrt_pos.2 hx
  have hh := sq_rt hx
  -- periodic functions at `x` and at `p`
  have q0 : ∀ i, vSm Z m nu e al i x = vSm Z m nu e al i p := fun i => (h.vSm_per e al i).at h.hn he.1 hq
  have q1 : ∀ i, radial e (vSm Z m nu e al i) x = radial e (vSm Z m nu e al i) p := fun i => ((h.vSm_per e al i).radial e).at h.hn he.1 hq
  have q2 : ∀ i, pd 1 (vSm Z m nu e al i) x = pd 1 (vSm Z m nu e al i) p := fun i => ((h.vSm_per e al i).pd 1).at h.hn he.1 hq
  have q3 : ∀ i, chartHeat nu e (vSm Z m nu e al) i x = chartHeat nu e (vSm Z m nu e al) i p := fun i =>
    (PerC.heat (h.vSm_sm e al) (h.vSm_per e al) e i).at h.hn he.1 hq
  have q4 : pd 0 (Y.p nu) x = pd 0 (Y.p nu) p := (pp.pd 0).at h.hn he.1 hq
  have q5 : pd 1 (Y.p nu) x = pd 1 (Y.p nu) p := (pp.pd 1).at h.hn he.1 hq
  have q6 : dil (Y.p nu) x = dil (Y.p nu) p := pp.dil.at h.hn he.1 hq
  have q7 : Y.p nu x = Y.p nu p := pp.at h.hn he.1 hq
  have q8 : x.2 = p.2 := rfl
  -- the constants
  set cc : Fin 2 → ℝ := fun i => vSm Z m nu e al i p + wv E zz e x i
  have U1 : ∀ k, Sfd Z W m nu e al k q + Wfd nu e (Cs * K) (wv E zz e) k q = lcp e (fun i _ => cc i) k q := fun k => by
    rw [h.Sfd_lcp he.1 he2 al k hq, hW k, lift_fac he.1 _ hq, lcp_fac, lcp_fac]
    simp only [cc]; ring
  have F1 : Fwd nu (Sfd Z W m nu e al j) q = lcp e (fun i x => x.2.2 * chartHeat nu e (vSm Z m nu e al) i x) j q := by
    rw [← Fwd_lcp nu he.1 (h.vSm_sm e al) hq j]
    have eqo : ∀ z ∈ OffAx, Sfd Z W m nu e al j z = lcp e (vSm Z m nu e al) j z := fun z hz => h.Sfd_lcp he.1 he2 al j hz
    have d1 : ∀ k, ∀ z ∈ OffAx, dX k (Sfd Z W m nu e al j) z = dX k (lcp e (vSm Z m nu e al) j) z := fun k z hz => dX_congr_off eqo hz k
    simp only [Fwd, dT_congr_off eqo hq, eqo q hq, d1 _ q hq, dX_congr_off (d1 _) hq]
  have A1 : ∑ k, lcp e (fun i _ => cc i) k q * dX k (Sfd Z W m nu e al j) q
      = lcp e (fun i y => y.2.2 * (cc 0 * radial e (vSm Z m nu e al i) y + cc 1 * pd 1 (vSm Z m nu e al i) y)) j q := by
    rw [← adv_lcp he.1 (fun i _ => cc i) (h.vSm_sm e al) hq j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dX_congr_off (fun z hz => h.Sfd_lcp he.1 he2 al j hz) hq k]
  have A2 : ∑ k, lcp e (fun i _ => cc i) k q * Gk k j q
      = fk q j * (√p.2.2 * (√p.2.2 * (cc 0 * (E.T nu e).rad (zz e).1 x (ci j) + cc 1 * (E.T nu e).ax (zz e).1 x (ci j)))) := by
    have r1 := (hg j).1
    have r2 := (hg j).2
    rw [lift_fac he.1 _ hq] at r1 r2
    rw [Fin.sum_univ_three]
    have t0 : lcp e (fun i _ => cc i) 0 q = er 0 q * (√p.2.2 * cc 0) := rfl
    have t1 : lcp e (fun i _ => cc i) 1 q = er 1 q * (√p.2.2 * cc 0) := rfl
    have t2 : lcp e (fun i _ => cc i) 2 q = √p.2.2 * cc 1 := rfl
    rw [t0, t1, t2, r2]
    linear_combination (√p.2.2 * cc 0) * r1
  have S1 : ∑ k, (Sfd Z W m nu e al k q + Wfd nu e (Cs * K) (wv E zz e) k q) * (dX k (Sfd Z W m nu e al j) q + Gk k j q)
      = (∑ k, lcp e (fun i _ => cc i) k q * dX k (Sfd Z W m nu e al j) q) + ∑ k, lcp e (fun i _ => cc i) k q * Gk k j q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [U1]; ring
  rw [S1, A1, A2, F1, lcp_fac, lcp_fac, lcp_fac, lift_fac he.1 _ hq, hrow (ci j)]
  rw [q0, q0, q1, q2, q3, q4, q5, q6, q7]
  change fk q j * (√p.2.2 * -(p.2.2 * chartHeat nu e (vSm Z m nu e al) (ci j) p
      + p.2.2 * (cc 0 * (radial e (vSm Z m nu e al (ci j)) p + (E.T nu e).rad (zz e).1 x (ci j) / √p.2.2)
        + cc 1 * (pd 1 (vSm Z m nu e al (ci j)) p + (E.T nu e).ax (zz e).1 x (ci j) / √p.2.2))
      + p.2.2 * ![pd 0 (Y.p nu) p - e * (dil (Y.p nu) p + 2 * Y.p nu p), pd 1 (Y.p nu) p] (ci j))) = _
  have k0 : ∀ a : ℝ, p.2.2 * (a / √p.2.2) = √p.2.2 * a := fun a => by
    rw [mul_div_assoc', div_eq_iff hs.ne']; linear_combination (-a) * hh
  have k1 := k0 (cc 0 * (E.T nu e).rad (zz e).1 x (ci j))
  have k2 := k0 (cc 1 * (E.T nu e).ax (zz e).1 x (ci j))
  linear_combination (-(fk q j * √p.2.2)) * k1 - (fk q j * √p.2.2) * k2

end

end NoFeller.Ray
