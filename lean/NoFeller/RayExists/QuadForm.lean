-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.QuadSrc

@[expose] public section

/-!
# Bounds and continuity of the quadratic term
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The constant of `srcOf_sqrt_bound`. -/
def SqC (C0 : ℝ) : Prop := ∀ nu, 0 < nu → ∀ (f : Fin 2 → Pt → ℝ) (A : ℝ), 0 ≤ A →
  (∀ i, ContinuousOn (f i) ages) → (∀ i, ∀ x ∈ ages, |f i x| ≤ A * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) →
  MemLp (fun x => (WithLp.toLp 2 fun i => f i x : V2)) pX (chartMeasure nu) ∧ ‖srcOf nu f‖ ≤ C0 * A

section
variable {nu e Ki Kd Ks C0 : ℝ} {ph : Fin 2 → Pt → ℝ} {T : Response nu}

theorem rdS_norm (hC : SqC C0) (hn : 0 < nu) (h : InOk nu ph Ki) (hT : RespOk T Kd Ks) (hd : 0 ≤ Kd) (he : 0 ≤ e)
    (he1 : e ≤ 1) (z : Src nu × V2) :
    ‖rdS e ph T z‖ ≤ (Kd + 2 * (C0 * Ki)) * ‖z‖ ∧ ‖axS e ph T z‖ ≤ (Kd + 2 * (C0 * Ki)) * ‖z‖ :=
  ⟨lin_norm (hT.rad z.1) hd fun l => (src_parts hC hn h he he1 l).1.2,
    lin_norm (hT.ax z.1) hd fun l => (src_parts hC hn h he he1 l).2.2⟩

theorem QQ_norm (hC : SqC C0) (hn : 0 < nu) (h : InOk nu ph Ki) (hT : RespOk T Kd Ks) (hd : 0 ≤ Kd) (hs : 0 ≤ Ks)
    (he : 0 ≤ e) (he1 : e ≤ 1) (z w : Src nu × V2) :
    ‖QQ e ph T z w‖ ≤ 2 * ((2 * Ki + Ks) * (Kd + 2 * (C0 * Ki))) * ‖z‖ * ‖w‖ := by
  obtain ⟨r1, r2⟩ := rdS_norm hC hn h hT hd he he1 w
  have b := fun j => Vv_bdd h hT hs he he1 z j
  have hK : 0 ≤ (2 * Ki + Ks) * ‖z‖ := mul_nonneg (by linarith [h.nonneg]) (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  have a1 := (pm_norm (b 0) (rdS e ph T w)).trans (mul_le_mul_of_nonneg_left r1 hK)
  have a2 := (pm_norm (b 1) (axS e ph T w)).trans (mul_le_mul_of_nonneg_left r2 hK)
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

theorem QQ_sub_right (h : InOk nu ph Ki) (hT : RespOk T Kd Ks) (hs : 0 ≤ Ks) (he : 0 ≤ e) (he1 : e ≤ 1)
    (z w u : Src nu × V2) : QQ e ph T z (w - u) = QQ e ph T z w - QQ e ph T z u := by
  have b := fun j => Vv_bdd h hT hs he he1 z j
  simp only [QQ, rdS_sub, axS_sub, pm_sub_right (b 0), pm_sub_right (b 1)]
  abel

theorem QQ_sub_left (h : InOk nu ph Ki) (hT : RespOk T Kd Ks) (hs : 0 ≤ Ks) (he : 0 ≤ e) (he1 : e ≤ 1)
    (z w u : Src nu × V2) : QQ e ph T (z - w) u = QQ e ph T z u - QQ e ph T w u := by
  have b := fun z j => Vv_bdd h hT hs he he1 z j
  simp only [QQ, pm_sub_left (b z 0) (b w 0) (b (z - w) 0) (Vv_sub z w 0),
    pm_sub_left (b z 1) (b w 1) (b (z - w) 1) (Vv_sub z w 1)]
  abel

/-- The representatives of the derivatives of the correction. -/
theorem rdS_coe (hC : SqC C0) (hn : 0 < nu) (h : InOk nu ph Ki) (he : 0 ≤ e) (he1 : e ≤ 1) (z : Src nu × V2) :
    ∀ᵐ x ∂chartMeasure nu, ∀ i,
      rdS e ph T z x i = T.rad z.1 x i + ∑ l, z.2 l * (√x.2.2 * radial e (vel e (ph l) i) x) ∧
      axS e ph T z x i = T.ax z.1 x i + ∑ l, z.2 l * (√x.2.2 * pd 1 (vel e (ph l) i) x) := by
  have p := fun l => src_parts hC hn h he he1 l
  have gen : ∀ {F0 : Src nu} {f : Fin 2 → Fin 2 → Pt → ℝ}, (∀ l, MemLp (pr (f l)) pX (chartMeasure nu)) →
      ∀ᵐ x ∂chartMeasure nu, ∀ i, (F0 + ∑ l, z.2 l • srcOf nu (f l) : Src nu) x i = F0 x i + ∑ l, z.2 l * f l i x := by
    intro F0 f hf
    have a1 := Lp.coeFn_add F0 (∑ l, z.2 l • srcOf nu (f l))
    have a2 := Lp.coeFn_finsetSum Finset.univ fun l => z.2 l • srcOf nu (f l)
    have a3 : ∀ᵐ x ∂chartMeasure nu, ∀ l, (z.2 l • srcOf nu (f l) : Src nu) x = z.2 l • srcOf nu (f l) x :=
      ae_all_iff.2 fun l => Lp.coeFn_smul _ _
    have a4 : ∀ᵐ x ∂chartMeasure nu, ∀ l i, srcOf nu (f l) x i = f l i x := ae_all_iff.2 fun l => srcOf_coe (hf l)
    filter_upwards [a1, a2, a3, a4] with x b1 b2 b3 b4 i
    rw [b1, Pi.add_apply, b2]
    simp only [Finset.sum_apply, b3, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4]
  filter_upwards [gen (F0 := T.rad z.1) fun l => (p l).1.1, gen (F0 := T.ax z.1) fun l => (p l).2.1] with x h1 h2 i
  exact ⟨h1 i, h2 i⟩

/-- `QQ` is the quadratic term of `corrQuad`. -/
theorem QQ_coe (hC : SqC C0) (hn : 0 < nu) (h : InOk nu ph Ki) (hT : RespOk T Kd Ks) (hs : 0 ≤ Ks) (he : 0 ≤ e) (he1 : e ≤ 1)
    (z : Src nu × V2) : ∀ᵐ x ∂chartMeasure nu, ∀ i, QQ e ph T z z x i = corrQuad e ph T z i x := by
  have b := fun j => Vv_bdd h hT hs he he1 z j
  filter_upwards [rdS_coe (T := T) hC hn h he he1 z, pm_coe (b 0) (rdS e ph T z), pm_coe (b 1) (axS e ph T z),
    Lp.coeFn_add (pm nu (Vv e ph T z 0) (rdS e ph T z)) (pm nu (Vv e ph T z 1) (axS e ph T z)), ae_ages nu]
    with x a1 a2 a3 a4 hx i
  have hs : 0 < √x.2.2 := Real.sqrt_pos.2 hx
  have hh := sq_rt hx
  have e0 : QQ e ph T z z x = (pm nu (Vv e ph T z 0) (rdS e ph T z) + pm nu (Vv e ph T z 1) (axS e ph T z) : Src nu) x := rfl
  rw [e0, a4, Pi.add_apply, a2, a3, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, (a1 i).1, (a1 i).2]
  simp only [corrQuad, Vv, smul_eq_mul]
  have e1 : ∀ (F : Src nu) (f : Fin 2 → ℝ), F x i + ∑ l, z.2 l * (√x.2.2 * f l)
      = √x.2.2 * (∑ l, z.2 l * f l + F x i / √x.2.2) := fun F f => by
    rw [mul_add, Finset.mul_sum, mul_div_cancel₀ _ hs.ne', add_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1, e1]
  linear_combination (corrVal e ph T z 0 x * (∑ l, z.2 l * radial e (vel e (ph l) i) x + T.rad z.1 x i / √x.2.2)
    + corrVal e ph T z 1 x * (∑ l, z.2 l * pd 1 (vel e (ph l) i) x + T.ax z.1 x i / √x.2.2)) * hh

end

/-- Continuity of the quadratic term at a fixed correction. -/
theorem QQ_tendsto {E : FreeResponse} (H : FreeEquation E) {nu Ki Kd C0 : ℝ} {ph : Fin 2 → Pt → ℝ} (hC : SqC C0) (hn : 0 < nu)
    (hn1 : nu ≤ 1) (h : InOk nu ph Ki) {e0 : ℝ} {S : Set ℝ} (hS : S ⊆ Eok nu) (he0 : e0 ∈ S) (hS1 : ∀ e ∈ S, e ≤ 1)
    {Ks : ℝ} (hs : 0 ≤ Ks) (hT : ∀ e ∈ S, RespOk (E.T nu e) Kd Ks) (z : Src nu × V2) :
    Tendsto (fun e => QQ e ph (E.T nu e) z z) (𝓝[S] e0) (𝓝 (QQ e0 ph (E.T nu e0) z z)) := by
  have he := hS he0
  obtain ⟨t1, t2, t3, _⟩ := resp_cont (E := E) H hn hn1 he hS (tendsto_const_nhds (x := z.1))
  have ndm : ∀ j, 0 ≤ nd j ∧ nd j ≤ 1 := fun j => ⟨(nd_mem j).1.le, by linarith [(nd_mem j).2]⟩
  -- the inlet parts
  have cR : ∀ l, Continuous fun e => srcOf nu fun i x => √x.2.2 * radial e (vel e (ph l) i) x := fun l =>
    (src_interp (nu := nu) (n := 2) (by norm_num) (ff := fun e i x => √x.2.2 * radial e (vel e (ph l) i) x)
      (fun i => (pf_vel (h.sm l) i).radial.smul sm_sqrt) fun j => (src_parts hC hn h (ndm j).1 (ndm j).2 l).1.1).2
  have cA : ∀ l, Continuous fun e => srcOf nu fun i x => √x.2.2 * pd 1 (vel e (ph l) i) x := fun l =>
    (src_interp (nu := nu) (n := 1) (by norm_num) (ff := fun e i x => √x.2.2 * pd 1 (vel e (ph l) i) x)
      (fun i => ((pf_vel (h.sm l) i).pd 1).smul sm_sqrt) fun j => (src_parts hC hn h (ndm j).1 (ndm j).2 l).2.1).2
  have r1 : Tendsto (fun e => rdS e ph (E.T nu e) z) (𝓝[S] e0) (𝓝 (rdS e0 ph (E.T nu e0) z)) :=
    t2.add (tendsto_finsetSum _ fun l _ => (cont_within (cR l) S e0).const_smul (z.2 l))
  have r2 : Tendsto (fun e => axS e ph (E.T nu e) z) (𝓝[S] e0) (𝓝 (axS e0 ph (E.T nu e0) z)) :=
    t3.add (tendsto_finsetSum _ fun l _ => (cont_within (cA l) S e0).const_smul (z.2 l))
  -- the velocity converges almost everywhere along subsequences
  have sub : ∀ j, ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[S] e0) → ∃ w : ℕ → ℕ, StrictMono w ∧
      ∀ᵐ x ∂chartMeasure nu, Tendsto (fun n => Vv (u (w n)) ph (E.T nu (u (w n))) z j x) atTop
        (𝓝 (Vv e0 ph (E.T nu e0) z j x)) := by
    intro j u hu
    have a1 : Tendsto (fun n => (E.T nu (u n)).val z.1) atTop (𝓝 ((E.T nu e0).val z.1)) := t1.comp hu
    have a2 : TendstoInMeasure (chartMeasure nu) (fun n => ⇑((E.T nu (u n)).val z.1)) atTop ((E.T nu e0).val z.1) :=
      tendstoInMeasure_of_tendsto_Lp a1
    obtain ⟨w, hw, hae⟩ := a2.exists_seq_tendsto_ae
    refine ⟨w, hw, ?_⟩
    have hu' : Tendsto (fun n => u (w n)) atTop (𝓝 e0) := (hu.mono_right nhdsWithin_le_nhds).comp hw.tendsto_atTop
    filter_upwards [hae, ae_ages nu] with x hx hx2
    have b1 : ∀ l, Tendsto (fun n => vel (u (w n)) (ph l) j x) atTop (𝓝 (vel e0 (ph l) j x)) := by
      intro l
      have hc : Continuous fun e => vel e (ph l) j x := by
        fin_cases j
        · exact continuous_const
        · change Continuous fun e => pd 0 (ph l) x + e * (ph l x - dil (ph l) x)
          fun_prop
      exact (hc.tendsto e0).comp hu'
    have b2 : Tendsto (fun n => (E.T nu (u (w n))).val z.1 x j) atTop (𝓝 ((E.T nu e0).val z.1 x j)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto _).comp hx
    exact ((tendsto_finsetSum _ fun l _ => (b1 l).const_mul (z.2 l)).add b2).const_mul _
  have K0 : 0 ≤ (2 * Ki + Ks) * ‖z‖ := mul_nonneg (by linarith [h.nonneg]) (norm_nonneg _)
  have bd : ∀ j, ∀ e ∈ S, Bdd nu (Vv e ph (E.T nu e) z j) ((2 * Ki + Ks) * ‖z‖) := fun j e hse =>
    Vv_bdd h (hT e hse) hs (hS hse).1.le (hS1 e hse) z j
  exact (pm_tendsto K0 (bd 0) (bd 0 e0 he0) (sub 0) r1).add (pm_tendsto K0 (bd 1) (bd 1 e0 he0) (sub 1) r2)

end NoFeller.Ray
