-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.LiftCont
public import NoFeller.RayCont.InletB

@[expose] public section

/-!
# The quadratic term of the correction as a bounded bilinear map
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {ν ε : ℝ}

/-! ### Multiplication by a bounded scalar function -/

/-- Multiplication by a scalar function. -/
noncomputable def sm (ν : ℝ) (h : Pt → ℝ) : Src ν →L[ℝ] Src ν := mulOp ν (matOf (diag h))

theorem diag_apply (h : Pt → ℝ) (x : Pt) (v : V2) : matOf (diag h) x v = h x • v := by
  ext i
  rw [matOf_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [diag]

theorem norm_diag_le (h : Pt → ℝ) (x : Pt) : ‖matOf (diag h) x‖ ≤ |h x| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by rw [diag_apply, norm_smul, Real.norm_eq_abs]

theorem aesm_diag {h : Pt → ℝ} (hm : AEStronglyMeasurable h (chartMeasure ν)) :
    AEStronglyMeasurable (matOf (diag h)) (chartMeasure ν) := by
  have e : matOf (diag h) = fun x => h x • ContinuousLinearMap.id ℝ V2 := funext fun x =>
    ContinuousLinearMap.ext fun v => by rw [diag_apply]; rfl
  rw [e]
  exact hm.smul_const _

/-- A bounded measurable function. -/
structure Bm (ν A : ℝ) (h : Pt → ℝ) : Prop where
  aesm : AEStronglyMeasurable h (chartMeasure ν)
  le : ∀ᵐ x ∂chartMeasure ν, |h x| ≤ A

theorem Bm.memLp {A : ℝ} {h : Pt → ℝ} (H : Bm ν A h) : MemLp (matOf (diag h)) ∞ (chartMeasure ν) :=
  memLp_top_of_bound (aesm_diag H.aesm) A (H.le.mono fun x hx => (norm_diag_le h x).trans hx)

theorem Bm.coe {A : ℝ} {h : Pt → ℝ} (H : Bm ν A h) (G : Src ν) : ∀ᵐ x ∂chartMeasure ν, sm ν h G x = h x • G x := by
  filter_upwards [mulOp_coeFn H.memLp G] with x hx
  rw [sm, hx, diag_apply]

theorem Bm.norm_le {A : ℝ} {h : Pt → ℝ} (H : Bm ν A h) (hA : 0 ≤ A) (G : Src ν) : ‖sm ν h G‖ ≤ A * ‖G‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [H.coe G, H.le] with x h1 h2
  rw [h1, norm_smul, Real.norm_eq_abs]
  gcongr

/-! ### The velocity and the gradient of a correction -/

/-- `√s` times the component `i` of the velocity `E_ε α + T f`. -/
noncomputable def vv (ε : ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) (z : Src ν × V2) (i : Fin 2) (x : Pt) : ℝ :=
  √x.2.2 * corrVal ε φ T z i x

/-- `√s Q_ε` of the velocity, as an element of the source space. -/
noncomputable def GR (ε : ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) (z : Src ν × V2) : Src ν :=
  ∑ l, z.2 l • srcOf ν (fun i x => √x.2.2 * radial ε (vel ε (φ l) i) x) + T.rad z.1

/-- `√s ∂_η` of the velocity, as an element of the source space. -/
noncomputable def GA (ε : ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) (z : Src ν × V2) : Src ν :=
  ∑ l, z.2 l • srcOf ν (fun i x => √x.2.2 * pd 1 (vel ε (φ l) i) x) + T.ax z.1

/-- The bilinear form of the quadratic term. -/
noncomputable def BQ (ε : ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) (z w : Src ν × V2) : Src ν :=
  sm ν (vv ε φ T z 0) (GR ε φ T w) + sm ν (vv ε φ T z 1) (GA ε φ T w)

/-- The bounds of the response that are used. -/
structure TB (T : Response ν) (B S : ℝ) : Prop where
  rad : ∀ F, ‖T.rad F‖ ≤ B * ‖F‖
  ax : ∀ F, ‖T.ax F‖ ≤ B * ‖F‖
  sup : ∀ F, ∀ᵐ x ∂chartMeasure ν, √x.2.2 * ‖T.val F x‖ ≤ S * ‖F‖

variable {φ : Fin 2 → Pt → ℝ} {T : Response ν} {b B S : ℝ}

theorem abs_coord (v : V2) (l : Fin 2) : |v l| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v l

theorem norm_parts (z : Src ν × V2) (l : Fin 2) : |z.2 l| ≤ ‖z‖ ∧ ‖z.1‖ ≤ ‖z‖ :=
  ⟨(abs_coord z.2 l).trans (norm_snd_le z), norm_fst_le z⟩

theorem vv_bm (hφ : InB ν b φ) (hT : TB T B S) (hb : 0 ≤ b) (hS : 0 ≤ S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (z : Src ν × V2) (i : Fin 2) : Bm ν ((2 * b + S) * ‖z‖) (vv ε φ T z i) := by
  have m2 : AEStronglyMeasurable (fun x => T.val z.1 x i) (chartMeasure ν) :=
    (EuclideanSpace.proj i : V2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have m1 : ∀ l, AEStronglyMeasurable (fun x => √x.2.2 * vel ε (φ l) i x) (chartMeasure ν) := fun l =>
    aesm_of_continuousOn (cont_sqrt.mul ((hφ.sm l).vel ε i).continuousOn) ν
  have ms : AEStronglyMeasurable (fun x : Pt => √x.2.2) (chartMeasure ν) :=
    (by fun_prop : Measurable fun x : Pt => √x.2.2).aestronglyMeasurable
  have e : vv ε φ T z i = fun x => ∑ l, z.2 l * (√x.2.2 * vel ε (φ l) i x) + √x.2.2 * T.val z.1 x i := by
    funext x
    rw [vv, corrVal, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨?_, ?_⟩
  · rw [e]
    simp only [Fin.sum_univ_two]
    exact (((m1 0).const_mul _).add ((m1 1).const_mul _)).add (ms.mul m2)
  · filter_upwards [hT.sup z.1, ae_ages ν] with x h2 hx
    rw [e]
    simp only [Fin.sum_univ_two]
    have k : ∀ l, |z.2 l * (√x.2.2 * vel ε (φ l) i x)| ≤ ‖z‖ * b := fun l => by
      rw [abs_mul]
      exact mul_le_mul (norm_parts z l).1 (hφ.sup ε h0 h1 l i x hx) (abs_nonneg _) (norm_nonneg _)
    have k2 : |√x.2.2 * T.val z.1 x i| ≤ S * ‖z‖ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ √x.2.2 * ‖T.val z.1 x‖ := by gcongr; exact abs_coord _ i
        _ ≤ S * ‖z.1‖ := h2
        _ ≤ S * ‖z‖ := by gcongr; exact (norm_parts z 0).2
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (k 0) (k 1))) k2).trans ?_)
    linarith

theorem GR_le (hφ : InB ν b φ) (hT : TB T B S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hb : 0 ≤ b) (hB : 0 ≤ B) (z : Src ν × V2) :
    ‖GR ε φ T z‖ ≤ (2 * b + B) * ‖z‖ ∧ ‖GA ε φ T z‖ ≤ (2 * b + B) * ‖z‖ := by
  have k : ∀ (l : Fin 2) (F : Src ν), ‖F‖ ≤ b → ‖z.2 l • F‖ ≤ ‖z‖ * b := fun l F hF => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (norm_parts z l).1 hF (norm_nonneg _) (norm_nonneg _)
  have k1 : ‖T.rad z.1‖ ≤ B * ‖z‖ := (hT.rad z.1).trans (by gcongr; exact (norm_parts z 0).2)
  have k2 : ‖T.ax z.1‖ ≤ B * ‖z‖ := (hT.ax z.1).trans (by gcongr; exact (norm_parts z 0).2)
  constructor
  · rw [GR, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      (k 0 _ (hφ.rad ε h0 h1 0).2) (k 1 _ (hφ.rad ε h0 h1 1).2))) k1).trans ?_)
    linarith
  · rw [GA, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      (k 0 _ (hφ.ax ε h0 h1 0).2) (k 1 _ (hφ.ax ε h0 h1 1).2))) k2).trans ?_)
    linarith

/-- The bilinear form is bounded. -/
theorem BQ_le (hφ : InB ν b φ) (hT : TB T B S) (hb : 0 ≤ b) (hB : 0 ≤ B) (hS : 0 ≤ S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (z w : Src ν × V2) : ‖BQ ε φ T z w‖ ≤ 2 * (2 * b + S) * (2 * b + B) * ‖z‖ * ‖w‖ := by
  have a0 : 0 ≤ (2 * b + S) * ‖z‖ := by positivity
  have p0 := (vv_bm hφ hT hb hS h0 h1 z 0).norm_le a0 (GR ε φ T w)
  have p1 := (vv_bm hφ hT hb hS h0 h1 z 1).norm_le a0 (GA ε φ T w)
  obtain ⟨g0, g1⟩ := GR_le hφ hT h0 h1 hb hB w
  refine (norm_add_le _ _).trans ((add_le_add p0 p1).trans ?_)
  have q0 := mul_le_mul_of_nonneg_left g0 a0
  have q1 := mul_le_mul_of_nonneg_left g1 a0
  linarith

/-- The values of the bilinear form. -/
theorem BQ_coe (hφ : InB ν b φ) (hT : TB T B S) (hb : 0 ≤ b) (hS : 0 ≤ S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (z w : Src ν × V2) : ∀ᵐ x ∂chartMeasure ν, BQ ε φ T z w x = vv ε φ T z 0 x • GR ε φ T w x + vv ε φ T z 1 x • GA ε φ T w x := by
  filter_upwards [Lp.coeFn_add (sm ν (vv ε φ T z 0) (GR ε φ T w)) (sm ν (vv ε φ T z 1) (GA ε φ T w)),
    (vv_bm hφ hT hb hS h0 h1 z 0).coe (GR ε φ T w), (vv_bm hφ hT hb hS h0 h1 z 1).coe (GA ε φ T w)] with x a1 a2 a3
  rw [BQ, a1, Pi.add_apply, a2, a3]

theorem vv_sub (T : Response ν) (z w : Src ν × V2) (i : Fin 2) :
    ∀ᵐ x ∂chartMeasure ν, vv ε φ T (z - w) i x = vv ε φ T z i x - vv ε φ T w i x := by
  have e : T.val (z - w).1 = T.val z.1 - T.val w.1 := by rw [Prod.fst_sub, map_sub]
  filter_upwards [Lp.coeFn_sub (T.val z.1) (T.val w.1)] with x hx
  simp only [vv, corrVal]
  rw [e, hx]
  simp only [Fin.sum_univ_two, Prod.snd_sub, PiLp.sub_apply, Pi.sub_apply]
  ring

theorem GR_sub (T : Response ν) (z w : Src ν × V2) : GR ε φ T (z - w) = GR ε φ T z - GR ε φ T w ∧
    GA ε φ T (z - w) = GA ε φ T z - GA ε φ T w := by
  constructor
  · simp only [GR, Fin.sum_univ_two, Prod.fst_sub, Prod.snd_sub, map_sub, PiLp.sub_apply, sub_smul]; abel
  · simp only [GA, Fin.sum_univ_two, Prod.fst_sub, Prod.snd_sub, map_sub, PiLp.sub_apply, sub_smul]; abel

/-- The difference of two values of the quadratic term. -/
theorem BQ_sub (hφ : InB ν b φ) (hT : TB T B S) (hb : 0 ≤ b) (hS : 0 ≤ S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (z w : Src ν × V2) : BQ ε φ T z z - BQ ε φ T w w = BQ ε φ T (z - w) z + BQ ε φ T w (z - w) := by
  have c := fun z w => BQ_coe hφ hT hb hS h0 h1 z w
  obtain ⟨g0, g1⟩ := GR_sub (ε := ε) (φ := φ) T z w
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (BQ ε φ T z z) (BQ ε φ T w w), Lp.coeFn_add (BQ ε φ T (z - w) z) (BQ ε φ T w (z - w)),
    c z z, c w w, c (z - w) z, c w (z - w), vv_sub (ε := ε) (φ := φ) T z w 0, vv_sub (ε := ε) (φ := φ) T z w 1,
    Lp.coeFn_sub (GR ε φ T z) (GR ε φ T w), Lp.coeFn_sub (GA ε φ T z) (GA ε φ T w)]
    with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  rw [a1, a2, Pi.sub_apply, Pi.add_apply, a3, a4, a5, a6, a7, a8, g0, g1, a9, a10, Pi.sub_apply, Pi.sub_apply]
  simp only [sub_smul, smul_sub]
  abel

/-- The bilinear form on the diagonal is the quadratic term of the correction. -/
theorem BQ_corr (hφ : InB ν b φ) (hT : TB T B S) (hb : 0 ≤ b) (hS : 0 ≤ S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (z : Src ν × V2) : ∀ᵐ x ∂chartMeasure ν, ∀ i, BQ ε φ T z z x i = corrQuad ε φ T z i x := by
  have r := fun l => srcOf_coe (hφ.rad ε h0 h1 l).1
  have a := fun l => srcOf_coe (hφ.ax ε h0 h1 l).1
  set R := fun l => srcOf ν (fun i x => √x.2.2 * radial ε (vel ε (φ l) i) x) with hR
  set A := fun l => srcOf ν (fun i x => √x.2.2 * pd 1 (vel ε (φ l) i) x) with hA
  have eR : GR ε φ T z = z.2 0 • R 0 + z.2 1 • R 1 + T.rad z.1 := by rw [GR, Fin.sum_univ_two]
  have eA : GA ε φ T z = z.2 0 • A 0 + z.2 1 • A 1 + T.ax z.1 := by rw [GA, Fin.sum_univ_two]
  filter_upwards [BQ_coe hφ hT hb hS h0 h1 z z, r 0, r 1, a 0, a 1, ae_ages ν,
    Lp.coeFn_add (z.2 0 • R 0 + z.2 1 • R 1) (T.rad z.1), Lp.coeFn_add (z.2 0 • R 0) (z.2 1 • R 1),
    Lp.coeFn_smul (z.2 0) (R 0), Lp.coeFn_smul (z.2 1) (R 1),
    Lp.coeFn_add (z.2 0 • A 0 + z.2 1 • A 1) (T.ax z.1), Lp.coeFn_add (z.2 0 • A 0) (z.2 1 • A 1),
    Lp.coeFn_smul (z.2 0) (A 0), Lp.coeFn_smul (z.2 1) (A 1)] with x c r0 r1 a0 a1 hx s1 s2 s3 s4 t1 t2 t3 t4 i
  have hs : 0 < x.2.2 := hx
  have hu : 0 < √x.2.2 := Real.sqrt_pos.2 hs
  have q : x.2.2 = √x.2.2 * √x.2.2 := (Real.mul_self_sqrt hs.le).symm
  have k1 : GR ε φ T z x i = √x.2.2 * (∑ l, z.2 l * radial ε (vel ε (φ l) i) x + T.rad z.1 x i / √x.2.2) := by
    rw [eR, s1, Pi.add_apply, s2, Pi.add_apply, s3, s4, Fin.sum_univ_two]
    simp only [PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [r0 i, r1 i]
    field_simp
  have k2 : GA ε φ T z x i = √x.2.2 * (∑ l, z.2 l * pd 1 (vel ε (φ l) i) x + T.ax z.1 x i / √x.2.2) := by
    rw [eA, t1, Pi.add_apply, t2, Pi.add_apply, t3, t4, Fin.sum_univ_two]
    simp only [PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [a0 i, a1 i]
    field_simp
  rw [c, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, k1, k2, corrQuad, vv, vv]
  have fin : ∀ u s V0 V1 X Y : ℝ, s = u * u → u * V0 * (u * X) + u * V1 * (u * Y) = s * (V0 * X + V1 * Y) := by
    intro u s V0 V1 X Y h; rw [h]; ring
  exact fin _ _ _ _ _ _ q

end NoFeller.RayC
