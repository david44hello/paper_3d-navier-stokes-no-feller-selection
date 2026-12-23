-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PtMul

@[expose] public section

/-!
# The quadratic term of the correction
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The profile with `√s`. -/
noncomputable def profR (x : Pt) : ℝ := √x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹

/-- The bounds of the inlet velocities at one viscosity. -/
structure InOk (nu : ℝ) (ph : Fin 2 → Pt → ℝ) (Ki : ℝ) : Prop where
  nonneg : 0 ≤ Ki
  sm : ∀ l, Sm (ph l)
  per : ∀ l, ∀ x ∈ ages, ph l (x.1 + cell nu, x.2) = ph l x
  vb : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l j, ∀ x ∈ ages, |√x.2.2 * vel e (ph l) j x| ≤ Ki
  rb : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l i, ∀ x ∈ ages, |√x.2.2 * radial e (vel e (ph l) i) x| ≤ Ki * profR x
  ab : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l i, ∀ x ∈ ages, |√x.2.2 * pd 1 (vel e (ph l) i) x| ≤ Ki * profR x

theorem profR_nonneg (x : Pt) : 0 ≤ profR x := by unfold profR; positivity

/-- A rapidly decaying family, times `√s`. -/
theorem dec_sqrt {ff : ℝ → ℝ → Pt → ℝ} (h : Dec ff) : ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧
    ∀ nu, 0 < nu → nu < n1 → ∀ e, 0 ≤ e → e ≤ 1 → ∀ x ∈ ages, |√x.2.2 * ff nu e x| ≤ C * nu⁻¹ ^ N * profR x := by
  obtain ⟨C, N, n1, h1, h2, h3, H⟩ := h.profile
  refine ⟨C, N, n1, h1, h2, h3, fun nu p q e e0 e1 x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have b := H nu p q e e0 e1 x hx
  rw [abs_mul, abs_of_pos hs] at b
  have b2 : |ff nu e x| ≤ C * nu⁻¹ ^ N * (((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := by
    refine le_of_mul_le_mul_left (b.trans (le_of_eq ?_)) hs
    ring
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), profR]
  calc √x.2.2 * |ff nu e x| ≤ √x.2.2 * (C * nu⁻¹ ^ N * (((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left b2 (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem profR_le_one {x : Pt} (hx : x ∈ ages) : profR x ≤ 1 := by
  have hs : 0 < x.2.2 := hx
  have h1 : √x.2.2 ≤ (1 + x.2.2) ^ 2 := by
    have : √x.2.2 ≤ 1 + x.2.2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    nlinarith
  have h2 : √x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h1
  have h3 : ((1 + |x.2.1|) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg x.2.1]))
  unfold profR
  calc _ ≤ 1 * 1 := mul_le_mul h2 h3 (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem inlet_ok {D : Train} {E : FreeResponse} (Z : FlatInverse D E) {m : ℝ} (hm : 0 < m) :
    ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧ ∀ nu, 0 < nu → nu < n1 → InOk nu (Z.inlet m nu) (C * nu⁻¹ ^ N) := by
  have hv : ∀ l i : Fin 2, SP fun nu e => vel e (Z.inlet m nu l) i := fun l i => (inlet_sp Z hm l).vel i
  have hr : ∀ l i : Fin 2, SP fun nu e => radial e (vel e (Z.inlet m nu l) i) := fun l i => by
    have := ((hv l i).pd 0).add ((((hv l i).dil.add (hv l i)).smul PB.eps).neg)
    refine cast (congrArg SP (funext fun nu => funext fun e => funext fun x => ?_)) this
    simp only [radial]; ring
  -- one constant for all families
  have key : ∀ f : Fin 3 × Fin 2 × Fin 2, ∃ (C : ℝ) (N : ℕ) (n1 : ℝ), 0 ≤ C ∧ 0 < n1 ∧ n1 ≤ 1 ∧
      ∀ nu, 0 < nu → nu < n1 → ∀ e, 0 ≤ e → e ≤ 1 → ∀ x ∈ ages,
        |√x.2.2 * ![vel e (Z.inlet m nu f.2.1) f.2.2 x, radial e (vel e (Z.inlet m nu f.2.1) f.2.2) x,
          pd 1 (vel e (Z.inlet m nu f.2.1) f.2.2) x] f.1| ≤ C * nu⁻¹ ^ N * profR x := by
    rintro ⟨k, l, i⟩
    fin_cases k
    · exact dec_sqrt (hv l i).dec
    · exact dec_sqrt (hr l i).dec
    · exact dec_sqrt ((hv l i).pd 1).dec
  choose C N n1 h1 h2 h3 h4 using key
  obtain ⟨n2, g1, g2⟩ : ∃ n2 > 0, ∀ nu, 0 < nu → nu < n2 → ∀ l, Sm (Z.inlet m nu l) := by
    obtain ⟨a0, b0, c0⟩ := (inlet_sp Z hm 0).smooth
    obtain ⟨a1, b1, c1⟩ := (inlet_sp Z hm 1).smooth
    refine ⟨min a0 a1, lt_min b0 b1, fun nu p q l => ?_⟩
    fin_cases l
    · exact c0 nu p (q.trans_le (min_le_left _ _)) 0 le_rfl zero_le_one
    · exact c1 nu p (q.trans_le (min_le_right _ _)) 0 le_rfl zero_le_one
  obtain ⟨n3, k1, k2⟩ := Z.stream_periodic
  have hne : (Finset.univ : Finset (Fin 3 × Fin 2 × Fin 2)).Nonempty := Finset.univ_nonempty
  set n0 := min (Finset.univ.inf' hne n1) (min n2 n3)
  have le1 : ∀ f, n0 ≤ n1 f := fun f => (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ f))
  refine ⟨∑ f, C f, ∑ f, N f, n0, Finset.sum_nonneg fun f _ => h1 f,
    lt_min ((Finset.lt_inf'_iff hne).2 fun f _ => h2 f) (lt_min g1 k1), (le1 (0, 0, 0)).trans (h3 _), fun nu p q => ?_⟩
  have c3 : (1 : ℝ) ≤ nu⁻¹ := (one_le_inv₀ p).2 (q.le.trans ((le1 (0, 0, 0)).trans (h3 _)))
  have up : ∀ f, C f * nu⁻¹ ^ N f ≤ (∑ f, C f) * nu⁻¹ ^ ∑ f, N f := fun f =>
    mul_le_mul (Finset.single_le_sum (fun f _ => h1 f) (Finset.mem_univ f))
      (pow_le_pow_right₀ c3 (Finset.single_le_sum (fun f _ => Nat.zero_le _) (Finset.mem_univ f))) (by positivity)
      (Finset.sum_nonneg fun f _ => h1 f)
  have all : ∀ f : Fin 3 × Fin 2 × Fin 2, ∀ e, 0 ≤ e → e ≤ 1 → ∀ x ∈ ages,
      |√x.2.2 * ![vel e (Z.inlet m nu f.2.1) f.2.2 x, radial e (vel e (Z.inlet m nu f.2.1) f.2.2) x,
        pd 1 (vel e (Z.inlet m nu f.2.1) f.2.2) x] f.1| ≤ ((∑ f, C f) * nu⁻¹ ^ ∑ f, N f) * profR x := fun f e e0 e1 x hx =>
    (h4 f nu p (q.trans_le (le1 f)) e e0 e1 x hx).trans (mul_le_mul_of_nonneg_right (up f) (profR_nonneg x))
  have K0 : 0 ≤ (∑ f, C f) * nu⁻¹ ^ ∑ f, N f := mul_nonneg (Finset.sum_nonneg fun f _ => h1 f) (by positivity)
  refine ⟨K0, g2 nu p (q.trans_le ((min_le_right _ _).trans (min_le_left _ _))), fun l x _ => ?_, fun e e0 e1 l j x hx => ?_,
    fun e e0 e1 l i x hx => all (1, l, i) e e0 e1 x hx, fun e e0 e1 l i x hx => all (2, l, i) e e0 e1 x hx⟩
  · have := k2 nu p (q.trans_le ((min_le_right _ _).trans (min_le_right _ _))) l (x.1, x.2.1)
    simp only [FlatInverse.inlet, inletOf] at this ⊢
    rw [this]
  · refine (all (0, l, j) e e0 e1 x hx).trans ?_
    exact mul_le_of_le_one_right K0 (profR_le_one hx)

/-! ### The bilinear form -/

section
variable {nu : ℝ}

/-- The velocity of the correction times `√s`. -/
noncomputable def Vv (e : ℝ) (ph : Fin 2 → Pt → ℝ) (T : Response nu) (z : Src nu × V2) (j : Fin 2) (x : Pt) : ℝ :=
  √x.2.2 * corrVal e ph T z j x

/-- The radial derivative of the correction, times `√s`. -/
noncomputable def rdS (e : ℝ) (ph : Fin 2 → Pt → ℝ) (T : Response nu) (z : Src nu × V2) : Src nu :=
  T.rad z.1 + ∑ l, z.2 l • srcOf nu fun i x => √x.2.2 * radial e (vel e (ph l) i) x

/-- The axial derivative of the correction, times `√s`. -/
noncomputable def axS (e : ℝ) (ph : Fin 2 → Pt → ℝ) (T : Response nu) (z : Src nu × V2) : Src nu :=
  T.ax z.1 + ∑ l, z.2 l • srcOf nu fun i x => √x.2.2 * pd 1 (vel e (ph l) i) x

/-- The bilinear form of the quadratic term. -/
noncomputable def QQ (e : ℝ) (ph : Fin 2 → Pt → ℝ) (T : Response nu) (z w : Src nu × V2) : Src nu :=
  pm nu (Vv e ph T z 0) (rdS e ph T w) + pm nu (Vv e ph T z 1) (axS e ph T w)

/-- The bounds of a response at one viscosity and one `ε`. -/
structure RespOk (T : Response nu) (Kd Ks : ℝ) : Prop where
  rad : ∀ F, ‖T.rad F‖ ≤ Kd * ‖F‖
  ax : ∀ F, ‖T.ax F‖ ≤ Kd * ‖F‖
  sup : ∀ F, ∀ᵐ x ∂chartMeasure nu, √x.2.2 * ‖T.val F x‖ ≤ Ks * ‖F‖

variable {e Ki Kd Ks : ℝ} {ph : Fin 2 → Pt → ℝ} {T : Response nu}

theorem src_parts {C0 : ℝ} (hC0 : ∀ nu, 0 < nu → ∀ (f : Fin 2 → Pt → ℝ) (A : ℝ), 0 ≤ A →
      (∀ i, ContinuousOn (f i) ages) → (∀ i, ∀ x ∈ ages, |f i x| ≤ A * (√x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹)) →
      MemLp (fun x => (WithLp.toLp 2 fun i => f i x : V2)) pX (chartMeasure nu) ∧ ‖srcOf nu f‖ ≤ C0 * A)
    (hn : 0 < nu) (h : InOk nu ph Ki) (he : 0 ≤ e) (he1 : e ≤ 1) (l : Fin 2) :
    (MemLp (pr fun i x => √x.2.2 * radial e (vel e (ph l) i) x) pX (chartMeasure nu) ∧
      ‖srcOf nu fun i x => √x.2.2 * radial e (vel e (ph l) i) x‖ ≤ C0 * Ki) ∧
    (MemLp (pr fun i x => √x.2.2 * pd 1 (vel e (ph l) i) x) pX (chartMeasure nu) ∧
      ‖srcOf nu fun i x => √x.2.2 * pd 1 (vel e (ph l) i) x‖ ≤ C0 * Ki) :=
  ⟨hC0 nu hn _ Ki h.nonneg (fun i => (((pf_vel (h.sm l) i).radial.smul sm_sqrt).sm e).continuousOn)
      fun i x hx => h.rb e he he1 l i x hx,
    hC0 nu hn _ Ki h.nonneg (fun i => ((((pf_vel (h.sm l) i).pd 1).smul sm_sqrt).sm e).continuousOn)
      fun i x hx => h.ab e he he1 l i x hx⟩

theorem abs_coord_le (z : Src nu × V2) (l : Fin 2) : |z.2 l| ≤ ‖z‖ :=
  (PiLp.norm_apply_le z.2 l).trans (norm_snd_le z)

theorem Vv_bdd (h : InOk nu ph Ki) (hT : RespOk T Kd Ks) (hK : 0 ≤ Ks) (he : 0 ≤ e) (he1 : e ≤ 1) (z : Src nu × V2) (j : Fin 2) :
    Bdd nu (Vv e ph T z j) ((2 * Ki + Ks) * ‖z‖) := by
  constructor
  · have m1 : AEStronglyMeasurable (fun x : Pt => ∑ l, z.2 l * (√x.2.2 * vel e (ph l) j x)) (chartMeasure nu) := by
      refine aesm_of_continuousOn ?_ nu
      exact continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (((pf_vel (h.sm l) j).smul sm_sqrt).sm e).continuousOn
    have m2 : AEStronglyMeasurable (fun x : Pt => √x.2.2 * T.val z.1 x j) (chartMeasure nu) := by
      have a : Measurable fun x : Pt => √x.2.2 := by fun_prop
      exact a.aestronglyMeasurable.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
        (Lp.memLp _).aestronglyMeasurable)
    refine (m1.add m2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Vv, corrVal, Fin.sum_univ_two]; ring
  · filter_upwards [hT.sup z.1, ae_ages nu] with x hx hx2
    have e1 : Vv e ph T z j x = z.2 0 * (√x.2.2 * vel e (ph 0) j x) + z.2 1 * (√x.2.2 * vel e (ph 1) j x)
        + √x.2.2 * T.val z.1 x j := by
      simp only [Vv, corrVal, Fin.sum_univ_two]; ring
    have b : ∀ l, |z.2 l * (√x.2.2 * vel e (ph l) j x)| ≤ ‖z‖ * Ki := fun l => by
      rw [abs_mul]; exact mul_le_mul (abs_coord_le z l) (h.vb e he he1 l j x hx2) (abs_nonneg _) (norm_nonneg _)
    have b2 : |√x.2.2 * T.val z.1 x j| ≤ Ks * ‖z‖ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (T.val z.1 x) j) (Real.sqrt_nonneg _)).trans (hx.trans ?_)
      exact mul_le_mul_of_nonneg_left (norm_fst_le z) hK
    rw [e1]
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
    nlinarith [b 0, b 1, b2]

theorem Vv_sub (z w : Src nu × V2) (j : Fin 2) :
    ∀ᵐ x ∂chartMeasure nu, Vv e ph T (z - w) j x = Vv e ph T z j x - Vv e ph T w j x := by
  have h1 : T.val (z - w).1 = T.val z.1 - T.val w.1 := by rw [Prod.fst_sub, map_sub]
  filter_upwards [Lp.coeFn_sub (T.val z.1) (T.val w.1)] with x hx
  simp only [Vv, corrVal, h1, hx, Pi.sub_apply, PiLp.sub_apply, Prod.snd_sub, Fin.sum_univ_two]
  ring

theorem rdS_sub (z w : Src nu × V2) : rdS e ph T (z - w) = rdS e ph T z - rdS e ph T w := by
  simp only [rdS, Prod.fst_sub, map_sub, Prod.snd_sub, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

theorem axS_sub (z w : Src nu × V2) : axS e ph T (z - w) = axS e ph T z - axS e ph T w := by
  simp only [axS, Prod.fst_sub, map_sub, Prod.snd_sub, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

theorem lin_norm {F0 : Src nu} {G : Fin 2 → Src nu} {z : Src nu × V2} {K1 K2 : ℝ} (h0 : ‖F0‖ ≤ K1 * ‖z.1‖) (hK1 : 0 ≤ K1)
    (h1 : ∀ l, ‖G l‖ ≤ K2) : ‖F0 + ∑ l, z.2 l • G l‖ ≤ (K1 + 2 * K2) * ‖z‖ := by
  have b : ∀ l, ‖z.2 l • G l‖ ≤ ‖z‖ * K2 := fun l => by
    rw [norm_smul]
    exact mul_le_mul (abs_coord_le z l) (h1 l) (norm_nonneg _) (norm_nonneg _)
  rw [Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ((add_le_add h0 (norm_add_le _ _)).trans ?_)
  have := mul_le_mul_of_nonneg_left (norm_fst_le z) hK1
  linarith [b 0, b 1]

end

end NoFeller.Ray
