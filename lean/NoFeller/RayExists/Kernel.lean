-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.Heat

@[expose] public section

/-!
# The kernel of `e^{aΔ} P div`

`(e^{aΔ} P div F)_i (x) = a^{-1/2} ∑_{jk} ∫ kker i j k (z) F_{jk}(x - √a z) dz` with an integrable
kernel. It is `δ_{ij} ∂_k g + ∫_1^∞ r^{-3} (∂_i ∂_j ∂_k g)(z/√r) dr`.
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The unit vectors. -/
noncomputable abbrev ue (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

/-- The Kronecker symbol. -/
def dl (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The polynomials of the derivatives of the Gaussian. -/
noncomputable def pa (k : Fin 3) (z : E3) : ℝ := -(z k / 2)
/-- Second order. -/
noncomputable def pb (j k : Fin 3) (z : E3) : ℝ := z j * z k / 4 - dl j k / 2
/-- Third order. -/
noncomputable def pc (i j k : Fin 3) (z : E3) : ℝ :=
  (dl i j * z k + dl i k * z j) / 4 - z i / 2 * pb j k z
/-- Fourth order. -/
noncomputable def pe (l i j k : Fin 3) (z : E3) : ℝ :=
  (dl i j * dl l k + dl i k * dl l j) / 4 - dl l i / 2 * pb j k z
    - z i / 2 * ((dl l j * z k + dl l k * z j) / 4) - z l / 2 * pc i j k z

/-- `∂_k g`. -/
noncomputable def ga (k : Fin 3) (z : E3) : ℝ := pa k z * gs z
/-- `∂_j ∂_k g`. -/
noncomputable def gb (j k : Fin 3) (z : E3) : ℝ := pb j k z * gs z
/-- `∂_i ∂_j ∂_k g`. -/
noncomputable def gc (i j k : Fin 3) (z : E3) : ℝ := pc i j k z * gs z
/-- `∂_l ∂_i ∂_j ∂_k g`. -/
noncomputable def ge (l i j k : Fin 3) (z : E3) : ℝ := pe l i j k z * gs z

theorem hasFDerivAt_coord (k : Fin 3) (z : E3) :
    HasFDerivAt (fun y : E3 => y k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt

theorem contDiff_coord3 (k : Fin 3) : ContDiff ℝ ∞ fun z : E3 => z k :=
  (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff

theorem contDiff_pa (k : Fin 3) : ContDiff ℝ ∞ (pa k) := ((contDiff_coord3 k).div_const 2).neg
theorem contDiff_pb (j k : Fin 3) : ContDiff ℝ ∞ (pb j k) :=
  (((contDiff_coord3 j).mul (contDiff_coord3 k)).div_const 4).sub contDiff_const
theorem contDiff_pc (i j k : Fin 3) : ContDiff ℝ ∞ (pc i j k) :=
  (((contDiff_const.mul (contDiff_coord3 k)).add (contDiff_const.mul (contDiff_coord3 j))).div_const
    4).sub (((contDiff_coord3 i).div_const 2).mul (contDiff_pb j k))
theorem contDiff_pe (l i j k : Fin 3) : ContDiff ℝ ∞ (pe l i j k) :=
  ((contDiff_const.sub (contDiff_const.mul (contDiff_pb j k))).sub (((contDiff_coord3 i).div_const
    2).mul (((contDiff_const.mul (contDiff_coord3 k)).add (contDiff_const.mul
      (contDiff_coord3 j))).div_const 4))).sub (((contDiff_coord3 l).div_const 2).mul (contDiff_pc i j k))

theorem contDiff_ga (k : Fin 3) : ContDiff ℝ ∞ (ga k) := (contDiff_pa k).mul contDiff_gs
theorem contDiff_gb (j k : Fin 3) : ContDiff ℝ ∞ (gb j k) := (contDiff_pb j k).mul contDiff_gs
theorem contDiff_gc (i j k : Fin 3) : ContDiff ℝ ∞ (gc i j k) := (contDiff_pc i j k).mul contDiff_gs
theorem contDiff_ge (l i j k : Fin 3) : ContDiff ℝ ∞ (ge l i j k) :=
  (contDiff_pe l i j k).mul contDiff_gs

/-- The derivative of a polynomial times the Gaussian. -/
theorem fderiv_mul_gs {qq : E3 → ℝ} (hq : ContDiff ℝ ∞ qq) (z : E3) (i : Fin 3) :
    fderiv ℝ (fun y => qq y * gs y) z (ue i) = (fderiv ℝ qq z (ue i) - z i / 2 * qq z) * gs z := by
  rw [fderiv_fun_mul (hq.differentiable (by simp) z) (contDiff_gs.differentiable (by simp) z)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_gs]
  have : inner ℝ z (ue i) = z i := by simp [EuclideanSpace.inner_single_right]
  rw [this]; ring

theorem coord_ue (k i : Fin 3) : (ue i) k = dl i k := by
  fin_cases k <;> fin_cases i <;> simp [dl]

theorem fderiv_coord (k i : Fin 3) (z : E3) : fderiv ℝ (fun y : E3 => y k) z (ue i) = dl i k := by
  rw [(hasFDerivAt_coord k z).fderiv, ← coord_ue]; rfl

theorem fderiv_gs_ue (z : E3) (k : Fin 3) : fderiv ℝ gs z (ue k) = ga k z := by
  rw [fderiv_gs, ga, pa]
  have : inner ℝ z (ue k) = z k := by simp [EuclideanSpace.inner_single_right]
  rw [this]; ring

theorem proj_ue (k i : Fin 3) : (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) (ue i) = dl i k := coord_ue k i

theorem dl_comm (i j : Fin 3) : dl i j = dl j i := by simp only [dl, eq_comm]

theorem fderiv_ga (z : E3) (j k : Fin 3) : fderiv ℝ (ga k) z (ue j) = gb j k z := by
  have h := fderiv_mul_gs (contDiff_pa k) z j
  have h2 : fderiv ℝ (pa k) z (ue j) = -(dl j k / 2) := by
    have : HasFDerivAt (pa k) _ z := ((hasFDerivAt_coord k z).mul_const (2⁻¹ : ℝ)).neg
    rw [this.fderiv]
    simp only [neg_apply, smul_apply, smul_eq_mul, proj_ue]; ring
  rw [h2] at h
  refine h.trans ?_
  rw [gb, pb, pa]; ring

theorem fderiv_pb (z : E3) (i j k : Fin 3) :
    fderiv ℝ (pb j k) z (ue i) = (dl i j * z k + dl i k * z j) / 4 := by
  have : HasFDerivAt (pb j k) _ z := (((hasFDerivAt_coord j z).mul (hasFDerivAt_coord k z)).mul_const
    (4⁻¹ : ℝ)).sub_const (dl j k / 2)
  rw [this.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, proj_ue]; ring

theorem fderiv_gb (z : E3) (i j k : Fin 3) : fderiv ℝ (gb j k) z (ue i) = gc i j k z := by
  have h := fderiv_mul_gs (contDiff_pb j k) z i
  rw [fderiv_pb] at h
  exact h

theorem fderiv_gc (z : E3) (l i j k : Fin 3) : fderiv ℝ (gc i j k) z (ue l) = ge l i j k z := by
  have h := fderiv_mul_gs (contDiff_pc i j k) z l
  have hb : HasFDerivAt (pb j k) (fderiv ℝ (pb j k) z) z :=
    ((contDiff_pb j k).differentiable (by simp) z).hasFDerivAt
  have : HasFDerivAt (pc i j k) _ z := ((((hasFDerivAt_coord k z).const_mul (dl i j)).add
    ((hasFDerivAt_coord j z).const_mul (dl i k))).mul_const (4⁻¹ : ℝ)).sub
    (((hasFDerivAt_coord i z).mul_const (2⁻¹ : ℝ)).mul hb)
  have h2 : fderiv ℝ (pc i j k) z (ue l) = (dl i j * dl l k + dl i k * dl l j) / 4
      - dl l i / 2 * pb j k z - z i / 2 * ((dl l j * z k + dl l k * z j) / 4) := by
    rw [this.fderiv]
    simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, proj_ue]
    rw [fderiv_pb]; ring
  rw [h2] at h
  refine h.trans ?_
  rw [ge, pe]

/-- `Δ (∂_j ∂_k g) = -(5/2) ∂_j ∂_k g - (z/2) · ∇ ∂_j ∂_k g`. -/
theorem sum_ge (z : E3) (j k : Fin 3) :
    ∑ i, ge i i j k z = -(5 / 2) * gb j k z - 1 / 2 * ∑ i, z i * gc i j k z := by
  simp only [Fin.sum_univ_three, ge, gb, gc, pe, pc, pb]
  fin_cases j <;> fin_cases k <;> simp [dl] <;> ring

/-! ### Bounds -/

theorem pow_gs_le (nn : ℕ) : ∃ CC : ℝ, 0 ≤ CC ∧ ∀ z : E3,
    (1 + ‖z‖) ^ nn * gs z ≤ CC * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
  refine ⟨(4 * Real.pi) ^ (-(3 / 2) : ℝ) * (nn.factorial * 16 ^ nn * Real.exp 1), by positivity,
    fun z => ?_⟩
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : (1 + ‖z‖) ^ nn ≤ (2 * (1 + ‖z‖ ^ 2)) ^ nn :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖z‖ - 1)]) nn
  have h2 : (2 * (1 + ‖z‖ ^ 2)) ^ nn
      ≤ nn.factorial * 16 ^ nn * Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2) := by
    have h3 := Real.pow_div_factorial_le_exp ((1 + ‖z‖ ^ 2) / 8) (by positivity) nn
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : Real.exp ((1 + ‖z‖ ^ 2) / 8) ≤ Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc (2 * (1 + ‖z‖ ^ 2)) ^ nn = ((1 + ‖z‖ ^ 2) / 8) ^ nn * 16 ^ nn := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (Real.exp ((1 + ‖z‖ ^ 2) / 8) * nn.factorial) * 16 ^ nn := by gcongr
      _ ≤ ((Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2)) * nn.factorial) * 16 ^ nn := by gcongr
      _ = _ := by ring
  calc (1 + ‖z‖) ^ nn * gs z
      ≤ (nn.factorial * 16 ^ nn * Real.exp 1 * Real.exp (1 / 8 * ‖z‖ ^ 2)) * gs z :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (gs_pos z).le
    _ = (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (nn.factorial * 16 ^ nn * Real.exp 1)
        * (Real.exp (1 / 8 * ‖z‖ ^ 2) * Real.exp (-(1 / 4) * ‖z‖ ^ 2)) := by rw [gs]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Polynomial growth. -/
def PolyB (nn : ℕ) (qq : E3 → ℝ) : Prop := ∃ CC : ℝ, 0 ≤ CC ∧ ∀ z, |qq z| ≤ CC * (1 + ‖z‖) ^ nn

theorem polyB_coord (k : Fin 3) : PolyB 1 fun z => z k :=
  ⟨1, zero_le_one, fun z => by
    have : |z k| ≤ ‖z‖ := PiLp.norm_apply_le z k
    linarith [this]⟩

theorem polyB_const (nn : ℕ) (cc : ℝ) : PolyB nn fun _ => cc :=
  ⟨|cc|, abs_nonneg _, fun z => le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (by linarith [norm_nonneg z]))⟩

theorem PolyB.mul {n1 n2 : ℕ} {q1 q2 : E3 → ℝ} (h1 : PolyB n1 q1) (h2 : PolyB n2 q2) :
    PolyB (n1 + n2) fun z => q1 z * q2 z := by
  obtain ⟨C1, p1, h1⟩ := h1
  obtain ⟨C2, p2, h2⟩ := h2
  refine ⟨C1 * C2, by positivity, fun z => ?_⟩
  rw [abs_mul]
  calc |q1 z| * |q2 z| ≤ (C1 * (1 + ‖z‖) ^ n1) * (C2 * (1 + ‖z‖) ^ n2) :=
        mul_le_mul (h1 z) (h2 z) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem PolyB.mono {n1 n2 : ℕ} {q1 : E3 → ℝ} (h1 : PolyB n1 q1) (h : n1 ≤ n2) : PolyB n2 q1 := by
  obtain ⟨C1, p1, h1⟩ := h1
  exact ⟨C1, p1, fun z => (h1 z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg z]) h) p1)⟩

theorem PolyB.add {nn : ℕ} {q1 q2 : E3 → ℝ} (h1 : PolyB nn q1) (h2 : PolyB nn q2) :
    PolyB nn fun z => q1 z + q2 z := by
  obtain ⟨C1, p1, h1⟩ := h1
  obtain ⟨C2, p2, h2⟩ := h2
  refine ⟨C1 + C2, by positivity, fun z => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h1 z) (h2 z)

theorem PolyB.cmul {nn : ℕ} {q1 : E3 → ℝ} (h1 : PolyB nn q1) (cc : ℝ) : PolyB nn fun z => cc * q1 z := by
  simpa using (polyB_const 0 cc).mul h1

theorem PolyB.congr {nn : ℕ} {q1 q2 : E3 → ℝ} (h1 : PolyB nn q1) (h : ∀ z, q2 z = q1 z) :
    PolyB nn q2 := by rwa [show q2 = q1 from funext h]

theorem polyB_pa (k : Fin 3) : PolyB 4 (pa k) :=
  (((polyB_coord k).cmul (-(1 / 2))).mono (by norm_num)).congr fun z => by rw [pa]; ring

theorem polyB_pb2 (j k : Fin 3) : PolyB 2 (pb j k) :=
  ((((polyB_coord j).mul (polyB_coord k)).cmul (1 / 4)).add (polyB_const 2 (-(dl j k / 2)))).congr
    fun z => by rw [pb]; ring

theorem polyB_pb (j k : Fin 3) : PolyB 4 (pb j k) := (polyB_pb2 j k).mono (by norm_num)

theorem polyB_pc3 (i j k : Fin 3) : PolyB 3 (pc i j k) :=
  (((((polyB_coord k).cmul (dl i j / 4)).add ((polyB_coord j).cmul (dl i k / 4))).mono
    (by norm_num)).add (((polyB_coord i).mul (polyB_pb2 j k)).cmul (-(1 / 2)))).congr
      fun z => by rw [pc]; ring

theorem polyB_pc (i j k : Fin 3) : PolyB 4 (pc i j k) := (polyB_pc3 i j k).mono (by norm_num)

theorem polyB_pe (l i j k : Fin 3) : PolyB 4 (pe l i j k) :=
  ((((polyB_const 4 ((dl i j * dl l k + dl i k * dl l j) / 4)).add
    (((polyB_pb2 j k).cmul (-(dl l i / 2))).mono (by norm_num))).add
    ((((polyB_coord i).mul (((polyB_coord k).cmul (dl l j / 4)).add
      ((polyB_coord j).cmul (dl l k / 4)))).cmul (-(1 / 2))).mono (by norm_num))).add
    (((polyB_coord l).mul (polyB_pc3 i j k)).cmul (-(1 / 2)))).congr fun z => by rw [pe]; ring

/-- A polynomial times the Gaussian is bounded and integrable. -/
theorem PolyB.gauss {nn : ℕ} {qq : E3 → ℝ} (h : PolyB nn qq) (hc : Continuous qq) :
    (∃ CC : ℝ, 0 ≤ CC ∧ ∀ z, |qq z * gs z| ≤ CC) ∧ Integrable fun z => qq z * gs z := by
  obtain ⟨C1, p1, h1⟩ := h
  obtain ⟨C2, p2, h2⟩ := pow_gs_le nn
  have b : ∀ z, |qq z * gs z| ≤ C1 * C2 * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := fun z => by
    rw [abs_mul, abs_of_pos (gs_pos z)]
    calc |qq z| * gs z ≤ (C1 * (1 + ‖z‖) ^ nn) * gs z :=
          mul_le_mul_of_nonneg_right (h1 z) (gs_pos z).le
      _ = C1 * ((1 + ‖z‖) ^ nn * gs z) := by ring
      _ ≤ C1 * (C2 * Real.exp (-(1 / 8) * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h2 z) p1
      _ = _ := by ring
  refine ⟨⟨C1 * C2, by positivity, fun z => (b z).trans ?_⟩, ?_⟩
  · refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    nlinarith [sq_nonneg ‖z‖]
  · exact ((integrable_gauss (bb := 1 / 8) (by norm_num)).const_mul (C1 * C2)).mono'
      (hc.mul continuous_gs).aestronglyMeasurable (Eventually.of_forall b)

theorem ga_facts (k : Fin 3) : (∃ CC : ℝ, 0 ≤ CC ∧ ∀ z, |ga k z| ≤ CC) ∧ Integrable (ga k) := (polyB_pa k).gauss (contDiff_pa k).continuous
theorem gb_facts (j k : Fin 3) : (∃ CC : ℝ, 0 ≤ CC ∧ ∀ z, |gb j k z| ≤ CC) ∧ Integrable (gb j k) := (polyB_pb j k).gauss (contDiff_pb j k).continuous
theorem gc_facts (i j k : Fin 3) :
    (∃ CC : ℝ, 0 ≤ CC ∧ ∀ z, |gc i j k z| ≤ CC) ∧ Integrable (gc i j k) := (polyB_pc i j k).gauss (contDiff_pc i j k).continuous
theorem ge_facts (l i j k : Fin 3) :
    (∃ CC : ℝ, 0 ≤ CC ∧ ∀ z, |ge l i j k z| ≤ CC) ∧ Integrable (ge l i j k) := (polyB_pe l i j k).gauss (contDiff_pe l i j k).continuous

/-! ### The kernel -/

/-- `r^{-1/2}`. -/
noncomputable def rh (r : ℝ) : ℝ := (√r)⁻¹

theorem rh_pos {r : ℝ} (h : 0 < r) : 0 < rh r := inv_pos.2 (Real.sqrt_pos.2 h)

theorem measurable_rh : Measurable rh := by unfold rh; fun_prop

theorem rh_pow_integrable {nn : ℕ} (hn : 3 ≤ nn) : IntegrableOn (fun r => rh r ^ nn) (Ioi (1 : ℝ)) := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ (-(nn / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by
      have : (3 : ℝ) ≤ nn := by exact_mod_cast hn
      linarith) one_pos
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have h0 : (0 : ℝ) < r := one_pos.trans hr
  simp only [rh]
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.rpow_neg h0.le]
  congr 2; ring

/-- The nonlocal part of the kernel. -/
noncomputable def kb (i j k : Fin 3) (z : E3) : ℝ := ∫ r in Ioi (1 : ℝ), rh r ^ 6 * gc i j k (rh r • z)

/-- The kernel of `e^{aΔ} P div`. -/
noncomputable def kker (i j k : Fin 3) (z : E3) : ℝ := dl i j * ga k z + kb i j k z

theorem kb_joint (i j k : Fin 3) : Integrable (fun pp : ℝ × E3 => rh pp.1 ^ 6 * gc i j k (rh pp.1 • pp.2))
    ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
  have mm : Measurable fun pp : ℝ × E3 => rh pp.1 ^ 6 * gc i j k (rh pp.1 • pp.2) := by
    have := (contDiff_gc i j k).continuous.measurable
    have := measurable_rh
    fun_prop
  have hg := (gc_facts i j k).2
  rw [integrable_prod_iff mm.aestronglyMeasurable]
  have h1 : ∀ r ∈ Ioi (1 : ℝ), Integrable fun z : E3 => rh r ^ 6 * gc i j k (rh r • z) := fun r hr =>
    (hg.comp_smul (rh_pos (one_pos.trans hr)).ne').const_mul _
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono h1, ?_⟩
  refine ((rh_pow_integrable (nn := 3) le_rfl).mul_const (∫ z, ‖gc i j k z‖)).congr ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
  have h0 := rh_pos (one_pos.trans hr)
  simp only [norm_mul]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun z : E3 => ‖gc i j k z‖) (rh r)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos (by positivity)]
  field_simp

theorem integrable_kb (i j k : Fin 3) : Integrable (kb i j k) := (kb_joint i j k).integral_prod_right

theorem sm_kb (i j k : Fin 3) : StronglyMeasurable (kb i j k) := by
  have mm : Measurable fun pp : E3 × ℝ => rh pp.2 ^ 6 * gc i j k (rh pp.2 • pp.1) := by
    have := (contDiff_gc i j k).continuous.measurable
    have := measurable_rh
    fun_prop
  exact mm.stronglyMeasurable.integral_prod_right

theorem integrable_kker (i j k : Fin 3) : Integrable (kker i j k) :=
  ((ga_facts k).2.const_mul _).add (integrable_kb i j k)

theorem sm_kker (i j k : Fin 3) : StronglyMeasurable (kker i j k) :=
  ((contDiff_ga k).continuous.stronglyMeasurable.const_mul _).add (sm_kb i j k)

end NoFeller.Ray
