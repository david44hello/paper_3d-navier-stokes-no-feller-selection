-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.ContRep

@[expose] public section

/-!
# Weak solutions of the Navier--Stokes equations have a representative that is a mild solution
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The norm of a vector is at most the sum of its components. -/
theorem norm_le_sum3 (vv : E3) : ‖vv‖ ≤ ∑ i, |vv i| := by
  have h : vv = ∑ i : Fin 3, vv i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
    ext l; fin_cases l <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]; simp

/-- The bilinear map `(u, w) ↦ -k(z) : u ⊗ w` of the mild formulation. -/
noncomputable def KO (z : E3) : Bil E3 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u w : E3 => (WithLp.toLp 2 fun i => -∑ j, ∑ k, kker i j k z * (u j * w k) : E3))
      (fun u u' w => by
        ext i
        simp only [PiLp.add_apply, ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
      (fun c u w => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
      (fun u w w' => by
        ext i
        simp only [PiLp.add_apply, ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
      (fun c u w => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring))
    (∑ i, ∑ j, ∑ k, |kker i j k z|) (fun u w => by
      rw [LinearMap.mk₂_apply]
      refine (norm_le_sum3 _).trans ?_
      simp only [abs_neg, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => ?_))
      rw [abs_mul, abs_mul, mul_assoc]
      have h1 : |u j| ≤ ‖u‖ := PiLp.norm_apply_le u j
      have h2 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
      gcongr)

theorem KO_apply (z u w : E3) (i : Fin 3) : KO z u w i = -∑ j, ∑ k, kker i j k z * (u j * w k) := rfl

/-- The majorant of the kernel. -/
noncomputable def kO (z : E3) : ℝ := ∑ i, ∑ j, ∑ k, |kker i j k z|

theorem measurable_toLp3 {Al : Type} [MeasurableSpace Al] {ff : Fin 3 → Al → ℝ}
    (h : ∀ i, Measurable (ff i)) : Measurable fun a => (WithLp.toLp 2 fun i => ff i a : E3) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.2 h)

theorem measurable_coord3 {Al : Type} [MeasurableSpace Al] {ff : Al → E3} (h : Measurable ff) (i : Fin 3) :
    Measurable fun a => ff a i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable.comp h

theorem ker_KO : Ker KO kO where
  sm hg hu hw := by
    refine Measurable.stronglyMeasurable (measurable_toLp3 fun i => Measurable.neg ?_)
    refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => ?_
    exact ((sm_kker i j k).measurable.comp hg).mul ((measurable_coord3 hu.measurable j).mul
      (measurable_coord3 hw.measurable k))
  int := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => (integrable_kker i j k).abs
  meas := Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun k _ => (sm_kker i j k).measurable.abs
  le z := LinearMap.mkContinuous₂_norm_le _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) _

theorem coord_int {Al : Type} [MeasurableSpace Al] {mu : Measure Al} {ff : Al → E3} (h : Integrable ff mu)
    (i : Fin 3) : (∫ a, ff a ∂mu) i = ∫ a, ff a i ∂mu :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).integral_comp_comm h).symm

/-- The product tensor of a vector field. -/
def tns (vv : ℝ → E3 → E3) (r : ℝ) (x : E3) (j k : Fin 3) : ℝ := vv r x j * vv r x k

/-- Components of the potential of the bilinear kernel. -/
theorem pot_KO {vv : ℝ → E3 → E3} (sm : StronglyMeasurable (Function.uncurry vv)) {aa bb MM : ℝ}
    (hM : 0 ≤ MM) (hb : ∀ t ∈ Ioo aa bb, ∀ x, ‖vv t x‖ ≤ MM) {tau tt : ℝ} (h0 : 0 ≤ tau)
    (h1 : aa ≤ tt - tau) (h2 : tt ≤ bb) (x : E3) (i : Fin 3) :
    pot (fun z r x => KO z (vv r x) (vv r x)) tau tt x i = -ptn (tns vv) i tau tt x := by
  have hd := dom1_bil ker_KO sm sm hM hb hb
  rw [pot, coord_int (hd.integrableOn h0 h1 h2 x)]
  have hi : ∀ j k, IntegrableOn (fun pp : ℝ × E3 => (√pp.1)⁻¹ • (kker i j k pp.2 *
      tns vv (tt - pp.1) (x - √pp.1 • pp.2) j k)) (Ioo (0 : ℝ) tau ×ˢ (univ : Set E3)) := fun j k => by
    have hd2 : Dom1 aa bb (fun z r x => kker i j k z * tns vv r x j k) fun z => |kker i j k z| * (MM * MM) :=
      ⟨(((sm_kker i j k).measurable.comp measurable_fst).mul (((measurable_coord3 sm.measurable j).mul
        (measurable_coord3 sm.measurable k)).comp measurable_snd)).stronglyMeasurable,
        (integrable_kker i j k).abs.mul_const _, (sm_kker i j k).measurable.abs.mul_const _,
        fun z r hr x => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [tns, norm_mul]
          have a1 := (PiLp.norm_apply_le (vv r x) j).trans (hb r hr x)
          have a2 := (PiLp.norm_apply_le (vv r x) k).trans (hb r hr x)
          exact mul_le_mul a1 a2 (norm_nonneg _) hM⟩
    exact hd2.integrableOn h0 h1 h2 x
  have e : ∀ pp : ℝ × E3, ((√pp.1)⁻¹ • KO pp.2 (vv (tt - pp.1) (x - √pp.1 • pp.2))
      (vv (tt - pp.1) (x - √pp.1 • pp.2)) : E3) i
      = -∑ j, ∑ k, (√pp.1)⁻¹ • (kker i j k pp.2 * tns vv (tt - pp.1) (x - √pp.1 • pp.2) j k) := fun pp => by
    rw [PiLp.smul_apply, KO_apply]
    simp only [smul_eq_mul, mul_neg, Finset.mul_sum, tns]
  simp only [e]
  rw [integral_neg, integral_finset_sum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ => hi j k]
  rfl

theorem ht_coord {ff : E3 → E3} {BB : ℝ} (h : CB ff BB) (tt : ℝ) (x : E3) (i : Fin 3) :
    ht tt ff x i = ht tt (fun y => ff y i) x := by
  rw [ht, coord_int (h.integrable _ _ integrable_gs), ht]; rfl

end NoFeller.Ray
