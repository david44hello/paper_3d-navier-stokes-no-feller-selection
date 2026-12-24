-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PointZero
public import NoFeller.LocalPath.CPath
import Mathlib

@[expose] public section

/-!
# The local energy identity at one time
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

theorem sq_mem {F : Type*} [NormedAddCommGroup F] {f : E3 → F} (hf : MemLp f 2 (volume : Measure E3)) (h4 : ∫⁻ x, ‖f x‖ₑ ^ 4 < ⊤) :
    MemLp (fun x => ‖f x‖ ^ 2) 2 (volume : Measure E3) := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (volume : Measure E3) := hf.aestronglyMeasurable.norm.pow 2
  rw [memLp_two_iff_lintegral hm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h4
  rw [enorm_pow, enorm_norm, ← pow_mul]

theorem add_four (a b : ℝ≥0∞) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 4) (by norm_num)
  norm_num at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_add]

/-- The sum with a continuous field of compact support. -/
theorem four_add {f V : E3 → E3} (hf : MemLp f 2 (volume : Measure E3)) (h4 : ∫⁻ x, ‖f x‖ₑ ^ 4 < ⊤) (hV : Continuous V) (hs : HasCompactSupport V) :
    ∫⁻ x, ‖f x + V x‖ₑ ^ 4 < ⊤ := by
  have h1 : ∫⁻ x, ‖V x‖ₑ ^ 4 < ⊤ := by
    have h2 := (hV.memLp_of_hasCompactSupport (μ := (volume : Measure E3)) hs (p := 4)).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hV.aestronglyMeasurable] at h2
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h2
    rw [← ENNReal.rpow_natCast]
    norm_num
  have hm : AEMeasurable (fun x => 8 * ‖f x‖ₑ ^ 4) (volume : Measure E3) := (hf.aestronglyMeasurable.enorm.pow_const 4).const_mul 8
  calc ∫⁻ x, ‖f x + V x‖ₑ ^ 4 ≤ ∫⁻ x, (8 * ‖f x‖ₑ ^ 4 + 8 * ‖V x‖ₑ ^ 4) := lintegral_mono fun x =>
        (pow_le_pow_left₀ zero_le (enorm_add_le _ _) 4).trans (add_four _ _)
    _ = 8 * (∫⁻ x, ‖f x‖ₑ ^ 4) + 8 * ∫⁻ x, ‖V x‖ₑ ^ 4 := by
        rw [lintegral_add_left' hm, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) h4, ENNReal.mul_lt_top (by norm_num) h1⟩

/-- Products of square integrable functions. -/
theorem mul_int {f g : E3 → ℝ} (hf : MemLp f 2 (volume : Measure E3)) (hg : MemLp g 2 (volume : Measure E3)) : Integrable fun x => f x * g x := by
  have h := int_inner hf hg
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

section

variable {χ p pV : E3 → ℝ} {V dV w u : E3 → E3} {g D : Fin 3 → E3 → E3}

/-- `∇χ · u` is square integrable. -/
theorem Wt.dmem (hχ : Wt χ) (hu : MemLp u 2 (volume : Measure E3)) : MemLp (fun x => ∑ j, dw χ j x * u x j) 2 (volume : Measure E3) :=
  memLp_finsetSum _ fun j _ => cs_smul (coord_mem hu j) (hχ.dcont j) (hχ.dcompact j)

theorem Wt.lap_int (hχ : Wt χ) (hu : MemLp u 2 (volume : Measure E3)) : Integrable fun x => ‖u x‖ ^ 2 / 2 * lapS χ x := by
  have hl : MemLp (fun x => lapS χ x • u x) 2 (volume : Measure E3) := by
    have h1 := isTest_lapS (D := Dom.space) (φ := χ) ⟨hχ.smooth, fun _ => hχ.compact, fun h => absurd rfl h⟩
    exact cs_smul hu h1.smooth.continuous (h1.support rfl)
  refine ((int_inner hl hu).const_mul (1 / 2)).congr (Eventually.of_forall fun x => ?_)
  simp only [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  ring

/-- The flux terms of the energy inequality of `u`. -/
theorem flux_int (hχ : Wt χ) (hu : MemLp u 2 (volume : Measure E3)) (h4 : ∫⁻ x, ‖u x‖ₑ ^ 4 < ⊤) (hp : MemLp p 2 (volume : Measure E3)) :
    Integrable fun x => ‖u x‖ ^ 2 / 2 * lapS χ x + (‖u x‖ ^ 2 / 2 + p x) * ∑ j, dw χ j x * u x j := by
  have h1 : MemLp (fun x => ‖u x‖ ^ 2 / 2 + p x) 2 (volume : Measure E3) := by
    refine MemLp.add ?_ hp
    have := (sq_mem hu h4).const_mul (1 / 2)
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).1 this
    ring
  exact (hχ.lap_int hu).add (mul_int h1 (hχ.dmem hu))

theorem grad_int (hχ : Wt χ) (hg : ∀ j, MemLp (g j) 2 (volume : Measure E3)) : Integrable fun x => χ x * ∑ j, ‖g j x‖ ^ 2 := by
  have h1 : ∀ j, Integrable fun x => (inner ℝ (χ x • g j x) (g j x) : ℝ) := fun j =>
    int_inner (cs_smul (hg j) hχ.smooth.continuous hχ.compact) (hg j)
  refine (integrable_finsetSum Finset.univ fun j _ => h1 j).congr (Eventually.of_forall fun x => ?_)
  simp only [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  rw [Finset.mul_sum]

/-- The integrand of the linear and quadratic flux terms. -/
theorem quad_int (hχ : Wt χ) (hV : Bgf V) (hw : MemLp w 2 (volume : Measure E3)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure E3))
    (hD : ∀ j, MemLp (D j) 2 (volume : Measure E3)) :
    Integrable fun x => ∑ j, (inner ℝ (w x j • V x + V x j • w x + D j x) (χ x • g j x + dw χ j x • w x) : ℝ) := by
  refine integrable_finsetSum _ fun j _ => int_inner (((cs_vec (coord_mem hw j) hV.smooth.continuous hV.compact).add ?_).add (hD j))
    ((cs_smul (hg j) hχ.smooth.continuous hχ.compact).add (cs_smul hw (hχ.dcont j) (hχ.dcompact j)))
  exact cs_smul hw (contDiff_coord hV.smooth j).continuous (compact_of_zero_far (R := 1 / 8) fun y hy => by
    rw [show V y = 0 from zero_of_supp hV.supp (by simpa using hy.le)]
    rfl)

/-- The drift of `u` tested with a smooth field that need not be solenoidal. -/
noncomputable def driftP (u : E3 → E3) (p : E3 → ℝ) (ψ : E3 → E3) : ℝ :=
  ∫ x, (inner ℝ (u x) (lap3 ψ x) + inner ℝ (u x) (fderiv ℝ ψ x (u x)) + p x * div3 ψ x)

theorem driftP_int (hu : MemLp u 2 (volume : Measure E3)) (hp : MemLp p 2 (volume : Measure E3)) {ψ : E3 → E3} (hψ : IsSmoothCompactVec ψ) :
    Integrable fun x => (inner ℝ (u x) (lap3 ψ x) + inner ℝ (u x) (fderiv ℝ ψ x (u x)) + p x * div3 ψ x : ℝ) := by
  have h0 : Dom.space.IsTest ψ := isTest_space_vec.2 hψ
  have i1 : Integrable fun x => (inner ℝ (u x) (lap3 ψ x) : ℝ) := int_inner hu ((isTest_lap3 h0).memLp 2)
  have i2 : Integrable fun x => (inner ℝ (u x) (fderiv ℝ ψ x (u x)) : ℝ) := by
    have h1 : MemLp (fun x => ∑ j, u x j • pdv ψ j x) 2 (volume : Measure E3) :=
      memLp_finsetSum _ fun j _ => cs_vec (coord_mem hu j) (contDiff_pd hψ.1 (ej j)).continuous (hψ.2.fderiv_apply ℝ (ej j))
    refine (int_inner hu h1).congr (Eventually.of_forall fun x => ?_)
    simp only [pdv_sum]
  have i3 : Integrable fun x => p x * div3 ψ x := mul_int hp ((isTest_div3 h0).memLp 2)
  exact (i1.add i2).add i3

/-- **The local energy identity at one time.** -/
theorem slice_id (hχ : Wt χ) (hV : Bgf V) (hB : Beq V dV pV D) (hw : Fld w g) (h4 : ∫⁻ x, ‖w x‖ₑ ^ 4 < ⊤) (hp : MemLp p 2 (volume : Measure E3)) :
    -(∫ x, χ x * ∑ j, ‖g j x + pdv V j x‖ ^ 2)
      + (∫ x, (‖w x + V x‖ ^ 2 / 2 * lapS χ x + (‖w x + V x‖ ^ 2 / 2 + p x) * fderiv ℝ χ x (w x + V x)))
      - driftP (fun x => w x + V x) p (fun x => χ x • V x)
      + (∫ x, inner ℝ (V x) (χ x • dV x)) - ∫ x, inner ℝ (w x + V x) (χ x • dV x)
    = -(∫ x, χ x * ∑ j, ‖g j x‖ ^ 2) + fluxA χ V w g D fun x => p x - pV x := by
  have mV : MemLp V 2 (volume : Measure E3) := cont_mem hV.smooth.continuous hV.compact
  have mu : MemLp (fun x => w x + V x) 2 (volume : Measure E3) := hw.mem.add mV
  have mgu : ∀ j, MemLp (fun x => g j x + pdv V j x) 2 (volume : Measure E3) := fun j => (hw.gmem j).add (hV.fld.gmem j)
  have u4 := four_add hw.mem h4 hV.smooth.continuous hV.compact
  have hψ : IsSmoothCompactVec fun x => χ x • V x := test_smul hχ.smooth ⟨hV.smooth, hV.compact⟩
  have mdV : MemLp (fun x => χ x • dV x) 2 (volume : Measure E3) := cs_smul hB.dV_mem hχ.smooth.continuous hχ.compact
  have l1 := (IV.of (grad_int hχ mgu)).neg
  have l2 := IV.of (flux_int hχ mu u4 hp)
  have l3 := IV.of (driftP_int mu hp hψ)
  have l4 := IV.of (int_inner mV mdV)
  have l5 := IV.of (int_inner mu mdV)
  have L := ((l1.add l2).sub l3).add l4 |>.sub l5
  have r1 := (IV.of (grad_int hχ hw.gmem)).neg
  have r2 := IV.of ((flux_int hχ hw.mem h4 (hp.sub hB.pV_mem)).add (quad_int hχ hV hw.mem hw.gmem hB.D_mem))
  have z1 := (X_zero hχ hV hw).mul 2
  have z2 := X_zero hχ hV hV.fld
  have z3 := Y_zero hχ hV
  have z4 := (A_zero hχ hV hw hw).div 2
  have z5 := B_zero hχ hV hw hw
  have z6 := (B_zero hχ hV hw hV.fld).div 2
  have z7 := A_zero hχ hV hw hV.fld
  have z8 := (A_zero hχ hV hV.fld hV.fld).div 2
  have z9 := F_zero hχ hV hB hw
  have Z := (((z1.add z2).add z3).add ((((z4.add z5).add z6).add z7).add z8)).add z9
  have R := (r1.add r2).sub Z
  have hd : ∀ x j, fderiv ℝ (fun x => χ x • V x) x (ej j) = χ x • pdv V j x + dw χ j x • V x := fun x j =>
    fderiv_smul_app hχ.smooth hV.smooth x (ej j)
  have hl : ∀ x, lap3 (fun x => χ x • V x) x = χ x • lap3 V x + (2 : ℝ) • (∑ j, dw χ j x • pdv V j x) + lapS χ x • V x := fun x => by
    have h1 : ∀ j, fderiv ℝ (fun z => fderiv ℝ (fun x => χ x • V x) z (ej j)) x (ej j)
        = χ x • fderiv ℝ (pdv V j) x (ej j) + (2 : ℝ) • (dw χ j x • pdv V j x) + fderiv ℝ (dw χ j) x (ej j) • V x := fun j => by
      have hdw : ContDiff ℝ ∞ (dw χ j) := contDiff_pd hχ.smooth (ej j)
      have hdv : ContDiff ℝ ∞ (pdv V j) := contDiff_pd hV.smooth (ej j)
      have h2 : (fun z => fderiv ℝ (fun x => χ x • V x) z (ej j)) = fun z => χ z • pdv V j z + dw χ j z • V z := funext fun z => hd z j
      have d1 : DifferentiableAt ℝ (fun z => χ z • pdv V j z) x := (hχ.smooth.smul hdv).differentiable (by simp) x
      have d2 : DifferentiableAt ℝ (fun z => dw χ j z • V z) x := (hdw.smul hV.smooth).differentiable (by simp) x
      rw [h2, fderiv_fun_add d1 d2, _root_.add_apply, fderiv_smul_app hχ.smooth hdv, fderiv_smul_app hdw hV.smooth, two_smul]
      change _ + dw χ j x • pdv V j x + (dw χ j x • pdv V j x + _) = _
      abel
    have h3 : lap3 V x = ∑ j, fderiv ℝ (pdv V j) x (ej j) := rfl
    have h4 : lapS χ x = ∑ j, fderiv ℝ (dw χ j) x (ej j) := rfl
    change ∑ j, fderiv ℝ (fun z => fderiv ℝ (fun x => χ x • V x) z (ej j)) x (ej j) = _
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h4, Finset.smul_sum, Finset.smul_sum, Finset.sum_smul]
  have hdv : ∀ x, div3 (fun x => χ x • V x) x = ∑ j, dw χ j x * V x j := fun x => by
    have h1 := hV.div x
    rw [div3_pdv] at h1
    rw [div3_pdv]
    simp only [pdv, hd, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination (χ x) * h1
  have hff : ∀ x v, fderiv ℝ (fun x => χ x • V x) x v = ∑ j, v j • (χ x • pdv V j x + dw χ j x • V x) := fun x v => by
    rw [clm_eq_sum (fderiv ℝ (fun x => χ x • V x) x) v]
    exact Finset.sum_congr rfl fun j _ => by rw [hd]
  have E := (L.congr fun x => by
    have h1 := alg_all (χ x) (lapS χ x) (p x) (pV x) (fun j => dw χ j x) (V x) (dV x) (lap3 V x) (w x) (fun j => pdv V j x) (fun j => g j x) (fun j => D j x)
    rw [hl x, hdv x, hff x]
    simp only [inner_sum, inner_smul_right (𝕜 := ℝ) (w x + V x) (χ x • pdv V _ x + dw χ _ x • V x)]
    exact h1).val.symm.trans (R.congr fun x => rfl).val
  have e1 : ∀ (u : E3 → E3) (p : E3 → ℝ), (fun x => ‖u x‖ ^ 2 / 2 * lapS χ x + (‖u x‖ ^ 2 / 2 + p x) * fderiv ℝ χ x (u x))
      = fun x => ‖u x‖ ^ 2 / 2 * lapS χ x + (‖u x‖ ^ 2 / 2 + p x) * ∑ j, dw χ j x * u x j := fun u p => funext fun x => by rw [Wt.fderiv_sum]
  have e2 : fluxA χ V w g D (fun x => p x - pV x) = ∫ x, ((‖w x‖ ^ 2 / 2 * lapS χ x + (‖w x‖ ^ 2 / 2 + (p x - pV x)) * ∑ j, dw χ j x * w x j)
      + ∑ j, inner ℝ (w x j • V x + V x j • w x + D j x) (χ x • g j x + dw χ j x • w x)) := by
    rw [fluxA]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [Wt.fderiv_sum x (w x)]
    rfl
  rw [e1, e2, driftP]
  simp only [mul_zero, zero_div, add_zero, sub_zero] at E
  exact E

end

end NoFeller.Pth
