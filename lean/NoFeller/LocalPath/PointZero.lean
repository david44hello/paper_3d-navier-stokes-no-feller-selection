-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LocalPath.PointInt
import Mathlib

@[expose] public section

/-!
# The divergence terms of the local energy identity
-/

namespace NoFeller.Pth

open MeasureTheory Set Filter NoFeller.Stp NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- A square integrable function times a continuous field of compact support. -/
theorem cs_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → ℝ} (hf : MemLp f 2 (volume : Measure E3)) {c : E3 → F}
    (hc : Continuous c) (hs : HasCompactSupport c) : MemLp (fun x => f x • c x) 2 (volume : Measure E3) := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  refine hf.of_le_mul (c := C) (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem coord_mem {f : E3 → E3} (hf : MemLp f 2 (volume : Measure E3)) (j : Fin 3) : MemLp (fun x => f x j) 2 (volume : Measure E3) := by
  refine hf.of_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (f x) j)

theorem fin3_mem {f : Fin 3 → E3 → E3} (hf : ∀ j, MemLp (f j) 2 (volume : Measure E3)) : MemLp (fun x => ∑ j, f j x) 2 (volume : Measure E3) :=
  memLp_finsetSum _ fun j _ => hf j

theorem Wt.fderiv_sum {χ : E3 → ℝ} (x v : E3) : fderiv ℝ χ x v = ∑ j, dw χ j x * v j := by
  rw [clm_eq_sum (fderiv ℝ χ x) v]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm, dw]

theorem pdv_sum (V : E3 → E3) (x v : E3) : fderiv ℝ V x v = ∑ j, v j • pdv V j x := clm_eq_sum (fderiv ℝ V x) v

theorem div3_pdv (V : E3 → E3) (x : E3) : div3 V x = pdv V 0 x 0 + pdv V 1 x 1 + pdv V 2 x 2 := by
  rw [div3, Fin.sum_univ_three]
  rfl

section

variable {χ : E3 → ℝ} {V w φ : E3 → E3} {g φ' : Fin 3 → E3 → E3}

theorem Bgf.coef (hV : Bgf V) {c : E3 → ℝ} (hc : Continuous c) (j : Fin 3) :
    Continuous (fun x => c x * V x j) ∧ HasCompactSupport fun x => c x * V x j :=
  ⟨hc.mul (contDiff_coord hV.smooth j).continuous, compact_of_zero_far (R := 1 / 8) fun y hy => by
    rw [show V y = 0 from zero_of_supp hV.supp (by simpa using hy.le)]
    simp⟩

theorem A_test (hχ : Wt χ) (hV : Bgf V) (hw : Fld w g) (hφ : CTest φ) :
    ∫ x, Apt (χ x) (fun j => dw χ j x) (V x) (w x) (φ x) (fun j => g j x) (fun j => fderiv ℝ φ x (ej j)) = 0 := by
  have hc : ∀ j, ContDiff ℝ ∞ fun x => χ x * V x j := fun j => hχ.smooth.mul (contDiff_coord hV.smooth j)
  have hη : ∀ j, IsSmoothCompactVec fun x => (χ x * V x j) • φ x := fun j => ⟨(hc j).smul hφ.1.1, cpt_smul _ hφ.1.2⟩
  have hs : ∀ j, tsupport (fun x => (χ x * V x j) • φ x) ⊆ Metric.ball 0 (1 / 4) := fun j => by
    have h0 : Function.support (fun x => (χ x * V x j) • φ x) ⊆ Function.support φ := fun x hx h0 =>
      (Function.mem_support.1 hx) (by simp only [h0, smul_zero])
    exact (closure_mono h0).trans hφ.2
  have hd : ∀ j x, fderiv ℝ (fun x => (χ x * V x j) • φ x) x (ej j)
      = (χ x * V x j) • fderiv ℝ φ x (ej j) + (χ x * pdv V j x j + dw χ j x * V x j) • φ x := fun j x => by
    rw [fderiv_smul_app (hc j) hφ.1.1]
    congr 2
    have h1 := fderiv_smul_app hχ.smooth (contDiff_coord hV.smooth j) x (ej j)
    simp only [smul_eq_mul] at h1
    rw [h1, fderiv_coord hV.smooth]
    rfl
  have h1 : ∀ j, IV (fun x => (inner ℝ (g j x) ((χ x * V x j) • φ x) : ℝ)
      + inner ℝ (w x) (fderiv ℝ (fun x => (χ x * V x j) • φ x) x (ej j))) 0 := fun j => by
    have i1 : Integrable fun x => (inner ℝ (g j x) ((χ x * V x j) • φ x) : ℝ) := integrable_inner_test' (hw.gmem j) (hη j).1.continuous (hη j).2
    have i2 : Integrable fun x => (inner ℝ (w x) (fderiv ℝ (fun x => (χ x * V x j) • φ x) x (ej j)) : ℝ) :=
      integrable_inner_test' hw.mem (contDiff_pd (hη j).1 (ej j)).continuous ((hη j).2.fderiv_apply ℝ (ej j))
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2, hw.wg j _ (hη j) (hs j)]
    ring
  have h2 := (IV.sum h1).val
  rw [Finset.sum_const_zero] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 := hV.div x
  rw [div3_pdv] at h3
  simp only [hd, Apt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (-(χ x) * (w x 0 * φ x 0 + w x 1 * φ x 1 + w x 2 * φ x 2)) * h3

theorem A_zero (hχ : Wt χ) (hV : Bgf V) (hw : Fld w g) (hφ : Fld φ φ') :
    IV (fun x => Apt (χ x) (fun j => dw χ j x) (V x) (w x) (φ x) (fun j => g j x) (fun j => φ' j x)) 0 := by
  have m1 : ∀ j, MemLp (fun x => (χ x * V x j) • g j x) 2 (volume : Measure E3) := fun j =>
    cs_smul (hw.gmem j) (hV.coef hχ.smooth.continuous j).1 (hV.coef hχ.smooth.continuous j).2
  have m2 : ∀ j, MemLp (fun x => (dw χ j x * V x j) • w x) 2 (volume : Measure E3) := fun j =>
    cs_smul hw.mem (hV.coef (hχ.dcont j) j).1 (hV.coef (hχ.dcont j) j).2
  have m3 : ∀ j, MemLp (fun x => (χ x * V x j) • w x) 2 (volume : Measure E3) := fun j =>
    cs_smul hw.mem (hV.coef hχ.smooth.continuous j).1 (hV.coef hχ.smooth.continuous j).2
  have h := hφ.dens.zero hφ.mem hφ.gmem (f₀ := fun x => (∑ j, (χ x * V x j) • g j x) + ∑ j, (dw χ j x * V x j) • w x)
    (f := fun j x => (χ x * V x j) • w x) ((fin3_mem m1).add (fin3_mem m2)) m3
    (fun x hx => by simp [hχ.zero hx, hχ.dzero _ hx]) (fun j x hx => by simp [hχ.zero hx]) fun ψ hψ _ => by
      rw [← A_test hχ hV hw hψ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Apt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  refine h.congr fun x => ?_
  simp only [Apt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem B_test (hχ : Wt χ) (hV : Bgf V) (hw : Fld w g) (hφ : CTest φ) :
    ∫ x, Bpt (χ x) (fun j => dw χ j x) (V x) (w x) (φ x) (fun j => pdv V j x) (fun j => fderiv ℝ φ x (ej j)) = 0 := by
  have hc : ContDiff ℝ ∞ fun x => (inner ℝ (V x) (φ x) : ℝ) := hV.smooth.inner ℝ hφ.1.1
  have h1 := hw.div (fun x => χ x • (inner ℝ (V x) (φ x) : ℝ)) (hχ.smooth.smul hc) (cpt_smul' _ hχ.compact)
    ((supp_smul χ _).trans (hχ.supp.trans (Metric.ball_subset_ball (by norm_num))))
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [fderiv_smul_app hχ.smooth hc, fderiv_inner_apply' hV.smooth hφ.1.1, Wt.fderiv_sum, pdv_sum V, clm_eq_sum (fderiv ℝ φ x) (w x)]
  simp only [Bpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem B_zero (hχ : Wt χ) (hV : Bgf V) (hw : Fld w g) (hφ : Fld φ φ') :
    IV (fun x => Bpt (χ x) (fun j => dw χ j x) (V x) (w x) (φ x) (fun j => pdv V j x) (fun j => φ' j x)) 0 := by
  have hV' : ∀ j, Continuous (pdv V j) := fun j => (contDiff_pd hV.smooth (ej j)).continuous
  have m1 : ∀ j, MemLp (fun x => w x j • (dw χ j x • V x)) 2 (volume : Measure E3) := fun j =>
    cs_vec (coord_mem hw.mem j) ((hχ.dcont j).smul hV.smooth.continuous) (cpt_smul _ hV.compact)
  have m2 : ∀ j, MemLp (fun x => w x j • (χ x • pdv V j x)) 2 (volume : Measure E3) := fun j =>
    cs_vec (coord_mem hw.mem j) (hχ.smooth.continuous.smul (hV' j)) (cpt_smul' _ hχ.compact)
  have m3 : ∀ j, MemLp (fun x => w x j • (χ x • V x)) 2 (volume : Measure E3) := fun j =>
    cs_vec (coord_mem hw.mem j) (hχ.smooth.continuous.smul hV.smooth.continuous) (cpt_smul _ hV.compact)
  have h := hφ.dens.zero hφ.mem hφ.gmem (f₀ := fun x => (∑ j, w x j • (dw χ j x • V x)) + ∑ j, w x j • (χ x • pdv V j x))
    (f := fun j x => w x j • (χ x • V x)) ((fin3_mem m1).add (fin3_mem m2)) m3
    (fun x hx => by simp [hχ.zero hx, hχ.dzero _ hx]) (fun j x hx => by simp [hχ.zero hx]) fun ψ hψ _ => by
      rw [← B_test hχ hV hw hψ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Bpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  refine h.congr fun x => ?_
  simp only [Bpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem X_zero (hχ : Wt χ) (hV : Bgf V) (hw : Fld w g) :
    IV (fun x => Xpt (χ x) (fun j => dw χ j x) (fun j => pdv V j x) (lap3 V x) (w x) (fun j => g j x)) 0 := by
  have hη : ∀ j, IsSmoothCompactVec fun x => χ x • pdv V j x := fun j => ⟨hχ.smooth.smul (contDiff_pd hV.smooth (ej j)), cpt_smul' _ hχ.compact⟩
  have hs : ∀ j, tsupport (fun x => χ x • pdv V j x) ⊆ Metric.ball 0 (1 / 4) := fun j =>
    (supp_smul χ _).trans (hχ.supp.trans (Metric.ball_subset_ball (by norm_num)))
  have h1 : ∀ j, IV (fun x => (inner ℝ (g j x) (χ x • pdv V j x) : ℝ) + inner ℝ (w x) (fderiv ℝ (fun x => χ x • pdv V j x) x (ej j))) 0 := fun j => by
    have i1 : Integrable fun x => (inner ℝ (g j x) (χ x • pdv V j x) : ℝ) := integrable_inner_test' (hw.gmem j) (hη j).1.continuous (hη j).2
    have i2 : Integrable fun x => (inner ℝ (w x) (fderiv ℝ (fun x => χ x • pdv V j x) x (ej j)) : ℝ) :=
      integrable_inner_test' hw.mem (contDiff_pd (hη j).1 (ej j)).continuous ((hη j).2.fderiv_apply ℝ (ej j))
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2, hw.wg j _ (hη j) (hs j)]
    ring
  have h2 := IV.sum h1
  rw [Finset.sum_const_zero] at h2
  refine h2.congr fun x => ?_
  have h3 : ∀ j, fderiv ℝ (fun x => χ x • pdv V j x) x (ej j) = χ x • fderiv ℝ (pdv V j) x (ej j) + dw χ j x • pdv V j x := fun j =>
    fderiv_smul_app hχ.smooth (contDiff_pd hV.smooth (ej j)) x (ej j)
  have h4 : lap3 V x = ∑ j, fderiv ℝ (pdv V j) x (ej j) := rfl
  simp only [h3, h4, Xpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Y_zero (hχ : Wt χ) (hV : Bgf V) :
    IV (fun x => Ypt (fun j => dw χ j x) (lapS χ x) (V x) (fun j => pdv V j x)) 0 := by
  have hc : ContDiff ℝ ∞ fun x => (inner ℝ (V x) (V x) : ℝ) := hV.smooth.inner ℝ hV.smooth
  have hj : ∀ j, ContDiff ℝ ∞ fun x => dw χ j x • (inner ℝ (V x) (V x) : ℝ) := fun j => (contDiff_pd hχ.smooth (ej j)).smul hc
  have hk : ∀ j, HasCompactSupport fun x => dw χ j x • (inner ℝ (V x) (V x) : ℝ) := fun j => cpt_smul' _ (hχ.dcompact j)
  have h1 : ∀ j, IV (fun x => fderiv ℝ (fun x => dw χ j x • (inner ℝ (V x) (V x) : ℝ)) x (ej j)) 0 := fun j =>
    ⟨(contDiff_pd (hj j) (ej j)).continuous.integrable_of_hasCompactSupport ((hk j).fderiv_apply ℝ (ej j)),
      integral_fderiv_zero (D := Dom.space) ⟨hj j, fun _ => hk j, fun h' => absurd rfl h'⟩ (ej j)⟩
  have h2 := (IV.sum h1).mul (1 / 2)
  rw [Finset.sum_const_zero, mul_zero] at h2
  refine h2.congr fun x => ?_
  have h3 : ∀ j, fderiv ℝ (fun x => dw χ j x • (inner ℝ (V x) (V x) : ℝ)) x (ej j)
      = dw χ j x * (2 * inner ℝ (V x) (pdv V j x)) + fderiv ℝ (dw χ j) x (ej j) * inner ℝ (V x) (V x) := fun j => by
    have hdw : ContDiff ℝ ∞ (dw χ j) := contDiff_pd hχ.smooth (ej j)
    rw [fderiv_smul_app hdw hc, fderiv_inner_apply' hV.smooth hV.smooth, real_inner_comm (V x)]
    simp only [smul_eq_mul, pdv]
    ring
  have h4 : lapS χ x = ∑ j, fderiv ℝ (dw χ j) x (ej j) := rfl
  simp only [h3, h4, Ypt]
  simp only [nsq3, inn3, Fin.sum_univ_three]
  ring

end

/-- The equation of the background at one time, tested near the center. -/
structure Beq (V dV : E3 → E3) (pV : E3 → ℝ) (D : Fin 3 → E3 → E3) : Prop where
  dV_mem : MemLp dV 2 (volume : Measure E3)
  pV_mem : MemLp pV 2 (volume : Measure E3)
  D_mem : ∀ j, MemLp (D j) 2 (volume : Measure E3)
  eqn : ∀ φ, CTest φ → ∫ x, ((inner ℝ (dV x - lap3 V x) (φ x) : ℝ) - inner ℝ (V x) (fderiv ℝ φ x (V x))
    + (∑ j, inner ℝ (D j x) (fderiv ℝ φ x (ej j))) - pV x * div3 φ x) = 0

theorem F_zero {χ pV : E3 → ℝ} {V dV w : E3 → E3} {g D : Fin 3 → E3 → E3} (hχ : Wt χ) (hV : Bgf V) (hB : Beq V dV pV D) (hw : Fld w g) :
    IV (fun x => Fpt (χ x) (fun j => dw χ j x) (V x) (dV x) (lap3 V x) (fun j => D j x) (pV x) (w x) (fun j => g j x)) 0 := by
  have hl : MemLp (lap3 V) 2 (volume : Measure E3) := (isTest_lap3 (D := Dom.space) (isTest_space_vec.2 ⟨hV.smooth, hV.compact⟩)).memLp 2
  have hχc := hχ.smooth.continuous
  have m0 : MemLp (fun x => χ x • (dV x - lap3 V x)) 2 (volume : Measure E3) := cs_smul (hB.dV_mem.sub hl) hχc hχ.compact
  have m1 : ∀ j, MemLp (fun x => (dw χ j x * V x j) • V x) 2 (volume : Measure E3) := fun j =>
    cs_smul (cont_mem hV.smooth.continuous hV.compact) (hV.coef (hχ.dcont j) j).1 (hV.coef (hχ.dcont j) j).2
  have m2 : ∀ j, MemLp (fun x => dw χ j x • D j x) 2 (volume : Measure E3) := fun j => cs_smul (hB.D_mem j) (hχ.dcont j) (hχ.dcompact j)
  have m3 : ∀ j, MemLp (fun x => pV x • (dw χ j x • ej j)) 2 (volume : Measure E3) := fun j =>
    cs_vec hB.pV_mem ((hχ.dcont j).smul continuous_const) (cpt_smul' _ (hχ.dcompact j))
  have m4 : ∀ j, MemLp (fun x => χ x • D j x - (χ x * V x j) • V x) 2 (volume : Measure E3) := fun j =>
    (cs_smul (hB.D_mem j) hχc hχ.compact).sub
      (cs_smul (cont_mem hV.smooth.continuous hV.compact) (hV.coef hχc j).1 (hV.coef hχc j).2)
  have hej : ∀ (j : Fin 3) (v : E3), (inner ℝ (ej j) v : ℝ) = v j := fun j v => by simp [EuclideanSpace.inner_single_left]
  have hpt : ∀ x (v : E3) (v' : Fin 3 → E3), (inner ℝ (χ x • (dV x - lap3 V x) - (∑ j, (dw χ j x * V x j) • V x) + (∑ j, dw χ j x • D j x)
        - ∑ j, pV x • (dw χ j x • ej j)) v : ℝ) + ∑ j, inner ℝ (χ x • D j x - (χ x * V x j) • V x) (v' j)
      = Fpt (χ x) (fun j => dw χ j x) (V x) (dV x) (lap3 V x) (fun j => D j x) (pV x) v v' := fun x v v' => by
    have h1 : (inner ℝ (∑ j, pV x • (dw χ j x • ej j)) v : ℝ) = pV x * ∑ j, dw χ j x * v j := by
      rw [sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_smul_left, hej]; simp
    rw [inner_sub_left, h1]
    simp only [Fpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h := hw.dens.zero hw.mem hw.gmem (f₀ := fun x => χ x • (dV x - lap3 V x) - (∑ j, (dw χ j x * V x j) • V x) + (∑ j, dw χ j x • D j x)
        - ∑ j, pV x • (dw χ j x • ej j)) (f := fun j x => χ x • D j x - (χ x * V x j) • V x)
    (((m0.sub (fin3_mem m1)).add (fin3_mem m2)).sub (fin3_mem m3)) m4
    (fun x hx => by simp [hχ.zero hx, hχ.dzero _ hx]) (fun j x hx => by simp [hχ.zero hx]) fun ψ hψ hdψ => by
      have h1 := hB.eqn (fun x => χ x • ψ x) ⟨test_smul hχ.smooth hψ.1, (supp_smul χ _).trans (hχ.supp.trans (Metric.ball_subset_ball (by norm_num)))⟩
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hpt x]
      have hd : ∀ j, fderiv ℝ (fun x => χ x • ψ x) x (ej j) = χ x • fderiv ℝ ψ x (ej j) + dw χ j x • ψ x := fun j =>
        fderiv_smul_app hχ.smooth hψ.1.1 x (ej j)
      have hdv : χ x * (fderiv ℝ ψ x (ej 0) 0 + fderiv ℝ ψ x (ej 1) 1 + fderiv ℝ ψ x (ej 2) 2) = 0 := by
        by_cases hx : ‖x‖ < 1 / 10
        · have := hdψ x hx
          rw [div3_pdv] at this
          simp only [pdv] at this
          rw [this, mul_zero]
        · rw [hχ.zero (not_lt.1 hx), zero_mul]
      rw [clm_eq_sum (fderiv ℝ (fun x => χ x • ψ x) x) (V x), div3_pdv]
      simp only [pdv, hd, Fpt, inn3, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (pV x) * hdv
  exact h.congr fun x => hpt x _ _

end NoFeller.Pth
