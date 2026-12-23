-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Fluid

@[expose] public section

/-!
# Translations on the domain
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

/-- The representative in the cube. -/
noncomputable def wrap3 (x : E3) : E3 := WithLp.toLp 2 fun i => x i - ⌊x i + 1 / 2⌋

theorem wrap3_mem (x : E3) : wrap3 x ∈ cube := fun i => by
  have h1 := Int.floor_le (x i + 1 / 2)
  have h2 := Int.lt_floor_add_one (x i + 1 / 2)
  simp only [wrap3, mem_Ico]
  constructor <;> linarith

theorem wrap3_of_mem {x : E3} (hx : x ∈ cube) : wrap3 x = x := by
  ext i
  have h := hx i
  have : ⌊x i + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [wrap3, this]; simp

theorem wrap3_add_latt (x : E3) (k : Fin 3 → ℤ) : wrap3 (x + latt k) = wrap3 x := by
  ext i
  have : x i + (k i : ℝ) + 1 / 2 = x i + 1 / 2 + (k i : ℝ) := by ring
  simp only [wrap3, latt, PiLp.add_apply]
  rw [this, Int.floor_add_intCast]
  push_cast; ring

theorem measurable_wrap3 : Measurable wrap3 := by
  unfold wrap3
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  have h : Measurable fun x : E3 => x i := by fun_prop
  exact h.sub ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
    ((h.add_const _).floor))

theorem measurableSet_cube : MeasurableSet cube := by
  have : cube = ⋂ i, (fun x : E3 => x i) ⁻¹' Ico (-(1 / 2) : ℝ) (1 / 2) := by ext; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun x : E3 => x i) measurableSet_Ico

/-- The lattice `ℤ³`. -/
noncomputable abbrev lattice : Submodule ℤ E3 :=
  Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

theorem mem_lattice {v : E3} (hv : v ∈ lattice) : ∃ k, v = latt k := by
  have h := (Module.Basis.mem_span_iff_repr_mem ℤ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis v).1 hv
  choose k hk using h
  refine ⟨k, ?_⟩
  ext i
  simpa [latt] using (hk i).symm

instance : VAddInvariantMeasure lattice E3 (volume : Measure E3) :=
  ⟨fun v S _ => measure_preimage_add volume (v : E3) S⟩

theorem fundamental_translate (v : E3) :
    IsAddFundamentalDomain lattice (v +ᵥ cube) (volume : Measure E3) := by
  have h := ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (volume : Measure E3)
  have e : v +ᵥ cube = (v - WithLp.toLp 2 fun _ => (1 / 2 : ℝ))
      +ᵥ ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    ext x
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ZSpan.mem_fundamentalDomain, cube,
      mem_setOf_eq, mem_Ico]
    refine forall_congr' fun i => ?_
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [e]
  exact h.vadd_of_comm _

/-- Integration of periodic functions over any translate of the cube. -/
theorem lintegral_cube_shift {F : E3 → ℝ≥0∞} (hF : ∀ k x, F (x + latt k) = F x) (y : E3) :
    ∫⁻ x in cube, F (x + y) = ∫⁻ x in cube, F x := by
  have h1 : ∫⁻ x in cube, F (x + y) = ∫⁻ x in y +ᵥ cube, F x := by
    have := (measurePreserving_add_right (volume : Measure E3) y).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight y).measurableEmbedding F (y +ᵥ cube)
    rw [← this]
    congr 2
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
  have h2 := (fundamental_translate y).setLIntegral_eq (fundamental_translate 0) F fun g x => by
    obtain ⟨k, hk⟩ := mem_lattice g.2
    change F ((g : E3) + x) = F x
    rw [hk, add_comm, hF]
  rw [h1, h2, zero_vadd]

/-- Translation by `y` on the domain. -/
noncomputable def Dom.shift (D : Dom) (y x : E3) : E3 :=
  match D with
  | .space => x + y
  | _ => wrap3 (x + y)

theorem Dom.ext_add (D : Dom) {G : Type*} (f : E3 → G) (x y : E3) :
    D.ext f (x + y) = f (D.shift y x) := by
  cases D <;> rfl

theorem Dom.shift_zero (D : Dom) : ∀ᵐ x ∂D.vol, D.shift 0 x = x := by
  cases D
  · exact Eventually.of_forall fun x => add_zero x
  all_goals
    refine (ae_restrict_mem measurableSet_cube).mono fun x hx => ?_
    change wrap3 (x + 0) = x
    rw [add_zero, wrap3_of_mem hx]

theorem Dom.ext_ae (D : Dom) {G : Type*} (f : E3 → G) : ∀ᵐ x ∂D.vol, D.ext f x = f x := by
  filter_upwards [D.shift_zero] with x hx
  have := D.ext_add f x 0
  rwa [add_zero, hx] at this

theorem measurePreserving_wrap (y : E3) :
    MeasurePreserving (fun x => wrap3 (x + y)) (volume.restrict cube) (volume.restrict cube) := by
  have m : Measurable fun x => wrap3 (x + y) := measurable_wrap3.comp (measurable_add_const y)
  refine ⟨m, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply m hS, ← lintegral_indicator_one (m hS), ← lintegral_indicator_one hS]
  have h := lintegral_cube_shift (F := fun x => S.indicator 1 (wrap3 x))
    (fun k x => by rw [wrap3_add_latt]) y
  refine (lintegral_congr fun x => rfl).trans (h.trans ?_)
  refine setLIntegral_congr_fun measurableSet_cube fun x hx => ?_
  simp only [wrap3_of_mem hx]

theorem Dom.measurePreserving_shift (D : Dom) (y : E3) :
    MeasurePreserving (D.shift y) D.vol D.vol := by
  cases D
  · exact measurePreserving_add_right (volume : Measure E3) y
  · exact measurePreserving_wrap y
  · exact measurePreserving_wrap y

/-- Translation as an isometry of the square integrable fields, `(τ_y u)(x) = u(x + y)`. -/
noncomputable def Dom.tr (D : Dom) (y : E3) : D.L2 →ₗᵢ[ℝ] D.L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (D.shift y) (D.measurePreserving_shift y)

theorem Dom.tr_ae (D : Dom) (y : E3) (u : D.L2) :
    ∀ᵐ x ∂D.vol, D.tr y u x = D.ext u (x + y) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving u (D.measurePreserving_shift y)] with x hx
  rw [D.ext_add]; exact hx

/-- The Sobolev seminorm through translations. -/
theorem Dom.sobSemi_eq (D : Dom) (s : ℝ) (u : D.L2) :
    D.sobSemi s u = ENNReal.ofReal s * ∫⁻ y in Metric.ball (0 : E3) 1,
      ENNReal.ofReal (‖y‖ ^ (-(3 + 2 * s))) * ‖D.tr y u - u‖ₑ ^ 2 := by
  rw [Dom.sobSemi]
  congr 1
  refine lintegral_congr fun y => ?_
  congr 1
  have h : ‖D.tr y u - u‖ₑ = eLpNorm (fun x => D.ext u (x + y) - D.ext u x) 2 D.vol := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (D.tr y u) u, D.tr_ae y u, D.ext_ae u] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hm : AEStronglyMeasurable (fun x => D.ext u (x + y) - D.ext u x) D.vol := by
    refine (Lp.aestronglyMeasurable (D.tr y u - u)).congr ?_
    filter_upwards [Lp.coeFn_sub (D.tr y u) u, D.tr_ae y u, D.ext_ae u] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [h, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hm, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

end NoFeller
