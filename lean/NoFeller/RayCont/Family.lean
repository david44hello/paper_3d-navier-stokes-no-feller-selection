-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Row
public import NoFeller.RayCont.RawB
public import NoFeller.Defs.Ray

@[expose] public section

/-!
# The family of corrections for all radii `R ≥ R₀` at one viscosity
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {D : Train} {E : FreeResponse}

/-- The bounds of the free response with polynomial cost. -/
theorem response_bounds (H : FreeEquation E) : ∃ (B S : ℝ) (N : ℕ), 0 ≤ B ∧ 0 ≤ S ∧ ∀ ν, 0 < ν → ν ≤ 1 → ∀ ε ∈ adm ν,
    TB (E.T ν ε) (B * ν⁻¹) (S * ν⁻¹ ^ N * ε ^ (-(8 / 11) : ℝ)) := by
  obtain ⟨Ct, hC⟩ := E.bound
  obtain ⟨C, N, hS⟩ := H.chart_sup
  refine ⟨|Ct|, |C|, N, abs_nonneg _, abs_nonneg _, fun ν hν hν1 ε hε => ?_⟩
  have sq : ν ≤ √ν := by nlinarith [Real.sq_sqrt hν.le, Real.sqrt_nonneg ν, Real.sqrt_le_one.2 hν1]
  have dn : ∀ (u : ℝ) (G : Src ν), √ν * u ≤ |Ct| * ‖G‖ → 0 ≤ u → u ≤ |Ct| * ν⁻¹ * ‖G‖ := by
    intro u G h hu
    have : ν * u ≤ |Ct| * ‖G‖ := (mul_le_mul_of_nonneg_right sq hu).trans h
    calc u = ν⁻¹ * (ν * u) := by field_simp
      _ ≤ ν⁻¹ * (|Ct| * ‖G‖) := by gcongr
      _ = _ := by ring
  have k : ∀ G, √ν * ‖(E.T ν ε).rad G‖ ≤ |Ct| * ‖G‖ ∧ √ν * ‖(E.T ν ε).ax G‖ ≤ |Ct| * ‖G‖ := fun G => by
    have k0 := (hC ν ε hν hν1 hε.1.le hε.2 G).trans (mul_le_mul_of_nonneg_right (le_abs_self Ct) (norm_nonneg G))
    rw [mul_add] at k0
    have p1 := norm_nonneg ((E.T ν ε).val G)
    have p2 := norm_nonneg ((E.T ν ε).age G)
    have p3 := mul_nonneg (Real.sqrt_nonneg ν) (norm_nonneg ((E.T ν ε).rad G))
    have p4 := mul_nonneg (Real.sqrt_nonneg ν) (norm_nonneg ((E.T ν ε).ax G))
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun G => dn _ G (k G).1 (norm_nonneg _), fun G => dn _ G (k G).2 (norm_nonneg _), fun G => ?_⟩
  filter_upwards [hS ν ε hν hν1 hε.1 hε.2 G] with x hx
  refine hx.trans ?_
  have : (0 : ℝ) ≤ ν⁻¹ ^ N * ε ^ (-(8 / 11) : ℝ) * ‖G‖ :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _)) (norm_nonneg _)
  calc C * ν⁻¹ ^ N * ε ^ (-(8 / 11) : ℝ) * ‖G‖ = C * (ν⁻¹ ^ N * ε ^ (-(8 / 11) : ℝ) * ‖G‖) := by ring
    _ ≤ |C| * (ν⁻¹ ^ N * ε ^ (-(8 / 11) : ℝ) * ‖G‖) := mul_le_mul_of_nonneg_right (le_abs_self C) this
    _ = _ := by ring

/-- What is chosen at one viscosity: everything that the family needs. -/
structure Choice (Z : FlatInverse D E) (Y : TrainPressure D) (m ν ε₀ b B S j a c : ℝ) : Prop where
  ν_pos : 0 < ν
  ν_le : ν ≤ 1
  νT : ν < D.νT
  e_pos : 0 < ε₀
  e_le : ε₀ ≤ 1 / 2
  e_adm : 2 * ε₀ * cell ν ≤ 1
  b_nonneg : 0 ≤ b
  B_nonneg : 0 ≤ B
  S_nonneg : 0 ≤ S
  j_nonneg : 0 ≤ j
  c_pos : 0 < c
  inl : InB ν b (Z.inlet m ν)
  psb : ∃ q, PsB q (D.ψ ν)
  mem : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l, MemLp (vec (inletSource ν e (D.ψ ν) (Z.inlet m ν l))) pX (chartMeasure ν)
  tb : ∀ ε ∈ adm ν, TB (E.T ν ε) B (S * ε ^ (-(8 / 11) : ℝ))
  raw : ∀ ε, 0 < ε → ε ≤ 1 / 2 → MemLp (vec (rawSource ν ε (D.ψ ν) (Y.p ν))) pX (chartMeasure ν) ∧
      ‖srcOf ν (rawSource ν ε (D.ψ ν) (Y.p ν))‖ ≤ a * ε
  half : ∀ e ∈ Ioc 0 ε₀, ‖(row ν e (D.ψ ν) (Z.inlet m ν) (E.T ν e) - row ν 0 (D.ψ ν) (Z.inlet m ν) (E.T ν 0))
          ∘L Z.J m ν‖ ≤ 1 / 2
  curv : ∀ e ∈ Ioc 0 ε₀, ‖Z.curved m ν e‖ ≤ j
  small : 8 * j * (2 * (2 * b + S) * (2 * b + B)) * c * ε₀ ^ (3 / 11 : ℝ) ≤ 1
  large : 2 * j * a ≤ c

section
variable {Z : FlatInverse D E} {Y : TrainPressure D} {m ν ε₀ b B S j a c : ℝ}

theorem Choice.sub_adm (h : Choice Z Y m ν ε₀ b B S j a c) : Ioc 0 ε₀ ⊆ adm ν := fun e he => by
  refine ⟨he.1, le_trans ?_ h.e_adm⟩
  have := cell_pos h.ν_pos
  have := he.2
  gcongr

/-- The right side of the fixed point equation. -/
noncomputable def rhs (Z : FlatInverse D E) (Y : TrainPressure D) (m ν ε : ℝ) (z : Src ν × V2) : Src ν :=
  -srcOf ν (rawSource ν ε (D.ψ ν) (Y.p ν)) - BQ ε (Z.inlet m ν) (E.T ν ε) z z

theorem Choice.tb' (h : Choice Z Y m ν ε₀ b B S j a c) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    TB (E.T ν ε) B (S * ε ^ (-(8 / 11) : ℝ)) ∧ 0 ≤ S * ε ^ (-(8 / 11) : ℝ) ∧ ε ≤ 1 :=
  ⟨h.tb ε (h.sub_adm hε), mul_nonneg h.S_nonneg (Real.rpow_nonneg hε.1.le _), hε.2.trans (h.e_le.trans (by norm_num))⟩

/-- A fixed point is a correction, and the converse. -/
theorem Choice.fix_iff (h : Choice Z Y m ν ε₀ b B S j a c) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) (z : Src ν × V2) :
    Z.curved m ν ε (rhs Z Y m ν ε z) = z ↔ Z.IsCorrection Y (Z.curved m ν ε) m ε z := by
  obtain ⟨t, hS, h1⟩ := h.tb' hε
  have r := srcOf_coe (h.raw ε hε.1 (hε.2.trans h.e_le)).1
  have q := BQ_corr h.inl t h.b_nonneg hS hε.1.le h1 z
  set R := srcOf ν (rawSource ν ε (D.ψ ν) (Y.p ν)) with hR
  set Q := BQ ε (Z.inlet m ν) (E.T ν ε) z z with hQ
  have v : ∀ᵐ x ∂chartMeasure ν, ∀ i, rhs Z Y m ν ε z x i
      = -(rawSource ν ε (D.ψ ν) (Y.p ν) i x + corrQuad ε (Z.inlet m ν) (E.T ν ε) z i x) := by
    filter_upwards [r, q, Lp.coeFn_sub (-R) Q, Lp.coeFn_neg R] with x a1 a2 a3 a4 i
    rw [rhs, ← hR, ← hQ, a3, Pi.sub_apply, a4, Pi.neg_apply, PiLp.sub_apply, PiLp.neg_apply, a1, a2]
    ring
  constructor
  · intro e; exact ⟨_, v, e⟩
  · rintro ⟨g, hg, e⟩
    have : rhs Z Y m ν ε z = g := by
      refine Lp.ext ?_
      filter_upwards [v, hg] with x a1 a2
      ext i; rw [a1, a2]
    rw [this, e]

theorem Choice.fam (h : Choice Z Y m ν ε₀ b B S j a c) :
    Fam (fun ε => Z.curved m ν ε) (fun ε => -srcOf ν (rawSource ν ε (D.ψ ν) (Y.p ν)))
      (fun ε => BQ ε (Z.inlet m ν) (E.T ν ε)) ε₀ c j a (2 * (2 * b + S) * (2 * b + B)) := by
  have hb := h.b_nonneg
  have hB := h.B_nonneg
  have hS := h.S_nonneg
  refine ⟨h.e_pos, h.c_pos, h.j_nonneg, by positivity, h.curv, fun ε hε => ?_, fun ε hε z w => ?_, fun ε hε z w => ?_,
    h.small, h.large⟩
  · rw [norm_neg]; exact (h.raw ε hε.1 (hε.2.trans h.e_le)).2
  · obtain ⟨t, hS', h1⟩ := h.tb' hε
    refine (BQ_le h.inl t hb hB hS' hε.1.le h1 z w).trans ?_
    have p1 : (1 : ℝ) ≤ ε ^ (-(8 / 11) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 h1 (by norm_num)
    have p2 : 2 * b + S * ε ^ (-(8 / 11) : ℝ) ≤ (2 * b + S) * ε ^ (-(8 / 11) : ℝ) := by
      have := le_mul_of_one_le_right (show 0 ≤ 2 * b by positivity) p1
      rw [add_mul]; linarith
    have p3 : 0 ≤ (2 * b + B) * ‖z‖ * ‖w‖ := by positivity
    calc _ = 2 * (2 * b + S * ε ^ (-(8 / 11) : ℝ)) * ((2 * b + B) * ‖z‖ * ‖w‖) := by ring
      _ ≤ 2 * ((2 * b + S) * ε ^ (-(8 / 11) : ℝ)) * ((2 * b + B) * ‖z‖ * ‖w‖) := by gcongr
      _ = _ := by ring
  · obtain ⟨t, hS', h1⟩ := h.tb' hε
    exact BQ_sub h.inl t hb hS' hε.1.le h1 z w

theorem Choice.cont (h : Choice Z Y m ν ε₀ b B S j a c) (H : FreeEquation E) (z : Src ν × V2) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    Tendsto (fun e => Z.curved m ν e (rhs Z Y m ν e z)) (𝓝[Ioc 0 ε₀] ε) (𝓝 (Z.curved m ν ε (rhs Z Y m ν ε z))) := by
  obtain ⟨q, hq⟩ := h.psb
  have r : Continuous fun e => srcOf ν (rawSource ν e (D.ψ ν) (Y.p ν)) :=
    (srcOf_poly (show (0 : ℝ) < 1 / 2 by norm_num) (f := fun e => rawSource ν e (D.ψ ν) (Y.p ν))
      (fun i _ hx => raw_pn hq.sm ν i hx) fun e he => (h.raw e he.1 he.2).1).2
  have t1 := (r.tendsto ε).mono_left (nhdsWithin_le_nhds (s := Ioc 0 ε₀))
  have t2 := BQ_tendsto H h.ν_pos h.ν_le (h.e_le.trans (by norm_num)) h.sub_adm h.inl h.b_nonneg h.S_nonneg
    (fun e he => h.tb e (h.sub_adm he)) z hε
  exact curved_tendsto H Z h.ν_pos h.ν_le hq h.inl.sm h.mem h.sub_adm h.half hε (t1.neg.sub t2)

/-- The family at a good choice. -/
theorem Choice.family (h : Choice Z Y m ν ε₀ b B S j a c) (H : FreeEquation E) : ∃ z : ℝ → Src ν × V2,
    (∀ ε ∈ Ioc 0 ε₀, Z.IsCorrection Y (Z.curved m ν ε) m ε (z ε) ∧ ‖z ε‖ ≤ c * ε ∧
      ∀ w, Z.IsCorrection Y (Z.curved m ν ε) m ε w → ‖w‖ ≤ 2 * (c * ε) → w = z ε) ∧ ContinuousOn z (Ioc 0 ε₀) := by
  obtain ⟨z, h1, h2⟩ := h.fam.family fun z ε hε => h.cont H z hε
  refine ⟨z, fun ε hε => ?_, h2⟩
  obtain ⟨a1, a2, a3⟩ := h1 ε hε
  exact ⟨(h.fix_iff hε _).1 a1, a2, fun w hw hw' => a3 w ((h.fix_iff hε w).2 hw) hw'⟩
end

end NoFeller.RayC
