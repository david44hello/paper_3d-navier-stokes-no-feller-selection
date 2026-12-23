-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.Exists
public import NoFeller.RawCont.Rings

@[expose] public section

/-!
# The raw field and the inlet fields: continuity in the radius, and small gradients outside the rings
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- A number `δ` for the Lipschitz constant on `[ε/2, 1]`. -/
theorem RawC.exists_step {ε r K : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hr : 0 < r) (hK : 0 ≤ K) : ∃ δ > 0,
    ∀ ε', 0 < ε' → ε' ≤ 1 / 2 → |ε' - ε| < δ → ε ∈ Icc (ε / 2) 1 ∧ ε' ∈ Icc (ε / 2) 1 ∧ K * |ε' - ε| ≤ r := by
  refine ⟨min (ε / 2) (r / (K + 1)), by positivity, fun ε' _ h2 h3 => ⟨⟨by linarith, by linarith⟩, ⟨?_, by linarith⟩, ?_⟩⟩
  · have := (abs_lt.1 (h3.trans_le (min_le_left _ _))).1
    linarith
  · have h4 := (h3.trans_le (min_le_right _ _)).le
    calc K * |ε' - ε| ≤ (K + 1) * (r / (K + 1)) := by gcongr; linarith
      _ = r := by field_simp

/-- With normalized phase the raw field is uniformly continuous in the radius. -/
theorem raw_continuous {D : Train} {Y : TrainPressure D} (W : RawLift D Y) : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ →
    ∀ ε, 0 < ε → ε ≤ 1 / 2 → ∀ r > 0, ∃ δ > 0, ∀ ε', 0 < ε' → ε' ≤ 1 / 2 → |ε' - ε| < δ → ∀ θ y,
      ‖W.raw ν ε' (period ν ε' * θ) y - W.raw ν ε (period ν ε * θ) y‖ ≤ r := by
  obtain ⟨ν₁, h1, H⟩ := RawC.exists_of_small ((RawC.train_fam D).tame.and
    (RawC.small_of W.νR_pos fun ν _ (b : ν < W.νR) => b))
  refine ⟨ν₁, h1, fun ν hν hν1 ε hε hε2 r hr => ?_⟩
  obtain ⟨⟨A, A0, hT, -⟩, hνR⟩ := H ν hν hν1
  obtain ⟨δ, hδ, step⟩ := RawC.exists_step (K := 3 * (2 * A / (ε / 2) ^ 2) + A) hε hε2 hr (by positivity)
  refine ⟨δ, hδ, fun ε' hε' hε2' hd θ y => ?_⟩
  obtain ⟨m, m', hle⟩ := step ε' hε' hε2' hd
  have c : ∀ e, 0 < e → e ≤ 1 / 2 → Continuous fun x : ℝ × E3 => W.raw ν e (period ν e * x.1) x.2 := fun e a b =>
    (W.raw_smooth ν e hν hνR a b).continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  refine RawC.le_of_off (f := fun x => ‖W.raw ν ε' (period ν ε' * x.1) x.2 - W.raw ν ε (period ν ε * x.1) x.2‖)
    (g := fun _ => r) ((c ε' hε' hε2').sub (c ε hε hε2)).norm continuous_const (fun x hx => ?_) (θ, y)
  have e' := W.raw_eq ν ε' hν hνR hε' hε2' (period ν ε' * x.1) x.2 hx
  have e := W.raw_eq ν ε hν hνR hε hε2 (period ν ε * x.1) x.2 hx
  have l := (hT.lift_lip hν (half_pos hε) m m' x.1 hx).trans hle
  beta_reduce
  rw [e', e]
  exact l

/-- The same for the lifts of the two inlet velocities. -/
theorem inlet_continuous {D : Train} {E : FreeResponse} (Z : FlatInverse D E) {m : ℝ} (hm : 0 < m) : ∃ ν₁ > 0,
    ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 < ε → ε ≤ 1 / 2 → ∀ r > 0, ∃ δ > 0, ∀ ε', 0 < ε' → ε' ≤ 1 / 2 → |ε' - ε| < δ →
      ∀ l θ y, cylRad y ≠ 0 →
        ‖lift ν ε' (RayC.vec (vel ε' (Z.inlet m ν l))) (period ν ε' * θ) y
          - lift ν ε (RayC.vec (vel ε (Z.inlet m ν l))) (period ν ε * θ) y‖ ≤ r := by
  obtain ⟨ν₁, h1, H⟩ := RawC.exists_of_small ((RawC.inlet_fam Z hm 0).tame.and (RawC.inlet_fam Z hm 1).tame)
  refine ⟨ν₁, h1, fun ν hν hν1 ε hε hε2 r hr => ?_⟩
  obtain ⟨⟨A, A0, hA, -⟩, ⟨B, B0, hB, -⟩⟩ := H ν hν hν1
  obtain ⟨δ, hδ, sA⟩ := RawC.exists_step (K := 3 * (2 * A / (ε / 2) ^ 2) + A) hε hε2 hr (by positivity)
  obtain ⟨δ', hδ', sB⟩ := RawC.exists_step (K := 3 * (2 * B / (ε / 2) ^ 2) + B) hε hε2 hr (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun ε' hε' hε2' hd l θ y hy => ?_⟩
  obtain ⟨m, m', hle⟩ := sA ε' hε' hε2' (hd.trans_le (min_le_left _ _))
  obtain ⟨-, -, hle'⟩ := sB ε' hε' hε2' (hd.trans_le (min_le_right _ _))
  fin_cases l
  · exact (hA.lift_lip hν (half_pos hε) m m' θ hy).trans hle
  · exact (hB.lift_lip hν (half_pos hε) m m' θ hy).trans hle'

/-- For large radii `R = 1/ε` the gradient of the raw field is small outside the rings `R/L ≤ ρ ≤ L R`. -/
theorem raw_rings {D : Train} {Y : TrainPressure D} (W : RawLift D Y) : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ →
    ∀ r > 0, ∃ L ≥ 1, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ τ y, (ε * cylRad y < 1 / L ∨ L < ε * cylRad y) →
      ‖fderiv ℝ (W.raw ν ε τ) y‖ ≤ r := by
  obtain ⟨ν₁, h1, H⟩ := RawC.exists_of_small ((RawC.train_fam D).tame.and
    (RawC.small_of W.νR_pos fun ν _ (b : ν < W.νR) => b))
  refine ⟨ν₁, h1, fun ν hν hν1 r hr => ?_⟩
  obtain ⟨⟨A, A0, -, hS⟩, hνR⟩ := H ν hν hν1
  exact RawC.rings_of W A0 hS hν hνR hr

end NoFeller
