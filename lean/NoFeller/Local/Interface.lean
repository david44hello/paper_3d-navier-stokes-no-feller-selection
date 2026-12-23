-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Profile
public import NoFeller.Defs.Suitable
public import NoFeller.Assembly.Density

@[expose] public section

/-!
# One path near the singular center

`NearPath` lists what is used of one path of a suitable solution from `V_b(ε) + J_ε g` in the proof of
the local estimate. The noise is not subtracted: it enters through the driving path `M` in `H`, and
through the noise terms of the local energy inequality, which are small on small balls outside an
event of small probability. The deterministic part of the proof (`near_path_bound`) and the stochastic
part (`near_path_event`) are independent of each other.
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- `C_g = sup_{0 < r < 1} r⁻³ ∫_{B_r} |g|² < ∞`. -/
def Dom.Centered (D : Dom) (g : D.H) : Prop :=
  ∃ C : ℝ, ∀ r, 0 < r → r < 1 → ∫ x in Metric.ball (0 : E3) r, ‖D.ext g.1 x‖ ^ 2 ≤ C * r ^ 3

/-- The kernel of `J_ε`: a nonnegative smooth function of integral one with support in the closed ball
of radius `ε/2`. -/
noncomputable def kernelBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E3) :=
  ⟨ε / 4, ε / 2, by positivity, by linarith⟩

/-- `J_ε g`. -/
noncomputable def Dom.mollH (D : Dom) (ε : ℝ) (hε : 0 < ε) (g : D.H) : D.H :=
  ⟨D.moll (kernelBump ε hε) g.1, D.moll_mem_sol _ g.2⟩

/-- The dyadic radii `2^{-k}/16`. -/
noncomputable def rad (k : ℕ) : ℝ := (1 / 2) ^ k / 16

/-- A fixed smooth function with values in `[0, 1]`, one on the ball of radius `1/2` and zero outside the
unit ball. -/
noncomputable def unitCut : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cutoff at radius `rad k` on the domain, periodic on the torus. -/
noncomputable def Dom.cutAt (D : Dom) (k : ℕ) : E3 → ℝ := D.ext fun x => unitCut ((rad k)⁻¹ • x)

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} {ι : Type}

/-- The noise of the solution tested with `χ_k V_b`, integrated by parts in time:
`⟨M(t), χ_k V_b(ε + t)⟩ - ∫₀ᵗ ⟨M(r), χ_k ∂_t V_b(ε + r)⟩ dr`. It is the stochastic integral of
`⟨χ_k V_b, dM⟩`. -/
noncomputable def CutFamily.crossNoise (F : CutFamily Q D ρ) (b : ℝ) (ε : ℝ≥0) (M : ℝ≥0 → D.H) (k : ℕ)
    (t : ℝ≥0) : ℝ :=
  D.pair (M t) (fun x => D.cutAt k x • D.ext (F.V b (ε + t)) x)
    - timeInt t fun r => D.pair (M r) fun x =>
        D.cutAt k x • D.ext (fun y => deriv (fun s => F.V b s y) (ε + r)) x

/-- What is used of one path `u` of a suitable solution from the datum `h` at the parameters `b`, `ε`.
Here `d = 1/2 + 2a`. The bounds for the noise hold at every radius `rad k` for times up to `T` and up to
`(rad k)²`; the number `Λ` is the constant in the bound of the weighted energy of `u` under which the noise of the
energy inequality is controlled, and `B` is a bound for the energy up to time one. -/
structure NearPath (F : CutFamily Q D ρ) (Φ : Diffusion D ι) (b : ℝ) (ε : ℝ≥0) (h : D.H)
    (a κ Λ B T : ℝ) (u M : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℕ → ℝ≥0 → ℝ) : Prop where
  initial : u 0 = h
  weakCont : ∀ v : D.H, Continuous fun t => inner ℝ (u t) v
  bounded : ∀ t ≤ 1, ‖u t‖ ^ 2 ≤ B
  gradient : timeLInt 1 (fun r => D.dissip (u r)) ≤ ENNReal.ofReal B
  gradient_all : ∀ t, timeLInt t (fun r => D.dissip (u r)) < ⊤
  p_meas : Measurable (Function.uncurry p)
  pressure : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), D.IsPressure (u r.toNNReal) (p r.toNNReal)
  M_zero : M 0 = 0
  M_cont : ∀ v : D.H, Continuous fun t => inner ℝ (M t) v
  equation : ∀ φ, D.IsSolTest φ → ∀ t, D.pair (u t) φ
    = D.pair h φ + timeInt t (fun r => D.drift (u r) φ) + D.pair (M t) φ
  N_zero : ∀ k, N k 0 = 0
  N_cont : ∀ k, Continuous (N k)
  /-- the local energy inequality from time zero -/
  energy : ∀ k t, EnergyIneq Φ (D.cutAt k) u p (N k) 0 t
  /-- the driving path is small -/
  M_small : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ‖M t‖ ^ 2 ≤ (t : ℝ) ^ (1 / 2 + 2 * a + κ)
  /-- the Itô correction is small -/
  cov_small : ∀ t : ℝ≥0, (t : ℝ) ≤ T →
    timeLInt t (fun r => ‖Φ.G (u r)‖ₑ ^ 2) ≤ ENNReal.ofReal ((t : ℝ) ^ (1 / 2 + 2 * a + κ))
  /-- the noise of the local energy is small as long as the weighted energy of `u` has a bound like that
  of `V_b` (the weight is the one of the energy inequality; with the whole ball in its place the
  estimate for paths would be false) -/
  noise_small : ∀ k, ∀ t : ℝ≥0, (t : ℝ) ≤ T → (t : ℝ) ≤ rad k ^ 2 →
    (∀ s ≤ t, D.energyOn (D.cutAt k) (u s) ≤ Λ * rad k) →
    |N k t| ≤ rad k ^ (2 * (1 / 2 + 2 * a) + κ)
  /-- the noise tested with the localized field `V_b` is small -/
  cross_small : ∀ k, ∀ t : ℝ≥0, (t : ℝ) ≤ T → (t : ℝ) ≤ rad k ^ 2 → (ε + t : ℝ) ≤ 1 →
    |F.crossNoise b ε M k t| ≤ rad k ^ (2 * (1 / 2 + 2 * a) + κ)

end NoFeller
