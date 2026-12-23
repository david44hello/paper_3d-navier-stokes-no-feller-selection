-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Navier--Stokes equations with noise, no Feller selection: the compared statements

The definitions come first, with the same text as in `NoFeller/Defs/Main.lean`. The theorems follow with open proofs. The
library `NoFeller` proves them under the same names.

A point of `ℝ³` is `E3`, the domain is `Dom` (`ℝ³`, the torus, or the torus with mean zero). Part I has the solutions, the
Sobolev norm, prevalence and selections, Part II what is taken from the literature.
-/

namespace NoFeller

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ## Part I. The chart, velocity fields, solutions, prevalence, selections -/

section
open scoped ContDiff

/-! ### The logarithmic ring chart
Notation of Buckmaster, Coiculescu and Li (cited as BCL). A point of the chart is `(q, η, s)`:
`q` runs around a circle of length `c = ν⁻²`, `η` is the transverse variable and `s > 0` is the
age. With `R = 1/ε` a point `(τ, y)` in similarity variables, at cylindrical radius `ρ`, has
`q = R log (ρ/R) + R τ/2`, `η = R y₃/ρ`, `s = R²/ρ²` (BCL Section 6.3).
Vector fields have a radial and an axial component and no swirl. -/

/-- A point `(q, η, s)` of the chart. -/
abbrev Pt := ℝ × ℝ × ℝ
/-- Pairs (radial component, axial component). -/
abbrev V2 := EuclideanSpace ℝ (Fin 2)
/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The points of positive age. -/
def ages : Set Pt := {x | 0 < x.2.2}

/-! #### Derivatives -/
/-- The directions of `q`, `η` and `s`. -/
def dir : Fin 3 → Pt := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
/-- The partial derivative in `q` (`i = 0`), in `η` (`i = 1`) or in `s` (`i = 2`). -/
noncomputable def pd (i : Fin 3) (f : Pt → ℝ) (x : Pt) : ℝ := fderiv ℝ f x (dir i)
/-- The mixed partial derivative named by a word in the letters `0`, `1`, `2`. -/
noncomputable def pds : List (Fin 3) → (Pt → ℝ) → Pt → ℝ
  | [], f => f
  | i :: w, f => pd i (pds w f)
/-- All mixed derivatives of order at most `k` are bounded by `A` at positive ages. -/
def CkLe (k : ℕ) (f : Pt → ℝ) (A : ℝ) : Prop :=
  ∀ w : List (Fin 3), w.length ≤ k → ∀ x ∈ ages, |pds w f x| ≤ A
/-- `K = η ∂_η + 2 s ∂_s`. -/
noncomputable def dil (f : Pt → ℝ) (x : Pt) : ℝ := x.2.1 * pd 1 f x + 2 * x.2.2 * pd 2 f x
/-- `Q_ε = ∂_q - ε (K + 1)`, the exact radial derivative in the chart (BCL Section 6.3). -/
noncomputable def radial (ε : ℝ) (f : Pt → ℝ) (x : Pt) : ℝ := pd 0 f x - ε * (dil f x + f x)
/-- The velocity of a stream `φ` in the chart, `(-φ_η, φ_q + ε (1 - K) φ)`
(BCL Proposition 5.1). At `ε = 0` it is the planar velocity `∇^⊥ φ`. -/
noncomputable def vel (ε : ℝ) (φ : Pt → ℝ) : Fin 2 → Pt → ℝ :=
  ![fun x => -pd 1 φ x, fun x => pd 0 φ x + ε * (φ x - dil φ x)]

/-! #### The source space -/
/-- The length `c = ν⁻²` of the `q`-circle. -/
noncomputable def cell (ν : ℝ) : ℝ := (ν ^ 2)⁻¹
/-- One period of the chart. -/
def chartDomain (ν : ℝ) : Set Pt := {x | x.1 ∈ Ico 0 (cell ν) ∧ 0 < x.2.2}
/-- The measure `s^{-9/8} ds (dq/c) dη` on one period (BCL (7.3)). -/
noncomputable def chartMeasure (ν : ℝ) : Measure Pt :=
  (volume.restrict (chartDomain ν)).withDensity
    fun x => ENNReal.ofReal (x.2.2 ^ (-(9 / 8) : ℝ) / cell ν)
/-- The exponent `p = 11/4`. -/
noncomputable def pX : ℝ≥0∞ := ENNReal.ofReal (11 / 4)

instance : Fact (1 ≤ pX) := ⟨by
  rw [pX, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
/-- The source space `X = L^p(s^{-9/8} ds dq/c dη)` of BCL (7.3). -/
noncomputable abbrev Src (ν : ℝ) := Lp V2 pX (chartMeasure ν)
open Classical in
/-- Multiplication by a matrix function on the source space. It is `0` by convention when the
matrix function is not measurable and essentially bounded. -/
noncomputable def mulOp (ν : ℝ) (a : Pt → V2 →L[ℝ] V2) : Src ν →L[ℝ] Src ν :=
  if h : MemLp a ∞ (chartMeasure ν) then
    (ContinuousLinearMap.id ℝ (V2 →L[ℝ] V2)).holderL (chartMeasure ν) ∞ pX pX (h.toLp a)
  else 0
/-- The matrix function with entries `M i j`. -/
noncomputable def matOf (M : Fin 2 → Fin 2 → Pt → ℝ) (x : Pt) : V2 →L[ℝ] V2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j => M i j x)
/-- The scalar matrix function `f · 1`. -/
def diag (f : Pt → ℝ) : Fin 2 → Fin 2 → Pt → ℝ := fun i j x => if i = j then f x else 0
open Classical in
/-- A pair of functions as an element of the source space. It is `0` by convention when the pair is not in the space. -/
noncomputable def srcOf (ν : ℝ) (f : Fin 2 → Pt → ℝ) : Src ν :=
  if h : MemLp (fun x => (WithLp.toLp 2 fun i => f i x : V2)) pX (chartMeasure ν) then
    h.toLp _
  else 0

/-! #### Rows of the linearized equation -/
/-- Four linear maps, meant as a linear response `F ↦ b` with its first derivatives: `val F = b`, `age F = s ∂_s b`,
`rad F = √s Q_ε b`, `ax F = √s ∂_η b`. The relations between them are `IsGraph` and `FreeResponse.graph` below. -/
structure Response (ν : ℝ) where
  /-- the response `b` -/
  val : Src ν →L[ℝ] Src ν
  /-- `s ∂_s b` -/
  age : Src ν →L[ℝ] Src ν
  /-- `√s Q_ε b` -/
  rad : Src ν →L[ℝ] Src ν
  /-- `√s ∂_η b` -/
  ax : Src ν →L[ℝ] Src ν
/-- `F ↦ s (V₁ Q_ε b + V₂ ∂_η b + b₁ Q_ε V + b₂ ∂_η V)` with `b` the response to `F`. This is
`K_ε = s B_ε T_ε` when `V` is the chart velocity of the train. -/
noncomputable def advect (ν ε : ℝ) (V : Fin 2 → Pt → ℝ) (T : Response ν) : Src ν →L[ℝ] Src ν :=
  mulOp ν (matOf (diag fun x => √x.2.2 * V 0 x)) ∘L T.rad
    + mulOp ν (matOf (diag fun x => √x.2.2 * V 1 x)) ∘L T.ax
    + mulOp ν (matOf fun i j x => x.2.2 * ![radial ε (V i) x, pd 1 (V i) x] j) ∘L T.val
/-- `F ↦ M₀ b + M₁ ∂_q b + M₂ ∂_η b` with `b` the response to `F`. The derivative `∂_q b` is
written as `Q_ε b + ε (2 s ∂_s + η ∂_η + 1) b`. -/
noncomputable def firstOrder (ν ε : ℝ) (M₀ M₁ M₂ : Fin 2 → Fin 2 → Pt → ℝ) (T : Response ν) :
    Src ν →L[ℝ] Src ν :=
  mulOp ν (matOf M₀) ∘L T.val
    + (mulOp ν (matOf fun i j x => M₁ i j x / √x.2.2) ∘L T.rad
      + ε • (mulOp ν (matOf M₁) ∘L ((2 : ℝ) • T.age + T.val)
        + mulOp ν (matOf fun i j x => x.2.1 * M₁ i j x / √x.2.2) ∘L T.ax))
    + mulOp ν (matOf fun i j x => M₂ i j x / √x.2.2) ∘L T.ax
/-- The complete linear source of an inlet stream `φ` over the train stream `ψ`: `s [(∂_s - ν L_ε) e + B_ε e]` with `e =
vel ε φ` and `L_ε = ∂_q² + ∂_η² - 2 ε (K + 1) ∂_q + ε² [(K + 1)² - diag(1, 0)]` (BCL, before (7.20)). -/
noncomputable def inletSource (ν ε : ℝ) (ψ φ : Pt → ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  x.2.2 * (pd 2 (vel ε φ i) x
    - ν * (pd 0 (pd 0 (vel ε φ i)) x + pd 1 (pd 1 (vel ε φ i)) x
      - 2 * ε * (dil (pd 0 (vel ε φ i)) x + pd 0 (vel ε φ i) x)
      + ε ^ 2 * (dil (fun y => dil (vel ε φ i) y + vel ε φ i y) x
        + (dil (vel ε φ i) x + vel ε φ i x) - if i = 0 then vel ε φ i x else 0))
    + (vel ε ψ 0 x * radial ε (vel ε φ i) x + vel ε ψ 1 x * pd 1 (vel ε φ i) x
      + vel ε φ 0 x * radial ε (vel ε ψ i) x + vel ε φ 1 x * pd 1 (vel ε ψ i) x))
/-- The inlet column `C_ε : ℝ² → X`. -/
noncomputable def inletCol (ν ε : ℝ) (ψ : Pt → ℝ) (φ : Fin 2 → Pt → ℝ) : V2 →L[ℝ] Src ν :=
  ∑ i, (EuclideanSpace.proj i : V2 →L[ℝ] ℝ).smulRight (srcOf ν (inletSource ν ε ψ (φ i)))
/-- The row `A_ε (f, α) = (1 + K_ε) f + C_ε α` of BCL Section 7.3. -/
noncomputable def row (ν ε : ℝ) (ψ : Pt → ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) :
    Src ν × V2 →L[ℝ] Src ν :=
  (ContinuousLinearMap.id ℝ (Src ν) + advect ν ε (vel ε ψ) T).coprod (inletCol ν ε ψ φ)

/-! #### What it means to be the free response -/
/-- A smooth test function on the chart: periodic in `q`, with compact support in `η` and in `s > 0`. -/
structure IsTest (ν : ℝ) (φ : Pt → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  periodic : ∀ x : Pt, φ (x.1 + cell ν, x.2) = φ x
  support : ∃ r > 0, ∀ x : Pt, φ x ≠ 0 → |x.2.1| ≤ r ∧ r⁻¹ ≤ x.2.2 ∧ x.2.2 ≤ r
/-- `bS = s ∂_s b`, `bR = √s Q_ε b` and `bA = √s ∂_η b` in the sense of distributions. -/
structure IsGraph (ν ε : ℝ) (b bS bR bA : Src ν) : Prop where
  age : ∀ φ, IsTest ν φ → ∀ i, ∫ x in chartDomain ν, b x i * pd 2 (fun y => y.2.2 * φ y) x
    = -∫ x in chartDomain ν, bS x i * φ x
  rad : ∀ φ, IsTest ν φ → ∀ i, ∫ x in chartDomain ν, b x i * (pd 0 φ x
      - ε * (2 * pd 2 (fun y => y.2.2 * φ y) x + pd 1 (fun y => y.2.1 * φ y) x - φ x))
    = -∫ x in chartDomain ν, bR x i / √x.2.2 * φ x
  ax : ∀ φ, IsTest ν φ → ∀ i, ∫ x in chartDomain ν, b x i * pd 1 φ x
    = -∫ x in chartDomain ν, bA x i / √x.2.2 * φ x
/-- `b` is the flat free response `T₀ F`: `(∂_s - ν Δ) b = P₀ F / s` on the cylinder with the
planar Leray projection `P₀`, and `b` is divergence free. -/
structure IsFlatResponse (ν : ℝ) (F b : Src ν) : Prop where
  div_free : ∀ g, IsTest ν g → ∫ x in chartDomain ν, (b x 0 * pd 0 g x + b x 1 * pd 1 g x) = 0
  equation : ∀ φ : Fin 2 → Pt → ℝ, (∀ i, IsTest ν (φ i)) →
    (∀ x, pd 0 (φ 0) x + pd 1 (φ 1) x = 0) →
    ∫ x in chartDomain ν, ∑ i, b x i * (-pd 2 (φ i) x
        - ν * (pd 0 (pd 0 (φ i)) x + pd 1 (pd 1 (φ i)) x))
      = ∫ x in chartDomain ν, ∑ i, F x i * φ i x / x.2.2
/-- The cylindrical radius of a point of `ℝ³`. -/
noncomputable def cylRad (y : E3) : ℝ := √(y 0 ^ 2 + y 1 ^ 2)
/-- For `c > 0`, the representative of `q` modulo `c` in `[0, c)`. -/
noncomputable def wrap (c q : ℝ) : ℝ := c * Int.fract (q / c)
/-- The chart point of `(τ, y)`, for `ε = 1/R`. -/
noncomputable def chartOf (ν ε τ : ℝ) (y : E3) : Pt :=
  (wrap (cell ν) (Real.log (ε * cylRad y) / ε + τ / (2 * ε)), y 2 / (ε * cylRad y),
    ((ε * cylRad y) ^ 2)⁻¹)
/-- The field `√s (b₁ e_ρ + b₂ e₃)` in similarity variables. It is `0` on the axis by convention. -/
noncomputable def lift (ν ε : ℝ) (b : Pt → V2) (τ : ℝ) (y : E3) : E3 :=
  (ε * cylRad y)⁻¹ • (WithLp.toLp 2 ![b (chartOf ν ε τ y) 0 * (y 0 / cylRad y),
    b (chartOf ν ε τ y) 0 * (y 1 / cylRad y), b (chartOf ν ε τ y) 1] : E3)
/-- The period `P = 2 ε c` in similarity time. -/
noncomputable def period (ν ε : ℝ) : ℝ := 2 * ε * cell ν
/-- A smooth test function of `(τ, y)`: `P`-periodic in `τ`, with compact support in `y`. -/
structure IsPhysTest {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (P : ℝ)
    (φ : ℝ → E3 → G) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry φ)
  periodic : ∀ τ, φ (τ + P) = φ τ
  support : ∃ r, ∀ τ y, φ τ y ≠ 0 → ‖y‖ ≤ r
/-- The divergence of a field on `ℝ³`. -/
noncomputable def div3 (u : E3 → E3) (y : E3) : ℝ :=
  ∑ i, fderiv ℝ u y (EuclideanSpace.single i 1) i
/-- The Laplacian of a field on `ℝ³`. -/
noncomputable def lap3 (u : E3 → E3) (y : E3) : E3 :=
  ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)
/-- The lift `w` of `b` is the free projected response to the lift of `F`: `w` is periodic,
divergence free, and `∂_τ w - y·∇w/2 - ν Δw - w/2 = P F` in the sense of distributions, tested
against divergence-free fields (BCL Lemma 6.1 at `μ = 0`). -/
structure IsFreeResponse (ν ε : ℝ) (F b : Src ν) : Prop where
  div_free : ∀ g : ℝ → E3 → ℝ, IsPhysTest (period ν ε) g →
    ∫ τ in Ioc 0 (period ν ε), ∫ y, fderiv ℝ (g τ) y (lift ν ε b τ y) = 0
  equation : ∀ φ : ℝ → E3 → E3, IsPhysTest (period ν ε) φ → (∀ τ y, div3 (φ τ) y = 0) →
    ∫ τ in Ioc 0 (period ν ε), ∫ y, inner ℝ (lift ν ε b τ y)
        (-deriv (fun r => φ r y) τ + (2⁻¹ : ℝ) • fderiv ℝ (φ τ) y y + φ τ y - ν • lap3 (φ τ) y)
      = ∫ τ in Ioc 0 (period ν ε), ∫ y, inner ℝ (lift ν ε F τ y) (φ τ y)

/-! ### Velocity fields on `ℝ³` and on the torus `ℝ³/ℤ³`
A field on the torus is given by its values on the unit cube centred at `0`. -/

/-- The domain `D` with its convention for the mean: `ℝ³`, the torus with unrestricted mean, the
torus with mean zero. -/
inductive Dom
  | space
  | torus
  | torusZero
/-- The unit cube centred at the origin. -/
def cube : Set E3 := {x | ∀ i, x i ∈ Ico (-(1 / 2) : ℝ) (1 / 2)}
/-- A lattice vector. -/
noncomputable def latt (k : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => (k i : ℝ)
/-- Lebesgue measure of the domain. -/
noncomputable def Dom.vol : Dom → Measure E3
  | .space => volume
  | _ => volume.restrict cube
/-- The value at any point of `ℝ³` of a field on the domain: periodic extension on the torus. -/
noncomputable def Dom.ext {G : Type*} (D : Dom) (f : E3 → G) : E3 → G :=
  match D with
  | .space => f
  | _ => fun x => f (WithLp.toLp 2 fun i => x i - ⌊x i + 1 / 2⌋)
/-- Smooth tests: compactly supported on `ℝ³`, periodic on the torus. -/
structure Dom.IsTest {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (D : Dom)
    (φ : E3 → G) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : D = .space → HasCompactSupport φ
  periodic : D ≠ .space → ∀ (k : Fin 3 → ℤ) x, φ (x + latt k) = φ x
/-- Smooth tests with divergence zero. -/
def Dom.IsSolTest (D : Dom) (φ : E3 → E3) : Prop := D.IsTest φ ∧ ∀ x, div3 φ x = 0
/-- Square integrable vector fields. -/
abbrev Dom.L2 (D : Dom) : Type := Lp E3 2 D.vol
/-- Gradients of tests, and constants when the mean is zero by convention. -/
def Dom.gradients (D : Dom) : Set D.L2 :=
  {f | ∃ g : E3 → ℝ, D.IsTest g ∧ f =ᵐ[D.vol] gradient g}
    ∪ {f | D = .torusZero ∧ ∃ c : E3, f =ᵐ[D.vol] fun _ => c}
/-- The space `H` of solenoidal square integrable fields. -/
noncomputable def Dom.sol (D : Dom) : Submodule ℝ D.L2 := (Submodule.span ℝ D.gradients)ᗮ
/-- The space `H` as a type. -/
abbrev Dom.H (D : Dom) : Type := D.sol

noncomputable instance (D : Dom) : MeasurableSpace D.H := borel _
instance (D : Dom) : BorelSpace D.H := ⟨rfl⟩
/-- `h` has the smooth representative `f`. -/
def Dom.HasSmoothRep (D : Dom) (h : D.H) : Prop :=
  ∃ f : E3 → E3, ContDiff ℝ ∞ f ∧ (D ≠ .space → ∀ (k : Fin 3 → ℤ) x, f (x + latt k) = f x) ∧
    h.1 =ᵐ[D.vol] f
/-- `s ∫_{|y| < 1} |y|^{-3-2s} ‖u(· + y) - u‖² dy`, the square of the Sobolev seminorm. The factor
`s` makes it vanish for `s = 0`. The part `|y| ≥ 1` is bounded by the `L²` norm, so `sobNorm` below is
equivalent to the usual norm of `H^s`. -/
noncomputable def Dom.sobSemi (D : Dom) (s : ℝ) (u : E3 → E3) : ℝ≥0∞ :=
  ENNReal.ofReal s * ∫⁻ y in Metric.ball (0 : E3) 1, ENNReal.ofReal (‖y‖ ^ (-(3 + 2 * s)))
    * ∫⁻ x, ‖D.ext u (x + y) - D.ext u x‖ₑ ^ 2 ∂D.vol
/-- The norm of `H^s`, for `0 ≤ s < 1`; it is `∞` outside `H^s`. -/
noncomputable def Dom.sobNorm (D : Dom) (s : ℝ) (u : D.H) : ℝ≥0∞ :=
  (‖u‖ₑ ^ 2 + D.sobSemi s u.1) ^ (1 / 2 : ℝ)
/-- `H^s_σ = H^s ∩ H`. -/
def Dom.Hs (D : Dom) (s : ℝ) : Set D.H := {u | D.sobNorm s u < ⊤}
/-- A set that is dense in `H^s_σ`. -/
def Dom.DenseHs (D : Dom) (s : ℝ) (A : Set D.H) : Prop :=
  A ⊆ D.Hs s ∧ ∀ u ∈ D.Hs s, ∀ r : ℝ≥0∞, 0 < r → ∃ v ∈ A, D.sobNorm s (v - u) < r
/-- `g i` is the weak derivative of `u` in direction `i`. -/
def Dom.IsWeakGrad (D : Dom) (u : D.L2) (g : Fin 3 → D.L2) : Prop :=
  ∀ φ : E3 → E3, D.IsTest φ → ∀ i, ∫ x, inner ℝ (g i x) (φ x) ∂D.vol
    = -∫ x, inner ℝ (u x) (fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂D.vol
/-- `‖∇u‖²`, equal to `∞` when `u` is not in `H¹`. -/
noncomputable def Dom.dissip (D : Dom) (u : D.H) : ℝ≥0∞ :=
  ⨅ (g : Fin 3 → D.L2) (_ : D.IsWeakGrad u.1 g), ∑ i, ‖g i‖ₑ ^ 2
/-- The drift of the Navier--Stokes equations paired with a solenoidal test:
`∫ u · Δφ + ∫ (u ⊗ u) : ∇φ`, where `(u ⊗ u) : ∇φ = ∑ u_i u_j ∂_j φ_i`. -/
noncomputable def Dom.drift (D : Dom) (u : D.H) (φ : E3 → E3) : ℝ :=
  ∫ x, (inner ℝ (u.1 x) (lap3 φ x) + inner ℝ (u.1 x) (fderiv ℝ φ x (u.1 x))) ∂D.vol
/-- The pairing with a test. -/
noncomputable def Dom.pair (D : Dom) (u : D.H) (φ : E3 → E3) : ℝ :=
  ∫ x, inner ℝ (u.1 x) (φ x) ∂D.vol
end

/-! ### Solutions of the stochastic Navier--Stokes equations
The noise is `∑ₖ G(u)ₖ dWᵏ` with independent Brownian motions `Wᵏ`, the coordinates of cylindrical
Brownian motion in an orthonormal basis of the noise space. -/

section Stochastic
/-- A globally Lipschitz map from `H` to the Hilbert--Schmidt operators `K → H`. With an orthonormal basis of `K`
indexed by `ι`, these operators are the square summable families in `H`. -/
structure Diffusion (D : Dom) (ι : Type) where
  /-- the family `G(u) e_k` -/
  G : D.H → lp (fun _ : ι => D.H) 2
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L G
/-- `∫₀ᵗ f(r) dr` for a function of the time `r ≥ 0`. The integral is `0` by convention when the function
is not integrable. For the solutions in this file it is integrable. -/
noncomputable def timeInt (t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ := ∫ r in Icc (0 : ℝ) t, f r.toNNReal
/-- `∫₀ᵗ f(r) dr` for a function with values in `[0, ∞]`. -/
noncomputable def timeLInt (t : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r in Icc (0 : ℝ) t, f r.toNNReal

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
/-- Independent Brownian motions `Wᵏ` for the filtration `ℱ`: they are adapted, and the increments
after time `s` are jointly independent of `ℱ_s`. -/
structure IsCylBrownian {ι : Type} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ι → ℝ≥0 → Ω → ℝ) : Prop where
  brownian : ∀ k, IsBrownianReal (W k) P
  independent : iIndepFun (fun k ω t => W k t ω) P
  adapted : ∀ k, StronglyAdapted ℱ (W k)
  future : ∀ s, Indep (⨆ (k : ι) (t : ℝ≥0), MeasurableSpace.comap
    (fun ω => W k (s + t) ω - W k s ω) inferInstance) (ℱ s) P
/-- Continuous local martingales. -/
def IsContLocalMart (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Continuous fun t => N t ω) ∧ Locally (fun X => Martingale X ℱ P) ℱ N P
/-- `N = ∑ₖ ∫ fₖ dWᵏ`, for a countable family of Brownian motions. Up to indistinguishability the Itô integral is the
only continuous local martingale from zero with `[N, Wᵏ] = ∫ fₖ dt` and `[N] = ∫ ∑ₖ fₖ² dt`. -/
structure IsItoIntegral {ι : Type} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ι → ℝ≥0 → Ω → ℝ) (f : ι → ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℝ) : Prop where
  progressive : ∀ k, IsProgressive ℱ (f k)
  square_integrable : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => ∑' k, ‖f k r ω‖ₑ ^ 2) < ⊤
  zero : ∀ᵐ ω ∂P, N 0 ω = 0
  localMart : IsContLocalMart ℱ P N
  bracket_noise : ∀ k, IsContLocalMart ℱ P fun t ω => N t ω * W k t ω - timeInt t fun r => f k r ω
  bracket : IsContLocalMart ℱ P fun t ω => N t ω ^ 2 - timeInt t fun r => ∑' k, f k r ω ^ 2
/-- A weak solution on `[0, ∞)`: a filtered probability space and a progressive process `u` that is
weakly continuous in `H`, locally in `L²_t H¹_x` down to time zero, starts at `h` and satisfies the
equation on solenoidal tests. The noise term `N`, tested with `φ`, is a continuous local martingale
from zero with `[N] = ∫ ∑ₖ ⟨G(u)ₖ, φ⟩² dt`, that is, with covariance density `G(u) G(u)*`. No Brownian
motion is asked for: this is the generality that Section 6 of the paper allows. -/
structure WeakSol {D : Dom} {ι : Type} (Φ : Diffusion D ι) (h : D.H) (Ω : Type) where
  /-- the events -/
  mΩ : MeasurableSpace Ω
  /-- the probability -/
  P : Measure Ω
  prob : IsProbabilityMeasure P
  /-- the filtration -/
  ℱ : Filtration ℝ≥0 mΩ
  /-- the velocity -/
  u : ℝ≥0 → Ω → D.H
  progressive : IsProgressive ℱ u
  weakCont : ∀ᵐ ω ∂P, ∀ v : D.H, Continuous fun t => inner ℝ (u t ω) v
  initial : ∀ᵐ ω ∂P, u 0 ω = h
  gradient : ∀ᵐ ω ∂P, ∀ T, timeLInt T (fun r => D.dissip (u r ω)) < ⊤
  equation : ∀ φ, D.IsSolTest φ → ∃ N : ℝ≥0 → Ω → ℝ,
    (∀ᵐ ω ∂P, N 0 ω = 0) ∧ IsContLocalMart ℱ P N ∧
    IsContLocalMart ℱ P (fun t ω => N t ω ^ 2
      - timeInt t fun r => ∑' k, D.pair (Φ.G (u r ω) k) φ ^ 2) ∧
    ∀ᵐ ω ∂P, ∀ t, D.pair (u t ω) φ
      = D.pair h φ + timeInt t (fun r => D.drift (u r ω) φ) + N t ω
/-- A martingale solution as in Section 1.1 of the paper: the noise term is the Itô integral of
`G(u)` against cylindrical Brownian motion in the filtration. -/
structure MartSol {D : Dom} {ι : Type} (Φ : Diffusion D ι) (h : D.H) (Ω : Type)
    extends WeakSol Φ h Ω where
  /-- the Brownian motions -/
  W : ι → ℝ≥0 → Ω → ℝ
  brownian : IsCylBrownian ℱ P W
  integral : ∀ φ, D.IsSolTest φ → ∃ N : ℝ≥0 → Ω → ℝ,
    IsItoIntegral ℱ P W (fun k r ω => D.pair (Φ.G (u r ω) k) φ) N ∧
    ∀ᵐ ω ∂P, ∀ t, D.pair (u t ω) φ
      = D.pair h φ + timeInt t (fun r => D.drift (u r ω) φ) + N t ω
/-- Class (b), stopped-energy solutions: the expected energy inequality from time zero at every
bounded stopping time, with finite right side. -/
def WeakSol.IsStopped {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type}
    (X : WeakSol Φ h Ω) : Prop :=
  letI := X.mΩ
  ∀ τ : Ω → ℝ≥0, IsStoppingTime X.ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∃ T, ∀ ω, τ ω ≤ T) →
    ∫⁻ ω, (‖X.u (τ ω) ω‖ₑ ^ 2 + 2 * timeLInt (τ ω) fun r => D.dissip (X.u r ω)) ∂X.P
        ≤ ‖h‖ₑ ^ 2 + ∫⁻ ω, timeLInt (τ ω) (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P ∧
      ∫⁻ ω, timeLInt (τ ω) (fun r => ‖Φ.G (X.u r ω)‖ₑ ^ 2) ∂X.P < ⊤
/-- The mean of `θ (ℓ · u(t))`. -/
noncomputable def WeakSol.mean {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type}
    (X : WeakSol Φ h Ω) (θ : ℝ → ℝ) (ℓ : D.H) (t : ℝ≥0) : ℝ :=
  letI := X.mΩ
  ∫ ω, θ (inner ℝ ℓ (X.u t ω)) ∂X.P
/-- The separation in Theorem 1.1 (ii) for two sequences of data and the solutions of class `C`:
for each small fixed `t > 0` some bounded continuous function of one linear observation has means
at time `t` that differ by at least `1/2`, for all late indices of the two sequences and every
choice of solutions. The existence of solutions is not part of this statement. -/
def Separated {D : Dom} {ι : Type} (Φ : Diffusion D ι)
    (C : ∀ {h : D.H} {Ω : Type}, WeakSol Φ h Ω → Prop) (h₀ h₁ : ℕ → D.H) : Prop :=
  ∃ T : ℝ≥0, 0 < T ∧ ∀ t, 0 < t → t < T → ∃ (ℓ : D.H) (θ : ℝ → ℝ), Continuous θ ∧
    (∀ r, θ r ∈ Icc (0 : ℝ) 1) ∧ ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ (Ω₀ Ω₁ : Type)
      (X₀ : WeakSol Φ (h₀ n) Ω₀) (X₁ : WeakSol Φ (h₁ m) Ω₁), C X₀ → C X₁ →
      X₀.mean θ ℓ t + 1 / 2 ≤ X₁.mean θ ℓ t
end Stochastic

/-! ### Suitable solutions, heat-subtracted solutions, laws and prevalence -/

section Suitable

/-! #### Fields -/
/-- The scalar Laplacian. -/
noncomputable def lapS (χ : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, fderiv ℝ (fun z => fderiv ℝ χ z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
open Classical in
/-- The weak gradient, with `wgrad u i` the derivative in direction `i`. It is `0` by convention when there is none. -/
noncomputable def Dom.wgrad (D : Dom) (u : D.L2) : Fin 3 → D.L2 :=
  if h : ∃ g, D.IsWeakGrad u g then h.choose else 0
/-- `p` is the pressure `∑ R_i R_j (u_i u_j)` of `u`: it lies in `L²`, solves
`-Δp = ∑ ∂_i ∂_j (u_i u_j)` in the sense of distributions, and has mean zero on the torus. These
properties determine it. They are asked for at almost every time, when `u` is in `H¹` and so in `L⁴`:
then `u_i u_j` is in `L²`, where the Riesz transforms are bounded by Plancherel's identity. -/
structure Dom.IsPressure (D : Dom) (u : D.H) (p : E3 → ℝ) : Prop where
  mem : MemLp p 2 D.vol
  equation : ∀ φ : E3 → ℝ, D.IsTest φ → ∫ x, p x * lapS φ x ∂D.vol
    = -∫ x, ∑ i, ∑ j, u.1 x i * u.1 x j * fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) ∂D.vol
  mean : D ≠ .space → ∫ x, p x ∂D.vol = 0
/-- The weights in the energy inequalities: nonnegative smooth tests, and the constant `1` for the global inequality. -/
def Dom.IsWeight (D : Dom) (χ : E3 → ℝ) : Prop := (D.IsTest χ ∧ ∀ x, 0 ≤ χ x) ∨ χ = fun _ => 1
/-- `∫ χ |u|² / 2`. The integral is `0` by convention when the function is not integrable. For the
solutions in this file it is integrable. -/
noncomputable def Dom.energyOn (D : Dom) (χ : E3 → ℝ) (u : D.H) : ℝ :=
  ∫ x, χ x * (‖u.1 x‖ ^ 2 / 2) ∂D.vol
/-- `∫ χ |∇u|²`. The integral is `0` by convention when the function is not integrable. For the
solutions in this file it is integrable. -/
noncomputable def Dom.dissipOn (D : Dom) (χ : E3 → ℝ) (u : D.H) : ℝ :=
  ∫ x, χ x * ∑ i, ‖D.wgrad u.1 i x‖ ^ 2 ∂D.vol
/-- `∫ [e Δχ + (e + p) u·∇χ]` with `e = |u|²/2`. The integral is `0` by convention when the function is
not integrable. For the solutions in this file it is integrable at almost every time. -/
noncomputable def Dom.fluxOn (D : Dom) (χ : E3 → ℝ) (u : D.H) (p : E3 → ℝ) : ℝ :=
  ∫ x, (‖u.1 x‖ ^ 2 / 2 * lapS χ x + (‖u.1 x‖ ^ 2 / 2 + p x) * fderiv ℝ χ x (u.1 x)) ∂D.vol
/-- `∫ₛᵗ f(r) dr` for a function of the time `r ≥ 0`. The integral is `0` by convention when the function
is not integrable. For the solutions in this file it is integrable. -/
noncomputable def timeIntFrom (s t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ := ∫ r in Ioc (s : ℝ) t, f r.toNNReal

/-! #### Class (a): suitable Leray--Hopf martingale solutions -/

variable {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {Ω : Type}
/-- The local Itô energy inequality with weight `χ` from time `s` to time `t` on one path. -/
def EnergyIneq (Φ : Diffusion D ι) (χ : E3 → ℝ) (u : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℝ≥0 → ℝ)
    (s t : ℝ≥0) : Prop :=
  D.energyOn χ (u t) + timeIntFrom s t (fun r => D.dissipOn χ (u r))
    ≤ D.energyOn χ (u s) + timeIntFrom s t (fun r => D.fluxOn χ (u r) (p r)
        + ∑' k, D.energyOn χ (Φ.G (u r) k)) + (N t - N s)
/-- Class (a): the local Itô energy inequality for every nonnegative smooth compactly supported weight
and the global one, almost surely from time `0` and from almost every later time, for all later
times. The noise term is the Itô integral of `∫ χ u·G(u)ₖ`. -/
def MartSol.IsSuitable (X : MartSol Φ h Ω) : Prop :=
  letI := X.mΩ
  ∃ p : ℝ≥0 → Ω → E3 → ℝ, (Measurable fun z : ℝ≥0 × Ω × E3 => p z.1 z.2.1 z.2.2) ∧
    (∀ᵐ ω ∂X.P, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      D.IsPressure (X.u r.toNNReal ω) (p r.toNNReal ω)) ∧
    ∀ χ, D.IsWeight χ → ∃ N : ℝ≥0 → Ω → ℝ,
      IsItoIntegral X.ℱ X.P X.W
        (fun k r ω => ∫ x, χ x * inner ℝ ((X.u r ω).1 x) ((Φ.G (X.u r ω) k).1 x) ∂D.vol) N ∧
      ∀ᵐ ω ∂X.P,
        (∀ t, EnergyIneq Φ χ (fun r => X.u r ω) (fun r => p r ω) (fun r => N r ω) 0 t) ∧
        ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ≥ s.toNNReal,
          EnergyIneq Φ χ (fun r => X.u r ω) (fun r => p r ω) (fun r => N r ω) s.toNNReal t
/-- The class (a) as a class of weak solutions. -/
def WeakSol.InSuitable (X : WeakSol Φ h Ω) : Prop := ∃ Y : MartSol Φ h Ω, Y.toWeakSol = X ∧ Y.IsSuitable

/-! #### Class (c): Romito's heat-subtracted additive solutions -/
/-- Additive noise: the coefficient does not depend on the velocity. -/
def Diffusion.IsAdditive (Φ : Diffusion D ι) : Prop := ∀ u v, Φ.G u = Φ.G v
/-- `∫ z·((a·∇) v)`. The integral is `0` by convention when the function is not integrable. For the
solutions in this file it is integrable at almost every time. -/
noncomputable def Dom.work (D : Dom) (z a v : D.H) : ℝ :=
  ∫ x, ∑ j, a.1 x j * inner ℝ (z.1 x) (D.wgrad v.1 j x) ∂D.vol
/-- The energy balance functional `ℰ_t(v, z)` of Romito at viscosity one. `toReal` turns `∞` into `0`.
This matters only on a null set of times. -/
noncomputable def Dom.balance (D : Dom) (v z : ℝ≥0 → D.H) (t : ℝ≥0) : ℝ :=
  ‖v t‖ ^ 2 / 2 + timeInt t (fun r => (D.dissip (v r)).toReal)
    - timeInt t (fun r => D.work (z r) (v r + z r) (v r))
/-- Class (c), M. Romito, *Critical strong Feller regularity for Markov solutions to the Navier--Stokes
equations*, arXiv:1003.4623, Definitions 2.1 and 2.2, for the initial velocity `h`: `z` is the solution of the linear heat equation
with the noise of `u` and `z(0) = 0`, the difference `v = u - z` has paths in the energy class, and
there is a null set `S ⊆ (0, ∞)` such that for every `s ∉ S` and `t ≥ s` almost surely
`ℰ_t(v, z) ≤ ℰ_s(v, z)`. The noise tested with `φ` is read off from the equation of `u`. -/
def WeakSol.IsHeatSubtracted (X : WeakSol Φ h Ω) : Prop :=
  letI := X.mΩ
  ∃ z : ℝ≥0 → Ω → D.H, (∀ t, Measurable (z t)) ∧
    (∀ᵐ ω ∂X.P, z 0 ω = 0 ∧ (∀ w : D.H, Continuous fun t => inner ℝ (z t ω) w) ∧
      ∀ φ, D.IsSolTest φ → ∀ t, D.pair (z t ω) φ = timeInt t (fun r => D.pair (z r ω) (lap3 φ))
        + (D.pair (X.u t ω) φ - D.pair h φ - timeInt t fun r => D.drift (X.u r ω) φ)) ∧
    (∀ᵐ ω ∂X.P, ∀ T : ℝ≥0, (∃ C, ∀ t ≤ T, ‖X.u t ω - z t ω‖ ≤ C) ∧
      timeLInt T (fun r => D.dissip (X.u r ω - z r ω)) < ⊤) ∧
    ∃ S : Set ℝ≥0, 0 ∉ S ∧ (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r.toNNReal ∉ S) ∧
      ∀ s ∉ S, ∀ t ≥ s, ∀ᵐ ω ∂X.P,
        D.balance (fun r => X.u r ω - z r ω) (fun r => z r ω) t
          ≤ D.balance (fun r => X.u r ω - z r ω) (fun r => z r ω) s

/-! #### Laws and prevalence -/
/-- The law of the velocity on `[0, T]`, on the sigma field of the time evaluations. The map is measurable
because `u` is progressive, so this is a probability measure. -/
noncomputable def WeakSol.law (X : WeakSol Φ h Ω) (T : ℝ≥0) : Measure (Iic T → D.H) :=
  letI := X.mΩ
  X.P.map fun ω t => X.u t ω
/-- Assertion (i) at the datum `h`: a family of global suitable solutions, indexed by `[0, 1]`, whose
laws are pairwise mutually singular on every initial interval of positive length. -/
def SingularContinuum (Φ : Diffusion D ι) (h : D.H) : Prop :=
  ∃ (Ω : Icc (0 : ℝ) 1 → Type) (X : ∀ b, MartSol Φ h (Ω b)), (∀ b, (X b).IsSuitable) ∧
    ∀ b b', b ≠ b' → ∀ T : ℝ≥0, 0 < T → (X b).law T ⟂ₘ (X b').law T
/-- `K` is compact in the topology of `H^s_σ`. -/
def Dom.IsCompactHs (D : Dom) (s : ℝ) (K : Set D.H) : Prop :=
  K ⊆ D.Hs s ∧ ∀ x : ℕ → D.H, (∀ n, x n ∈ K) → ∃ y ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => D.sobNorm s (x (φ n) - y)) atTop (𝓝 0)
/-- Prevalence in `H^s_σ` (Hunt, Sauer and Yorke): a Borel set such that some compactly supported probability gives
every translate of its complement measure zero. The Borel sets of `H^s_σ` are the Borel sets of `H` inside `H^s_σ`. -/
def Dom.Prevalent (D : Dom) (s : ℝ) (S : Set D.H) : Prop :=
  S ⊆ D.Hs s ∧ MeasurableSet S ∧ ∃ μ : Measure D.H, IsProbabilityMeasure μ ∧
    (∃ K, D.IsCompactHs s K ∧ μ Kᶜ = 0) ∧ ∀ g ∈ D.Hs s, μ {ψ | g + ψ ∉ S} = 0
end Suitable

/-! ### Approximating data and Feller selections -/

section Selection
/-- Two sequences of smooth data in `H^s_σ` that converge to `h` in `H^s_σ`. -/
def Approximate (D : Dom) (s : ℝ) (h : D.H) (h₀ h₁ : ℕ → D.H) : Prop :=
  (∀ n, D.HasSmoothRep (h₀ n) ∧ D.HasSmoothRep (h₁ n) ∧ h₀ n ∈ D.Hs s ∧ h₁ n ∈ D.Hs s) ∧
    Tendsto (fun n => D.sobNorm s (h₀ n - h)) atTop (𝓝 0) ∧
    Tendsto (fun n => D.sobNorm s (h₁ n - h)) atTop (𝓝 0)

variable {D : Dom} {ι : Type}
/-- A selection: one solution of the class `Cl` for every datum in `H^s_σ`. A selection for all data in
`H` restricts to one of these. -/
structure Selection (Φ : Diffusion D ι) (s : ℝ) (Cl : ∀ {h : D.H} {Ω : Type}, WeakSol Φ h Ω → Prop) where
  /-- the probability space for each datum -/
  Ω : D.Hs s → Type
  /-- the chosen solution -/
  X : ∀ h : D.Hs s, WeakSol Φ h.1 (Ω h)
  mem : ∀ h, Cl (X h)
/-- The Feller property at the datum `h` with the topology of `H^s_σ` for the data: the mean of every
bounded continuous function on `H` at every positive time is continuous at `h`. -/
def Selection.FellerAt {Φ : Diffusion D ι} {s : ℝ}
    {Cl : ∀ {h : D.H} {Ω : Type}, WeakSol Φ h Ω → Prop} (S : Selection Φ s Cl) (h : D.Hs s) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ f : D.H →ᵇ ℝ, ∀ x : ℕ → D.Hs s,
    Tendsto (fun n => D.sobNorm s ((x n).1 - h.1)) atTop (𝓝 0) →
      Tendsto (fun n => letI := (S.X (x n)).mΩ; ∫ ω, f ((S.X (x n)).u t ω) ∂(S.X (x n)).P) atTop
        (𝓝 (letI := (S.X h).mΩ; ∫ ω, f ((S.X h).u t ω) ∂(S.X h).P))
end Selection

/-! ## Part II. What is taken from the literature -/

section
open scoped ContDiff

/-! ### What is taken from Buckmaster, Coiculescu and Li
T. Buckmaster, M. P. Coiculescu and C. Li, *Non-uniqueness of Leray--Hopf solutions to the
unforced three-dimensional Navier--Stokes equations*, Hexagon 2611.00143v1 (2026), cited as BCL.
The comments name the places in BCL. A comment at a number, a function or a map says which object of BCL is
meant. What a structure requires of it is only what its other fields say. A few fields are not displayed
there in exactly this form, see AUDIT_NOTES.md. The estimates (7.20)--(7.22) of BCL are printed only for
`ε = e^{-d/ν}` with `d` in a compact interval. They are NOT fields here: what is needed for all
`0 < ε ≤ ε₀` is proved in this project. -/

/-- BCL's `≤ P` ("`P` denotes a polynomial in `c, ν⁻¹`", Section 3, with `c = ν⁻²`), for a function of the viscosity and
the chart point: there is a polynomial bound in `ν⁻¹` for all sufficiently small `ν` and all positive ages. -/
def PolyLe (f : ℝ → Pt → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 < ν₁ ∧
    ∀ ν, 0 < ν → ν < ν₁ → ∀ x ∈ ages, |f ν x| ≤ C * ν⁻¹ ^ N
/-- The number of letters `i` in a word: the order of the derivative in that variable. -/
abbrev cnt (i : Fin 3) (w : List (Fin 3)) : ℕ := w.count i
/-- The heat kernel `G_{νs}(η)` on the line. -/
noncomputable def lineHeat (ν : ℝ) (x : Pt) : ℝ :=
  (√(4 * Real.pi * (ν * x.2.2)))⁻¹ * Real.exp (-x.2.1 ^ 2 / (4 * (ν * x.2.2)))
/-- The exact periodic planar train of BCL Section 3 with cell length `c = ν⁻²`: its stream `ψ`,
the mean `S` of the stream over a cell, and the moments `a_{2j}` of (3.12). -/
structure Train where
  /-- the stream `ψ(q, η, s)` for viscosity `ν` -/
  ψ : ℝ → Pt → ℝ
  /-- the horizontal mean of the stream -/
  S : ℝ → Pt → ℝ
  /-- the coefficients `a_{2j}` of (3.11) -/
  a : ℝ → ℕ → ℝ
  /-- a bound for the viscosities in use ("small `ν`") -/
  νT : ℝ
  νT_pos : 0 < νT
  /-- Section 3: the solution is smooth. -/
  ψ_smooth : ∀ ν, 0 < ν → ν < νT → ContDiffOn ℝ ∞ (ψ ν) ages
  /-- Lemma 3.2: every mixed derivative of the mean stream exists. -/
  S_smooth : ∀ ν, 0 < ν → ν < νT → ContDiffOn ℝ ∞ (S ν) ages
  /-- Section 3: the cylinder is `(ℝ/cℤ) × ℝ`. -/
  ψ_periodic : ∀ ν, 0 < ν → ν < νT → ∀ x ∈ ages, ψ ν (x.1 + cell ν, x.2) = ψ ν x
  /-- Section 3: "a bar denotes the normalized horizontal average". -/
  S_mean : ∀ ν, 0 < ν → ν < νT → ∀ x ∈ ages,
    S ν x = (cell ν)⁻¹ * ∫ q in (0 : ℝ)..cell ν, ψ ν (q, x.2)
  /-- Section 3: `v = ∇^⊥ ψ` solves the cylinder Navier--Stokes equations with viscosity `ν`,
  in the vorticity form used in the proof of Lemma 3.2. -/
  ψ_equation : ∀ ν, 0 < ν → ν < νT → ∀ x ∈ ages,
    let vort : Pt → ℝ := fun y => pd 0 (pd 0 (ψ ν)) y + pd 1 (pd 1 (ψ ν)) y
    pd 2 vort x - pd 1 (ψ ν) x * pd 0 vort x + pd 0 (ψ ν) x * pd 1 vort x
      = ν * (pd 0 (pd 0 vort) x + pd 1 (pd 1 vort) x)
  /-- Section 3: the initial stream is `∑_n -2 exp(-((q - nc)² + η²)/4)`. -/
  ψ_initial : ∀ ν, 0 < ν → ν < νT → ∀ q η : ℝ,
    Tendsto (fun s => ψ ν (q, η, s)) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, -2 * Real.exp (-((q - n * cell ν) ^ 2 + η ^ 2) / 4)))
  /-- Lemma 3.2, (3.10), for the stream and in the supremum norm: every weighted mixed derivative
  of `ψ - S` is at most `P e^{-κ ν s / c²}`. -/
  fluctuation : ∀ (w : List (Fin 3)) (m : ℕ), ∃ κ > 0, PolyLe fun ν x =>
    x.2.1 ^ m * pds w (fun y => ψ ν y - S ν y) x * Real.exp (κ * ν * x.2.2 / cell ν ^ 2)
  /-- Lemma 3.2, the sentence after (3.13), for `p = ∞`: `|η^m ∂_η^b ∂_s^ℓ S| ≤ P (1 + s)^{(m - b - 1)/2 - ℓ}`. -/
  mean : ∀ (w : List (Fin 3)) (m : ℕ), 0 ∉ w → PolyLe fun ν x =>
    x.2.1 ^ m * pds w (S ν) x
      * (1 + x.2.2) ^ ((cnt 1 w + 1 - m : ℝ) / 2 + cnt 2 w)
  /-- Lemma 3.2, (3.11) and (3.13), for `p = ∞`: with `R_N = S - ∑_{j ≤ N} a_{2j} ∂_η^{2j} G_{νs}` and `s ≥ 1`, `|η^m
  ∂_η^b ∂_s^ℓ R_N| ≤ P s^{(m - b - 2N - 3)/2 - ℓ}`. -/
  expansion : ∀ (N : ℕ) (w : List (Fin 3)) (m : ℕ), 0 ∉ w → PolyLe fun ν x =>
    if 1 ≤ x.2.2 then
      x.2.1 ^ m * pds w (fun y => S ν y - ∑ j ∈ Finset.range (N + 1),
          a ν j * pds (List.replicate (2 * j) 1) (lineHeat ν) y) x
        * x.2.2 ^ ((cnt 1 w + 2 * N + 3 - m : ℝ) / 2 + cnt 2 w)
    else 0
  /-- Lemma 3.2 at one fixed viscosity, for every order at once. This follows from the sentence "All
  higher-order versions of the argument therefore hold at fixed parameters, without requiring a new
  smallness condition for each order" (BCL, before Lemma 3.2) and the proof of Lemma 3.2, which adds no
  condition on the viscosity. The constant may depend on the viscosity. -/
  fluctuation_fixed : ∀ ν, 0 < ν → ν < νT → ∀ (w : List (Fin 3)) (m : ℕ), ∃ κ > 0, ∃ C : ℝ,
    ∀ x ∈ ages, |x.2.1 ^ m * pds w (fun y => ψ ν y - S ν y) x
      * Real.exp (κ * ν * x.2.2 / cell ν ^ 2)| ≤ C
  /-- The same for the mean stream, the sentence after (3.13). -/
  mean_fixed : ∀ ν, 0 < ν → ν < νT → ∀ (w : List (Fin 3)) (m : ℕ), 0 ∉ w → ∃ C : ℝ,
    ∀ x ∈ ages, |x.2.1 ^ m * pds w (S ν) x
      * (1 + x.2.2) ^ ((cnt 1 w + 1 - m : ℝ) / 2 + cnt 2 w)| ≤ C
  /-- The same for the remainder of the mean stream, (3.13). -/
  expansion_fixed : ∀ ν, 0 < ν → ν < νT → ∀ (N : ℕ) (w : List (Fin 3)) (m : ℕ), 0 ∉ w → ∃ C : ℝ,
    ∀ x ∈ ages, 1 ≤ x.2.2 → |x.2.1 ^ m * pds w (fun y => S ν y - ∑ j ∈ Finset.range (N + 1),
          a ν j * pds (List.replicate (2 * j) 1) (lineHeat ν) y) x
        * x.2.2 ^ ((cnt 1 w + 2 * N + 3 - m : ℝ) / 2 + cnt 2 w)| ≤ C
/-- The free projected response `T_ε` in the chart at spectral shift `μ = 0`, for `ε > 0` and for
`ε = 0`, with the two estimates of BCL Section 6 that are used. They are printed for every
`ε = 1/R` with `P = 2 ε c ≤ 1`, with constants that do not depend on `P`. -/
structure FreeResponse where
  /-- the response with its first derivatives -/
  T : (ν ε : ℝ) → Response ν
  /-- Section 6.3 and Section 6.4: `T_ε = (-A_ε)⁻¹ P_ε`, the conjugate of the projected inverse of `𝓛` of Lemma 6.1. -/
  free : ∀ ν ε, 0 < ν → ν ≤ 1 → 0 < ε → 2 * ε * cell ν ≤ 1 →
    ∀ F, IsFreeResponse ν ε F ((T ν ε).val F)
  /-- (7.3): `T₀` solves the flat equation. -/
  flat : ∀ ν, 0 < ν → ν ≤ 1 → ∀ F, IsFlatResponse ν F ((T ν 0).val F)
  /-- The other three maps are the derivatives named in (6.13). -/
  graph : ∀ ν ε, 0 < ν → ν ≤ 1 → 0 ≤ ε → 2 * ε * cell ν ≤ 1 → ∀ F,
    IsGraph ν ε ((T ν ε).val F) ((T ν ε).age F) ((T ν ε).rad F) ((T ν ε).ax F)
  /-- (6.13) at `r = 11/4` and `μ = 0`: `‖T_ε F‖ + ‖S T_ε F‖ + √ν ‖√s (Q_ε, ∂_η) T_ε F‖ ≤ C ‖F‖`, also for `ε = 0`. -/
  bound : ∃ C : ℝ, ∀ ν ε, 0 < ν → ν ≤ 1 → 0 ≤ ε → 2 * ε * cell ν ≤ 1 → ∀ F,
    ‖(T ν ε).val F‖ + ‖(T ν ε).age F‖ + √ν * (‖(T ν ε).rad F‖ + ‖(T ν ε).ax F‖) ≤ C * ‖F‖
  /-- Proposition 6.5, (6.14), at `μ = 0`: for a first-order operator `B` in `q, η` with smooth coefficients supported
  in the box `σ ≤ s ≤ H`, `|η| ≤ L`, `‖B (T_ε - T₀)‖ ≤ C Γ^k ε^{2/539}`. Here `Γ` is any number above `2 + ν + ν⁻¹ + c +
  c⁻¹ + σ⁻¹ + H + L`, the `C^8` norms of the two cutoffs of Proposition 6.4 and finitely many seminorms of the
  coefficients. -/
  comparison : ∃ (k j : ℕ) (C : ℝ), ∀ ν ε, 0 < ν → ν ≤ 1 → 0 < ε → 2 * ε * cell ν ≤ 1 →
    ∀ σ H L Γ : ℝ, 0 < σ → σ < H → 0 < L →
      2 + ν + ν⁻¹ + cell ν + (cell ν)⁻¹ + σ⁻¹ + H + L ≤ Γ →
    ∀ χ χ₁ : Pt → ℝ, ContDiff ℝ ∞ χ → ContDiff ℝ ∞ χ₁ → CkLe 8 χ Γ → CkLe 8 χ₁ Γ →
      (∀ x : Pt, χ (x.1 + cell ν, x.2) = χ x) → (∀ x : Pt, χ₁ (x.1 + cell ν, x.2) = χ₁ x) →
      (∀ x, χ x ≠ 0 → σ ≤ x.2.2 ∧ x.2.2 ≤ H ∧ |x.2.1| ≤ L) →
      (∃ U, IsOpen U ∧ {x : Pt | σ ≤ x.2.2 ∧ x.2.2 ≤ H ∧ |x.2.1| ≤ L} ⊆ U ∧ ∀ x ∈ U, χ₁ x = 1) →
    ∀ M : Fin 3 → Fin 2 → Fin 2 → Pt → ℝ, (∀ l i i', ContDiffOn ℝ ∞ (M l i i') ages) →
      (∀ l i i', CkLe j (M l i i') Γ) →
      (∀ l i i', ∀ x ∈ ages, M l i i' (x.1 + cell ν, x.2) = M l i i' x) →
      (∀ l i i', ∀ x ∈ ages, M l i i' x ≠ 0 → χ x = 1) →
    ‖firstOrder ν ε (M 0) (M 1) (M 2) (T ν ε) - firstOrder ν 0 (M 0) (M 1) (M 2) (T ν 0)‖
      ≤ C * Γ ^ k * ε ^ (2 / 539 : ℝ)
/-- An inlet stream with its age cutoff: `χ(ν s/Σ) θ(q, η)`. -/
noncomputable def inletOf (cut : ℝ → ℝ) (Sig : ℝ) (θ : ℝ → Fin 2 → ℝ × ℝ → ℝ) (ν : ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  cut (ν / Sig * x.2.2) * θ ν i (x.1, x.2.1)
/-- The flat right inverse of BCL Sections 7.1--7.3 for every loss exponent `m > 0`, with its two
inlet streams. The exponent enters through `Σ`, which fixes the terminal age `T = Σ/ν`. -/
structure FlatInverse (D : Train) (E : FreeResponse) where
  /-- a fixed smooth cutoff, a function of `s/T` -/
  cut : ℝ → ℝ
  /-- the number `Σ` for the loss exponent `m` -/
  Sig : ℝ → ℝ
  /-- the two inlet streams `θ(q, η)` for viscosity `ν`; in BCL they are periodized angular-two eigenstreams -/
  stream : ℝ → Fin 2 → ℝ × ℝ → ℝ
  /-- the right inverse `R₀`, called `J` in the paper -/
  J : (m ν : ℝ) → Src ν →L[ℝ] Src ν × V2
  Sig_pos : ∀ m, 0 < m → 0 < Sig m
  /-- Section 7.2, before (7.18): "an age cutoff equal to one near zero and zero before the terminal time `T`". -/
  cut_smooth : ContDiff ℝ ∞ cut
  cut_young : ∀ u ≤ 1 / 4, cut u = 1
  cut_old : ∀ u ≥ 1 / 2, cut u = 0
  stream_smooth : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ i, ContDiff ℝ ∞ (stream ν i)
  stream_periodic : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ i (z : ℝ × ℝ),
    stream ν i (z.1 + cell ν, z.2) = stream ν i z
  /-- Section 7.3, before (7.20): "the actual periodized stream and every fixed derivative have
  exponential transverse decay, with polynomial `c` costs". Only polynomial decay is recorded. -/
  stream_decay : ∀ (i : Fin 2) (w : List (Fin 3)) (n : ℕ),
    PolyLe fun ν x => x.2.1 ^ n * pds w (fun y => stream ν i (y.1, y.2.1)) x
  /-- The same sentence at one fixed viscosity, for every derivative at once: the stream is an explicit periodized
  function and each of its derivatives has exponential transverse decay. The constant may depend on the viscosity. -/
  stream_decay_fixed : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ (i : Fin 2) (w : List (Fin 3)) (n : ℕ),
    ∃ C : ℝ, ∀ x ∈ ages, |x.2.1 ^ n * pds w (fun y => stream ν i (y.1, y.2.1)) x| ≤ C
  /-- Section 7.3: `A₀ R₀ = 1`. -/
  right_inverse : ∀ m, 0 < m → ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ →
    row ν 0 (D.ψ ν) (inletOf cut (Sig m) stream ν) (E.T ν 0) ∘L J m ν
      = ContinuousLinearMap.id ℝ (Src ν)
  /-- (7.19), "for every fixed `m > 0`": `‖R₀‖ ≤ P e^{m/ν}`. -/
  bound : ∀ m, 0 < m → ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 < ν₁ ∧ ∀ ν, 0 < ν → ν < ν₁ →
    ‖J m ν‖ ≤ C * ν⁻¹ ^ N * Real.exp (m / ν)
/-- The two inlet streams with their age cutoff. -/
noncomputable def FlatInverse.inlet {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (m ν : ℝ) :
    Fin 2 → Pt → ℝ := inletOf Z.cut (Z.Sig m) Z.stream ν
/-- The right inverse of the curved row, `J_ε = J [1 + (A_ε - A₀) J]⁻¹` (BCL (7.22)). `Ring.inverse` is
`0` when the operator is not invertible. For the parameters in use it is invertible by BCL (7.22), and
`FlatInverse.curved_right_inverse` proves what is needed of it. -/
noncomputable def FlatInverse.curved {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (m ν ε : ℝ) :
    Src ν →L[ℝ] Src ν × V2 :=
  Z.J m ν ∘L Ring.inverse (ContinuousLinearMap.id ℝ (Src ν)
    + (row ν ε (D.ψ ν) (Z.inlet m ν) (E.T ν ε) - row ν 0 (D.ψ ν) (Z.inlet m ν) (E.T ν 0))
      ∘L Z.J m ν)

/-! ### What is taken from Buckmaster, Coiculescu and Li, second part
The pressure of the train, the free equation in similarity variables with its uniform norm, and the
growing mode of BCL Section 18 for the background that is built with the right inverse of
`FlatInverse`. The mode is taken from Section 18 and not from BCL Proposition 2.1, because the
paper continues exactly this background to larger lifting radii. -/

section Background

/-! #### The pressure of the train -/
/-- The bounded periodic pressure of the train in its decaying gauge. -/
structure TrainPressure (D : Train) where
  /-- the pressure `p(q, η, s)` -/
  p : ℝ → Pt → ℝ
  smooth : ∀ ν, 0 < ν → ν < D.νT → ContDiffOn ℝ ∞ (p ν) ages
  periodic : ∀ ν, 0 < ν → ν < D.νT → ∀ x ∈ ages, p ν (x.1 + cell ν, x.2) = p ν x
  /-- Section 3: `v = ∇^⊥ ψ` and `p` solve the cylinder Navier--Stokes equations. -/
  momentum : ∀ ν, 0 < ν → ν < D.νT → ∀ x ∈ ages, ∀ i,
    pd 2 (vel 0 (D.ψ ν) i) x + vel 0 (D.ψ ν) 0 x * pd 0 (vel 0 (D.ψ ν) i) x
        + vel 0 (D.ψ ν) 1 x * pd 1 (vel 0 (D.ψ ν) i) x + ![pd 0 (p ν) x, pd 1 (p ν) x] i
      = ν * (pd 0 (pd 0 (vel 0 (D.ψ ν) i)) x + pd 1 (pd 1 (vel 0 (D.ψ ν) i)) x)
  /-- Lemma 3.2, (3.10), for the pressure. -/
  decay : ∀ (w : List (Fin 3)) (m : ℕ), ∃ κ > 0, PolyLe fun ν x =>
    x.2.1 ^ m * pds w (p ν) x * Real.exp (κ * ν * x.2.2 / cell ν ^ 2)
  /-- The same at one fixed viscosity, for every order at once. This follows from BCL, before Lemma
  3.2 ("All higher-order versions of the argument therefore hold at fixed parameters"), and the proof
  of Lemma 3.2, which adds no condition on the viscosity. -/
  decay_fixed : ∀ ν, 0 < ν → ν < D.νT → ∀ (w : List (Fin 3)) (m : ℕ), ∃ κ > 0, ∃ C : ℝ,
    ∀ x ∈ ages, |x.2.1 ^ m * pds w (p ν) x * Real.exp (κ * ν * x.2.2 / cell ν ^ 2)| ≤ C

/-! #### The raw lift -/
/-- `W` lifts the pair `V` off the axis. -/
def LiftsTo (ν ε : ℝ) (V : Fin 2 → Pt → ℝ) (W : ℝ → E3 → E3) : Prop :=
  ∀ τ y, cylRad y ≠ 0 → W τ y = lift ν ε (fun x => WithLp.toLp 2 fun i => V i x) τ y

/-! #### The background equation in the chart -/
/-- `(∂_s - ν L_ε) e` for a pair `e`, with `L_ε = ∂_q² + ∂_η² - 2 ε (K + 1) ∂_q + ε² [(K + 1)² - diag(1, 0)]`. -/
noncomputable def chartHeat (ν ε : ℝ) (e : Fin 2 → Pt → ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  pd 2 (e i) x - ν * (pd 0 (pd 0 (e i)) x + pd 1 (pd 1 (e i)) x
    - 2 * ε * (dil (pd 0 (e i)) x + pd 0 (e i) x)
    + ε ^ 2 * (dil (fun y => dil (e i) y + e i y) x + (dil (e i) x + e i x)
      - if i = 0 then e i x else 0))
/-- The residual `F_R` of the raw lift as a chart source, with the lifted pressure `s p` (BCL Proposition 5.1). -/
noncomputable def rawSource (ν ε : ℝ) (ψ p : Pt → ℝ) (i : Fin 2) (x : Pt) : ℝ :=
  x.2.2 * (chartHeat ν ε (vel ε ψ) i x + vel ε ψ 0 x * radial ε (vel ε ψ i) x
    + vel ε ψ 1 x * pd 1 (vel ε ψ i) x
    + ![pd 0 p x - ε * (dil p x + 2 * p x), pd 1 p x] i)
/-- The velocity `E_ε α + w` of the correction `(f, α)`, where `w` is the free response to `f`. -/
noncomputable def corrVal {ν : ℝ} (ε : ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) (z : Src ν × V2)
    (i : Fin 2) (x : Pt) : ℝ := ∑ l, z.2 l * vel ε (φ l) i x + T.val z.1 x i
/-- The quadratic term `s (z₁ Q_ε z + z₂ ∂_η z)` of the correction. -/
noncomputable def corrQuad {ν : ℝ} (ε : ℝ) (φ : Fin 2 → Pt → ℝ) (T : Response ν) (z : Src ν × V2)
    (i : Fin 2) (x : Pt) : ℝ :=
  x.2.2 * (corrVal ε φ T z 0 x
      * (∑ l, z.2 l * radial ε (vel ε (φ l) i) x + T.rad z.1 x i / √x.2.2)
    + corrVal ε φ T z 1 x * (∑ l, z.2 l * pd 1 (vel ε (φ l) i) x + T.ax z.1 x i / √x.2.2))

variable {D : Train} {E : FreeResponse}
/-- `z = (f, α)` is the fixed point that BCL Section 7.3 selects: the right inverse `J_ε` applied to
minus the residual and minus the quadratic term. -/
def FlatInverse.IsCorrection {ν : ℝ} (Z : FlatInverse D E) (Y : TrainPressure D) (Jε : Src ν →L[ℝ] Src ν × V2)
    (m ε : ℝ) (z : Src ν × V2) : Prop :=
  ∃ g : Src ν, (∀ᵐ x ∂chartMeasure ν, ∀ i, g x i
      = -(rawSource ν ε (D.ψ ν) (Y.p ν) i x + corrQuad ε (Z.inlet m ν) (E.T ν ε) z i x)) ∧
    Jε g = z
/-- The background `U = V₀ + E_ε α + w` of BCL (7.24) in similarity variables, as an almost everywhere
representative: on the axis `lift` is `0` by convention, and `w` is an element of an `L^p` space. -/
noncomputable def FlatInverse.background (Z : FlatInverse D E) (m ν ε : ℝ) (z : Src ν × V2) :
    ℝ → E3 → E3 :=
  lift ν ε fun x => WithLp.toLp 2 fun i =>
    vel ε (D.ψ ν) i x + corrVal ε (Z.inlet m ν) (E.T ν ε) z i x
/-- `b` is a periodic energy mode with exponent `σ` over the background `U` (BCL (2.3), (2.4)):
real, periodic, divergence free, nonzero, `b, ∇b ∈ Y₂`, and
`σ b + ∂_τ b - y·∇b/2 - ν Δb - b/2 + P div (U ⊗ b + b ⊗ U) = 0` in distributions. -/
structure IsEnergyMode (ν P σ : ℝ) (U b : ℝ → E3 → E3) : Prop where
  periodic : ∀ τ, b (τ + P) = b τ
  square_integrable : MemLp (Function.uncurry b) 2 ((volume.restrict (Ioc 0 P)).prod volume)
  gradient : ∀ i : Fin 3, ∃ g : ℝ → E3 → E3,
    MemLp (Function.uncurry g) 2 ((volume.restrict (Ioc 0 P)).prod volume) ∧
    ∀ φ : ℝ → E3 → E3, IsPhysTest P φ → ∫ τ in Ioc 0 P, ∫ y, inner ℝ (g τ y) (φ τ y)
      = -∫ τ in Ioc 0 P, ∫ y, inner ℝ (b τ y) (fderiv ℝ (φ τ) y (EuclideanSpace.single i 1))
  ne_zero : ¬ ∀ᵐ x ∂(volume.restrict (Ioc 0 P)).prod (volume : Measure E3), b x.1 x.2 = 0
  div_free : ∀ g : ℝ → E3 → ℝ, IsPhysTest P g →
    ∫ τ in Ioc 0 P, ∫ y, fderiv ℝ (g τ) y (b τ y) = 0
  equation : ∀ φ : ℝ → E3 → E3, IsPhysTest P φ → (∀ τ y, div3 (φ τ) y = 0) →
    ∫ τ in Ioc 0 P, ∫ y, (inner ℝ (b τ y) (σ • φ τ y - deriv (fun r => φ r y) τ
          + (2⁻¹ : ℝ) • fderiv ℝ (φ τ) y y + φ τ y - ν • lap3 (φ τ) y)
        - inner ℝ (U τ y) (fderiv ℝ (φ τ) y (b τ y))
        - inner ℝ (b τ y) (fderiv ℝ (φ τ) y (U τ y))) = 0
/-- BCL Section 18: along a sequence of viscosities `ν_n > 0`, `ν_n → 0`, with `-ν_n log ε_n → d₀ > 0`, and for every sufficiently
small loss exponent `m`, the background built with the right inverse of Section 7.3 has a periodic energy mode with
exponent in `(0, 1/4)`. The sequences come from the explicit formulas of Section 18.3 and do not depend on `m`. -/
structure GrowingMode (Z : FlatInverse D E) (Y : TrainPressure D) (curved : (m ν ε : ℝ) →
    Src ν →L[ℝ] Src ν × V2) where
  /-- the viscosities `ν_n` of Section 18.3 -/
  ν : ℕ → ℝ
  /-- `ε_n`, the inverse of the lifting radius -/
  ε : ℕ → ℝ
  /-- the limit of `-ν_n log ε_n`; in BCL it is `γ/3` -/
  d₀ : ℝ
  /-- the bound for the loss exponent in Section 18.2 -/
  m₀ : ℝ
  ν_pos : ∀ n, 0 < ν n
  ν_zero : Tendsto ν atTop (𝓝 0)
  ε_pos : ∀ n, 0 < ε n
  d₀_pos : 0 < d₀
  m₀_pos : 0 < m₀
  /-- Section 18.3: `-ν_n log ε_n → d₀`. -/
  rate : Tendsto (fun n => -ν n * Real.log (ε n)) atTop (𝓝 d₀)
  /-- (7.24) and the conclusion of Section 18.3. BCL prints the bound for `w` and `α`. For the pair
  `z = (f, α)` it is the radius of the ball in which the contraction is made: `z = J_ε g` with
  `‖J_ε‖ ≤ 2 P e^{m/ν}` and `‖g‖_{Y_p} ≤ P ε^{3/11}`, and (7.3) turns the norm of `Y_p` into the norm
  of the chart with the factor `(π R²)^{-1/p}`, of size `ε^{8/11}`. -/
  mode : ∀ m, 0 < m → m < m₀ → ∃ (C : ℝ) (N : ℕ), ∀ᶠ n in atTop, ∃ z : Src (ν n) × V2,
    Z.IsCorrection Y (curved m (ν n) (ε n)) m (ε n) z ∧
    ‖z‖ ≤ C * (ν n)⁻¹ ^ N * Real.exp (m / ν n) * ε n ∧
    ∃ σ, 0 < σ ∧ σ < 1 / 4 ∧ ∃ b, IsEnergyMode (ν n) (period (ν n) (ε n)) σ
      (Z.background m (ν n) (ε n) z) b

/-! #### The free equation in similarity variables -/
/-- The norm of `Y_r` for `r = 11/4`, with the phase average normalized. -/
noncomputable def physNorm {G : Type*} [NormedAddCommGroup G] (P : ℝ) (f : ℝ → E3 → G) : ENNReal :=
  ENNReal.ofReal (P ^ (-(4 / 11) : ℝ))
    * eLpNorm (Function.uncurry f) pX ((volume.restrict (Ioc 0 P)).prod volume)
/-- `w` is divergence free and `∂_τ w - y·∇w/2 - ν Δw - w/2 = P f` in distributions. -/
structure IsPhysResponse (ν P : ℝ) (f w : ℝ → E3 → E3) : Prop where
  periodic : ∀ τ, w (τ + P) = w τ
  div_free : ∀ g : ℝ → E3 → ℝ, IsPhysTest P g →
    ∫ τ in Ioc 0 P, ∫ y, fderiv ℝ (g τ) y (w τ y) = 0
  equation : ∀ φ : ℝ → E3 → E3, IsPhysTest P φ → (∀ τ y, div3 (φ τ) y = 0) →
    ∫ τ in Ioc 0 P, ∫ y, inner ℝ (w τ y)
        (-deriv (fun r => φ r y) τ + (2⁻¹ : ℝ) • fderiv ℝ (φ τ) y y + φ τ y - ν • lap3 (φ τ) y)
      = ∫ τ in Ioc 0 P, ∫ y, inner ℝ (f τ y) (φ τ y)
/-- `g` is the weak derivative of `w` in direction `i`. -/
def IsPhysDeriv (P : ℝ) (i : Fin 3) (w g : ℝ → E3 → E3) : Prop :=
  ∀ φ : ℝ → E3 → E3, IsPhysTest P φ → ∫ τ in Ioc 0 P, ∫ y, inner ℝ (g τ y) (φ τ y)
    = -∫ τ in Ioc 0 P, ∫ y, inner ℝ (w τ y) (fderiv ℝ (φ τ) y (EuclideanSpace.single i 1))
/-- BCL Lemmas 6.1 and 6.2 at `r = 11/4`, `μ = 0`, for the projected equation, together with the
Calderón--Zygmund bound of the second derivatives by the Laplacian. The constants do not depend on
the period `0 < P ≤ 1`. (In this version of Mathlib `eLpNorm` is infinite for functions that are not
almost everywhere strongly measurable, so the bounds contain the measurability.) The last field is the uniform bound in the chart, where the lift has the
norm factor `(π R²)^{1/p}` of (7.3). -/
structure FreeEquation (E : FreeResponse) : Prop where
  solve : ∃ (C : ℝ) (N : ℕ), ∀ ν P, 0 < ν → ν ≤ 1 → 0 < P → P ≤ 1 → ∀ f : ℝ → E3 → E3,
    (∀ τ, f (τ + P) = f τ) →
    MemLp (Function.uncurry f) pX ((volume.restrict (Ioc 0 P)).prod volume) →
    ∃ (w : ℝ → E3 → E3) (g : Fin 3 → ℝ → E3 → E3) (g₂ : Fin 3 → Fin 3 → ℝ → E3 → E3),
      IsPhysResponse ν P f w ∧ (∀ i, IsPhysDeriv P i w (g i)) ∧
      (∀ i j, IsPhysDeriv P j (g i) (g₂ i j)) ∧
      physNorm P w ≤ ENNReal.ofReal (C * ν⁻¹ ^ N) * physNorm P f ∧
      (∀ i, physNorm P (g i) ≤ ENNReal.ofReal (C * ν⁻¹ ^ N) * physNorm P f) ∧
      (∀ i j, physNorm P (g₂ i j) ≤ ENNReal.ofReal (C * ν⁻¹ ^ N) * physNorm P f) ∧
      ∀ᵐ x ∂(volume.restrict (Ioc 0 P)).prod (volume : Measure E3),
        ‖w x.1 x.2‖ₑ ≤ ENNReal.ofReal (C * ν⁻¹ ^ N) * physNorm P f
  unique : ∀ ν P, 0 < ν → ν ≤ 1 → 0 < P → P ≤ 1 → ∀ f w w' : ℝ → E3 → E3,
    (∀ τ, f (τ + P) = f τ) →
    MemLp (Function.uncurry f) pX ((volume.restrict (Ioc 0 P)).prod volume) →
    MemLp (Function.uncurry w) pX ((volume.restrict (Ioc 0 P)).prod volume) →
    MemLp (Function.uncurry w') pX ((volume.restrict (Ioc 0 P)).prod volume) →
    IsPhysResponse ν P f w → IsPhysResponse ν P f w' →
    ∀ᵐ x ∂(volume.restrict (Ioc 0 P)).prod (volume : Measure E3), w x.1 x.2 = w' x.1 x.2
  chart_sup : ∃ (C : ℝ) (N : ℕ), ∀ ν ε, 0 < ν → ν ≤ 1 → 0 < ε → 2 * ε * cell ν ≤ 1 → ∀ F,
    ∀ᵐ x ∂chartMeasure ν,
      √x.2.2 * ‖(E.T ν ε).val F x‖ ≤ C * ν⁻¹ ^ N * ε ^ (-(8 / 11) : ℝ) * ‖F‖
/-- BCL Proposition 5.1 at `p = 11/4`, for every lifting radius `R = 1/ε ≥ 2`: the raw field `U_R` in
similarity variables, its residual `F_R` and its datum `a_raw`. -/
structure RawLift (D : Train) (Y : TrainPressure D) where
  /-- the raw field -/
  raw : ℝ → ℝ → ℝ → E3 → E3
  /-- the residual -/
  res : ℝ → ℝ → ℝ → E3 → E3
  /-- the datum -/
  datum : ℝ → ℝ → E3 → E3
  /-- a bound for the viscosities in use -/
  νR : ℝ
  νR_pos : 0 < νR
  νR_le : νR ≤ D.νT
  /-- "It is smooth through the axis for positive time." -/
  raw_smooth : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ContDiff ℝ ∞ (Function.uncurry (raw ν ε))
  raw_eq : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → LiftsTo ν ε (vel ε (D.ψ ν)) (raw ν ε)
  /-- "period `2c/R`" -/
  raw_periodic : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ∀ τ,
    raw ν ε (τ + period ν ε) = raw ν ε τ
  /-- "exactly divergence-free" -/
  raw_div : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ∀ τ y, div3 (raw ν ε τ) y = 0
  /-- "globally bounded fixed spatial derivatives", uniformly for `R ≥ 2` -/
  raw_bounded : ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 < ν₁ ∧ ∀ ν ε, 0 < ν → ν < ν₁ → 0 < ε →
    ε ≤ 1 / 2 → ∀ τ y, ‖iteratedFDeriv ℝ k (raw ν ε τ) y‖ ≤ C * ν⁻¹ ^ N
  /-- The same at one fixed viscosity, for every order at once and uniformly for `R ≥ 2`. The constant
  may depend on the viscosity. -/
  raw_bounded_fixed : ∀ ν, 0 < ν → ν < νR → ∀ k : ℕ, ∃ C : ℝ, ∀ ε, 0 < ε → ε ≤ 1 / 2 →
    ∀ τ y, ‖iteratedFDeriv ℝ k (raw ν ε τ) y‖ ≤ C
  res_eq : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 →
    LiftsTo ν ε (rawSource ν ε (D.ψ ν) (Y.p ν)) (res ν ε)
  /-- (5.1) at `p = 11/4`: `‖F_R‖_{C_per W^{1,p}} ≤ P ε^{3/11}`, with weak derivatives. -/
  res_bound : ∃ (C : ℝ) (N : ℕ) (ν₁ : ℝ), 0 < ν₁ ∧ ∀ ν ε, 0 < ν → ν < ν₁ → 0 < ε → ε ≤ 1 / 2 →
    (∀ τ, eLpNorm (res ν ε τ) pX volume ≤ ENNReal.ofReal (C * ν⁻¹ ^ N * ε ^ (3 / 11 : ℝ))) ∧
    ∀ i, ∃ g : ℝ → E3 → E3, IsPhysDeriv (period ν ε) i (res ν ε) g ∧
      AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Ioc 0 (period ν ε))).prod volume) ∧
      ∀ τ, eLpNorm (g τ) pX volume ≤ ENNReal.ofReal (C * ν⁻¹ ^ N * ε ^ (3 / 11 : ℝ))
  datum_smooth : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ContDiffOn ℝ ∞ (datum ν ε) {0}ᶜ
  /-- (5.2) -/
  datum_bound : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ∀ j : ℕ, ∃ C, ∀ x, x ≠ 0 →
    ‖iteratedFDeriv ℝ j (datum ν ε) x‖ ≤ C * ‖x‖ ^ (-(1 + j) : ℝ)
  /-- "has the same discrete scaling", ratio `e^{c/R}` -/
  datum_homogeneous : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ∀ x,
    datum ν ε (Real.exp (ε * cell ν) • x) = Real.exp (-(ε * cell ν)) • datum ν ε x
  datum_ne_zero : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ∃ x, x ≠ 0 ∧ datum ν ε x ≠ 0
  /-- The datum is the initial value of `t^{-1/2} U_R(log t, x/√t)`, off the axis: "At `t = 0` use the
  same stream formula with the Gaussian inlet." -/
  datum_initial : ∀ ν ε, 0 < ν → ν < νR → 0 < ε → ε ≤ 1 / 2 → ∀ x, cylRad x ≠ 0 →
    Tendsto (fun t : ℝ => (√t)⁻¹ • raw ν ε (Real.log t) ((√t)⁻¹ • x)) (𝓝[>] 0) (𝓝 (datum ν ε x))
end Background
end

/-! ## Part III. The theorems -/

/-- **Theorem 1.1, (i) and (ii).** From results of the preprint of Buckmaster, Coiculescu and Li: on `ℝ³`
and on the torus, for every `0 ≤ s < 1/2`, there is a prevalent set in `H^s_σ`, independent of the
diffusion, such that from each of its points `h` and for every globally Lipschitz diffusion (i) there is
a continuum of global suitable solutions with pairwise mutually singular laws on every initial interval of positive length,
and (ii) two sequences of smooth data converge to `h` in `H^s_σ`, and for each small fixed `t > 0` some
bounded continuous function of one linear observation, which may depend on `t`, has means at time `t` that
differ by at least `1/2` along them, for all late indices and every choice of suitable solutions. In particular no selection of suitable solutions has the Feller property
at `h`, also with the topology of `H^s_σ` for the data. -/
theorem prevalent_no_feller {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) (O : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ S : Set O.H, O.Prevalent s S ∧ ∀ h ∈ S,
      (∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι), SingularContinuum Φ h) ∧
      (∃ h₀ h₁ : ℕ → O.H, Approximate O s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι), Separated Φ (fun X => X.InSuitable) h₀ h₁) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι) (X : Selection Φ s fun Y => Y.InSuitable)
        (hh : h ∈ O.Hs s), ¬ X.FellerAt ⟨h, hh⟩ := by
  sorry

/-- **Theorem 1.1, last paragraph, first part.** From results of the preprint of Buckmaster, Coiculescu
and Li: on `ℝ³` and on the torus, for every `0 ≤ s < 1/2`, there is a dense set of data in `H^s_σ`,
independent of the diffusion, at which the separation of Theorem 1.1 (ii) holds for all weak
solutions with the expected energy inequality at bounded stopping times. At these data no selection of
such solutions has the Feller property, also with the topology of `H^s_σ` for the data. -/
theorem stopped_dense {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) (O : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ A : Set O.H, O.DenseHs s A ∧ ∀ h ∈ A,
      (∃ h₀ h₁ : ℕ → O.H, Approximate O s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι), Separated Φ (fun X => X.IsStopped) h₀ h₁) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion O ι) (X : Selection Φ s fun Y => Y.IsStopped)
        (hh : h ∈ O.Hs s), ¬ X.FellerAt ⟨h, hh⟩ := by
  sorry

/-- **Theorem 1.1, last paragraph, second part.** From results of the preprint of Buckmaster, Coiculescu
and Li: for every `0 ≤ s < 1/2` the discontinuity holds on a dense set in `H^s_σ` for Romito's
heat-subtracted additive class on the mean-zero torus. At these data no selection of such solutions has the Feller property, also with the topology of `H^s_σ` for the data. -/
theorem romito_dense {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    ∃ A : Set Dom.torusZero.H, Dom.torusZero.DenseHs s A ∧ ∀ h ∈ A,
      (∃ h₀ h₁ : ℕ → Dom.torusZero.H, Approximate .torusZero s h h₀ h₁ ∧
        ∀ (ι : Type) [Countable ι] (Φ : Diffusion .torusZero ι), Φ.IsAdditive →
          Separated Φ (fun X => X.IsHeatSubtracted) h₀ h₁) ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion .torusZero ι), Φ.IsAdditive →
        ∀ (X : Selection Φ s fun Y => Y.IsHeatSubtracted) (hh : h ∈ Dom.torusZero.Hs s),
          ¬ X.FellerAt ⟨h, hh⟩ := by
  sorry

/-- **Proposition 4.2, first sentence.** Global suitable solutions exist for every datum in `H`. -/
theorem suitable_exists {D : Dom} {ι : Type} [Countable ι] (Φ : Diffusion D ι) (h : D.H) :
    ∃ (Ω : Type) (X : MartSol Φ h Ω), X.IsSuitable := by
  sorry

end NoFeller
