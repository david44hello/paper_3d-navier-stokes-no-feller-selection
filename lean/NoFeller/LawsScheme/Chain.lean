-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.JointMeas
public import NoFeller.LawsScheme.Gauss4
public import NoFeller.LawsScheme.TStep
public import NoFeller.LawsExact.Brown
import Mathlib

@[expose] public section

/-!
# The Markov chain of the scheme and its moments
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- The increments of the Brownian motions in the step `k`. -/
noncomputable def dW (W : ι → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (k : ℕ) (ω : Ω) (j : ι) : ℝ := W j (gt τ (k + 1)) ω - W j (gt τ k) ω

/-- The states of the scheme. -/
noncomputable def zz (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) : ℕ → Ω → D.H
  | 0 => fun _ => mollH D q.n h
  | k + 1 => fun ω => nxt Φ q (zz Φ q h W k ω) (dW W q.τ k ω)

/-- The velocities of the scheme. -/
noncomputable def uu (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : D.H :=
  vel q (zz Φ q h W k ω)

theorem brown_meas (hW : IsCylBrownian ℱ P W) (j : ι) {s t : ℝ≥0} (h : s ≤ t) : Measurable[ℱ t] (W j s) :=
  (hW.adapted j s).measurable.mono (ℱ.mono h) le_rfl

theorem dW_meas (hW : IsCylBrownian ℱ P W) (τ : ℝ≥0) (k : ℕ) : Measurable[ℱ (gt τ (k + 1))] (dW W τ k) :=
  @measurable_pi_lambda _ _ _ (ℱ (gt τ (k + 1))) _ _ fun j =>
    (brown_meas hW j le_rfl).sub (brown_meas hW j (gt_mono τ k.le_succ))

theorem dW_meas' (hW : IsCylBrownian ℱ P W) (τ : ℝ≥0) (k : ℕ) : Measurable (dW W τ k) :=
  (dW_meas hW τ k).mono (ℱ.le _) le_rfl

theorem zz_meas [Countable ι] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (k : ℕ) :
    Measurable[ℱ (gt q.τ k)] (zz Φ q h W k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable[ℱ (gt q.τ (k + 1))] (zz Φ q h W k) := ih.mono (ℱ.mono (gt_mono q.τ k.le_succ)) le_rfl
    have h2 : Measurable[ℱ (gt q.τ (k + 1))] fun ω => (zz Φ q h W k ω, dW W q.τ k ω) :=
      h1.prodMk (dW_meas hW q.τ k)
    change Measurable[ℱ (gt q.τ (k + 1))] fun ω => nxt Φ q (zz Φ q h W k ω) (dW W q.τ k ω)
    intro S hS
    have h3 : MeasurableSet ((fun p : D.H × (ι → ℝ) => nxt Φ q p.1 p.2) ⁻¹' S) := measurable_nxt Φ q hS
    exact h2 h3

theorem zz_meas' [Countable ι] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (k : ℕ) :
    Measurable (zz Φ q h W k) := (zz_meas hW Φ q h k).mono (ℱ.le _) le_rfl

/-- The state is independent of the next increments. -/
theorem indep_step [Countable ι] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (k : ℕ) :
    IndepFun (zz Φ q h W k) (dW W q.τ k) P := by
  have h1 : Indep (futureS W (gt q.τ k)) (ℱ (gt q.τ k)) P := hW.future (gt q.τ k)
  have h2 : Measurable[futureS W (gt q.τ k)] (dW W q.τ k) :=
    @measurable_pi_lambda _ _ _ (futureS W (gt q.τ k)) _ _ fun j => incr_meas_future W j (gt_mono q.τ k.le_succ)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h1.symm h2.comap_le) (zz_meas hW Φ q h k).comap_le

/-- **The law of one step.** -/
theorem law_step [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι)
    (h : D.H) (k : ℕ) {f : D.H × (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (zz Φ q h W k ω, dW W q.τ k ω) ∂P
      = ∫⁻ ω, ∫⁻ ω', f (zz Φ q h W k ω, dW W q.τ k ω') ∂P ∂P := by
  have hz := zz_meas' hW Φ q h k
  have hd := dW_meas' hW q.τ k
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hz.aemeasurable hd.aemeasurable).1 (indep_step hW Φ q h k)
  have h2 := lintegral_map (μ := P) hf (hz.prodMk hd)
  rw [← h2, h1, lintegral_prod _ hf.aemeasurable, lintegral_map (hf.lintegral_prod_right') hz]
  exact lintegral_congr fun ω => lintegral_map (hf.comp measurable_prodMk_left) hd

theorem dW_indep (hW : IsCylBrownian ℱ P W) (τ : ℝ≥0) (k : ℕ) : iIndepFun (fun j ω => dW W τ k ω j) P :=
  hW.independent.comp (fun _ (f : ℝ≥0 → ℝ) => f (gt τ (k + 1)) - f (gt τ k)) fun _ => by fun_prop

theorem dW_law (hW : IsCylBrownian ℱ P W) (τ : ℝ≥0) (k : ℕ) (j : ι) :
    P.map (fun ω => dW W τ k ω j) = gaussianReal 0 τ := by
  have h1 := ((hW.brownian j).toIsPreBrownianReal.hasLaw_sub (gt τ (k + 1)) (gt τ k)).map_eq
  have h2 : nndist (gt τ (k + 1)).1 (gt τ k).1 = τ := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq, gt_succ]
    change |((gt τ k + τ : ℝ≥0) : ℝ) - gt τ k| = τ
    rw [NNReal.coe_add, add_sub_cancel_left, NNReal.abs_eq]
  rw [h2] at h1
  exact h1

/-- The fourth moment of an energy after the noise of one step. -/
theorem gauss_dW [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (τ : ℝ≥0) (k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : ι → E) (S : Finset ι) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ∫⁻ ω, ENNReal.ofReal ((c + ‖x + ∑ j ∈ S, dW W τ k ω j • g j‖ ^ 2) ^ 4) ∂P
      ≤ ENNReal.ofReal ((c + ‖x‖ ^ 2 + cG * τ * ∑ j ∈ S, ‖g j‖ ^ 2) ^ 4) :=
  gauss4 (dW_indep hW τ k) (fun j => (measurable_pi_apply j).comp (dW_meas' hW τ k)) (dW_law hW τ k) g S hc x

/-! ### Recursion of moments -/

/-- **The recursion.** -/
theorem chain_moment [Countable ι] [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι)
    (h : D.H) {V : D.H → ℝ} (hV : Measurable V) (hV0 : ∀ z, 0 ≤ V z) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ k z, ∫⁻ ω, ENNReal.ofReal (V (nxt Φ q z (dW W q.τ k ω)) ^ 4) ∂P ≤ ENNReal.ofReal (((1 + C * q.τ) * V z) ^ 4))
    (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (V (zz Φ q h W k ω) ^ 4) ∂P
      ≤ ENNReal.ofReal (((1 + C * q.τ) ^ k * V (mollH D q.n h)) ^ 4) := by
  induction k with
  | zero => simp [zz]
  | succ k ih =>
    have hm : Measurable fun p : D.H × (ι → ℝ) => ENNReal.ofReal (V (nxt Φ q p.1 p.2) ^ 4) :=
      ((hV.comp (measurable_nxt Φ q)).pow_const 4).ennreal_ofReal
    have h1 := law_step hW Φ q h k hm
    change ∫⁻ ω, ENNReal.ofReal (V (nxt Φ q (zz Φ q h W k ω) (dW W q.τ k ω)) ^ 4) ∂P ≤ _
    have hnn : (0 : ℝ) ≤ 1 + C * q.τ := by positivity
    rw [h1]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + C * q.τ) ^ 4) * ENNReal.ofReal (V (zz Φ q h W k ω) ^ 4) ∂P := by
          refine lintegral_mono fun ω => (hstep k (zz Φ q h W k ω)).trans (le_of_eq ?_)
          rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((1 + C * q.τ) ^ 4) * ∫⁻ ω, ENNReal.ofReal (V (zz Φ q h W k ω) ^ 4) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 + C * q.τ) ^ 4) * ENNReal.ofReal (((1 + C * q.τ) ^ k * V (mollH D q.n h)) ^ 4) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-! ### Growth of the coefficient -/

theorem exists_growthG (Φ : Diffusion D ι) : ∃ A : ℝ, 0 ≤ A ∧ ∀ u : D.H, ‖Φ.G u‖ ^ 2 ≤ A * (1 + ‖u‖ ^ 2) := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  refine ⟨2 * ‖Φ.G 0‖ ^ 2 + 2 * (L : ℝ) ^ 2, by positivity, fun u => ?_⟩
  have h1 : ‖Φ.G u‖ ≤ ‖Φ.G 0‖ + L * ‖u‖ := by
    have h2 := hL.dist_le_mul u 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h2
    have h3 := norm_le_norm_add_norm_sub' (Φ.G u) (Φ.G 0)
    linarith
  have h4 : ‖Φ.G u‖ ^ 2 ≤ (‖Φ.G 0‖ + L * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖Φ.G 0‖ - L * ‖u‖), sq_nonneg (‖Φ.G 0‖ * ‖u‖), sq_nonneg (L : ℝ), sq_nonneg ‖u‖,
    mul_nonneg (sq_nonneg ‖Φ.G 0‖) (sq_nonneg ‖u‖)]

/-- The constant of the growth of the coefficient. -/
noncomputable def cA (Φ : Diffusion D ι) : ℝ := (exists_growthG Φ).choose

theorem cA_nonneg (Φ : Diffusion D ι) : 0 ≤ cA Φ := (exists_growthG Φ).choose_spec.1

theorem sum_G_le (Φ : Diffusion D ι) (F : Finset ι) (u : D.H) :
    ∑ j ∈ F, ‖Φ.G u j‖ ^ 2 ≤ cA Φ * (1 + ‖u‖ ^ 2) := by
  refine le_trans ?_ ((exists_growthG Φ).choose_spec.2 u)
  have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (Φ.G u) F
  simpa using h1

/-! ### The two moment bounds -/

/-- The energy `1 + |u|² + τ |∇u|²` of a state. -/
noncomputable def en1 (q : Par ι) (z : D.H) : ℝ := 1 + ‖vel q z‖ ^ 2 + q.τ * ds q z

/-- The energy with the full gradient. -/
noncomputable def en2 (q : Par ι) (z : D.H) : ℝ := en1 q z + ds q z

theorem one_le_en1 (q : Par ι) (z : D.H) : 1 + ‖vel q z‖ ^ 2 ≤ en1 q z := by
  have := mul_nonneg q.pos.le (ds_nonneg q z)
  unfold en1; linarith

theorem cont_en1 (q : Par ι) : Continuous (en1 q : D.H → ℝ) := by
  have := cont_ds (D := D) q
  have := cont_vel (D := D) q
  unfold en1; fun_prop

theorem en1_nonneg (q : Par ι) (z : D.H) : 0 ≤ en1 q z := le_trans (by positivity) (one_le_en1 q z)

/-- The constant of the first moment bound. It does not depend on the parameters. -/
noncomputable def c1 (Φ : Diffusion D ι) : ℝ := 2 * cG * cA Φ

theorem c1_nonneg (Φ : Diffusion D ι) : 0 ≤ c1 Φ := by
  have := cA_nonneg Φ
  have := one_le_cG
  unfold c1; positivity

theorem en1_step [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι)
    (hs : 2 * q.τ * cK D q ≤ 1) (k : ℕ) (z : D.H) :
    ∫⁻ ω, ENNReal.ofReal (en1 q (nxt Φ q z (dW W q.τ k ω)) ^ 4) ∂P ≤ ENNReal.ofReal (((1 + c1 Φ * q.τ) * en1 q z) ^ 4) := by
  have hG := one_le_cG
  have hτ := q.pos
  set g : ι → WithLp 2 (D.H × D.H) := fun j =>
    WithLp.toLp 2 (mollH D q.n (Φ.G (vel q z) j), mollH D q.n (Φ.G (vel q z) j)) with hg
  set x : WithLp 2 (D.H × D.H) := WithLp.toLp 2 (vel q z, 0) with hx
  set c : ℝ := 1 + q.τ * ds q z with hc
  have hc0 : 0 ≤ c := by have := mul_nonneg hτ.le (ds_nonneg q z); rw [hc]; linarith
  have h1 := gauss_dW hW q.τ k g q.F hc0 x
  have e1 : ∀ y : ι → ℝ, ‖x + ∑ j ∈ q.F, y j • g j‖ ^ 2 = ‖vel q z + jmp Φ q z y‖ ^ 2 + ‖jmp Φ q z y‖ ^ 2 := by
    intro y
    have e : x + ∑ j ∈ q.F, y j • g j = WithLp.toLp 2 (vel q z + jmp Φ q z y, jmp Φ q z y) := by
      have e2 : ∑ j ∈ q.F, y j • g j = WithLp.toLp 2 (jmp Φ q z y, jmp Φ q z y) := by
        have e3 : ∀ j, y j • g j = WithLp.toLp 2 (y j • mollH D q.n (Φ.G (vel q z) j), y j • mollH D q.n (Φ.G (vel q z) j)) :=
          fun j => rfl
        simp only [e3]
        rw [← WithLp.toLp_sum]
        congr 1
        exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
      rw [e2, hx, ← WithLp.toLp_add, Prod.mk_add_mk, zero_add]
    rw [e, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have e4 : ‖x‖ ^ 2 = ‖vel q z‖ ^ 2 := by rw [hx, WithLp.prod_norm_sq_eq_of_L2]; simp
  have e5 : ∑ j ∈ q.F, ‖g j‖ ^ 2 ≤ 2 * (cA Φ * (1 + ‖vel q z‖ ^ 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_G_le Φ q.F (vel q z)) (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hg, WithLp.prod_norm_sq_eq_of_L2]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le (D := D) q.n (Φ.G (vel q z) j)) 2
    change ‖mollH D q.n (Φ.G (vel q z) j)‖ ^ 2 + ‖mollH D q.n (Φ.G (vel q z) j)‖ ^ 2 ≤ _
    linarith
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine pow_le_pow_left₀ (en1_nonneg _ _) ?_ 4
    rw [e1, hc, en1]
    have h2 := step_energy Φ q hs z (dW W q.τ k ω)
    have h3 := mul_nonneg hτ.le (ds_nonneg q (nxt Φ q z (dW W q.τ k ω)))
    linarith
  · have h0 : 0 ≤ ∑ j ∈ q.F, ‖g j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    rw [e4, hc]
    have h4 : cG * q.τ * ∑ j ∈ q.F, ‖g j‖ ^ 2 ≤ cG * q.τ * (2 * (cA Φ * (1 + ‖vel q z‖ ^ 2))) := by gcongr
    have h5 := one_le_en1 q z
    have h6 : c1 Φ * q.τ * (1 + ‖vel q z‖ ^ 2) ≤ c1 Φ * q.τ * en1 q z :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (c1_nonneg Φ) hτ.le)
    have h7 : cG * q.τ * (2 * (cA Φ * (1 + ‖vel q z‖ ^ 2))) = c1 Φ * q.τ * (1 + ‖vel q z‖ ^ 2) := by unfold c1; ring
    have h8 : en1 q z = 1 + q.τ * ds q z + ‖vel q z‖ ^ 2 := by unfold en1; ring
    calc _ ≤ 1 + q.τ * ds q z + ‖vel q z‖ ^ 2 + c1 Φ * q.τ * en1 q z := by linarith
      _ = _ := by rw [← h8]; ring

/-- The constant of the second moment bound. -/
noncomputable def c2 (Φ : Diffusion D ι) (q : Par ι) : ℝ := c1 Φ + cK D q + cG * cM D q.n * cA Φ

theorem c2_nonneg (Φ : Diffusion D ι) (q : Par ι) : 0 ≤ c2 Φ q := by
  have h1 := cA_nonneg Φ
  have h2 := one_le_cG
  have h3 := c1_nonneg Φ
  have h4 := cK_nonneg D q
  have h5 := cM_nonneg D q.n
  unfold c2; positivity

theorem en2_nonneg (q : Par ι) (z : D.H) : 0 ≤ en2 q z := add_nonneg (en1_nonneg q z) (ds_nonneg q z)

theorem cont_en2 (q : Par ι) : Continuous (en2 q : D.H → ℝ) := (cont_en1 q).add (cont_ds q)

theorem en2_step [IsProbabilityMeasure P] (hW : IsCylBrownian ℱ P W) (Φ : Diffusion D ι) (q : Par ι)
    (hs : 2 * q.τ * cK D q ≤ 1) (k : ℕ) (z : D.H) :
    ∫⁻ ω, ENNReal.ofReal (en2 q (nxt Φ q z (dW W q.τ k ω)) ^ 4) ∂P ≤ ENNReal.ofReal (((1 + c2 Φ q * q.τ) * en2 q z) ^ 4) := by
  have hG := one_le_cG
  have hτ := q.pos
  obtain ⟨kk, -, hkk, hstep⟩ := step_grad Φ q z
  set g : ι → WithLp 2 (WithLp 2 (D.H × D.H) × G3 D) := fun j =>
    WithLp.toLp 2 (WithLp.toLp 2 (mollH D q.n (Φ.G (vel q z) j), mollH D q.n (Φ.G (vel q z) j)), WithLp.toLp 2 (kk j)) with hg
  set x : WithLp 2 (WithLp 2 (D.H × D.H) × G3 D) :=
    WithLp.toLp 2 (WithLp.toLp 2 (vel q z, 0), WithLp.toLp 2 (gr q z)) with hx
  set c : ℝ := 1 + q.τ * ds q z + q.τ * (cK D q * ds q z) with hc
  have hd := ds_nonneg q z
  have hK := cK_nonneg D q
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h1 := gauss_dW hW q.τ k g q.F hc0 x
  have n3 : ∀ w : Fin 3 → D.L2, ‖(WithLp.toLp 2 w : G3 D)‖ ^ 2 = gsq w := fun w => PiLp.norm_sq_eq_of_L2 _ _
  have e1 : ∀ y : ι → ℝ, ‖x + ∑ j ∈ q.F, y j • g j‖ ^ 2 = ‖vel q z + jmp Φ q z y‖ ^ 2 + ‖jmp Φ q z y‖ ^ 2
      + gsq (gr q z + ∑ j ∈ q.F, y j • kk j) := by
    intro y
    have e : x + ∑ j ∈ q.F, y j • g j = WithLp.toLp 2 (WithLp.toLp 2 (vel q z + jmp Φ q z y, jmp Φ q z y),
        WithLp.toLp 2 (gr q z + ∑ j ∈ q.F, y j • kk j)) := by
      have e2 : ∑ j ∈ q.F, y j • g j = WithLp.toLp 2 (WithLp.toLp 2 (jmp Φ q z y, jmp Φ q z y),
          WithLp.toLp 2 (∑ j ∈ q.F, y j • kk j)) := by
        have e3 : ∀ j, y j • g j = WithLp.toLp 2 (WithLp.toLp 2 (y j • mollH D q.n (Φ.G (vel q z) j),
            y j • mollH D q.n (Φ.G (vel q z) j)), WithLp.toLp 2 (y j • kk j)) := fun j => rfl
        simp only [e3]
        rw [← WithLp.toLp_sum]
        congr 1
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum, ← WithLp.toLp_sum]
          congr 1
          exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
        · rw [Prod.snd_sum, ← WithLp.toLp_sum]
      rw [e2, hx, ← WithLp.toLp_add, Prod.mk_add_mk, ← WithLp.toLp_add, ← WithLp.toLp_add, Prod.mk_add_mk, zero_add]
    rw [e, WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.toLp 2 (vel q z + jmp Φ q z y, jmp Φ q z y)‖ ^ 2 + ‖(WithLp.toLp 2 (gr q z + ∑ j ∈ q.F, y j • kk j) : G3 D)‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, n3]
    rfl
  have e4 : ‖x‖ ^ 2 = ‖vel q z‖ ^ 2 + ds q z := by
    rw [hx, WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.toLp 2 (vel q z, (0 : D.H))‖ ^ 2 + ‖(WithLp.toLp 2 (gr q z) : G3 D)‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, n3]; simp [ds]
  have e5 : ∑ j ∈ q.F, ‖g j‖ ^ 2 ≤ (2 + cM D q.n) * (cA Φ * (1 + ‖vel q z‖ ^ 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_G_le Φ q.F (vel q z)) (by linarith [cM_nonneg D q.n]))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hg, WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.toLp 2 (mollH D q.n (Φ.G (vel q z) j), mollH D q.n (Φ.G (vel q z) j))‖ ^ 2 + ‖(WithLp.toLp 2 (kk j) : G3 D)‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2, n3]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_mollH_le (D := D) q.n (Φ.G (vel q z) j)) 2
    change ‖mollH D q.n (Φ.G (vel q z) j)‖ ^ 2 + ‖mollH D q.n (Φ.G (vel q z) j)‖ ^ 2 + _ ≤ _
    linarith [hkk j]
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine pow_le_pow_left₀ (en2_nonneg _ _) ?_ 4
    rw [e1, hc, en2, en1]
    have h2 := step_energy Φ q hs z (dW W q.τ k ω)
    have h3 := mul_nonneg hτ.le (ds_nonneg q (nxt Φ q z (dW W q.τ k ω)))
    have h4 := (hstep (dW W q.τ k ω)).1
    linarith
  · have h0 : 0 ≤ ∑ j ∈ q.F, ‖g j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    rw [e4, hc]
    have hA := cA_nonneg Φ
    have hM := cM_nonneg D q.n
    have h4 : cG * q.τ * ∑ j ∈ q.F, ‖g j‖ ^ 2 ≤ cG * q.τ * ((2 + cM D q.n) * (cA Φ * (1 + ‖vel q z‖ ^ 2))) := by gcongr
    have h5 : 1 + ‖vel q z‖ ^ 2 ≤ en2 q z := (one_le_en1 q z).trans (le_add_of_nonneg_right hd)
    have h6 : (c1 Φ + cG * cM D q.n * cA Φ) * q.τ * (1 + ‖vel q z‖ ^ 2)
        ≤ (c1 Φ + cG * cM D q.n * cA Φ) * q.τ * en2 q z :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (by have := c1_nonneg Φ; positivity) hτ.le)
    have h7 : cG * q.τ * ((2 + cM D q.n) * (cA Φ * (1 + ‖vel q z‖ ^ 2)))
        = (c1 Φ + cG * cM D q.n * cA Φ) * q.τ * (1 + ‖vel q z‖ ^ 2) := by unfold c1; ring
    have h8 : ds q z ≤ en2 q z := le_add_of_nonneg_left (en1_nonneg q z)
    have h9 : q.τ * (cK D q * ds q z) ≤ cK D q * q.τ * en2 q z := by
      calc _ = cK D q * q.τ * ds q z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (mul_nonneg hK hτ.le)
    have h10 : en2 q z = 1 + q.τ * ds q z + ‖vel q z‖ ^ 2 + ds q z := by unfold en2 en1; ring
    calc _ ≤ en2 q z + cK D q * q.τ * en2 q z + (c1 Φ + cG * cM D q.n * cA Φ) * q.τ * en2 q z := by linarith
      _ = _ := by unfold c2; ring

/-! ### The start -/

theorem en1_start (q : Par ι) (h : D.H) : en1 q (mollH D q.n h) ≤ 1 + ‖h‖ ^ 2 := by
  have h1 := res_energy q.pos (mollH D q.n h).1
  have h2 := real_inner_le_norm (mollH D q.n h).1 (Res D q.τ (mollH D q.n h).1)
  have h3 := norm_res_le q.pos (mollH D q.n h).1
  have h4 : ‖(mollH D q.n h).1‖ ≤ ‖h‖ := norm_mollH_le q.n h
  have h5 : ‖(mollH D q.n h).1‖ * ‖Res D q.τ (mollH D q.n h).1‖ ≤ ‖h‖ * ‖h‖ :=
    mul_le_mul h4 (h3.trans h4) (norm_nonneg _) (norm_nonneg _)
  have h6 : ‖vel q (mollH D q.n h)‖ ^ 2 + q.τ * ds q (mollH D q.n h) ≤ ‖h‖ * ‖h‖ := by
    refine le_trans (le_of_eq ?_) (h2.trans h5)
    exact h1
  unfold en1; nlinarith

theorem ds_start (q : Par ι) (h : D.H) : ds q (mollH D q.n h) ≤ cM D q.n * ‖h‖ ^ 2 := by
  obtain ⟨k, hk, hk2⟩ := (exists_mollG_le D q.n).choose_spec.2 h.1
  refine le_trans ?_ hk2
  have h1 := res_grad q.pos hk
  have h2 : ∑ i, (inner ℝ (ResG D q.τ i (mollL D q.n h.1)) (k i) : ℝ)
      ≤ (gsq (fun i => ResG D q.τ i (mollL D q.n h.1)) + gsq k) / 2 := by
    rw [gsq, gsq, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have := real_inner_le_norm (ResG D q.τ i (mollL D q.n h.1)) (k i)
    nlinarith [sq_nonneg (‖ResG D q.τ i (mollL D q.n h.1)‖ - ‖k i‖)]
  have h3 : q.τ * gsq (fun i => ResG D q.τ i (mollL D q.n h.1))
      ≤ q.τ * ((gsq (fun i => ResG D q.τ i (mollL D q.n h.1)) + gsq k) / 2) := by
    nlinarith [sq_nonneg ‖Res D q.τ (mollL D q.n h.1) - mollL D q.n h.1‖, q.pos]
  have h4 := le_of_mul_le_mul_left h3 q.pos
  change gsq (fun i => ResG D q.τ i (mollL D q.n h.1)) ≤ gsq k
  linarith

/-- The initial velocity is close to the datum. -/
theorem start_close (q : Par ι) (h : D.H) :
    ‖vel q (mollH D q.n h) - h‖ ≤ √(q.τ * (cM D q.n * ‖h‖ ^ 2)) + ‖mollH D q.n h - h‖ := by
  obtain ⟨k, hk, hk2⟩ := (exists_mollG_le D q.n).choose_spec.2 h.1
  have h1 := res_grad q.pos hk
  have h2 : ∑ i, (inner ℝ (ResG D q.τ i (mollL D q.n h.1)) (k i) : ℝ)
      ≤ gsq (fun i => ResG D q.τ i (mollL D q.n h.1)) + gsq k := by
    rw [gsq, gsq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := real_inner_le_norm (ResG D q.τ i (mollL D q.n h.1)) (k i)
    nlinarith [sq_nonneg (‖ResG D q.τ i (mollL D q.n h.1)‖ - ‖k i‖), sq_nonneg ‖ResG D q.τ i (mollL D q.n h.1)‖, sq_nonneg ‖k i‖]
  have h3 : ‖Res D q.τ (mollL D q.n h.1) - mollL D q.n h.1‖ ^ 2 ≤ q.τ * (cM D q.n * ‖h‖ ^ 2) := by
    have h4 : gsq k ≤ cM D q.n * ‖h‖ ^ 2 := hk2
    nlinarith [q.pos, mul_le_mul_of_nonneg_left h2 q.pos.le, mul_le_mul_of_nonneg_left h4 q.pos.le]
  have h5 : ‖vel q (mollH D q.n h) - mollH D q.n h‖ ≤ √(q.τ * (cM D q.n * ‖h‖ ^ 2)) := Real.le_sqrt_of_sq_le h3
  calc _ = ‖(vel q (mollH D q.n h) - mollH D q.n h) + (mollH D q.n h - h)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr)

end NoFeller.Sch
