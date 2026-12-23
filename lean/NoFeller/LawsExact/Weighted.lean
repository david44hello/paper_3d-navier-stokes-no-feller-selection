-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsExact.Limit
public import NoFeller.LawsExact.PathMeas
public import NoFeller.LawsExact.Cutoff

@[expose] public section

/-!
# The noise of the local energy inequality as a function of the velocity

`∫ χ v·G(v)ₖ` is continuous in `v`, of quadratic growth, square summable in `k`, and converges for the cut-off weights.
-/

namespace NoFeller.Exa

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt
open scoped ENNReal NNReal Topology ContDiff

variable {D : Dom} {ι : Type}

/-- The integrand of the noise with the weight `χ`. -/
noncomputable def wF (Φ : Diffusion D ι) (χ : E3 → ℝ) (k : ι) (v : D.H) : ℝ :=
  ∫ x, χ x * inner ℝ (v.1 x) ((Φ.G v k).1 x) ∂D.vol

variable (Φ : Diffusion D ι) {χ : E3 → ℝ} {C : ℝ}

theorem wmul_norm (hc : Continuous χ) (hC : ∀ x, |χ x| ≤ C) (w : D.L2) : ‖wmul D hc hC w‖ ≤ C * ‖w‖ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [wmul_ae hc hC w] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem wF_eq (hc : Continuous χ) (hC : ∀ x, |χ x| ≤ C) (k : ι) (v : D.H) :
    wF Φ χ k v = inner ℝ (wmul D hc hC v.1) (Φ.G v k).1 := (wmul_inner hc hC _ _).symm

theorem wF_cont (hc : Continuous χ) (hC : ∀ x, |χ x| ≤ C) (k : ι) : Continuous (wF Φ χ k) := by
  have h : wF Φ χ k = fun v => inner ℝ (wmul D hc hC v.1) (Φ.G v k).1 := funext (wF_eq Φ hc hC k)
  rw [h]
  have h1 : Continuous fun w : D.H => w.1 := continuous_subtype_val
  exact ((wmul D hc hC).continuous.comp h1).inner (h1.comp (coordG_cont Φ k))

theorem wF_abs_le (hc : Continuous χ) (hC : ∀ x, |χ x| ≤ C) (k : ι) (v : D.H) :
    |wF Φ χ k v| ≤ C * ‖v‖ * ‖Φ.G v k‖ := by
  rw [wF_eq Φ hc hC]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (wmul_norm hc hC v.1) (norm_nonneg _)

theorem normG_real : ∃ L : ℝ≥0, ∀ v : D.H, ‖Φ.G v‖ ≤ L * (1 + ‖v‖) := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  refine ⟨‖Φ.G 0‖₊ + L, fun v => ?_⟩
  have h1 : ‖Φ.G v - Φ.G 0‖ ≤ L * ‖v - 0‖ := hL.norm_sub_le v 0
  rw [sub_zero] at h1
  have h2 : ‖Φ.G v‖ ≤ ‖Φ.G 0‖ + ‖Φ.G v - Φ.G 0‖ := by simpa using norm_add_le (Φ.G 0) (Φ.G v - Φ.G 0)
  push_cast
  nlinarith [norm_nonneg (Φ.G 0), norm_nonneg v, mul_nonneg (norm_nonneg (Φ.G 0)) (norm_nonneg v), L.coe_nonneg]

theorem coordG_le (k : ι) (v : D.H) : ‖Φ.G v k‖ ≤ ‖Φ.G v‖ := lp.norm_apply_le_norm (by simp) _ k

/-- **The integrands of the cut-off weights converge.** -/
theorem exists_fconv {χs : ℕ → E3 → ℝ} (hc : Continuous χ) (hC : ∀ x, |χ x| ≤ C) (hcs : ∀ j, Continuous (χs j))
    (hCs : ∀ j x, |χs j x| ≤ C) (hl : ∀ x, Tendsto (fun j => χs j x) atTop (𝓝 (χ x))) :
    ∃ c, FConv (fun j => wF Φ (χs j)) (wF Φ χ) c := by
  obtain ⟨L, hL⟩ := normG_real Φ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  lift C to ℝ≥0 using hC0
  -- linear growth and the sum of squares
  have grow : ∀ (χ' : E3 → ℝ) (_ : Continuous χ') (_ : ∀ x, |χ' x| ≤ C) (k : ι) (v : D.H),
      |wF Φ χ' k v| ≤ 2 * (C * L) * (1 + ‖v‖ ^ 2) := by
    intro χ' h1 h2 k v
    have h3 := (coordG_le Φ k v).trans (hL v)
    calc |wF Φ χ' k v| ≤ C * ‖v‖ * ‖Φ.G v k‖ := wF_abs_le Φ h1 h2 k v
      _ ≤ C * ‖v‖ * (L * (1 + ‖v‖)) := by gcongr
      _ = C * L * (‖v‖ * (1 + ‖v‖)) := by ring
      _ ≤ C * L * (2 * (1 + ‖v‖ ^ 2)) := by
          have h4 : ‖v‖ * (1 + ‖v‖) ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have sqk : ∀ (χ' : E3 → ℝ) (_ : Continuous χ') (_ : ∀ x, |χ' x| ≤ C) (k : ι) (v : D.H),
      wF Φ χ' k v ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 * ‖Φ.G v k‖ ^ 2 := by
    intro χ' h1 h2 k v
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (wF_abs_le Φ h1 h2 k v) 2).trans (le_of_eq ?_)
    ring
  have hsum : ∀ v : D.H, HasSum (fun k => (C : ℝ) ^ 2 * ‖v‖ ^ 2 * ‖Φ.G v k‖ ^ 2) (C ^ 2 * ‖v‖ ^ 2 * ‖Φ.G v‖ ^ 2) :=
    fun v => (normG_hasSum Φ v).mul_left _
  have size : ∀ (χ' : E3 → ℝ) (_ : Continuous χ') (_ : ∀ x, |χ' x| ≤ C) (v : D.H),
      ∑' k, ‖wF Φ χ' k v‖ₑ ^ 2 ≤ ((4 * (C * L) ^ 2 : ℝ≥0) : ℝ≥0∞) * (1 + ‖v‖ₑ ^ 4) := by
    intro χ' h1 h2 v
    rw [tsum_enorm_eq (hsum v).summable fun k => sqk χ' h1 h2 k v]
    have h3 : ∑' k, wF Φ χ' k v ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 * ‖Φ.G v‖ ^ 2 := by
      rw [← (hsum v).tsum_eq]
      exact ((hsum v).summable.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => sqk χ' h1 h2 k v).tsum_le_tsum
        (fun k => sqk χ' h1 h2 k v) (hsum v).summable
    have h4 : (C : ℝ) ^ 2 * ‖v‖ ^ 2 * ‖Φ.G v‖ ^ 2 ≤ 4 * (C * L) ^ 2 * (1 + ‖v‖ ^ 4) := by
      calc (C : ℝ) ^ 2 * ‖v‖ ^ 2 * ‖Φ.G v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 * (L * (1 + ‖v‖)) ^ 2 := by gcongr; exact hL v
        _ = (C * L) ^ 2 * (‖v‖ ^ 2 * (1 + ‖v‖) ^ 2) := by ring
        _ ≤ (C * L) ^ 2 * (4 * (1 + ‖v‖ ^ 4)) := by
            have h4 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
            have h5 : ‖v‖ ^ 2 * (1 + ‖v‖) ^ 2 ≤ 4 * (1 + ‖v‖ ^ 4) := by
              calc ‖v‖ ^ 2 * (1 + ‖v‖) ^ 2 ≤ ‖v‖ ^ 2 * (2 * (1 + ‖v‖ ^ 2)) := by gcongr
                _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 1), sq_nonneg (‖v‖ ^ 2)]
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal (h3.trans h4)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm, ENNReal.ofReal_one]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  set c : ℝ≥0 := 2 * (C * L) + 4 * (C * L) ^ 2 with hcdef
  have hcC : ((2 * (C * L) : ℝ≥0) : ℝ) ≤ c := by exact_mod_cast le_self_add
  have grow' : ∀ (χ' : E3 → ℝ) (_ : Continuous χ') (_ : ∀ x, |χ' x| ≤ C) (k : ι) (v : D.H),
      |wF Φ χ' k v| ≤ c * (1 + ‖v‖ ^ 2) := fun χ' h1 h2 k v => by
    refine (grow χ' h1 h2 k v).trans ?_
    push_cast at hcC
    gcongr
  have size' : ∀ (χ' : E3 → ℝ) (_ : Continuous χ') (_ : ∀ x, |χ' x| ≤ C) (v : D.H),
      ∑' k, ‖wF Φ χ' k v‖ₑ ^ 2 ≤ (c : ℝ≥0∞) * (1 + ‖v‖ₑ ^ 4) := fun χ' h1 h2 v => by
    refine (size χ' h1 h2 v).trans ?_
    gcongr
    exact le_add_self
  refine ⟨c, ⟨fun j => ⟨fun k => wF_cont Φ (hcs j) (hCs j) k, grow' _ (hcs j) (hCs j)⟩,
    ⟨fun k => wF_cont Φ hc hC k, grow' _ hc hC⟩, fun v => ⟨_, (hsum v).summable, fun j k => sqk _ (hcs j) (hCs j) k v,
      fun k => sqk _ hc hC k v⟩, fun j v => size' _ (hcs j) (hCs j) v, fun v => size' _ hc hC v, fun k v => ?_⟩⟩
  have hi : Integrable (fun x => (inner ℝ (v.1 x) ((Φ.G v k).1 x) : ℝ)) D.vol := integrable_inner_L2 _ _
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖(inner ℝ (v.1 x) ((Φ.G v k).1 x) : ℝ)‖)
    (fun j => (hcs j).aestronglyMeasurable.mul hi.aestronglyMeasurable) (hi.norm.const_mul _)
    (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (hl x).mul_const _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hCs j x) (norm_nonneg _)

end NoFeller.Exa
