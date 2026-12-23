-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.PathEq
public import NoFeller.LawsScheme.Quad
import Mathlib

@[expose] public section

/-!
# The error in the energy inequality, on one path
-/

namespace NoFeller.Sch

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Exa NoFeller.Stp
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ} {χ : E3 → ℝ} (hχ : D.IsBddWeight χ)

/-! ### The functionals -/

/-- The sup bound of the gradient of the weight. -/
noncomputable def cX' : ℝ := (fderiv_norm_of_bdd hχ).choose

theorem cX'_spec (x : E3) : ‖fderiv ℝ χ x‖ ≤ cX' hχ := (fderiv_norm_of_bdd hχ).choose_spec x

theorem cX'_nonneg : 0 ≤ cX' hχ := (norm_nonneg _).trans (cX'_spec hχ 0)

/-- The sup bound of the Laplacian of the weight. -/
noncomputable def cL : ℝ := (bd_lapS hχ).bdd.choose

theorem cL_spec (x : E3) : ‖lapS χ x‖ ≤ cL hχ := (bd_lapS hχ).bdd.choose_spec x

theorem cL_nonneg : 0 ≤ cL hχ := (norm_nonneg _).trans (cL_spec hχ 0)

theorem wq_symm (a b : D.H) : wq hχ a b = wq hχ b a := by
  rw [wq, wq, mulB_symm, real_inner_comm]

theorem wq_abs_le (a b : D.H) : |wq hχ a b| ≤ cX hχ * ‖a‖ * ‖b‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mulB_le (wt_of_bdd hχ).bd (cX_spec hχ) a.1) (norm_nonneg _))

theorem energyOn_wq (u : D.H) : D.energyOn χ u = wq hχ u u / 2 := energyOn_eq (wt_of_bdd hχ).bd u

theorem energyOn_le (u : D.H) : D.energyOn χ u ≤ cX hχ * ‖u‖ ^ 2 / 2 := by
  rw [energyOn_wq hχ]
  have := (le_abs_self _).trans (wq_abs_le hχ u u)
  nlinarith

include hχ in
theorem energyOn_nonneg (u : D.H) : 0 ≤ D.energyOn χ u := by
  rw [energyOn_wq hχ]
  exact div_nonneg (inner_mulB_nonneg (wt_of_bdd hχ).bd hχ.nonneg u.1) (by norm_num)

include hχ in
theorem dissipOn_nonneg (q : Par ι) (z : D.H) : 0 ≤ D.dissipOn χ (vel q z) := by
  rw [dissipOn_eq (wt_of_bdd hχ).bd (gr_weakGrad q z)]
  exact Finset.sum_nonneg fun i _ => inner_mulB_nonneg (wt_of_bdd hχ).bd hχ.nonneg _

theorem dissipOn_le (q : Par ι) (z : D.H) : D.dissipOn χ (vel q z) ≤ cX hχ * ds q z := by
  rw [dissipOn_eq (wt_of_bdd hχ).bd (gr_weakGrad q z), ds, gsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (real_inner_le_norm _ _).trans ?_
  have := mul_le_mul_of_nonneg_right (norm_mulB_le (wt_of_bdd hχ).bd (cX_spec hχ) (gr q z i)) (norm_nonneg (gr q z i))
  rw [sq, ← mul_assoc]; exact this

theorem heatF_le (u : D.H) : |heatF hχ u| ≤ cL hχ * ‖u‖ ^ 2 := by
  have h1 := (abs_real_inner_le_norm (mulB D E3 (bd_lapS hχ) u.1) u.1).trans
    (mul_le_mul_of_nonneg_right (norm_mulB_le (bd_lapS hχ) (cL_spec hχ) u.1) (norm_nonneg _))
  have h2 : ‖u.1‖ = ‖u‖ := rfl
  rw [h2] at h1
  rw [heatF, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 := mul_nonneg (cL_nonneg hχ) (sq_nonneg ‖u‖)
  nlinarith

theorem tranF_le (q : Par ι) (z : D.H) : |tranF hχ q z| ≤ cX hχ * (‖vel q z‖ ^ 2 + cK D q * ds q z) := by
  have h1 := (abs_real_inner_le_norm (kick q z).1 (mulB D E3 (wt_of_bdd hχ).bd (vel q z).1)).trans
    (mul_le_mul_of_nonneg_left (norm_mulB_le (wt_of_bdd hχ).bd (cX_spec hχ) (vel q z).1) (norm_nonneg _))
  have h2 : ‖(vel q z).1‖ = ‖vel q z‖ := rfl
  have h3 : ‖(kick q z).1‖ = ‖kick q z‖ := rfl
  rw [h2, h3] at h1
  rw [tranF, abs_neg]
  have h4 := norm_kick_le q z
  have h5 := cX_nonneg hχ
  calc _ ≤ _ := h1
    _ = cX hχ * (‖kick q z‖ * ‖vel q z‖) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ h5
      nlinarith [sq_nonneg (‖kick q z‖ - ‖vel q z‖), sq_nonneg ‖kick q z‖, sq_nonneg ‖vel q z‖]

/-- The energy of the noise. -/
noncomputable def gF (χ : E3 → ℝ) (Φ : Diffusion D ι) (q : Par ι) (u : D.H) : ℝ := ∑ j ∈ q.F, D.energyOn χ (Φ.G u j)

theorem gF_le (Φ : Diffusion D ι) (q : Par ι) (u : D.H) : |gF χ Φ q u| ≤ cX hχ * (cA Φ * (1 + ‖u‖ ^ 2)) := by
  have h0 : 0 ≤ gF χ Φ q u := Finset.sum_nonneg fun j _ => energyOn_nonneg hχ _
  rw [abs_of_nonneg h0]
  have h5 := cX_nonneg hχ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_G_le Φ q.F u) h5)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (energyOn_le hχ _).trans ?_
  have := mul_nonneg h5 (sq_nonneg ‖Φ.G u j‖)
  linarith

/-- The integrand of the right side of the energy inequality. -/
noncomputable def FF (χ : E3 → ℝ) (Φ : Diffusion D ι) (q : Par ι) (u : D.H) : ℝ :=
  D.fluxOn₂ χ u (adH q u) (fun x => pg D q (u, x)) + ∑' k, (q.F : Set ι).indicator (fun k => D.energyOn χ (Φ.G u k)) k

include hχ in
theorem FF_eq (Φ : Diffusion D ι) (q : Par ι) (z : D.H) :
    FF χ Φ q (vel q z) = heatF hχ (vel q z) + tranF hχ q z + gF χ Φ q (vel q z) := by
  classical
  rw [FF, ← flux_eq hχ q z]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [pg_ae q (vel q z)] with x hx
    rw [hx]
  · rw [tsum_eq_sum (s := q.F) fun j hj => indicator_of_notMem (fun hh => hj (Finset.mem_coe.1 hh)) _]
    exact Finset.sum_congr rfl fun j hj => indicator_of_mem (Finset.mem_coe.2 hj) _

/-- The constant of the terms of the order `τ`. -/
noncomputable def cE (Φ : Diffusion D ι) : ℝ := cL hχ + cX hχ + cX hχ * cA Φ

theorem cE_nonneg (Φ : Diffusion D ι) : 0 ≤ cE hχ Φ := by
  have h1 := cL_nonneg hχ
  have h2 := cX_nonneg hχ
  have h3 := cA_nonneg Φ
  unfold cE; positivity

theorem FF_le (Φ : Diffusion D ι) (q : Par ι) (z : D.H) : |FF χ Φ q (vel q z)| ≤ cE hχ Φ * (bq D q * en2 q z) := by
  have h1 := heatF_le hχ (vel q z)
  have h2 := tranF_le hχ q z
  have h3 := gF_le hχ Φ q (vel q z)
  have c1 := cL_nonneg hχ
  have c2 := cX_nonneg hχ
  have c3 := cA_nonneg Φ
  have k0 := cK_nonneg D q
  have hb := one_le_bq D q
  have d0 := ds_nonneg q z
  have e1 := one_le_en1 q z
  have e2 : 1 + ‖vel q z‖ ^ 2 ≤ en2 q z := e1.trans (le_add_of_nonneg_right d0)
  have e3 : en2 q z ≤ bq D q * en2 q z := le_mul_of_one_le_left (en2_nonneg q z) hb
  have e4 : ‖vel q z‖ ^ 2 + cK D q * ds q z ≤ bq D q * en2 q z := by
    have b1 : 1 + cK D q ≤ bq D q := by
      have := mul_nonneg (cR_nonneg D q.n) q.hm
      unfold bq; linarith
    have b2 : ds q z ≤ en2 q z := le_add_of_nonneg_left (en1_nonneg q z)
    calc _ ≤ en2 q z + cK D q * en2 q z := add_le_add (by linarith) (mul_le_mul_of_nonneg_left b2 k0)
      _ = (1 + cK D q) * en2 q z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b1 (en2_nonneg q z)
  rw [FF_eq hχ]
  calc _ ≤ |heatF hχ (vel q z)| + |tranF hχ q z| + |gF χ Φ q (vel q z)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ cL hχ * (bq D q * en2 q z) + cX hχ * (bq D q * en2 q z) + cX hχ * (cA Φ * (bq D q * en2 q z)) := by
        refine add_le_add (add_le_add (h1.trans ?_) (h2.trans (mul_le_mul_of_nonneg_left e4 c2))) (h3.trans ?_)
        · exact mul_le_mul_of_nonneg_left (by linarith) c1
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e2.trans e3) c3) c2
    _ = _ := by unfold cE; ring

/-! ### One step -/

/-- The coefficients of the quadratic noise. -/
noncomputable def cq (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (i j : ι) (k : ℕ) (ω : Ω) : ℝ :=
  wq hχ (mollH D q.n (Φ.G (uu Φ q h W k ω) i)) (mollH D q.n (Φ.G (uu Φ q h W k ω) j)) / 2

/-- The quadratic noise of the step `l`. -/
noncomputable def Qn (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  qt W (cq hχ Φ q h W) q.F q.τ l (gt q.τ (l + 1)) ω

theorem Qn_eq (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (l : ℕ) (ω : Ω) :
    wq hχ (jmp Φ q (zz Φ q h W l ω) (dW W q.τ l ω)) (jmp Φ q (zz Φ q h W l ω) (dW W q.τ l ω)) / 2
      = Qn hχ Φ q h W l ω + q.τ * ∑ j ∈ q.F, wq hχ (mollH D q.n (Φ.G (uu Φ q h W l ω) j)) (mollH D q.n (Φ.G (uu Φ q h W l ω) j)) / 2 := by
  classical
  set z := zz Φ q h W l ω with hz
  set y := dW W q.τ l ω with hy
  set a : ι → D.H := fun j => mollH D q.n (Φ.G (vel q z) j) with ha
  have hu : uu Φ q h W l ω = vel q z := rfl
  have e1 : wq hχ (jmp Φ q z y) (jmp Φ q z y) = ∑ i ∈ q.F, ∑ j ∈ q.F, wq hχ (a i) (a j) * (y i * y j) := by
    rw [← wX_inner, inner_jmp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wX_inner, wq_symm, ← wX_inner, inner_jmp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wX_inner]; ring
  have hle := gt_mono q.τ l.le_succ
  have e2 : ∀ j, bi W j (gt q.τ l) (gt q.τ (l + 1)) (gt q.τ (l + 1)) ω = y j := fun j => by
    simp only [bi, min_self, min_eq_right hle]; rfl
  have e3 : ∀ i j : ι, dl i j (gt q.τ l) (gt q.τ (l + 1)) (gt q.τ (l + 1)) = if i = j then (q.τ : ℝ) else 0 := fun i j => by
    simp only [dl, min_self, min_eq_right hle]
    congr 1
    rw [gt_succ]; push_cast; ring
  have e4 : Qn hχ Φ q h W l ω = ∑ i ∈ q.F, ∑ j ∈ q.F, wq hχ (a i) (a j) / 2 * (y i * y j - if i = j then (q.τ : ℝ) else 0) := by
    rw [Qn, qt, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [e2, e3, cq, hu]; rfl
  have e5 : ∑ i ∈ q.F, ∑ j ∈ q.F, wq hχ (a i) (a j) / 2 * (if i = j then (q.τ : ℝ) else 0)
      = q.τ * ∑ j ∈ q.F, wq hχ (a j) (a j) / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj; rw [if_neg (Ne.symm hj), mul_zero]
    · intro h; exact absurd hi h
  rw [e4, hu, ← e5, e1, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The rest of one step. -/
noncomputable def Rn (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (W : ι → ℝ≥0 → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  q.τ * (heatF hχ (uu Φ q h W (l + 1) ω) - heatF hχ (uu Φ q h W l ω))
    + ∑ j ∈ q.F, aw Φ q h W (fun u => mollH D q.n (wX hχ u) - wX hχ u) j l ω * dW W q.τ l ω j
    + Qn hχ Φ q h W l ω
    + (cX' hχ * cA Φ) * ((bump q.n).rOut * (q.τ * en1 q (zz Φ q h W l ω)))
    + cX hχ * (√q.τ * (‖uu Φ q h W (l + 1) ω - uu Φ q h W l ω‖ ^ 2 + q.τ * (cK D q * ds q (zz Φ q h W l ω))))

theorem step_loc (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (l : ℕ) (ω : Ω) :
    D.energyOn χ (uu Φ q h W (l + 1) ω) + q.τ * D.dissipOn χ (uu Φ q h W (l + 1) ω)
      ≤ D.energyOn χ (uu Φ q h W l ω) + q.τ * FF χ Φ q (uu Φ q h W l ω)
        + ∑ j ∈ q.F, aw Φ q h W (wX hχ) j l ω * dW W q.τ l ω j + Rn hχ Φ q h W l ω := by
  set z := zz Φ q h W l ω with hz
  set y := dW W q.τ l ω with hy
  have hu : uu Φ q h W l ω = vel q z := rfl
  have hu' : uu Φ q h W (l + 1) ω = vel q (nxt Φ q z y) := rfl
  have h1 := step_local Φ q z y hχ
  have h2 := Qn_eq hχ Φ q h (W := W) l ω
  have h3 : wq hχ (vel q z) (jmp Φ q z y) = ∑ j ∈ q.F, aw Φ q h W (wX hχ) j l ω * y j
      + ∑ j ∈ q.F, aw Φ q h W (fun u => mollH D q.n (wX hχ u) - wX hχ u) j l ω * y j := by
    rw [← wX_inner]; exact inner_kick_split Φ q h (wX hχ) l ω
  have c0 := cX_nonneg hχ
  have c1 := cX'_nonneg hχ
  have hr : 0 ≤ (bump q.n).rOut := (bump q.n).rOut_pos.le
  have hτ := q.pos.le
  have h4 : ∑ j ∈ q.F, wq hχ (mollH D q.n (Φ.G (vel q z) j)) (mollH D q.n (Φ.G (vel q z) j)) / 2
      ≤ gF χ Φ q (vel q z) + (cX' hχ * cA Φ) * ((bump q.n).rOut * en1 q z) := by
    have h5 : ∀ j, wq hχ (mollH D q.n (Φ.G (vel q z) j)) (mollH D q.n (Φ.G (vel q z) j)) / 2
        ≤ D.energyOn χ (Φ.G (vel q z) j) + cX' hχ * (bump q.n).rOut * ‖Φ.G (vel q z) j‖ ^ 2 := by
      intro j
      rw [energyOn_wq hχ]
      have h6 := weighted_moll_le (wt_of_bdd hχ) hχ.nonneg (cX'_spec hχ) q.n (Φ.G (vel q z) j).1
      have h7 : 0 ≤ cX' hχ * (bump q.n).rOut * ‖Φ.G (vel q z) j‖ ^ 2 := by positivity
      change wq hχ (mollH D q.n (Φ.G (vel q z) j)) (mollH D q.n (Φ.G (vel q z) j))
        ≤ wq hχ (Φ.G (vel q z) j) (Φ.G (vel q z) j) + cX' hχ * (bump q.n).rOut * ‖Φ.G (vel q z) j‖ ^ 2 at h6
      linarith
    refine (Finset.sum_le_sum fun j _ => h5 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    have h8 := (sum_G_le Φ q.F (vel q z)).trans (mul_le_mul_of_nonneg_left (one_le_en1 q z) (cA_nonneg Φ))
    calc _ ≤ cX' hχ * (bump q.n).rOut * (cA Φ * en1 q z) := mul_le_mul_of_nonneg_left h8 (mul_nonneg c1 hr)
      _ = _ := by ring
  have h9 : -(q.τ * wq hχ (vel q (nxt Φ q z y) - vel q z) (kick q z))
      ≤ cX hχ * (√q.τ * (‖vel q (nxt Φ q z y) - vel q z‖ ^ 2 + q.τ * (cK D q * ds q z))) := by
    have a1 := neg_le_of_abs_le (wq_abs_le hχ (vel q (nxt Φ q z y) - vel q z) (kick q z))
    set a := ‖vel q (nxt Φ q z y) - vel q z‖ with ha
    set b := ‖kick q z‖ with hb
    have a2 : b ^ 2 ≤ cK D q * ds q z := norm_kick_le q z
    have a3 : (q.τ : ℝ) = √q.τ * √q.τ := (Real.mul_self_sqrt hτ).symm
    have s0 := Real.sqrt_nonneg (q.τ : ℝ)
    set s := √(q.τ : ℝ) with hs
    have a4 : s * (a * b) ≤ a ^ 2 + q.τ * b ^ 2 := by
      rw [a3]; nlinarith [sq_nonneg (a - s * b), sq_nonneg a, sq_nonneg (s * b)]
    calc _ ≤ q.τ * (cX hχ * a * b) := by
          have := mul_le_mul_of_nonneg_left a1 hτ
          linarith
      _ = cX hχ * (s * (s * (a * b))) := by rw [a3]; ring
      _ ≤ cX hχ * (s * (a ^ 2 + q.τ * b ^ 2)) := by gcongr
      _ ≤ _ := by gcongr
  rw [h3] at h1
  rw [hu] at h2
  rw [h2] at h1
  have h10 := mul_le_mul_of_nonneg_left h4 hτ
  rw [Rn, hu, hu', FF_eq hχ]
  linarith

/-! ### Sums over the steps -/

theorem ico_shift (f : ℕ → ℝ) {i k : ℕ} (hik : i ≤ k) :
    ∑ l ∈ Finset.Ico i k, f l + f k = f i + ∑ l ∈ Finset.Ico i k, f (l + 1) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, ih]; ring

theorem loc_sum (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (ω : Ω) {i k : ℕ} (hik : i ≤ k) :
    D.energyOn χ (uu Φ q h W k ω) + ∑ l ∈ Finset.Ico i k, q.τ * D.dissipOn χ (uu Φ q h W (l + 1) ω)
      ≤ D.energyOn χ (uu Φ q h W i ω) + ∑ l ∈ Finset.Ico i k, q.τ * FF χ Φ q (uu Φ q h W l ω)
        + ∑ l ∈ Finset.Ico i k, ∑ j ∈ q.F, aw Φ q h W (wX hχ) j l ω * dW W q.τ l ω j
        + ∑ l ∈ Finset.Ico i k, Rn hχ Φ q h W l ω := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk]
    have := step_loc hχ Φ q h (W := W) k ω
    linarith

/-- The time integral between two times. -/
theorem timeIntFrom_UU (Φ : Diffusion D ι) (q : Par ι) (h : D.H) (β : D.H → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    timeIntFrom s t (fun r => β (UU Φ q h W r ω)) = ∑ l ∈ Finset.Ico (idx q.τ s) (idx q.τ t), q.τ * β (uu Φ q h W l ω)
      + β (uu Φ q h W (idx q.τ t) ω) * len q.τ (idx q.τ t) t - β (uu Φ q h W (idx q.τ s) ω) * len q.τ (idx q.τ s) s := by
  rw [timeIntFrom_step q.hτ (c := fun k => β (uu Φ q h W k ω)) (fun r hr => by rw [UU_pos Φ q h hr]) hst,
    timeInt_UU, timeInt_UU, Finset.sum_Ico_eq_sub _ (idx_mono q.hτ hst)]
  ring

/-- **The discrepancy in the energy inequality, in terms of the steps.** -/
theorem dEn_le (Φ : Diffusion D ι) (q : Par ι) (h : D.H) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) (ω : Ω) :
    dEn Φ q h W hχ s t ω ≤ (D.energyOn χ (uu Φ q h W (idx q.τ s) ω) - D.energyOn χ (UU Φ q h W s ω))
      + ∑ l ∈ Finset.Ico (idx q.τ s) (idx q.τ t), Rn hχ Φ q h W l ω
      + q.τ * D.dissipOn χ (uu Φ q h W (idx q.τ s) ω)
      + q.τ * |FF χ Φ q (uu Φ q h W (idx q.τ t) ω)| + q.τ * |FF χ Φ q (uu Φ q h W (idx q.τ s) ω)|
      + |trm W (aw Φ q h W (wX hχ)) q.F q.τ (idx q.τ t) t ω| + |trm W (aw Φ q h W (wX hχ)) q.F q.τ (idx q.τ s) s ω| := by
  set i := idx q.τ s with hi
  set k := idx q.τ t with hk
  have hik : i ≤ k := idx_mono q.hτ hst
  have h1 := loc_sum hχ Φ q h (W := W) ω hik
  have h2 := timeIntFrom_UU Φ q h (W := W) (D.dissipOn χ) hst ω
  have h3 := timeIntFrom_UU Φ q h (W := W) (FF χ Φ q) hst ω
  have h4 := ico_shift (fun l => q.τ * D.dissipOn χ (uu Φ q h W l ω)) hik
  have h5 : elN W (aw Φ q h W (wX hχ)) q.F q.τ t ω - elN W (aw Φ q h W (wX hχ)) q.F q.τ s ω
      = ∑ l ∈ Finset.Ico i k, ∑ j ∈ q.F, aw Φ q h W (wX hχ) j l ω * dW W q.τ l ω j
        + trm W (aw Φ q h W (wX hχ)) q.F q.τ k t ω - trm W (aw Φ q h W (wX hχ)) q.F q.τ i s ω := by
    rw [elN_split q.hτ t, elN_split q.hτ s, elN_grid q.hτ, elN_grid q.hτ, Finset.sum_Ico_eq_sub _ hik]; ring
  have hτ := q.pos.le
  have d1 : 0 ≤ D.dissipOn χ (uu Φ q h W k ω) := dissipOn_nonneg hχ q _
  have d2 : 0 ≤ D.dissipOn χ (uu Φ q h W i ω) := dissipOn_nonneg hχ q _
  have l1 : ∀ m r, (0 : ℝ) ≤ len q.τ m r := fun m r => NNReal.coe_nonneg _
  have l2 : ∀ m r, (len q.τ m r : ℝ) ≤ q.τ := fun m r => by exact_mod_cast len_le m r
  have h6 : D.dissipOn χ (uu Φ q h W k ω) * len q.τ k t ≤ q.τ * D.dissipOn χ (uu Φ q h W k ω) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (l2 k t) d1
  have h7 : 0 ≤ D.dissipOn χ (uu Φ q h W i ω) * len q.τ i s := mul_nonneg d2 (l1 i s)
  have a1 : ∀ (x : ℝ) m r, |x * len q.τ m r| ≤ q.τ * |x| := fun x m r => by
    rw [abs_mul, abs_of_nonneg (l1 m r), mul_comm]; exact mul_le_mul_of_nonneg_right (l2 m r) (abs_nonneg _)
  have h8 := neg_le_of_abs_le (a1 (FF χ Φ q (uu Φ q h W k ω)) k t)
  have h9 := le_of_abs_le (a1 (FF χ Φ q (uu Φ q h W i ω)) i s)
  have h10 := neg_abs_le (trm W (aw Φ q h W (wX hχ)) q.F q.τ k t ω)
  have h11 := le_abs_self (trm W (aw Φ q h W (wX hχ)) q.F q.τ i s ω)
  have h12 : dEn Φ q h W hχ s t ω = D.energyOn χ (uu Φ q h W k ω) + timeIntFrom s t (fun r => D.dissipOn χ (UU Φ q h W r ω))
      - (D.energyOn χ (UU Φ q h W s ω) + timeIntFrom s t (fun r => FF χ Φ q (UU Φ q h W r ω))
        + (elN W (aw Φ q h W (wX hχ)) q.F q.τ t ω - elN W (aw Φ q h W (wX hχ)) q.F q.τ s ω)) := by
    rw [dEn, UU_pos Φ q h ht]; rfl
  rw [h12, h2, h3, h5]
  linarith

end NoFeller.Sch
