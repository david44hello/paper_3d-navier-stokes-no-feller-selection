-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Sobolev

@[expose] public section

/-!
# The one-parameter family `u_* + b X`
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable {lam : ℝ}

theorem Flow.add_smul {u u' : Fin 3 → ℝ → E3 → ℝ} {q q' : Fin 3 → Fin 3 → ℝ → E3 → ℝ}
    (h : Flow u q) (h' : Flow u' q') (b : ℝ) :
    Flow (fun i t x => u i t x + b * u' i t x) (fun i l t x => q i l t x + b * q' i l t x) where
  smooth i := (h.smooth i).add ((JS.of_space contDiff_const).mul (h'.smooth i))
  qsmooth i l := (h.qsmooth i l).add ((JS.of_space contDiff_const).mul (h'.qsmooth i l))
  div t ht x := by
    have hs := fun i => (h.smooth i).slice ht
    have hs' := fun i => (h'.smooth i).slice ht
    have e : ∀ i, dd i (fun x => u i t x + b * u' i t x) x
        = dd i (u i t) x + b * dd i (u' i t) x := fun i => by
      rw [dd_add (hs i) (contDiff_const.mul (hs' i)), dd_const_mul (hs' i)]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h.div t ht, h'.div t ht, mul_zero,
      add_zero]
  eq t ht Φ hΦ hd := by
    have ht0 : (0 : ℝ) < t := ht
    have hs := fun i => ((h.smooth i).slice ht).continuous
    have hs' := fun i => ((h'.smooth i).slice ht).continuous
    have hq := fun i l => ((h.qsmooth i l).slice ht).continuous
    have hq' := fun i l => ((h'.qsmooth i l).slice ht).continuous
    have hdt := fun i => (h.dt_smooth i ht0).continuous
    have hdt' := fun i => (h'.dt_smooth i ht0).continuous
    have e0 : ∀ i x, dt (fun t x => u i t x + b * u' i t x) t x
        = dt (u i) t x + b * dt (u' i) t x := fun i x =>
      (((h.smooth i).hasDerivAt isOpen_Ioi ht x).add
        (((h'.smooth i).hasDerivAt isOpen_Ioi ht x).const_mul b)).deriv
    have lin : ∀ {f g : E3 → ℝ} {m : E3 → ℝ}, Continuous f → Continuous g → Cc m →
        ∫ x, (f x + b * g x) * m x = (∫ x, f x * m x) + b * ∫ x, g x * m x := by
      intro f g m hf hg hm
      rw [← integral_const_mul, ← integral_add (integrable_mul_cc hf hm)
        ((integrable_mul_cc hg hm).const_mul b)]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h1 := h.eq t ht Φ hΦ hd
    have h2 := h'.eq t ht Φ hΦ hd
    simp only [e0, lin (hdt _) (hdt' _) (hΦ _), lin (hs _) (hs' _) (hΦ _).lap,
      lin (hq _ _) (hq' _ _) ((hΦ _).dd _), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]; ring

/-- The components of `u_* + b X`. -/
noncomputable def fb (Q : Profile lam) (b : ℝ) (i : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  uS Q i t x + b * uX Q i t x

/-- The flux of `u_* + b X`. -/
noncomputable def qb (Q : Profile lam) (b : ℝ) (i l : Fin 3) (t : ℝ) (x : E3) : ℝ :=
  physQ 0 (fun τ y => Uc Q i τ y * Uc Q l τ y) t x + b * physQ 0 (Lc Q i l) t x

theorem flow_fb (Q : Profile lam) (b : ℝ) : Flow (fb Q b) (qb Q b) :=
  ((simSol_U Q).flow 0).add_smul ((simSol_B Q).flow 0) b

theorem qb_eq (Q : Profile lam) (b : ℝ) (i l : Fin 3) (t : ℝ) (x : E3) :
    qb Q b i l t x = uS Q i t x * uS Q l t x
      + b * (uS Q i t x * uX Q l t x + uX Q i t x * uS Q l t x) := by
  simp only [qb, physQ, Lc, uS, uX, phys]; ring

theorem fb_flux (Q : Profile lam) (b : ℝ) (i l : Fin 3) (t : ℝ) (x : E3) :
    fb Q b i t x * fb Q b l t x - qb Q b i l t x = b ^ 2 * (uX Q i t x * uX Q l t x) := by
  rw [qb_eq, fb, fb]; ring

/-- The bounds of the family, with one constant for all `b`. -/
structure FamB (Q : Profile lam) (C : ℝ) : Prop where
  pos : 0 < C
  flow : ∀ b ∈ Icc (0 : ℝ) 1, FlowB (fb Q b) (qb Q b) C
  size : ∀ b ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, |fb Q b i t x| ≤ C * (√t + ‖x‖)⁻¹
  diff : ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc 0 t,
    eLpNorm (fun x => fb Q b i t x - fb Q b' i s x) 2 volume
      ≤ ENNReal.ofReal (C * t ^ (1 / 4 : ℝ))
  grad : ∀ b ∈ Icc (0 : ℝ) 1, ∀ i l, ∀ t ∈ Ioc (0 : ℝ) 1,
    eLpNorm (dd l (fb Q b i t)) 2 volume ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))
  flux : ∀ b ∈ Icc (0 : ℝ) 1, ∀ i l, ∀ t ∈ Ioc (0 : ℝ) 1,
    eLpNorm (fun x => fb Q b i t x * fb Q b l t x - qb Q b i l t x) 2 volume
      ≤ ENNReal.ofReal (C * t ^ (2 * lam - 1 / 4))

theorem weight_sq_L2 {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x : E3 => ((√t + ‖x‖)⁻¹) ^ 2) 2 volume
      ≤ ENNReal.ofReal (√(Iw 2) * t ^ (-(1 / 4) : ℝ)) := by
  have hI := Iw_nonneg 2
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hc : Continuous fun x : E3 => ((√t + ‖x‖)⁻¹) ^ 2 :=
    ((continuous_const.add continuous_norm).inv₀ fun x =>
      (by linarith [norm_nonneg x] : (0 : ℝ) < √t + ‖x‖).ne').pow 2
  have pt : ∀ x : E3, ‖((√t + ‖x‖)⁻¹) ^ 2‖ ^ 2 ≤ (t + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
    intro x
    have h1 : t + ‖x‖ ^ 2 ≤ (√t + ‖x‖) ^ 2 := by
      have := Real.sq_sqrt ht.le
      nlinarith [mul_nonneg hst.le (norm_nonneg x)]
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), inv_pow, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hi := integrable_weight ht (p := 2) (by norm_num)
  have hi2 : Integrable fun x : E3 => ‖((√t + ‖x‖)⁻¹) ^ 2‖ ^ 2 :=
    hi.mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact pt x)
  refine eLpNorm_of_integral hc.aestronglyMeasurable
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _)) hi2 ?_
  refine (integral_mono hi2 hi pt).trans (le_of_eq ?_)
  rw [integral_weight ht, mul_pow, Real.sq_sqrt hI, ← Real.rpow_natCast (t ^ (-(1 / 4) : ℝ)) 2,
    ← Real.rpow_mul ht.le]
  norm_num

/-- **The bounds of the family.** -/
theorem exists_famB (Q : Profile lam) (hlam : 0 < lam) : ∃ C, FamB Q C := by
  obtain ⟨C1, hC1, B1, S1⟩ := uS_bounds Q
  obtain ⟨C2, hC2, S2, N2, G2⟩ := uX_bounds Q hlam
  have hI : 0 ≤ √(Iw 2) := Real.sqrt_nonneg _
  set C := C1 + 2 * C2 + (C1 + C2) ^ 2 + C2 ^ 2 * √(Iw 2) with hC
  have hCpos : 0 < C := by positivity
  have tl : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → t ^ lam ≤ 1 := fun ht =>
    Real.rpow_le_one ht.1.le ht.2 hlam.le
  have tl0 : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → 0 ≤ t ^ lam := fun ht => Real.rpow_nonneg ht.1.le _
  have sX : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, |uX Q i t x| ≤ C2 * (√t + ‖x‖)⁻¹ := by
    intro i t ht x
    have hw : 0 ≤ (√t + ‖x‖)⁻¹ := by positivity
    calc |uX Q i t x| ≤ C2 * t ^ lam * (√t + ‖x‖)⁻¹ := S2 i t ht.1 x
      _ ≤ C2 * 1 * (√t + ‖x‖)⁻¹ := by gcongr; exact tl ht
      _ = _ := by ring
  have hb1 : ∀ {b : ℝ}, b ∈ Icc (0 : ℝ) 1 → |b| ≤ 1 := fun hb => by
    rw [abs_of_nonneg hb.1]; exact hb.2
  have size : ∀ b ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      |fb Q b i t x| ≤ (C1 + C2) * (√t + ‖x‖)⁻¹ := by
    intro b hb i t ht x
    have hw : 0 ≤ (√t + ‖x‖)⁻¹ := by positivity
    calc |fb Q b i t x| ≤ |uS Q i t x| + |b| * |uX Q i t x| := by
          rw [fb, ← abs_mul]; exact abs_add_le _ _
      _ ≤ C1 * (√t + ‖x‖)⁻¹ + 1 * (C2 * (√t + ‖x‖)⁻¹) :=
          add_le_add (S1 i t ht.1 x) (mul_le_mul (hb1 hb) (sX i t ht x) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hwle : ∀ (t : ℝ) {x : E3}, x ≠ 0 → (√t + ‖x‖)⁻¹ ≤ ‖x‖⁻¹ := fun t x hx =>
    inv_anti₀ (norm_pos_iff.2 hx) (by linarith [Real.sqrt_nonneg t])
  have q0 : 0 ≤ C1 + C2 := by positivity
  have r1 : C1 + C2 ≤ C := by
    have : 0 ≤ C2 + (C1 + C2) ^ 2 + C2 ^ 2 * √(Iw 2) := by positivity
    linarith
  have r2 : (C1 + C2) ^ 2 ≤ C := by
    have : 0 ≤ C1 + 2 * C2 + C2 ^ 2 * √(Iw 2) := by positivity
    linarith
  have r3 : C1 + 2 * C2 ≤ C := by
    have : 0 ≤ (C1 + C2) ^ 2 + C2 ^ 2 * √(Iw 2) := by positivity
    linarith
  have r4 : C2 ^ 2 * √(Iw 2) ≤ C := by
    have : 0 ≤ C1 + 2 * C2 + (C1 + C2) ^ 2 := by positivity
    linarith
  refine ⟨C, hCpos, fun b hb => ⟨hCpos.le, flow_fb Q b, fun i t ht x hx => ?_,
    fun i l t ht x hx => ?_⟩, fun b hb i t ht x => ?_, fun b hb b' hb' i t ht s hs => ?_,
    fun b hb i l t ht => ?_, fun b hb i l t ht => ?_⟩
  · refine (size b hb i t ht x).trans ?_
    exact mul_le_mul r1 (hwle t hx) (by positivity) hCpos.le
  · have h1 := S1 i t ht.1 x; have h2 := S1 l t ht.1 x
    have h3 := sX i t ht x; have h4 := sX l t ht x
    set w := (√t + ‖x‖)⁻¹ with hw
    have hw0 : 0 ≤ w := by positivity
    have e1 : |qb Q b i l t x| ≤ (C1 + C2) ^ 2 * w ^ 2 := by
      rw [qb_eq]
      calc _ ≤ |uS Q i t x| * |uS Q l t x|
            + |b| * (|uS Q i t x| * |uX Q l t x| + |uX Q i t x| * |uS Q l t x|) := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul b]
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
        _ ≤ (C1 * w) * (C1 * w) + 1 * ((C1 * w) * (C2 * w) + (C2 * w) * (C1 * w)) := by
              refine add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) ?_
              refine mul_le_mul (hb1 hb) (add_le_add (mul_le_mul h1 h4 (abs_nonneg _)
                (by positivity)) (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)))
                (by positivity) zero_le_one
        _ = (C1 ^ 2 + 2 * C1 * C2) * w ^ 2 := by ring
        _ ≤ (C1 + C2) ^ 2 * w ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              nlinarith [sq_nonneg C2]
    refine e1.trans (mul_le_mul r2 ?_ (by positivity) hCpos.le)
    exact pow_le_pow_left₀ hw0 (hwle t hx) 2
  · exact (size b hb i t ht x).trans (mul_le_mul_of_nonneg_right r1 (by positivity))
  · have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have ht4 : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
    have hst : s ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hs.1.le hs.2 (by norm_num)
    have nX : ∀ {b r : ℝ}, b ∈ Icc (0 : ℝ) 1 → r ∈ Ioc (0 : ℝ) 1 → r ≤ t →
        eLpNorm (fun x => b * uX Q i r x) 2 volume ≤ ENNReal.ofReal (C2 * t ^ (1 / 4 : ℝ)) := by
      intro b r hb hr hrt
      have hr4 : 0 ≤ r ^ (1 / 4 : ℝ) := Real.rpow_nonneg hr.1.le _
      refine eL_le (eL_mul continuous_const zero_le_one (fun _ => hb1 hb) (N2 i r hr.1)) ?_
      calc 1 * (C2 * r ^ lam * r ^ (1 / 4 : ℝ)) ≤ 1 * (C2 * 1 * t ^ (1 / 4 : ℝ)) := by
            have := tl hr
            have := tl0 hr
            have := Real.rpow_le_rpow hr.1.le hrt (show (0 : ℝ) ≤ 1 / 4 by norm_num)
            gcongr
        _ = _ := by ring
    have h1 := eLpNorm_add_ofReal (μ := (volume : Measure E3)) (by positivity) (by positivity)
      (B1.diff i t ht s hs) (eLpNorm_sub_ofReal (by positivity) (by positivity)
        (nX hb ht le_rfl) (nX hb' hs' hs.2))
    refine le_trans (le_of_eq ?_) (eL_le h1 ?_)
    · congr 1; funext x; simp only [fb]; ring
    · calc C1 * t ^ (1 / 4 : ℝ) + (C2 * t ^ (1 / 4 : ℝ) + C2 * t ^ (1 / 4 : ℝ))
          = (C1 + 2 * C2) * t ^ (1 / 4 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right r3 ht4
  · have ht4 : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
    have sS := (B1.smooth i).slice ht.1
    have sX' := ((flow_fb Q 1).smooth i).slice ht.1
    have sXs : ContDiff ℝ ∞ (uX Q i t) := (((simSol_B Q).flow 0).smooth i).slice ht.1
    have e : dd l (fb Q b i t) = fun x => dd l (uS Q i t) x + b * dd l (uX Q i t) x := by
      have h1 : fb Q b i t = fun x => uS Q i t x + b * uX Q i t x := rfl
      rw [h1, dd_add sS (contDiff_const.mul sXs), dd_const_mul sXs]
    have n2 : eLpNorm (fun x => b * dd l (uX Q i t) x) 2 volume
        ≤ ENNReal.ofReal (C2 * t ^ (-(1 / 4) : ℝ)) := by
      refine eL_le (eL_mul continuous_const zero_le_one (fun _ => hb1 hb) (G2 i l t ht.1)) ?_
      calc 1 * (C2 * t ^ lam * t ^ (-(1 / 4) : ℝ)) ≤ 1 * (C2 * 1 * t ^ (-(1 / 4) : ℝ)) := by
            have := tl ht
            gcongr
        _ = _ := by ring
    rw [e]
    refine eL_le (eLpNorm_add_ofReal (by positivity) (by positivity) (B1.grad i l t ht) n2) ?_
    calc C1 * t ^ (-(1 / 4) : ℝ) + C2 * t ^ (-(1 / 4) : ℝ)
        = (C1 + C2) * t ^ (-(1 / 4) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right r1 ht4
  · have ht0 := ht.1
    have hp : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
    have sXs : ∀ i, ContDiff ℝ ∞ (uX Q i t) := fun i =>
      (((simSol_B Q).flow 0).smooth i).slice ht0
    simp only [fb_flux]
    have n1 : eLpNorm (fun x => b ^ 2 * (uX Q i t x * uX Q l t x)) 2 volume
        ≤ ENNReal.ofReal (C2 ^ 2 * t ^ (2 * lam)) * eLpNorm (fun x : E3 => ((√t + ‖x‖)⁻¹) ^ 2) 2
          volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (continuous_const.mul
        ((sXs i).continuous.mul (sXs l).continuous)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2
      set w := (√t + ‖x‖)⁻¹ with hw
      have hw0 : 0 ≤ w := by positivity
      have h1 := S2 i t ht0 x
      have h2 := S2 l t ht0 x
      have hb2 : |b ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb1 hb)
      have e2 : t ^ (2 * lam) = t ^ lam * t ^ lam := by rw [← Real.rpow_add ht0]; congr 1; ring
      have := tl0 ht
      rw [Pi.mul_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul,
        Real.norm_of_nonneg (by positivity), e2]
      calc |b ^ 2| * (|uX Q i t x| * |uX Q l t x|)
          ≤ 1 * ((C2 * t ^ lam * w) * (C2 * t ^ lam * w)) :=
            mul_le_mul hb2 (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (by positivity)
              zero_le_one
        _ = C2 ^ 2 * (t ^ lam * t ^ lam) * w ^ 2 := by ring
    refine n1.trans ((mul_le_mul_right (weight_sq_L2 ht0) _).trans ?_)
    have hp2 : 0 ≤ t ^ (2 * lam) := Real.rpow_nonneg ht0.le _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : t ^ (2 * lam - 1 / 4) = t ^ (2 * lam) * t ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add ht0]; congr 1
    rw [e3]
    calc C2 ^ 2 * t ^ (2 * lam) * (√(Iw 2) * t ^ (-(1 / 4) : ℝ))
        = (C2 ^ 2 * √(Iw 2)) * (t ^ (2 * lam) * t ^ (-(1 / 4) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right r4 (by positivity)

end NoFeller.Cut
