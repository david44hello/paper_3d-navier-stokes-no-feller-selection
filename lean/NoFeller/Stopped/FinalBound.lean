-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.FinalNoise
public import NoFeller.Stopped.PathEq

@[expose] public section

/-!
# Section 6: the probability bound for an abstract stopped-energy path
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ} (F : CutFamily Q D ρ) {g : D.H} {f : E3 → E3}
  {C₀ : ℝ} {b : ℝ}

/-- The error of block `k` after taking expectations. -/
noncomputable def meanErr (f : E3 → E3) (a C K b ε t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * tk t k ^ (-(1 / 2 + 2 * a))) * ((∫⁻ q in Ioo ε (tk t k), res2 F f b q)
    + ENNReal.ofReal (tk t k)⁻¹ * ENNReal.ofReal (2 * K * tk t k ^ 2))

/-- All the constants together: `O(t^{1-d} + t^{1/2+4λ-d})`. -/
theorem total_const (h0 : 0 < lam) (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) {a : ℝ} (ha : 0 < a)
    (ha' : a < 2 * lam) (ha4 : a < 1 / 4) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ M, 0 ≤ M ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε t : ℝ, 0 < ε → ε ≤ t → t ≤ 1 →
      (∫⁻ q in Ioo ε t, ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * ENNReal.ofReal K)
        + 2 * (∑' k, meanErr F f a C K b ε t k)
        + 2 * (∫⁻ q in Ioo ε t, ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * res2 F f b q)
      ≤ ENNReal.ofReal (M * (t ^ (1 - (1 / 2 + 2 * a)) + t ^ (1 / 2 + 4 * lam - (1 / 2 + 2 * a)))) := by
  obtain ⟨R, hR0, hR⟩ := res2_int F h0 hρ' hf
  set d := 1 / 2 + 2 * a with hd
  set p := 1 / 2 + 4 * lam with hp
  have hd0 : 0 ≤ d := by positivity
  have hx : 0 < 1 - d := by rw [hd]; linarith
  have hy : 0 < p - d := by rw [hd, hp]; linarith
  have hresT : ∀ b ∈ Icc (0 : ℝ) 1, ∀ ε T : ℝ, 0 < ε → 0 < T → T ≤ 1 →
      ∫⁻ q in Ioo ε T, res2 F f b q ≤ ENNReal.ofReal (R * (T + T ^ p)) := fun b hb ε T hε hT hT1 =>
    (lintegral_mono_set (s := Ioo ε T) (t := Ioc 0 T) fun q hq => ⟨hε.trans hq.1, hq.2.le⟩).trans (hR b hb T ⟨hT, hT1⟩)
  obtain ⟨M1, hM1, h1⟩ := tsum_blocks hx hy (B := Real.exp d * K) (by positivity)
  obtain ⟨M2, hM2, h2⟩ := tsum_blocks hx hy (B := C * (R + 2 * K)) (by positivity)
  obtain ⟨M3, hM3, h3⟩ := tsum_blocks hx hy (B := Real.exp d * R) (by positivity)
  refine ⟨M1 + 2 * M2 + 2 * M3, by positivity, fun b hb ε t hε hεt ht1 => ?_⟩
  have ht : 0 < t := hε.trans_le hεt
  have e1 : (∫⁻ q in Ioo ε t, ENNReal.ofReal (q ^ (-d)) * ENNReal.ofReal K)
      ≤ ENNReal.ofReal (M1 * (t ^ (1 - d) + t ^ (p - d))) := by
    refine (weighted_density (p := p) hd0 hK hε hεt ht1 fun T hT hT1 => ?_).trans (h1 t ht)
    have hT0 : 0 < T := hε.trans_le hT
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK)
    linarith [Real.rpow_nonneg hT0.le p]
  have e3 : (∫⁻ q in Ioo ε t, ENNReal.ofReal (q ^ (-d)) * res2 F f b q)
      ≤ ENNReal.ofReal (M3 * (t ^ (1 - d) + t ^ (p - d))) :=
    (weighted_density (p := p) hd0 hR0 hε hεt ht1 fun T hT hT1 =>
      hresT b hb ε T hε (hε.trans_le hT) hT1).trans (h3 t ht)
  have e2 : (∑' k, meanErr F f a C K b ε t k) ≤ ENNReal.ofReal (M2 * (t ^ (1 - d) + t ^ (p - d))) := by
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans (h2 t ht)
    have hT := tk_pos ht k
    have hT1 := (tk_le ht k).trans ht1
    have hTp := Real.rpow_nonneg hT.le p
    have hTd := Real.rpow_nonneg hT.le (-d)
    rw [meanErr, ← hd, ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le)]
    refine (mul_le_mul_right (add_le_add (hresT b hb ε _ hε hT hT1) le_rfl) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e4 : (tk t k)⁻¹ * (2 * K * tk t k ^ 2) = 2 * K * tk t k := by field_simp
    have e6 : tk t k ^ (1 - d) = tk t k * tk t k ^ (-d) := by
      rw [sub_eq_add_neg, Real.rpow_add hT 1 (-d), Real.rpow_one]
    have e7 : tk t k ^ (p - d) = tk t k ^ p * tk t k ^ (-d) := by
      rw [sub_eq_add_neg, Real.rpow_add hT p (-d)]
    rw [e4, e6, e7]
    have e5 : C * tk t k ^ (-d) * (R * (tk t k + tk t k ^ p) + 2 * K * tk t k)
        ≤ C * tk t k ^ (-d) * ((R + 2 * K) * (tk t k + tk t k ^ p)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg hK hTp]
    refine e5.trans (le_of_eq ?_)
    ring
  have hr : 0 ≤ t ^ (1 - d) + t ^ (p - d) :=
    add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)
  refine (add_le_add (add_le_add e1 (mul_le_mul_right e2 2)) (mul_le_mul_right e3 2)).trans
    (le_of_eq ?_)
  have h2r : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2r, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → Ω → D.H} {ε S : ℝ≥0}

theorem wpath_meas (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2)
    (hu : Measurable (Function.uncurry u)) {s : ℝ≥0} (hs : s ≤ S) (ω : Ω) :
    AEMeasurable (wpath F g b ε u ω) (volume.restrict (Ioo (ε : ℝ) (ε + s))) := by
  have h1 : Measurable fun q : ℝ => wmp F g b ε u (q - ε).toNNReal ω :=
    Measurable.comp (g := Function.uncurry (wmp F g b ε u)) (f := fun q : ℝ => ((q - ε).toNNReal, ω))
      (measurable_wmp F hb hu)
      ((measurable_real_toNNReal.comp (measurable_id.sub_const _)).prodMk measurable_const)
  refine h1.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  exact wmp_shift F hε hS hs hq ω

theorem energy_meas (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2)
    (hu : Measurable (Function.uncurry u)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hτS : ∀ ω, τ ω ≤ S)
    (a : ℝ) : Measurable fun ω => ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q) := by
  have h1 : Measurable (Function.uncurry (alp F g a b ε u)) := by
    have h2 : Measurable fun p : ℝ≥0 × Ω => (((p.1 : ℝ) + ε, wmp F g b ε u p.1 p.2) : ℝ × D.H) :=
      ((measurable_coe_nnreal_real.comp measurable_fst).add_const _).prodMk (measurable_wmp F hb hu)
    exact Measurable.comp (g := fun p : ℝ × D.H => den a p.1 p.2)
      (f := fun p : ℝ≥0 × Ω => (((p.1 : ℝ) + ε, wmp F g b ε u p.1 p.2) : ℝ × D.H)) (measurable_den a) h2
  have h3 := (measurable_timeLInt_joint h1).comp (hτ.prodMk measurable_id)
  have e : (fun ω => ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), den a q (wpath F g b ε u ω q))
      = fun ω => timeLInt (τ ω) fun r => alp F g a b ε u r ω :=
    funext fun ω => (alp_shift F hε hS a (hτS ω) ω).symm
  rw [e]
  exact h3

theorem terminal_meas (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hS : (S : ℝ) + ε ≤ 1 / 2)
    (hu : Measurable (Function.uncurry u)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hτS : ∀ ω, τ ω ≤ S) :
    Measurable fun ω => ‖wpath F g b ε u ω (ε + τ ω)‖ₑ ^ 2 := by
  have h1 : Measurable fun ω => ‖wmp F g b ε u (τ ω) ω‖ₑ ^ 2 :=
    Measurable.comp (g := Function.uncurry fun s ω => ‖wmp F g b ε u s ω‖ₑ ^ 2)
      (f := fun ω => (τ ω, ω)) (measurable_wmp_nn F hb hu) (hτ.prodMk measurable_id)
  have e : (fun ω => ‖wpath F g b ε u ω (ε + τ ω)‖ₑ ^ 2) = fun ω => ‖wmp F g b ε u (τ ω) ω‖ₑ ^ 2 := by
    funext ω
    rw [wmp_eq F hε hS (hτS ω), wpath, add_sub_cancel_left, Real.toNNReal_coe, add_comm (ε : ℝ)]
  rw [e]
  exact h1

/-- `d` times the weighted energy density is at most the two densities of the energy inequality. -/
theorem den_split {a q : ℝ} (ha0 : 0 ≤ 1 / 2 + 2 * a) (ha1 : 1 / 2 + 2 * a ≤ 1) (hq : 0 < q) (w : D.H) :
    ENNReal.ofReal (1 / 2 + 2 * a) * den a q w
      ≤ ENNReal.ofReal ((1 / 2 + 2 * a) * q ^ (-(1 / 2 + 2 * a) - 1)) * ‖w‖ₑ ^ 2
        + ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * D.dissip w := by
  set d := 1 / 2 + 2 * a with hd
  have hqd := Real.rpow_nonneg hq.le (-d)
  have e1 : ENNReal.ofReal (d * q ^ (-d - 1)) = ENNReal.ofReal d * (ENNReal.ofReal (q ^ (-d))
      * ENNReal.ofReal q⁻¹) := by
    rw [← ENNReal.ofReal_mul hqd, ← ENNReal.ofReal_mul ha0, Real.rpow_sub hq, Real.rpow_one, div_eq_mul_inv]
  have e2 : ENNReal.ofReal d ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha1
  rw [e1, den, ← hd]
  calc ENNReal.ofReal d * (ENNReal.ofReal (q ^ (-d)) * (D.dissip w + ENNReal.ofReal q⁻¹ * ‖w‖ₑ ^ 2))
      = ENNReal.ofReal d * (ENNReal.ofReal (q ^ (-d)) * ENNReal.ofReal q⁻¹) * ‖w‖ₑ ^ 2
        + ENNReal.ofReal d * (ENNReal.ofReal (q ^ (-d)) * D.dissip w) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' e2)

/-- The bound of the right side of the weighted energy inequality along one path. -/
theorem path_right (hρ' : ρ < 1 / 8) (hf : NiceRep D g f C₀) (hb : b ∈ Icc (0 : ℝ) 1) (hε : 0 < ε)
    (hS : (S : ℝ) + ε ≤ 1 / 2) {a c C T₀ : ℝ} {N : ℕ} (hLB : BlockBound F f a c N C T₀ b) (hc : 0 ≤ c)
    (hT₀ : (ε : ℝ) + S ≤ T₀) (hu : Measurable (Function.uncurry u)) {G : D.H → ℝ≥0∞} (hG : Measurable G)
    (hnm : ∀ φ, D.IsSolTest φ → Measurable fun p : ℝ≥0 × Ω =>
      noise (F.VH b ε + g) (fun r => u r p.2) φ p.1)
    {s : ℝ≥0} (hs : s ≤ S) {ω : Ω} (hω : ∀ v : D.H, Continuous fun t => (inner ℝ (u t ω) v : ℝ))
    (hi : u 0 ω = F.VH b ε + g)
    (hA : ∫⁻ q in Ioo (ε : ℝ) (ε + s), den a q (wpath F g b ε u ω q) ≤ 1) :
    ∫⁻ q in Ioo (ε : ℝ) (ε + s), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a)))
        * (G (u (q - ε).toNNReal ω) + 2 * pot F f b q (wpath F g b ε u ω q) + 2 * res2 F f b q)
      ≤ (∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * G (u (q - ε).toNNReal ω))
        + 2 * (ENNReal.ofReal c * (∫⁻ q in Ioo (ε : ℝ) (ε + s), den a q (wpath F g b ε u ω q))
          + ∑' k, ENNReal.ofReal (C * tk (ε + S) k ^ (-(1 / 2 + 2 * a)))
            * ((∫⁻ q in Ioo (ε : ℝ) (tk (ε + S) k), res2 F f b q) + ENNReal.ofReal (tk (ε + S) k)⁻¹
              * ∫⁻ q in Ioo (ε : ℝ) (tk (ε + S) k), ∑' n, ENNReal.ofReal (wgt n)
                * ‖nuk (fun φ r ω => noise (F.VH b ε + g) (fun r => u r ω) φ r) D ε (ε + S) k n ω q‖ₑ ^ 2))
        + 2 * ∫⁻ q in Ioo (ε : ℝ) (ε + S), ENNReal.ofReal (q ^ (-(1 / 2 + 2 * a))) * res2 F f b q := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hS0 : (0 : ℝ) ≤ S := S.2
  have hsS : (s : ℝ) ≤ S := by exact_mod_cast hs
  have ht0 : (0 : ℝ) < ε + S := by linarith
  have hsub : Ioo (ε : ℝ) (ε + s) ⊆ Ioo (ε : ℝ) (ε + S) := Ioo_subset_Ioo_right (by linarith)
  set d := 1 / 2 + 2 * a with hd
  set nz : (E3 → E3) → ℝ≥0 → Ω → ℝ := fun φ r ω => noise (F.VH b ε + g) (fun r => u r ω) φ r with hnz
  set ν : ℕ → ℕ → ℝ → ℝ := fun k n q => nuk nz D ε (ε + S) k n ω q with hν
  have hνm : ∀ k n, Measurable (ν k n) := fun k n =>
    Measurable.comp (g := fun p : ℝ × Ω => nuk nz D ε (ε + S) k n p.2 p.1) (f := fun q : ℝ => (q, ω))
      (nuk_measurable ht0 hnm k n) (measurable_id.prodMk measurable_const)
  have hw0 : wpath F g b ε u ω ε = 0 := by
    rw [wpath, sub_self, Real.toNNReal_zero, hi, dev]; abel
  have hblocks := path_blocks F (ν := ν) hLB hc hε0 (show (ε : ℝ) ≤ ε + s by linarith)
    (show (ε : ℝ) + s ≤ ε + S by linarith) hT₀ hw0 (wpath_meas F hb hε hS hu hs ω).aestronglyMeasurable hA
    (fun k n => (hνm k n).aemeasurable) (by
      intro k n hn q hq
      have h1 := dev_equation F hρ' hf hb hε (fun r => u r ω) hω
        (rtest_solTest (D := D) (tk_pos ht0 k) hn) hq.1 (by linarith [hq.2])
      simp only [hν, nuk, if_pos hn, hnz]
      exact h1)
  -- the three parts
  have hwq : Measurable fun q : ℝ => ENNReal.ofReal (q ^ (-d)) := by fun_prop
  have hGm : Measurable fun q : ℝ => ENNReal.ofReal (q ^ (-d)) * G (u (q - ε).toNNReal ω) := by
    refine hwq.mul (hG.comp ?_)
    exact Measurable.comp (g := Function.uncurry u) (f := fun q : ℝ => ((q - ε).toNNReal, ω)) hu
      ((measurable_real_toNNReal.comp (measurable_id.sub_const _)).prodMk measurable_const)
  have hrm : AEMeasurable (fun q : ℝ => 2 * (ENNReal.ofReal (q ^ (-d)) * res2 F f b q))
      (volume.restrict (Ioo (ε : ℝ) (ε + s))) :=
    (hwq.aemeasurable.mul ((aemeasurable_res2 F hρ' hf hb).mono_set (shift_subset hε hS hs))).const_mul 2
  have hsplit : ∫⁻ q in Ioo (ε : ℝ) (ε + s), ENNReal.ofReal (q ^ (-d))
        * (G (u (q - ε).toNNReal ω) + 2 * pot F f b q (wpath F g b ε u ω q) + 2 * res2 F f b q)
      = (∫⁻ q in Ioo (ε : ℝ) (ε + s), ENNReal.ofReal (q ^ (-d)) * G (u (q - ε).toNNReal ω))
        + 2 * (∫⁻ q in Ioo (ε : ℝ) (ε + s), ENNReal.ofReal (q ^ (-d)) * pot F f b q (wpath F g b ε u ω q))
        + 2 * ∫⁻ q in Ioo (ε : ℝ) (ε + s), ENNReal.ofReal (q ^ (-d)) * res2 F f b q := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left hGm, ← lintegral_add_right' _ hrm]
    refine lintegral_congr fun q => ?_
    ring
  rw [hsplit]
  refine add_le_add (add_le_add (lintegral_mono_set hsub) (mul_le_mul_right (hblocks.trans ?_) 2))
    (mul_le_mul_right (lintegral_mono_set hsub) 2)
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
  refine mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right ?_ _)) _
  exact lintegral_mono_set (Ioo_subset_Ioo_right (min_le_right _ _))

end NoFeller.Stp
