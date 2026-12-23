-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Observe
public import NoFeller.Cut
public import NoFeller.Defs.Selection
public import NoFeller.Stopped

@[expose] public section

/-!
# Incompatible limits for stopped-energy solutions (Section 7 of the paper)
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {lam : ℝ} {Q : Profile lam} {D : Dom} {ρ : ℝ}

theorem eventually_rate {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (C : ℝ) :
    ∃ r₁ > 0, ∀ r, 0 < r → r < r₁ → C * (r ^ p + r ^ q) ≤ 1 / 4 := by
  have z : ∀ {p : ℝ}, 0 < p → Tendsto (fun r : ℝ => r ^ p) (𝓝 0) (𝓝 0) := fun {p} hp => by
    have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rwa [Real.zero_rpow hp.ne'] at this
  have h : Tendsto (fun r : ℝ => C * (r ^ p + r ^ q)) (𝓝 0) (𝓝 0) := by
    simpa using ((z hp).add (z hq)).const_mul C
  obtain ⟨d, hd, hd2⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨d, hd, fun r h1 h2 => (hd2 ?_).le⟩
  rwa [Real.dist_eq, sub_zero, abs_of_pos h1]

theorem eventually_gain {c a : ℝ} (hc : 0 < c) (ha : lam < a) (C : ℝ) :
    ∃ r₁ > 0, ∀ t, 0 < t → t < r₁ →
      (√(c * t ^ (2 * lam + 1 / 2)))⁻¹ * (C * (2 * t) ^ ((1 / 2 + 2 * a) / 2)) ≤ 1 / 8 := by
  set K : ℝ := (√c)⁻¹ * C * 2 ^ ((1 / 2 + 2 * a) / 2) with hK
  have h : Tendsto (fun r : ℝ => K * r ^ (a - lam)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (a - lam) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : a - lam ≠ 0)] at this
    simpa using this.const_mul K
  obtain ⟨d, hd, hd2⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨d, hd, fun t h1 h2 => ?_⟩
  have h3 : K * t ^ (a - lam) < 1 / 8 := hd2 (by rwa [Real.dist_eq, sub_zero, abs_of_pos h1])
  refine le_trans (le_of_eq ?_) h3.le
  have e1 : (√(c * t ^ (2 * lam + 1 / 2)))⁻¹ = (√c)⁻¹ * t ^ (-(lam + 1 / 4)) := by
    rw [Real.sqrt_mul hc.le, mul_inv, Real.sqrt_eq_rpow (t ^ _), ← Real.rpow_mul h1.le,
      ← Real.rpow_neg h1.le]
    congr 2; ring
  rw [e1, Real.mul_rpow (by norm_num) h1.le, hK]
  have e2 : t ^ (a - lam) = t ^ (-(lam + 1 / 4)) * t ^ ((1 / 2 + 2 * a) / 2) := by
    rw [← Real.rpow_add h1]; congr 1; ring
  rw [e2]; ring

/-- The mode has a lower bound in a ball of radius at least one. -/
theorem Profile.lower_ball (Q : Profile lam) : ∃ R ≥ (1 : ℝ), ∃ c > 0, ∀ τ,
    c ≤ ∫ y in Metric.ball (0 : E3) R, ‖Q.B τ y‖ ^ 2 := by
  obtain ⟨R, hR, c, hc, hB⟩ := Q.B_lower
  refine ⟨max R 1, le_max_right _ _, c, hc, fun τ => (hB τ).trans ?_⟩
  obtain ⟨f, hf⟩ := Q.B_mem τ
  have int : Integrable (fun y => ‖Q.B τ y‖ ^ 2) volume := by
    refine (Dom.space.integrable_sq f.1).congr ?_
    filter_upwards [hf] with x hx
    rw [hx]
  exact setIntegral_mono_set int.integrableOn (Eventually.of_forall fun x => by positivity)
    (Metric.ball_subset_ball (le_max_left _ _)).eventuallyLE

/-- If the solutions of a class from the two families of data stay close to `V_b(t) + g` on small
balls, their means are separated. -/
theorem separated_of_near (h0 : 0 < lam) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 8)
    (F : CutFamily Q D ρ) {a : ℝ} (ha : lam < a) {ι : Type} {Φ : Diffusion D ι}
    (Cl : ∀ {h : D.H} {Ω : Type}, WeakSol Φ h Ω → Prop) {data : ℝ → ℕ → D.H} {g : D.H} {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0))
    (key : ∀ R : ℝ, 1 ≤ R → ∃ C T0 : ℝ, 0 ≤ C ∧ 0 < T0 ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ n, ∀ t : ℝ≥0,
      ε n ≤ t → (t : ℝ) ≤ T0 → ∀ (Ω : Type) (X : WeakSol Φ (data b n) Ω), Cl X →
        X.P {ω | C * (t : ℝ) ^ ((1 / 2 + 2 * a) / 2)
          < D.ballNorm (R * √t) (X.u (t - ε n) ω - (F.VH b t + g))} ≤ ENNReal.ofReal (1 / 4)) :
    Separated Φ (fun X => Cl X) (data 0) (data 1) := by
  obtain ⟨R, hR1, c, hc, hB⟩ := Q.lower_ball
  have hR : 0 < R := by linarith
  obtain ⟨C, T0, hC, hT0, key⟩ := key R hR1
  obtain ⟨r2, hr2, e2⟩ := eventually_gain (lam := lam) (a := a) hc ha C
  set T : ℝ := min (T0 / 2) (min r2 (min (1 / 2) ((ρ / (4 * R)) ^ 2))) with hT
  have Tpos : 0 < T := by
    refine lt_min ?_ (lt_min hr2 (lt_min ?_ ?_)) <;> positivity
  refine ⟨T.toNNReal, Real.toNNReal_pos.2 Tpos, fun t ht htT => ?_⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have htT' : (t : ℝ) < T := (Real.lt_toNNReal_iff_coe_lt).1 htT
  have b1 : (t : ℝ) < T0 / 2 := htT'.trans_le (min_le_left _ _)
  have b3 : (t : ℝ) < r2 := htT'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : (t : ℝ) < 1 / 2 := htT'.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b5 : (t : ℝ) < (ρ / (4 * R)) ^ 2 := htT'.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have b6 : R * √(t : ℝ) ≤ ρ / 4 := by
    have h1 : √(t : ℝ) ≤ ρ / (4 * R) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ / (4 * R))]; exact Real.sqrt_le_sqrt b5.le
    calc _ ≤ R * (ρ / (4 * R)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨ℓ, hℓ, hℓ2⟩ := F.exists_separator hρ hc hB ht' (by linarith) b6
  set K : ℝ := (√(c * (t : ℝ) ^ (2 * lam + 1 / 2)))⁻¹ with hK
  have K0 : 0 ≤ K := by positivity
  set m : ℝ := inner ℝ ℓ (F.VH 0 t + g) with hm
  -- late indices
  have lim : ∀ b ∈ Icc (0 : ℝ) 1, ∀ᶠ n in atTop,
      |inner ℝ ℓ (F.VH b ((t + ε n : ℝ≥0) : ℝ)) - inner ℝ ℓ (F.VH b t)| ≤ 1 / 8 := fun b hb => by
    have h1 : Tendsto (fun n => ((t + ε n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have h2 : Tendsto (fun n => t + ε n) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add hε
      rw [add_zero] at h2
      exact (NNReal.continuous_coe.tendsto t).comp h2
    have h3 := ((F.tendsto_VH hb ht' (by linarith)).comp h1)
    have h4 : Tendsto (fun n => (inner ℝ ℓ (F.VH b ((t + ε n : ℝ≥0) : ℝ)) : ℝ)) atTop
        (𝓝 (inner ℝ ℓ (F.VH b t))) :=
      ((continuous_const.inner continuous_id : Continuous fun v : D.H => (inner ℝ ℓ v : ℝ)).tendsto _).comp h3
    have h5 := (Metric.tendsto_nhds.1 h4) (1 / 8) (by norm_num)
    filter_upwards [h5] with n hn
    rw [Real.dist_eq] at hn; exact hn.le
  have small : ∀ᶠ n in atTop, ε n ≤ t := (hε.eventually (gt_mem_nhds ht)).mono fun n hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((lim 0 (by simp)).and ((lim 1 (by simp)).and small))
  have two : ∀ n ≥ N, ((t + ε n : ℝ≥0) : ℝ) ≤ 2 * t := fun n hn => by
    have : (ε n : ℝ) ≤ t := by exact_mod_cast (hN n hn).2.2
    push_cast; linarith
  -- the estimate
  have bad : ∀ b ∈ Icc (0 : ℝ) 1, ∀ n ≥ N, ∀ (Ω : Type) (X : WeakSol Φ (data b n) Ω),
      Cl X → X.P {ω | C * ((t + ε n : ℝ≥0) : ℝ) ^ ((1 / 2 + 2 * a) / 2)
        < D.ballNorm (R * √(t : ℝ)) (X.u t ω - (F.VH b ((t + ε n : ℝ≥0) : ℝ) + g))}
          ≤ ENNReal.ofReal (1 / 4) := by
    intro b hb n hn Ω X hX
    have h1 := key b hb n (t + ε n) le_add_self (by linarith [two n hn]) Ω X hX
    simp only [add_tsub_cancel_right] at h1
    refine (measure_mono fun ω hω => ?_).trans h1
    refine lt_of_lt_of_le hω (D.ballNorm_mono ?_ _)
    have : (0 : ℝ) ≤ ε n := (ε n).2
    gcongr
    push_cast; linarith
  have gain : ∀ n ≥ N, K * (C * ((t + ε n : ℝ≥0) : ℝ) ^ ((1 / 2 + 2 * a) / 2)) ≤ 1 / 8 := by
    intro n hn
    refine le_trans ?_ (e2 t ht' b3)
    have := two n hn
    gcongr
    linarith
  refine ⟨ℓ, ramp m, continuous_ramp m, ramp_mem m, N, fun n hn k hk Ω₀ Ω₁ X₀ X₁ hX₀ hX₁ => ?_⟩
  have low := X₀.mean_low t (m := m) (bad 0 (by simp) n hn Ω₀ X₀ hX₀) K0 hℓ2 (gain n hn) (by
    have h1 := (hN n hn).1
    rw [hm, inner_add_right, inner_add_right, add_sub_add_right_eq_sub]; exact h1)
  have high := X₁.mean_high t (m := m) (bad 1 (by simp) k hk Ω₁ X₁ hX₁) K0 hℓ2 (gain k hk) (by
    have h1 := (hN k hk).2.1
    have h2 : inner ℝ ℓ (F.VH 1 t) = inner ℝ ℓ (F.VH 0 t) + 1 := by
      have := hℓ 1 (by simp)
      rw [inner_sub_right] at this; linarith
    rw [hm, inner_add_right, inner_add_right]
    have e : inner ℝ ℓ (F.VH 1 ((t + ε k : ℝ≥0) : ℝ)) + inner ℝ ℓ g
        - (inner ℝ ℓ (F.VH 0 t) + inner ℝ ℓ g + 1)
        = inner ℝ ℓ (F.VH 1 ((t + ε k : ℝ≥0) : ℝ)) - inner ℝ ℓ (F.VH 1 t) := by rw [h2]; ring
    rw [e]; exact h1)
  linarith

/-- The two families of data give separated means for all stopped-energy solutions. -/
theorem separated_of_family (h0 : 0 < lam) (h8 : lam < 1 / 8) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 8)
    (F : CutFamily Q D ρ) {g : D.H} (hg : D.Nice g) {ε : ℕ → ℝ≥0} (hε0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {ι : Type} [Countable ι] (Φ : Diffusion D ι) :
    Separated Φ (fun X => X.IsStopped) (fun n => F.VH 0 (ε n) + g) (fun n => F.VH 1 (ε n) + g) := by
  refine separated_of_near h0 hρ0 hρ F (a := 3 / 2 * lam) (by linarith) (fun X => X.IsStopped)
    (data := fun b n => F.VH b (ε n) + g) (g := g) hε fun R _ => ?_
  obtain ⟨C, T0, hT0, hT1, key⟩ := prop_6_1 h0 h8 Q D hρ0 hρ F (a := 3 / 2 * lam) (by linarith)
    (by linarith) hg Φ
  obtain ⟨r1, hr1, e1⟩ := eventually_rate (p := 1 - (1 / 2 + 2 * (3 / 2 * lam)))
    (q := 1 / 2 + 4 * lam - (1 / 2 + 2 * (3 / 2 * lam))) (by linarith) (by linarith) C
  refine ⟨1, min T0 (r1 / 2), zero_le_one, by positivity, fun b hb n t hnt htT Ω X hX => ?_⟩
  have t0 : (0 : ℝ) < t := lt_of_lt_of_le (hε0 n) hnt
  have h1 := key b hb (ε n) t (hε0 n) hnt (htT.trans (min_le_left _ _)) Ω X hX
  refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal
    (e1 _ t0 (by linarith [htT.trans (min_le_right _ _)]))))
  have h2 := lt_of_lt_of_le hω (D.ballNorm_le _ _)
  rwa [one_mul, ← sub_sub] at h2

/-- A sequence of small positive times at which the traces are finite in `H^s`. -/
theorem exists_times {f : ℝ → ℝ≥0∞} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ d > 0, ∀ r, 0 < r → r < d → f r < ⊤ := by
  have h := hf.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))
  obtain ⟨d, hd, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  exact ⟨d, hd, fun r h3 h4 => h2 ⟨h3, h4⟩⟩

theorem Dom.Hs.add {s : ℝ} {u v : D.H} (hu : u ∈ D.Hs s) (hv : v ∈ D.Hs s) : u + v ∈ D.Hs s :=
  (D.sobNorm_add_le s u v).trans_lt (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hu, hv⟩))

/-- The data of the first assertion: a common trace plus a smooth field. -/
def goodData (Q : Profile lam) (D : Dom) (s : ℝ) : Set D.H :=
  {h | h ∈ D.Hs s ∧ ∃ (ρ : ℝ) (F : CutFamily Q D ρ) (g : D.H), 0 < ρ ∧ ρ < 1 / 8 ∧ D.Nice g ∧
    h = F.ψ + g ∧
    ∀ b ∈ Icc (0 : ℝ) 1, Tendsto (fun t => D.sobNorm s (F.VH b t - F.ψ)) (𝓝[>] 0) (𝓝 0)}

theorem goodData_dense (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) : D.DenseHs s (goodData Q D s) := by
  refine ⟨fun h hh => hh.1, fun u hu r hr => ?_⟩
  set r' := min r 1 with hr'
  have r0 : 0 < r' := lt_min hr one_pos
  have rt : r' ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have r4 : 0 < r' / 4 := ENNReal.div_pos r0.ne' (by simp)
  obtain ⟨g, hg, hN⟩ := D.exists_smooth_near s hu r4
  obtain ⟨ρ₀, hρ₀, hF⟩ := prop_3_1 h0 h8 Q D hs hs' r4
  obtain ⟨F, hψ, htr⟩ := hF (min ρ₀ (1 / 8) / 2) (by positivity) (by
    linarith [min_le_left ρ₀ (1 / 8), lt_min hρ₀ (by norm_num : (0 : ℝ) < 1 / 8)])
  have e : F.ψ + g - u = F.ψ + (g - u) := by abel
  have close : D.sobNorm s (F.ψ + g - u) < r' := by
    rw [e]
    refine (D.sobNorm_add_le s _ _).trans_lt ?_
    calc 2 * (D.sobNorm s F.ψ + D.sobNorm s (g - u)) < 2 * (r' / 4 + r' / 4) := by
          refine (ENNReal.mul_lt_mul_iff_right two_ne_zero (by simp)).2 (ENNReal.add_lt_add hψ hg)
      _ = r' := by
          rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
          exact ENNReal.mul_div_cancel (by simp) (by simp)
  have mem : F.ψ + g ∈ D.Hs s := by
    have h1 : F.ψ + g - u ∈ D.Hs s := close.trans_le le_top
    have h2 := Dom.Hs.add h1 hu
    rwa [sub_add_cancel] at h2
  refine ⟨F.ψ + g, ⟨mem, _, F, g, by positivity, ?_, hN, rfl, htr⟩, close.trans_le (min_le_left _ _)⟩
  linarith [min_le_right ρ₀ (1 / 8)]

/-- The two sequences `V_b(ε_n) + g`, `b = 0, 1`. -/
theorem goodData_sequences (Q : Profile lam) (D : Dom) {s : ℝ} {h : D.H} (hh : h ∈ goodData Q D s) :
    ∃ (ρ : ℝ) (F : CutFamily Q D ρ) (g : D.H) (ε : ℕ → ℝ≥0), 0 < ρ ∧ ρ < 1 / 8 ∧ D.Nice g ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Approximate D s h (fun n => F.VH 0 (ε n) + g) (fun n => F.VH 1 (ε n) + g) := by
  obtain ⟨hs, ρ, F, g, hρ0, hρ, hg, rfl, htr⟩ := hh
  obtain ⟨d0, hd0, f0⟩ := exists_times (htr 0 (by simp))
  obtain ⟨d1, hd1, f1⟩ := exists_times (htr 1 (by simp))
  set d : ℝ := min (min d0 d1) 1 with hd
  have dpos : 0 < d := lt_min (lt_min hd0 hd1) one_pos
  let ε : ℕ → ℝ≥0 := fun n => ⟨d / (n + 2), by positivity⟩
  have ε0 : ∀ n, 0 < ε n := fun n => by
    change (0 : ℝ) < d / (n + 2); positivity
  have εlt : ∀ n, (ε n : ℝ) < d := fun n => by
    change d / ((n : ℝ) + 2) < d
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have εlim : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 2)
    refine h1.congr fun n => ?_
    change d / ((n + 2 : ℕ) : ℝ) = d / ((n : ℝ) + 2)
    push_cast; rfl
  have εlim' : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨εlim, Eventually.of_forall fun n => ε0 n⟩
  have e : ∀ b n, F.VH b (ε n) + g - (F.ψ + g) = F.VH b (ε n) - F.ψ := fun b n => by abel
  have mem : ∀ b n, D.sobNorm s (F.VH b (ε n) - F.ψ) < ⊤ → F.VH b (ε n) + g ∈ D.Hs s := by
    intro b n h1
    have h2 : F.VH b (ε n) + g = (F.VH b (ε n) - F.ψ) + (F.ψ + g) := by abel
    rw [h2]; exact Dom.Hs.add h1 hs
  have gs : D.HasSmoothRep g := by
    obtain ⟨f, k1, k2, k3, _⟩ := hg
    exact ⟨f, k1, k2, k3⟩
  have sm : ∀ b ∈ Icc (0 : ℝ) 1, ∀ n, D.HasSmoothRep (F.VH b (ε n) + g) := fun b hb n => by
    have ht : (ε n : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨ε0 n, (εlt n).le.trans (min_le_right _ _)⟩
    exact (D.hasSmoothRep_of_support (F.smooth_at hb ht) hρ (F.support b hb _ ht)
      (F.VH_eq b hb _ ht)).add gs
  refine ⟨ρ, F, g, ε, hρ0, hρ, hg, ε0, by rw [← NNReal.tendsto_coe]; exact εlim, fun n =>
    ⟨sm 0 (by simp) n, sm 1 (by simp) n, mem 0 n ?_, mem 1 n ?_⟩, ?_, ?_⟩
  · exact f0 _ (ε0 n) ((εlt n).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  · exact f1 _ (ε0 n) ((εlt n).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · simp only [e]; exact (htr 0 (by simp)).comp εlim'
  · simp only [e]; exact (htr 1 (by simp)).comp εlim'

theorem goodData_separated (h0 : 0 < lam) (h8 : lam < 1 / 8) (Q : Profile lam) (D : Dom) {s : ℝ}
    {h : D.H} (hh : h ∈ goodData Q D s) : ∃ h₀ h₁ : ℕ → D.H, Approximate D s h h₀ h₁ ∧
      ∀ (ι : Type) [Countable ι] (Φ : Diffusion D ι), Separated Φ (fun X => X.IsStopped) h₀ h₁ := by
  obtain ⟨ρ, F, g, ε, hρ0, hρ, hg, ε0, εlim, happ⟩ := goodData_sequences Q D hh
  exact ⟨_, _, happ, fun ι _ Φ => separated_of_family h0 h8 hρ0 hρ F hg ε0 εlim Φ⟩

end NoFeller
