-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.ChartClass
public import NoFeller.Flat.TrainBounds

@[expose] public section

/-!
# The train in the chart classes, at one fixed viscosity

The fluctuation `ψ - S` and the pressure decay rapidly with all derivatives at every age. The whole
stream does so for ages `s ≤ 1`. At later ages the velocity has the weighted bound
`|η^m V| ≤ C (1 + s)^{(m-1)/2}`.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

/-- `t^n e^{-a t}` is bounded. -/
theorem pow_le_exp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ n ≤ C * Real.exp (a * t) := by
  refine ⟨n.factorial / a ^ n, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a * t) (by positivity) n
  rw [mul_pow] at h
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have ha' : 0 < a ^ n := pow_pos ha n
  rw [div_mul_eq_mul_div, le_div_iff₀ ha']
  rw [div_le_iff₀ hf] at h
  linarith

/-- `(a + b)^n ≤ 2^n (a^n + b^n)`. -/
theorem add_pow_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  rcases le_total a b with h | h
  · calc _ ≤ (2 * b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * b ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith [pow_nonneg ha n]
  · calc _ ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * a ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith [pow_nonneg hb n]

theorem wtC_pow_le {x : Pt} (hx : x ∈ ages) (N : ℕ) :
    wtC x ^ N ≤ 2 ^ N * (|x.2.1| ^ N + (1 + x.2.2) ^ N) := by
  have hs : 0 < x.2.2 := hx
  have e : wtC x = |x.2.1| + (1 + x.2.2) := by rw [wtC]; ring
  rw [e]; exact add_pow_le' (abs_nonneg _) (by linarith) N

/-- Weights in `η` and an exponential in `s` give the class at all ages. -/
theorem cc_of_exp {f : Pt → ℝ} (hf : Sm f)
    (h : ∀ (w : List (Fin 3)) (m : ℕ), ∃ a > 0, ∃ C : ℝ, ∀ x ∈ ages,
      |x.2.1 ^ m * pds w f x * Real.exp (a * x.2.2)| ≤ C) : CC ages f := by
  refine DC.of_dds isOpen_ages hf fun w N => ?_
  rw [dds_dir]
  obtain ⟨a, ha, C, hC⟩ := h w N
  obtain ⟨b, hb, C', hC'⟩ := h w 0
  obtain ⟨K, hK0, hK⟩ := pow_le_exp hb N
  refine ⟨2 ^ N * (C + K * Real.exp b * C'), fun x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have h1 := hC x hx
  have h2 := hC' x hx
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] at h1
  rw [pow_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
  have p0 := abs_nonneg (pds w f x)
  have h3 : |x.2.1| ^ N * |pds w f x| ≤ C := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) h1
    exact Real.one_le_exp (by positivity)
  have h4 : (1 + x.2.2) ^ N * |pds w f x| ≤ K * Real.exp b * C' := by
    have := hK (1 + x.2.2) (by linarith)
    calc _ ≤ K * Real.exp (b * (1 + x.2.2)) * |pds w f x| := by gcongr
      _ = K * Real.exp b * (|pds w f x| * Real.exp (b * x.2.2)) := by
        rw [mul_add, Real.exp_add, mul_one]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ 2 ^ N * (|x.2.1| ^ N + (1 + x.2.2) ^ N) * |pds w f x| := by
        gcongr; exact wtC_pow_le hx N
    _ = 2 ^ N * (|x.2.1| ^ N * |pds w f x| + (1 + x.2.2) ^ N * |pds w f x|) := by ring
    _ ≤ _ := by gcongr

/-- The young ages. -/
def young : Set Pt := {x | 0 < x.2.2 ∧ x.2.2 ≤ 1}

theorem young_sub : young ⊆ ages := fun _ hx => hx.1

theorem CC.sub_set {A A' : Set Pt} {f : Pt → ℝ} (hf : CC A f) (h : A' ⊆ A) (hA : A ⊆ ages) :
    CC A' f :=
  DC.mono_set hf h (fun x hx => by linarith [one_le_wtC (hA (h hx))]) fun _ _ => le_rfl

variable {D : Train} {ν : ℝ}

theorem kap_pos (h0 : 0 < ν) {κ : ℝ} (hκ : 0 < κ) : 0 < κ * ν / cell ν ^ 2 := by
  have : 0 < cell ν := inv_pos.2 (by positivity)
  positivity

/-- The fluctuation is in the class at all ages. -/
theorem cc_fluct (D : Train) (h0 : 0 < ν) (hν : ν < D.νT) :
    CC ages fun y => D.ψ ν y - D.S ν y := by
  refine cc_of_exp ((D.ψ_smooth ν h0 hν).sub (D.S_smooth ν h0 hν)) fun w m => ?_
  obtain ⟨κ, hκ, C, hC⟩ := D.fluctuation_fixed ν h0 hν w m
  refine ⟨κ * ν / cell ν ^ 2, kap_pos h0 hκ, C, fun x hx => ?_⟩
  rw [div_mul_eq_mul_div]; exact hC x hx

/-- The pressure is in the class at all ages. -/
theorem cc_press {D : Train} (Y : TrainPressure D) (h0 : 0 < ν) (hν : ν < D.νT) :
    CC ages (Y.p ν) := by
  refine cc_of_exp (Y.smooth ν h0 hν) fun w m => ?_
  obtain ⟨κ, hκ, C, hC⟩ := Y.decay_fixed ν h0 hν w m
  refine ⟨κ * ν / cell ν ^ 2, kap_pos h0 hκ, C, fun x hx => ?_⟩
  rw [div_mul_eq_mul_div]; exact hC x hx

/-- A lower bound of the weight in the mean estimates at young ages. -/
theorem rpow_young {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (r : ℝ) :
    (2 : ℝ) ^ (-|r|) ≤ (1 + t) ^ r := by
  have a : (1 + t) ^ (-|r|) ≤ (1 + t) ^ r :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_abs_le r)
  refine le_trans ?_ a
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _))

/-- The mean stream is in the class at young ages. -/
theorem cc_mean (D : Train) (h0 : 0 < ν) (hν : ν < D.νT) : CC young (D.S ν) := by
  refine DC.of_dds isOpen_ages (D.S_smooth ν h0 hν) fun w N => ?_
  rw [dds_dir]
  by_cases hw : 0 ∈ w
  · exact ⟨0, fun x hx => by rw [mean_q_zero D h0 hν w hw x hx.1]; simp⟩
  · have key : ∀ m : ℕ, ∃ C : ℝ, ∀ x ∈ young, |x.2.1| ^ m * |pds w (D.S ν) x| ≤ C := fun m => by
      obtain ⟨C, hC⟩ := D.mean_fixed ν h0 hν w m hw
      set r : ℝ := (cnt 1 w + 1 - m : ℝ) / 2 + cnt 2 w
      have hq : (0 : ℝ) < 2 ^ (-|r|) := Real.rpow_pos_of_pos (by norm_num) _
      refine ⟨C / 2 ^ (-|r|), fun x hx => ?_⟩
      have h1 := hC x hx.1
      have hp : 0 < (1 + x.2.2) ^ r := Real.rpow_pos_of_pos (by linarith [hx.1]) _
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos hp] at h1
      rw [le_div_iff₀ hq]
      exact le_trans (mul_le_mul_of_nonneg_left (rpow_young hx.1 hx.2 r) (by positivity)) h1
    obtain ⟨C, hC⟩ := key N
    obtain ⟨C', hC'⟩ := key 0
    refine ⟨2 ^ N * (C + 2 ^ N * C'), fun x hx => ?_⟩
    have h2 := hC' x hx
    rw [pow_zero, one_mul] at h2
    have h3 : (1 + x.2.2) ^ N ≤ 2 ^ N :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) N
    calc _ ≤ 2 ^ N * (|x.2.1| ^ N + (1 + x.2.2) ^ N) * |pds w (D.S ν) x| := by
          gcongr; exact wtC_pow_le hx.1 N
      _ = 2 ^ N * (|x.2.1| ^ N * |pds w (D.S ν) x| + (1 + x.2.2) ^ N * |pds w (D.S ν) x|) := by ring
      _ ≤ _ := by
          have := hC x hx
          gcongr

/-- The stream is in the class at young ages. -/
theorem cc_stream (D : Train) (h0 : 0 < ν) (hν : ν < D.νT) : CC young (D.ψ ν) :=
  (((cc_fluct D h0 hν).sub_set young_sub subset_rfl).add (isWt_chart young_sub)
    (cc_mean D h0 hν)).congr (isWt_chart young_sub) fun x _ => by simp

/-- The `q`-derivative of the stream is in the class at all ages. -/
theorem cc_stream_q (D : Train) (h0 : 0 < ν) (hν : ν < D.νT) : CC ages (pd 0 (D.ψ ν)) := by
  refine ((cc_fluct D h0 hν).pd 0).congr (isWt_chart subset_rfl) fun x hx => ?_
  have h1 := psi_split D h0 hν [0] x hx
  rw [mean_q_zero D h0 hν [0] (by simp) x hx, add_zero] at h1
  exact h1.symm

/-! ### The velocity at all ages -/

/-- `|η^m f| ≤ C (1 + s)^{(m-1)/2}` at all ages. -/
def Slow (m : ℕ) (f : Pt → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x ∈ ages, |x.2.1| ^ m * |f x| ≤ C * (1 + x.2.2) ^ ((m - 1 : ℝ) / 2)

theorem Slow.add {m : ℕ} {f g : Pt → ℝ} (hf : Slow m f) (hg : Slow m g) :
    Slow m fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C + C', fun x hx => ?_⟩
  calc _ ≤ |x.2.1| ^ m * (|f x| + |g x|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add (hC x hx) (hC' x hx)

theorem Slow.const_mul {m : ℕ} {f : Pt → ℝ} (hf : Slow m f) (a : ℝ) :
    Slow m fun x => a * f x := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|a| * C, fun x hx => ?_⟩
  rw [abs_mul]
  calc _ = |a| * (|x.2.1| ^ m * |f x|) := by ring
    _ ≤ |a| * (C * (1 + x.2.2) ^ ((m - 1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg a)
    _ = _ := by ring

theorem Slow.congr {m : ℕ} {f g : Pt → ℝ} (hf : Slow m f) (h : ∀ x ∈ ages, f x = g x) :
    Slow m g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x hx => by rw [← h x hx]; exact hC x hx⟩

theorem CC.slow {f : Pt → ℝ} (hf : CC ages f) (m : ℕ) : Slow m f := by
  obtain ⟨C, hC⟩ := (hf 0).2 (m + 1)
  have hC0 : 0 ≤ C := (mul_nonneg (pow_nonneg (by simp [wtC]) _) (abs_nonneg _)).trans
    (hC (0, 0, 1) (by simp [ages]))
  refine ⟨C, fun x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have a := abs_nonneg x.2.1
  have h1 : |x.2.1| ^ m * (1 + x.2.2) ≤ wtC x ^ (m + 1) := by
    rw [pow_succ]
    refine mul_le_mul (pow_le_pow_left₀ a ?_ m) ?_ (by linarith) (pow_nonneg ?_ m) <;>
    simp only [wtC] <;> linarith
  have h2 : (1 + x.2.2)⁻¹ ≤ (1 + x.2.2) ^ ((m - 1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h3 : |x.2.1| ^ m * |f x| ≤ C * (1 + x.2.2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    calc _ = |x.2.1| ^ m * (1 + x.2.2) * |f x| := by ring
      _ ≤ wtC x ^ (m + 1) * |f x| := by gcongr
      _ ≤ C := hC x hx
  exact h3.trans (by gcongr)

/-- The mean estimate in the form needed here. -/
theorem slow_mean (D : Train) (h0 : 0 < ν) (hν : ν < D.νT) (w : List (Fin 3)) (m : ℕ) (hw : 0 ∉ w)
    (i j : ℕ) (hij : i + 2 * j ≤ cnt 1 w + 2 * cnt 2 w) :
    Slow m fun x => x.2.1 ^ i * (x.2.2 ^ j * pds w (D.S ν) x) := by
  obtain ⟨C, hC⟩ := D.mean_fixed ν h0 hν w (m + i) hw
  refine ⟨C, fun x hx => ?_⟩
  have hs : 0 < x.2.2 := hx
  have h1 := hC x hx
  set r : ℝ := (cnt 1 w + 1 - (m + i : ℕ) : ℝ) / 2 + cnt 2 w with hr
  have hb : (0 : ℝ) < 1 + x.2.2 := by linarith
  have hp : 0 < (1 + x.2.2) ^ r := Real.rpow_pos_of_pos hb _
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos hp, ← le_div_iff₀ hp] at h1
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hs]
  have hC0 : 0 ≤ C := by
    have := (by positivity : 0 ≤ |x.2.1| ^ (m + i) * |pds w (D.S ν) x|).trans h1
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at this) (inv_pos.2 hp)
  have h2 : x.2.2 ^ j ≤ (1 + x.2.2) ^ (j : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hs.le (by linarith) j
  calc _ = x.2.2 ^ j * (|x.2.1| ^ (m + i) * |pds w (D.S ν) x|) := by ring
    _ ≤ (1 + x.2.2) ^ (j : ℝ) * (C / (1 + x.2.2) ^ r) := by gcongr
    _ = C * (1 + x.2.2) ^ ((j : ℝ) - r) := by rw [Real.rpow_sub hb]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hC0
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (i : ℝ) + 2 * j ≤ cnt 1 w + 2 * cnt 2 w := by exact_mod_cast hij
      rw [hr]; push_cast; linarith

/-- The chart velocity of the stream is slowly growing with every weight in `η`. -/
theorem slow_vel (D : Train) (h0 : 0 < ν) (hν : ν < D.νT) (ε : ℝ) (m : ℕ) (i : Fin 2) :
    Slow m (vel ε (D.ψ ν) i) := by
  have hf := (((cc_fluct D h0 hν).vel subset_rfl ε i)).slow m
  have sS := D.S_smooth ν h0 hν
  have sF : Sm fun y => D.ψ ν y - D.S ν y := (D.ψ_smooth ν h0 hν).sub sS
  have hs : Slow m (vel ε (D.S ν) i) := by
    have a1 := slow_mean D h0 hν [1] m (by simp) 0 0 (by simp)
    have a2 := slow_mean D h0 hν [1] m (by simp) 1 0 (by simp [cnt])
    have a3 := slow_mean D h0 hν [2] m (by simp) 0 1 (by simp [cnt])
    have a0 := slow_mean D h0 hν [] m (by simp) 0 0 (by simp)
    fin_cases i
    · exact (a1.const_mul (-1)).congr fun x _ => by simp [vel, pds]
    · refine (((a0.add (a2.const_mul (-1))).add (a3.const_mul (-2))).const_mul ε).congr
        fun x hx => ?_
      have hz : pd 0 (D.S ν) x = 0 := mean_q_zero D h0 hν [0] (by simp) x hx
      simp only [vel, pds, dil, hz, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  refine (hf.add hs).congr fun x hx => ?_
  have e : ∀ j, pd j (D.ψ ν) x = pd j (fun y => D.ψ ν y - D.S ν y) x + pd j (D.S ν) x :=
    fun j => psi_split D h0 hν [j] x hx
  fin_cases i
  · simp only [vel, Fin.zero_eta, Matrix.cons_val_zero, e 1]; ring
  · simp only [vel, dil, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, e 0, e 1, e 2]
    ring

end NoFeller.RawSob
