-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.DatumLimit

@[expose] public section

/-!
# The chart velocities of the train and of the inlets at age zero
-/

namespace NoFeller.Ray.Dat

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

section
variable (D : Train) {nu : ℝ}

/-- The fluctuation with weights in `η`. -/
theorem fluct_bd (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n : ℕ) :
    Bd ages fun x => x.2.1 ^ n * pds w (fun y => D.ψ nu y - D.S nu y) x := by
  obtain ⟨kap, hk, C, hC⟩ := D.fluctuation_fixed nu h0 hn w n
  refine Bd.of_le (C := C) fun x hx => ?_
  have hs : 0 < x.2.2 := hx
  have h1 := hC x hx
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h1
  exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))).trans h1

/-- The mean stream with weights in `η`, with the power of the age taken to the other side. -/
theorem mean_le (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ages,
    |x.2.1 ^ n * pds w (D.S nu) x| ≤ C * (1 + x.2.2) ^ (-((cnt 1 w + 1 - n : ℝ) / 2 + cnt 2 w)) := by
  by_cases hw : 0 ∈ w
  · exact ⟨0, le_rfl, fun x hx => by rw [mean_q_zero D h0 hn w hw x hx]; simp⟩
  · obtain ⟨C, hC⟩ := D.mean_fixed nu h0 hn w n hw
    refine ⟨|C|, abs_nonneg _, fun x hx => ?_⟩
    have hs : 0 < x.2.2 := hx
    have hp : 0 < (1 + x.2.2) ^ ((cnt 1 w + 1 - n : ℝ) / 2 + cnt 2 w) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := (hC x hx).trans (le_abs_self C)
    rw [abs_mul, abs_of_pos hp] at h1
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hp]
    exact h1

theorem mean_yng (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n : ℕ) :
    Bd yng fun x => x.2.1 ^ n * pds w (D.S nu) x := by
  obtain ⟨C, c0, hC⟩ := mean_le D h0 hn w n
  refine Bd.of_le (C := C * 2 ^ |-((cnt 1 w + 1 - n : ℝ) / 2 + cnt 2 w)|) fun x hx => (hC x hx.1).trans ?_
  have h1 := hx.1
  have h2 := hx.2
  refine mul_le_mul_of_nonneg_left ?_ c0
  calc _ ≤ (1 + x.2.2) ^ |-((cnt 1 w + 1 - n : ℝ) / 2 + cnt 2 w)| :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)
    _ ≤ _ := Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _)

theorem mean_old (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n j : ℕ) (h : 2 * j + n ≤ cnt 1 w + 2 * cnt 2 w + 3) :
    Bd old fun x => x.2.2⁻¹ * (x.2.2 ^ j * (x.2.1 ^ n * pds w (D.S nu) x)) := by
  obtain ⟨C, c0, hC⟩ := mean_le D h0 hn w n
  refine Bd.of_le (C := 2 * C) fun x hx => ?_
  have h1 : (1 : ℝ) ≤ x.2.2 := hx
  have hs : 0 < x.2.2 := by linarith
  have hx' : x ∈ ages := hs
  rw [abs_mul, abs_mul (x.2.2 ^ j), abs_of_pos (inv_pos.2 hs), abs_of_pos (pow_pos hs j), inv_mul_le_iff₀ hs]
  have h2 : x.2.2 ^ j ≤ (1 + x.2.2) ^ (j : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hs.le (by linarith) j
  have h3 : (2 * j + n : ℝ) ≤ cnt 1 w + 2 * cnt 2 w + 3 := by exact_mod_cast h
  calc _ ≤ (1 + x.2.2) ^ (j : ℝ) * (C * (1 + x.2.2) ^ (-((cnt 1 w + 1 - n : ℝ) / 2 + cnt 2 w))) := by
        gcongr; exact hC x hx'
    _ = C * (1 + x.2.2) ^ ((j : ℝ) + -((cnt 1 w + 1 - n : ℝ) / 2 + cnt 2 w)) := by
        rw [Real.rpow_add (by linarith)]; ring
    _ ≤ C * (1 + x.2.2) ^ (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) c0
        linarith
    _ ≤ _ := by rw [Real.rpow_one]; nlinarith

theorem psi_yng (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n : ℕ) :
    Bd yng fun x => x.2.1 ^ n * pds w (D.ψ nu) x :=
  (((fluct_bd D h0 hn w n).mono fun _ hx => hx.1).add (mean_yng D h0 hn w n)).congr fun x hx => by
    rw [psi_split D h0 hn w x hx.1]; ring

theorem psi_yng_age (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n : ℕ) :
    Bd yng fun x => x.2.2 * (x.2.1 ^ n * pds w (D.ψ nu) x) := by
  obtain ⟨C, c0, hC⟩ := psi_yng D h0 hn w n
  refine ⟨C, c0, fun x hx => ?_⟩
  rw [abs_mul, abs_of_pos hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (hC x hx)

theorem psi_old (h0 : 0 < nu) (hn : nu < D.νT) (w : List (Fin 3)) (n j : ℕ) (hj : j ≤ 1)
    (h : 0 ∈ w ∨ 2 * j + n ≤ cnt 1 w + 2 * cnt 2 w + 3) :
    Bd old fun x => x.2.2⁻¹ * (x.2.2 ^ j * (x.2.1 ^ n * pds w (D.ψ nu) x)) := by
  have hsub : old ⊆ ages := fun x (hx : (1 : ℝ) ≤ x.2.2) => (by linarith : (0 : ℝ) < x.2.2)
  have h1 : Bd old fun x => x.2.2⁻¹ * (x.2.2 ^ j * (x.2.1 ^ n * pds w (fun y => D.ψ nu y - D.S nu y) x)) := by
    obtain ⟨C, c0, hC⟩ := fluct_bd D h0 hn w n
    refine ⟨C, c0, fun x hx => ?_⟩
    have a1 : (1 : ℝ) ≤ x.2.2 := hx
    have hs : 0 < x.2.2 := by linarith
    rw [abs_mul, abs_mul (x.2.2 ^ j), abs_of_pos (inv_pos.2 hs), abs_of_pos (pow_pos hs j), inv_mul_le_iff₀ hs]
    have a2 : x.2.2 ^ j ≤ x.2.2 := by simpa using pow_le_pow_right₀ a1 hj
    exact mul_le_mul a2 (hC x (hsub hx)) (abs_nonneg _) hs.le
  have h2 : Bd old fun x => x.2.2⁻¹ * (x.2.2 ^ j * (x.2.1 ^ n * pds w (D.S nu) x)) := by
    rcases h with h | h
    · refine ⟨0, le_rfl, fun x hx => ?_⟩
      beta_reduce
      rw [mean_q_zero D h0 hn w h x (hsub hx)]; simp
    · exact mean_old D h0 hn w n j h
  refine (h1.add h2).congr fun x hx => ?_
  rw [psi_split D h0 hn w x (hsub hx)]; ring

/-- The age derivative of the axial velocity. -/
theorem pd_age_vel {ph : Pt → ℝ} (h : Sm ph) (e : ℝ) {x : Pt} (hx : x ∈ ages) : pd 2 (vel e ph 1) x
    = pds [2, 0] ph x + e * (-1 * (x.2.1 * pds [2, 1] ph x) + -1 * pds [2] ph x + -2 * (x.2.2 * pds [2, 2] ph x)) := by
  have e1 : ∀ y ∈ ages, vel e ph 1 y = pd 0 ph y + e * (ph y + -1 * dil ph y) := fun y _ => by
    simp only [vel, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have s1 : Sm fun y => ph y + -1 * dil ph y := h.add (contDiffOn_const.mul h.dil)
  rw [pd_congr e1 2 x hx, pd_add (h.pd 0) (contDiffOn_const.mul s1) 2 hx, pd_const_mul s1 _ 2 hx,
    pd_add h (contDiffOn_const.mul h.dil) 2 hx, pd_const_mul h.dil _ 2 hx, pd_dil h 2 hx, if_neg (by decide), if_pos rfl]
  simp only [pds]
  ring

/-- **The chart velocity of the train has a limit at age zero**, with the rate and the weight. -/
theorem train_rate (h0 : 0 < nu) (hn : nu < D.νT) (e : ℝ) (i : Fin 2) :
    ∃ b0 : ℝ × ℝ → ℝ, RateC (vel e (D.ψ nu) i) fun x => b0 (x.1, x.2.1) := by
  have sm := D.ψ_smooth nu h0 hn
  have hsub : yng ⊆ ages := fun x hx => hx.1
  have hy : ∀ n : ℕ, Bd yng fun x => x.2.1 ^ n * pd 2 (vel e (D.ψ nu) i) x := by
    intro n
    fin_cases i
    · refine ((psi_yng D h0 hn [2, 1] n).cmul (-1)).congr fun x hx => ?_
      have e1 : ∀ y ∈ ages, vel e (D.ψ nu) 0 y = -1 * pd 1 (D.ψ nu) y := fun y _ => by simp [vel]
      simp only [Fin.zero_eta]
      rw [pd_congr e1 2 x (hsub hx), pd_const_mul (Sm.pd sm 1) _ 2 (hsub hx)]
      simp only [pds]; ring
    · refine ((psi_yng D h0 hn [2, 0] n).add ((((psi_yng D h0 hn [2, 1] (n + 1)).cmul (-1)).add
        (((psi_yng D h0 hn [2] n).cmul (-1)).add ((psi_yng_age D h0 hn [2, 2] n).cmul (-2)))).cmul e)).congr fun x hx => ?_
      simp only [Fin.mk_one]
      rw [pd_age_vel sm e (hsub hx)]; ring
  have ho : ∀ n : ℕ, n ≤ 3 → Bd old fun x => x.2.1 ^ n * (x.2.2⁻¹ * vel e (D.ψ nu) i x) := by
    intro n hn3
    fin_cases i
    · refine ((psi_old D h0 hn [1] n 0 zero_le_one (Or.inr (by simp [cnt]; omega))).cmul (-1)).congr fun x _ => ?_
      simp [vel, pds]; ring
    · refine ((psi_old D h0 hn [0] n 0 zero_le_one (Or.inl (by simp))).add (((psi_old D h0 hn [] n 0 zero_le_one
        (Or.inr (by simp [cnt]; omega))).add (((psi_old D h0 hn [1] (n + 1) 0 zero_le_one (Or.inr (by simp [cnt]; omega))).cmul (-1)).add
          ((psi_old D h0 hn [2] n 1 le_rfl (Or.inr (by simp [cnt]; omega))).cmul (-2)))).cmul e)).congr fun x _ => ?_
      simp only [vel, dil, pds, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  refine exists_rate ((pf_vel sm i).sm e) ((hy 0).congr fun x _ => by ring) (hy 3) ((ho 0 (by norm_num)).congr fun x _ => by ring)
    (ho 3 le_rfl)

end

section
variable {D : Train} {E : FreeResponse} (Z : FlatInverse D E)

/-- The inlet stream without the age cutoff. -/
noncomputable def stm (nu : ℝ) (l : Fin 2) (x : Pt) : ℝ := Z.stream nu l (x.1, x.2.1)

theorem pd_age_free {FF : ℝ × ℝ → ℝ} (x : Pt) : pd 2 (fun y => FF (y.1, y.2.1)) x = 0 := by
  rw [pd]
  by_cases hd : DifferentiableAt ℝ (fun y : Pt => FF (y.1, y.2.1)) x
  · have h1 : HasDerivAt (fun t : ℝ => x + t • dir 2) (dir 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir 2)).const_add x
    have h2 : HasFDerivAt (fun y : Pt => FF (y.1, y.2.1)) (fderiv ℝ (fun y : Pt => FF (y.1, y.2.1)) x) (x + (0 : ℝ) • dir 2) := by
      simpa using hd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : ((fun y : Pt => FF (y.1, y.2.1)) ∘ fun t : ℝ => x + t • dir 2) = fun _ => FF (x.1, x.2.1) := by
      funext t; simp [dir]
    rw [h4] at h3
    exact h3.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- The inlet streams are in the class, at small viscosities. -/
theorem stm_ok : ∃ n1 > 0, ∀ nu, 0 < nu → nu < n1 → ∀ l, Dk (stm Z nu l) ∧ ∀ x : Pt, stm Z nu l (x.1 + cell nu, x.2) = stm Z nu l x := by
  obtain ⟨n1, a1, h1⟩ := Z.stream_smooth
  obtain ⟨n2, a2, h2⟩ := Z.stream_periodic
  obtain ⟨n3, a3, h3⟩ := Z.stream_decay_fixed
  refine ⟨min n1 (min n2 n3), by positivity, fun nu hn h l => ?_⟩
  simp only [lt_min_iff] at h
  refine ⟨⟨((h1 nu hn h.1 l).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn,
    fun x _ => pd_age_free x, fun w n => ?_⟩, fun x => h2 nu hn h.2.1 l (x.1, x.2.1)⟩
  obtain ⟨C, hC⟩ := h3 nu hn h.2.2 l w n
  refine ⟨C, fun x hx => ?_⟩
  have := hC x hx
  rwa [abs_mul, abs_pow] at this

/-- At young ages the inlet is the stream without cutoff. -/
theorem inlet_young {m nu : ℝ} (hm : 0 < m) (hn : 0 < nu) (l : Fin 2) {x : Pt} (hx : x.2.2 < Z.Sig m / (4 * nu)) :
    Z.inlet m nu l x = stm Z nu l x := by
  have hs := Z.Sig_pos m hm
  have h1 : Z.cut (nu / Z.Sig m * x.2.2) = 1 := by
    refine Z.cut_young _ ?_
    rw [lt_div_iff₀ (by positivity)] at hx
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
  simp only [FlatInverse.inlet, inletOf, stm, h1, one_mul]

theorem vel_congr_near {f g : Pt → ℝ} {x : Pt} (h : f =ᶠ[𝓝 x] g) (e : ℝ) (i : Fin 2) : vel e f i x = vel e g i x := by
  have h1 : ∀ j, pd j f x = pd j g x := fun j => by rw [pd, pd, h.fderiv_eq]
  fin_cases i <;> simp [vel, dil, h1, h.eq_of_nhds]

/-- **The chart velocities of the inlets at age zero.** -/
theorem inlet_rate {m : ℝ} (hm : 0 < m) : ∃ n1 > 0, ∀ nu, 0 < nu → nu < n1 → ∀ e, 0 ≤ e → e ≤ 1 → ∀ l i,
    RateC (vel e (Z.inlet m nu l) i) (vel e (stm Z nu l) i) := by
  obtain ⟨n1, a1, h1⟩ := stm_ok Z
  have key : ∀ (l i : Fin 2) (n : ℕ), ∃ n2 > 0, ∀ nu, 0 < nu → nu < n2 → ∀ e, 0 ≤ e → e ≤ 1 →
      Bd ages fun x => x.2.1 ^ n * vel e (Z.inlet m nu l) i x := fun l i n => by
    obtain ⟨C, N, n2, -, a2, -, h2⟩ := ((inlet_sp Z hm l).vel i).bound [] 0 n
    refine ⟨n2, a2, fun nu hn hn2 e he he1 => Bd.of_le (C := C * nu⁻¹ ^ N) fun x hx => ?_⟩
    simpa [pds] using h2 nu hn hn2 e he he1 x hx
  choose n2 a2 h2 using key
  refine ⟨min n1 (min (min (min (n2 0 0 0) (n2 0 1 0)) (min (n2 1 0 0) (n2 1 1 0)))
    (min (min (n2 0 0 3) (n2 0 1 3)) (min (n2 1 0 3) (n2 1 1 3)))), ?_, fun nu hn h e he he1 l i => ?_⟩
  · have := fun l i n => a2 l i n
    simp only [gt_iff_lt, lt_min_iff]
    exact ⟨a1, ⟨⟨this _ _ _, this _ _ _⟩, this _ _ _, this _ _ _⟩, ⟨this _ _ _, this _ _ _⟩, this _ _ _, this _ _ _⟩
  · simp only [lt_min_iff] at h
    have hd := ((h1 nu hn h.1 l).1).vel e i
    have hb : ∀ n : ℕ, Bd ages fun x => x.2.1 ^ n * vel e (stm Z nu l) i x := fun n => by
      obtain ⟨C, hC⟩ := hd.dec [] n
      refine Bd.of_le (C := C) fun x hx => ?_
      have := hC x hx
      rw [abs_mul, abs_pow]; exact this
    have hs := Z.Sig_pos m hm
    have h0 : nu < n2 l i 0 := by fin_cases l <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> tauto
    have h3 : nu < n2 l i 3 := by fin_cases l <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> tauto
    refine rate_of_eq (s0 := Z.Sig m / (4 * nu)) (by positivity) (fun x _ hx => ?_) ((h2 l i 0 nu hn h0 e he he1).congr fun x _ => by ring)
      (h2 l i 3 nu hn h3 e he he1) ((hb 0).congr fun x _ => by ring) (hb 3)
    refine vel_congr_near ?_ e i
    have ho : IsOpen {y : Pt | y.2.2 < Z.Sig m / (4 * nu)} := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy using inlet_young Z hm hn l hy

/-- The inlets are smooth and periodic. -/
theorem inlet_reg {m nu : ℝ} {l : Fin 2} (h : Dk (stm Z nu l) ∧ ∀ x : Pt, stm Z nu l (x.1 + cell nu, x.2) = stm Z nu l x) :
    Sm (Z.inlet m nu l) ∧ ∀ x ∈ ages, Z.inlet m nu l (x.1 + cell nu, x.2) = Z.inlet m nu l x := by
  refine ⟨(Z.cut_smooth.comp_contDiffOn (contDiffOn_const.mul sm_age)).mul h.1.sm, fun x _ => ?_⟩
  have := h.2 x
  simp only [stm] at this
  simp only [FlatInverse.inlet, inletOf, this]

/-- The size of the inlet velocities. -/
theorem inlet_size {m : ℝ} (hm : 0 < m) : ∃ n1 > 0, ∀ nu, 0 < nu → nu < n1 → ∀ e, 0 ≤ e → e ≤ 1 → ∀ l i,
    ∃ C : ℝ, ∀ x ∈ ages, √x.2.2 * |vel e (Z.inlet m nu l) i x| ≤ C := by
  have key : ∀ (l i : Fin 2), ∃ n2 > 0, ∀ nu, 0 < nu → nu < n2 → ∀ e, 0 ≤ e → e ≤ 1 →
      ∃ C : ℝ, ∀ x ∈ ages, √x.2.2 * |vel e (Z.inlet m nu l) i x| ≤ C := fun l i => by
    obtain ⟨C, N, n2, -, a2, -, h2⟩ := ((inlet_sp Z hm l).vel i).bound [] 1 0
    refine ⟨n2, a2, fun nu hn hn2 e he he1 => ⟨C * nu⁻¹ ^ N, fun x hx => ?_⟩⟩
    have hs : 0 < x.2.2 := hx
    have h3 := h2 nu hn hn2 e he he1 x hx
    simp only [pds, pow_one, pow_zero, one_mul] at h3
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + x.2.2)] at h3
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h3
    nlinarith [Real.sq_sqrt hs.le, sq_nonneg (√x.2.2 - 1), Real.sqrt_nonneg x.2.2]
  choose n2 a2 h2 using key
  refine ⟨min (min (n2 0 0) (n2 0 1)) (min (n2 1 0) (n2 1 1)), ?_, fun nu hn h e he he1 l i => ?_⟩
  · simp only [gt_iff_lt, lt_min_iff]
    exact ⟨⟨a2 _ _, a2 _ _⟩, a2 _ _, a2 _ _⟩
  · simp only [lt_min_iff] at h
    refine h2 l i nu hn ?_ e he he1
    fin_cases l <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> tauto

/-- The velocity of a stream without age has no age. -/
theorem vel_noage {ph : Pt → ℝ} (h : ∀ (x : Pt) (s : ℝ), ph (x.1, x.2.1, s) = ph x) (e : ℝ) (i : Fin 2) (x : Pt) (s : ℝ) :
    vel e ph i (x.1, x.2.1, s) = vel e ph i x := by
  have h1 : ph = fun y => (fun z : ℝ × ℝ => ph (z.1, z.2, 0)) (y.1, y.2.1) := by
    funext y; exact (h y 0).symm
  have h2 : ∀ j, pd j ph (x.1, x.2.1, s) = pd j ph x := fun j => by
    have e1 : ((x.1, x.2.1, s) : Pt) = x + (s - x.2.2) • dir 2 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [dir]
    have e2 : (fun y : Pt => ph (y + (s - x.2.2) • dir 2)) = ph := by
      funext y
      have : y + (s - x.2.2) • dir 2 = ((y.1, y.2.1, y.2.2 + (s - x.2.2)) : Pt) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [dir]
      rw [this]; exact h y _
    rw [pd, pd, e1, ← fderiv_comp_add_right, e2]
  have h3 : ∀ y, pd 2 ph y = 0 := fun y => by
    rw [h1]; exact pd_age_free (FF := fun z : ℝ × ℝ => ph (z.1, z.2, 0)) y
  fin_cases i
  · simp [vel, h2]
  · simp [vel, dil, h2, h3, h x s]

theorem vel_per_all {ph : Pt → ℝ} {c : ℝ} (h : ∀ x : Pt, ph (x.1 + c, x.2) = ph x) (e : ℝ) (i : Fin 2) (x : Pt) :
    vel e ph i (x.1 + c, x.2) = vel e ph i x := by
  have h2 := fun j => pd_shift h j x
  fin_cases i <;> simp [vel, dil, h2, h x]

end

end NoFeller.Ray.Dat
