-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RawSobolev.PhysClass
public import NoFeller.RawSobolev.Interp
public import NoFeller.RawSobolev.Train
public import NoFeller.RawSobolev.Identity
public import NoFeller.RawSobolev.Major

@[expose] public section

/-!
# Decay of the residual with all its derivatives

Inside the cylinder `ρ ≤ 1/ε` the raw field and its derivatives decay faster than every power of
`y₃`, by interpolation. Outside, the chart bounds of the source are used.
-/

namespace NoFeller.RawSob

open Set Filter
open scoped ContDiff Topology

variable {D : Train} {Y : TrainPressure D} {ν ε : ℝ}

/-! ### Decay of the raw field -/

/-- The product of `|η|^m` with a slowly growing function, in the physical variables. -/
theorem slow_phys (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 1 ≤ m) {f : Pt → ℝ} (hf : Slow m f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ off, sg ε x * |f (ch ε x)| * |x.2 2| ^ m ≤ C * (1 + cylRad x.2) ^ m := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, abs_nonneg _, fun x hx => ?_⟩
  have h1 := hC _ (ch_mem hε hx)
  have hs := sg_pos hε hx
  have hr := cylRad_pos hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
  have e : ((n.succ : ℕ) - 1 : ℝ) / 2 = (n : ℝ) / 2 := by push_cast; ring
  rw [e, ch_age] at h1
  have hη : |(ch ε x).2.1| = |x.2 2| * sg ε x := by rw [ch_eta, abs_mul, abs_of_pos hs]
  rw [hη, mul_pow] at h1
  -- the age factor
  have h2 : (1 + sg ε x ^ 2) ^ ((n : ℝ) / 2) ≤ (sg ε x * (1 + cylRad x.2)) ^ n := by
    have h3 : 1 + sg ε x ^ 2 ≤ (sg ε x * (1 + cylRad x.2)) ^ 2 := by
      have h4 : 1 ≤ sg ε x * cylRad x.2 := by
        rw [sg, mul_inv]
        field_simp
        exact hε1
      nlinarith
    calc _ ≤ ((sg ε x * (1 + cylRad x.2)) ^ 2) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        congr 1; push_cast; ring
  have h5 : |x.2 2| ^ n.succ * sg ε x ^ n.succ * |f (ch ε x)|
      ≤ |C| * (sg ε x * (1 + cylRad x.2)) ^ n :=
    h1.trans (mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg _))
  have hsn : 0 < sg ε x ^ n := pow_pos hs n
  have h6 : sg ε x ^ n * (sg ε x * |f (ch ε x)| * |x.2 2| ^ n.succ)
      ≤ sg ε x ^ n * (|C| * (1 + cylRad x.2) ^ n) := by
    calc _ = |x.2 2| ^ n.succ * sg ε x ^ n.succ * |f (ch ε x)| := by rw [pow_succ (sg ε x)]; ring
      _ ≤ _ := h5
      _ = _ := by rw [mul_pow]; ring
  refine (le_of_mul_le_mul_left h6 hsn).trans ?_
  gcongr
  · linarith
  · exact Nat.le_succ n

theorem raw_cart (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (i : Fin 3) : EqOn (cart ε (vel ε (D.ψ ν)) i) (fun x => W.raw ν ε x.1 x.2 i) off := by
  intro x hx
  have hp : PerA (cell ν) (D.ψ ν) := D.ψ_periodic ν hν (hνR.trans_le W.νR_le)
  simp only
  rw [W.raw_eq ν ε hν hνR hε hε2 x.1 x.2 hx, lift_cart hν hε (fun j => hp.vel ε j) i hx]

theorem res_cart (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (i : Fin 3) :
    EqOn (cart ε (rawSource ν ε (D.ψ ν) (Y.p ν)) i) (fun x => W.res ν ε x.1 x.2 i) off := by
  intro x hx
  have hp : PerA (cell ν) (D.ψ ν) := D.ψ_periodic ν hν (hνR.trans_le W.νR_le)
  have hp' : PerA (cell ν) (Y.p ν) := Y.periodic ν hν (hνR.trans_le W.νR_le)
  simp only
  rw [W.res_eq ν ε hν hνR hε hε2 x.1 x.2 hx,
    lift_cart hν hε (fun j => PerA.rawSource ν ε hp hp' j) i hx]

theorem continuous_rat : Continuous rat := by
  unfold rat
  refine Continuous.div (by have := continuous_cylRad; fun_prop) (by fun_prop) fun x => ?_
  have := abs_nonneg (x.2 2)
  positivity

/-- The points off the axis are dense. -/
theorem dense_off : Dense off := by
  intro x
  by_cases hx : x ∈ off
  · exact subset_closure hx
  · have h0 : x.2 0 ^ 2 + x.2 1 ^ 2 = 0 := by
      have : cylRad x.2 = 0 := not_not.1 hx
      rw [← cylRad_sq, this]; norm_num
    have h0' : x.2 0 = 0 := by nlinarith [sq_nonneg (x.2 0), sq_nonneg (x.2 1)]
    have ht : Tendsto (fun t : ℝ => x + t • ey 0) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + t • ey 0) (𝓝 0) (𝓝 (x + (0 : ℝ) • ey 0)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    refine cylRad_ne_of_coord (Or.inl ?_)
    simp [ey, h0', ht0.ne']

theorem raw_decay_zero (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (i : Fin 3) (N : ℕ) :
    ∃ C : ℝ, ∀ x : TY, |W.raw ν ε x.1 x.2 i| ≤ C * rat x ^ N := by
  have hU := W.raw_smooth ν ε hν hνR hε hε2
  have hνT := hνR.trans_le W.νR_le
  obtain ⟨M, hM⟩ := dds_bounded hU (fun k => by
    obtain ⟨C, hC⟩ := W.raw_bounded_fixed ν hν hνR k
    exact ⟨C, hC ε hε hε2⟩) i []
  simp only [dds] at hM
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨M, fun x => by simpa using hM x⟩
  obtain ⟨C₀, h00, h0⟩ := slow_phys hε (by linarith) hN (slow_vel D hν hνT ε N 0)
  obtain ⟨C₁, h10, h1⟩ := slow_phys hε (by linarith) hN (slow_vel D hν hνT ε N 1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨2 ^ N * (M + (C₀ + C₁)), fun x => ?_⟩
  have hcl : IsClosed {x : TY | |W.raw ν ε x.1 x.2 i| ≤ 2 ^ N * (M + (C₀ + C₁)) * rat x ^ N} := by
    refine isClosed_le ?_ (continuous_const.mul (continuous_rat.pow N))
    have : Continuous fun x : TY => W.raw ν ε x.1 x.2 := hU.continuous
    exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp this).abs
  refine closure_minimal (s := off) (fun x hx => ?_) hcl (dense_off x)
  have hs := sg_pos hε hx
  have a := cylRad_nonneg x.2
  have b := abs_nonneg (x.2 2)
  have e1 : |W.raw ν ε x.1 x.2 i| ≤ sg ε x * |vel ε (D.ψ ν) 0 (ch ε x)|
      + sg ε x * |vel ε (D.ψ ν) 1 (ch ε x)| := by
    have := raw_cart W hν hνR hε hε2 i hx
    simp only at this
    rw [← this, cart, abs_mul, abs_of_pos hs, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hs.le
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_un_le hx i)
    · rw [abs_mul]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
      split_ifs <;> simp
  have e2 : |W.raw ν ε x.1 x.2 i| * |x.2 2| ^ N ≤ (C₀ + C₁) * (1 + cylRad x.2) ^ N := by
    calc _ ≤ (sg ε x * |vel ε (D.ψ ν) 0 (ch ε x)| + sg ε x * |vel ε (D.ψ ν) 1 (ch ε x)|)
          * |x.2 2| ^ N := by gcongr
      _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add (h0 x hx) (h1 x hx)
  have e3 : (1 : ℝ) ≤ (1 + cylRad x.2) ^ N := one_le_pow₀ (by linarith)
  have e4 : (1 + |x.2 2|) ^ N ≤ 2 ^ N * (1 + |x.2 2| ^ N) := by
    simpa using add_pow_le' zero_le_one b N
  have hp : 0 < (1 + |x.2 2|) ^ N := by positivity
  show _ ≤ _
  rw [rat, div_pow, ← mul_div_assoc, le_div_iff₀ hp]
  have hMx : |W.raw ν ε x.1 x.2 i| ≤ M := hM x
  calc _ ≤ |W.raw ν ε x.1 x.2 i| * (2 ^ N * (1 + |x.2 2| ^ N)) := by gcongr
    _ = 2 ^ N * (|W.raw ν ε x.1 x.2 i| * 1 + |W.raw ν ε x.1 x.2 i| * |x.2 2| ^ N) := by ring
    _ ≤ 2 ^ N * (M * (1 + cylRad x.2) ^ N + (C₀ + C₁) * (1 + cylRad x.2) ^ N) := by gcongr
    _ = _ := by ring

/-! ### The class inside the cylinder -/

/-- The points off the axis with `ρ ≤ 1/ε`. -/
def cyl (ε : ℝ) : Set TY := {x | x ∈ off ∧ ε * cylRad x.2 ≤ 1}

/-- The weight inside the cylinder. -/
noncomputable def wtN (x : TY) : ℝ := 1 + |x.2 2|

theorem isWt_near (ε : ℝ) : IsWt off (cyl ε) wtN :=
  ⟨isOpen_off, fun _ hx => hx.1, fun x _ => by simp [wtN]⟩

/-- Rapid decay inside the cylinder. -/
abbrev NC (ε : ℝ) (F : TY → ℝ) : Prop := DC off (cyl ε) ey wtN F

theorem nc_raw (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (i : Fin 3) : NC ε fun x => W.raw ν ε x.1 x.2 i := by
  have hU := W.raw_smooth ν ε hν hνR hε hε2
  have hs : ContDiff ℝ ∞ fun x : TY => W.raw ν ε x.1 x.2 i :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp hU
  refine DC.of_dds isOpen_off hs.contDiffOn fun w N => ?_
  obtain ⟨C, hC⟩ := interp_decay hs (fun w => dds_bounded hU (fun k => by
    obtain ⟨C, hC⟩ := W.raw_bounded_fixed ν hν hνR k
    exact ⟨C, hC ε hε hε2⟩) i w) (raw_decay_zero W hν hνR hε hε2 i) w N
  refine ⟨|C| * (1 + 1 / ε) ^ N, fun x hx => ?_⟩
  have hw : 0 < wtN x := by have := abs_nonneg (x.2 2); simp only [wtN]; linarith
  have hr : cylRad x.2 ≤ 1 / ε := by rw [le_div_iff₀ hε, mul_comm]; exact hx.2
  have h0 := cylRad_nonneg x.2
  calc _ ≤ wtN x ^ N * (|C| * rat x ^ N) := by
        gcongr
        exact (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (pow_nonneg (rat_pos x).le N))
    _ = |C| * (1 + cylRad x.2) ^ N := by
        have : rat x = (1 + cylRad x.2) / wtN x := rfl
        rw [this, div_pow]; field_simp
    _ ≤ _ := by gcongr

theorem PC.near (hε : 0 < ε) {F : TY → ℝ} (hF : PC ε ages F) : NC ε F := by
  refine DC.mono_set hF (fun x hx => ⟨hx.1, ch_mem hε hx.1⟩) (fun x _ => ?_) fun x hx => ?_
  · have := abs_nonneg (x.2 2); simp only [wtN]; linarith
  · have hr := cylRad_pos hx.1
    have h1 : 1 ≤ sg ε x := (one_le_inv₀ (mul_pos hε hr)).2 hx.2
    have h2 : 0 < (ch ε x).2.2 := ch_mem hε hx.1
    rw [wtP, wtC, ch_eta, abs_mul, abs_of_pos (sg_pos hε hx.1), wtN]
    have := le_mul_of_one_le_right (abs_nonneg (x.2 2)) h1
    linarith

theorem tc_coord (hε : 0 < ε) (j : Fin 3) : TC off (cyl ε) ey wtN fun x => x.2 j := by
  have w := isWt_near ε
  have hs : ContDiffOn ℝ ∞ (fun x : TY => x.2 j) off := (contDiff_coord j).contDiffOn
  have hb : Tmp (cyl ε) wtN fun x : TY => x.2 j := by
    refine ⟨1, 1 + 1 / ε, by positivity, fun x hx => ?_⟩
    have hr : cylRad x.2 ≤ 1 / ε := by rw [le_div_iff₀ hε, mul_comm]; exact hx.2
    have h1 : 1 ≤ wtN x := w.one_le x hx
    have h2 : 0 < 1 / ε := by positivity
    obtain ⟨a0, a1⟩ := abs_coord_le_cylRad x.2
    rw [pow_one]
    fin_cases j
    · simp only [Fin.zero_eta]; nlinarith
    · simp only [Fin.mk_one]; nlinarith
    · have : |x.2 2| ≤ wtN x := by simp [wtN]
      simp only [Fin.reduceFinMk]; nlinarith
  rintro (_ | k)
  · exact ⟨hs, hb⟩
  · refine ⟨hs, hb, fun i => ?_⟩
    have : dd (ey i) (fun x : TY => x.2 j) = fun _ => if j = i then 1 else 0 :=
      funext fun x => dd_coord j i x
    rw [this]; exact tc_const w _ k

theorem DC.sum3 {O B : Set TY} {θ : TY → ℝ} (h : IsWt O B θ) {F : Fin 3 → TY → ℝ}
    (hF : ∀ j, DC O B ey θ (F j)) : DC O B ey θ fun x => ∑ j, F j x := by
  simp only [Fin.sum_univ_three]
  exact ((hF 0).add h (hF 1)).add h (hF 2)

theorem PC.cart (hε : 0 < ε) {A : Set Pt} (hA : A ⊆ ages) {b : Fin 2 → Pt → ℝ}
    (hb : ∀ i, CC A (b i)) (i : Fin 3) : PC ε A (cart ε b i) := by
  have w := isWt_phys hε A
  exact (tc_sg hε A).mul_dc w (((tc_un hε A i).mul_dc w ((hb 0).lift hε hA)).add w
    (((hb 1).lift hε hA).const_mul w _))

/-- Inside the cylinder the residual decays rapidly in `y₃` with all its derivatives. -/
theorem nc_res (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (i : Fin 3) : NC ε fun x => W.res ν ε x.1 x.2 i := by
  have w := isWt_near ε
  have hνT := hνR.trans_le W.νR_le
  have sψ : Sm (D.ψ ν) := D.ψ_smooth ν hν hνT
  have sp : Sm (Y.p ν) := Y.smooth ν hν hνT
  have hb : ∀ i, Sm (vel ε (D.ψ ν) i) := fun i => by
    fin_cases i
    · exact (sψ.pd 1).neg
    · exact (sψ.pd 0).add (contDiffOn_const.mul (sψ.sub sψ.dil))
  have hU : ∀ j, NC ε (cart ε (vel ε (D.ψ ν)) j) := fun j =>
    (nc_raw W hν hνR hε hε2 j).congr w (raw_cart W hν hνR hε hε2 j).symm
  -- the time derivative
  have hT : NC ε (dd et (cart ε (vel ε (D.ψ ν)) i)) := by
    have h1 : ∀ l, CC ages (pd 0 (vel ε (D.ψ ν) l)) := fun l => by
      refine ((cc_stream_q D hν hνT).vel subset_rfl ε l).congr (isWt_chart subset_rfl)
        fun x hx => ?_
      fin_cases l
      · have e : ∀ y ∈ ages, vel ε (D.ψ ν) 0 y = -1 * pd 1 (D.ψ ν) y := fun y _ => by
          simp [vel]
        simp only [Fin.zero_eta]
        rw [pd_congr e 0 x hx, pd_const_mul (sψ.pd 1) _ 0 hx, pd_comm sψ 0 1 hx]
        simp [vel]
      · have e : ∀ y ∈ ages, vel ε (D.ψ ν) 1 y
            = pd 0 (D.ψ ν) y + ε * (D.ψ ν y + -1 * dil (D.ψ ν) y) := fun y _ => by
          simp only [vel, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        have s1 : Sm fun y => D.ψ ν y + -1 * dil (D.ψ ν) y :=
          sψ.add (contDiffOn_const.mul sψ.dil)
        simp only [Fin.mk_one]
        rw [pd_congr e 0 x hx, pd_add (sψ.pd 0) (contDiffOn_const.mul s1) 0 hx,
          pd_const_mul s1 _ 0 hx, pd_add sψ (contDiffOn_const.mul sψ.dil) 0 hx,
          pd_const_mul sψ.dil _ 0 hx, dil_pd_zero sψ hx]
        simp only [vel, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    exact (((PC.cart hε subset_rfl h1 i).near hε).const_mul w (2 * ε)⁻¹).congr w
      fun x hx => (dd_cart_time hε hb i hx).symm
  -- the pressure
  have hP : NC ε (dd (ey i) fun x => sg ε x ^ 2 * Y.p ν (ch ε x)) := by
    have wp := isWt_phys hε ages
    have h1 : PC ε ages fun x => sg ε x ^ 2 * Y.p ν (ch ε x) :=
      (((tc_sg hε ages).mul wp (tc_sg hε ages)).mul_dc wp
        ((cc_press Y hν hνT).lift hε subset_rfl)).congr wp fun x _ => by ring
    exact PC.near hε (h1.dd i)
  have h1 := (DC.sum3 w fun j => (tc_coord hε j).mul_dc w ((hU i).dd j)).const_mul w (1 / 2)
  have h2 := (hU i).const_mul w (1 / 2)
  have h3 := (DC.sum3 w fun j => ((hU i).dd j).dd j).const_mul w ν
  have h4 := DC.sum3 w fun j => (hU j).mul w ((hU i).dd j)
  refine (((((hT.sub w h1).sub w h2).sub w h3).add w h4).add w hP).congr w fun x hx => ?_
  have e := residual_cart hε ν sψ sp i hx
  have e' := res_cart W hν hνR hε hε2 i hx
  simp only at e' ⊢
  rw [← e', e]; ring

/-- Outside the cylinder the residual is `σ³` times a function that decays rapidly in the chart. -/
theorem far_res (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (i : Fin 3) : ∃ G, PC ε young G ∧
      EqOn (fun x => sg ε x ^ 3 * G x) (fun x => W.res ν ε x.1 x.2 i) off := by
  have wp := isWt_phys hε young
  have hνT := hνR.trans_le W.νR_le
  have hc := CC.rawCore young_sub ν ε (cc_stream D hν hνT)
    ((cc_press Y hν hνT).sub_set young_sub subset_rfl)
  refine ⟨fun x => un i x * rawCore ν ε (D.ψ ν) (Y.p ν) 0 (ch ε x)
      + (if i = 2 then 1 else 0) * rawCore ν ε (D.ψ ν) (Y.p ν) 1 (ch ε x),
    ((tc_un hε young i).mul_dc wp ((hc 0).lift hε young_sub)).add wp
      (((hc 1).lift hε young_sub).const_mul wp _), fun x hx => ?_⟩
  have e' := res_cart W hν hνR hε hε2 i hx
  simp only at e' ⊢
  rw [← e', cart, rawSource_eq, rawSource_eq, ch_age]; ring

/-! ### The majorant -/

theorem maj_eq (y : E3) : maj y = (1 + |y 0|)⁻¹ * (1 + |y 1|)⁻¹ * (1 + |y 2|)⁻¹ := by
  simp only [maj, Fin.prod_univ_three, Real.rpow_neg_one, Real.norm_eq_abs]

theorem maj_ge (y : E3) : ((1 + cylRad y) ^ 2 * (1 + |y 2|))⁻¹ ≤ maj y := by
  obtain ⟨a0, a1⟩ := abs_coord_le_cylRad y
  have b0 := abs_nonneg (y 0)
  have b1 := abs_nonneg (y 1)
  have b2 := abs_nonneg (y 2)
  have b3 : 0 ≤ 1 + cylRad y := by linarith [cylRad_nonneg y]
  rw [maj_eq, ← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  rw [sq]
  gcongr

/-- Every derivative of the residual is below a multiple of the majorant off the axis. -/
theorem res_le_maj (W : RawLift D Y) (hν : 0 < ν) (hνR : ν < W.νR) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (i : Fin 3) (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ off, |dds ey w (fun x => W.res ν ε x.1 x.2 i) x| ≤ C * maj x.2 := by
  obtain ⟨C₁, h1⟩ := ((nc_res W hν hνR hε hε2 i).dds w 0).2 1
  obtain ⟨G, hG, hGe⟩ := far_res W hν hνR hε hε2 i
  obtain ⟨H, hH, hHe⟩ := dds_cube hε hG w
  obtain ⟨C₂, h2⟩ := (hH 0).2 1
  refine ⟨|C₁| * (1 + 1 / ε) ^ 2 + |C₂| * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have hr := cylRad_pos hx
  have hs := sg_pos hε hx
  have b2 := abs_nonneg (x.2 2)
  have hm := maj_ge x.2
  have hm0 := maj_nonneg x.2
  have hA : ∀ K L : ℝ, 0 ≤ K → 0 ≤ L → ∀ v : ℝ, v ≤ K * L ^ 2 * ((1 + cylRad x.2) ^ 2
      * (1 + |x.2 2|))⁻¹ → v ≤ K * L ^ 2 * maj x.2 := fun K L hK hL v hv =>
    hv.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [add_mul]
  by_cases hc : ε * cylRad x.2 ≤ 1
  · have h := h1 x ⟨hx, hc⟩
    rw [pow_one, wtN] at h
    have hrr : 1 + cylRad x.2 ≤ 1 + 1 / ε := by
      have : cylRad x.2 ≤ 1 / ε := by rw [le_div_iff₀ hε, mul_comm]; exact hc
      linarith
    refine le_add_of_le_of_nonneg (hA _ _ (abs_nonneg _) (by positivity) _ ?_) (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = ((1 + |x.2 2|) * |dds ey w (fun x => W.res ν ε x.1 x.2 i) x|)
          * (1 + cylRad x.2) ^ 2 := by ring
      _ ≤ |C₁| * (1 + 1 / ε) ^ 2 := by
        gcongr
        exact h.trans (le_abs_self _)
  · have hc' := not_le.1 hc
    have hs1 : sg ε x ≤ 1 := inv_le_one_of_one_le₀ hc'.le
    have hy : ch ε x ∈ young := ⟨ch_mem hε hx, by rw [ch_age]; exact pow_le_one₀ hs.le hs1⟩
    have h := h2 x ⟨hx, hy⟩
    have e : dds ey w (fun x => W.res ν ε x.1 x.2 i) x = sg ε x ^ 3 * H x := by
      rw [← hHe x hx]; exact (dds_congr isOpen_off hGe w hx).symm
    have hw : sg ε x * (1 + |x.2 2|) ≤ wtP ε x := by
      rw [wtP, wtC, ch_eta, abs_mul, abs_of_pos hs]
      have : 0 < (ch ε x).2.2 := ch_mem hε hx
      nlinarith
    have hh : sg ε x * (1 + |x.2 2|) * |H x| ≤ |C₂| := by
      refine le_trans ?_ (h.trans (le_abs_self _))
      rw [pow_one]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    have h1r : 1 ≤ cylRad x.2 := by nlinarith
    have hsr : sg ε x * (1 + cylRad x.2) ≤ 2 / ε := by
      rw [sg, mul_inv, mul_assoc, div_eq_mul_inv, mul_comm 2 ε⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hε).le
      rw [inv_mul_le_iff₀ hr]; linarith
    refine le_add_of_nonneg_of_le (by positivity) (hA _ _ (abs_nonneg _) (by positivity) _ ?_)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), e, abs_mul, abs_of_pos (pow_pos hs 3)]
    calc _ = (sg ε x * (1 + |x.2 2|) * |H x|) * (sg ε x * (1 + cylRad x.2)) ^ 2 := by ring
      _ ≤ _ := by gcongr

end NoFeller.RawSob
