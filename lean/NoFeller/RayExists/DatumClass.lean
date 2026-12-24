-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.InletLift

@[expose] public section

/-!
# A class of homogeneous functions that is closed under derivatives

`Dk F` says that the chart function `F` does not depend on the age and that all its derivatives decay
faster than every power of `η`. `HC e a G` says that `G` is a sum of products of the components of the
radial unit vector with functions `ρ^{-(a+1)} F(q, η)`. Each Cartesian derivative raises `a` by one.
-/

namespace NoFeller.Ray.Dat

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- A chart function without age, with rapidly decaying derivatives. -/
structure Dk (FF : Pt → ℝ) : Prop where
  sm : Sm FF
  age : ∀ x ∈ ages, pd 2 FF x = 0
  dec : ∀ (w : List (Fin 3)) (n : ℕ), ∃ C : ℝ, ∀ x ∈ ages, |x.2.1| ^ n * |pds w FF x| ≤ C

variable {FF GG : Pt → ℝ}

theorem Dk.congr (h : Dk FF) (hG : ∀ x ∈ ages, FF x = GG x) : Dk GG := by
  refine ⟨h.sm.congr fun x hx => (hG x hx).symm, fun x hx => ?_, fun w n => ?_⟩
  · rw [← pd_congr hG 2 x hx]; exact h.age x hx
  · obtain ⟨C, hC⟩ := h.dec w n
    exact ⟨C, fun x hx => by rw [← pds_congr hG w x hx]; exact hC x hx⟩

theorem pd_zero_ages (h : ∀ x ∈ ages, FF x = 0) (i : Fin 3) : ∀ x ∈ ages, pd i FF x = 0 := by
  intro x hx
  rw [pd_congr (g := fun _ => 0) h i x hx, pd]; simp

theorem Dk.pd (h : Dk FF) (i : Fin 3) : Dk (pd i FF) := by
  refine ⟨h.sm.pd i, fun x hx => ?_, fun w n => ?_⟩
  · rw [pd_comm h.sm 2 i hx]; exact pd_zero_ages h.age i x hx
  · obtain ⟨C, hC⟩ := h.dec (w ++ [i]) n
    refine ⟨C, fun x hx => ?_⟩
    have := hC x hx
    rwa [pds_append] at this

theorem Dk.add (h : Dk FF) (hG : Dk GG) : Dk fun x => FF x + GG x := by
  refine ⟨h.sm.add hG.sm, fun x hx => ?_, fun w n => ?_⟩
  · rw [pd_add h.sm hG.sm 2 hx, h.age x hx, hG.age x hx, add_zero]
  · obtain ⟨C, hC⟩ := h.dec w n
    obtain ⟨C', hC'⟩ := hG.dec w n
    refine ⟨C + C', fun x hx => ?_⟩
    rw [pds_add h.sm hG.sm w x hx]
    calc _ ≤ |x.2.1| ^ n * (|pds w FF x| + |pds w GG x|) := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hC x hx) (hC' x hx)

theorem Dk.cmul (h : Dk FF) (a : ℝ) : Dk fun x => a * FF x := by
  refine ⟨contDiffOn_const.mul h.sm, fun x hx => ?_, fun w n => ?_⟩
  · rw [pd_const_mul h.sm a 2 hx, h.age x hx, mul_zero]
  · obtain ⟨C, hC⟩ := h.dec w n
    refine ⟨|a| * C, fun x hx => ?_⟩
    rw [pds_const_mul h.sm a w x hx, abs_mul]
    calc _ = |a| * (|x.2.1| ^ n * |pds w FF x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg a)

theorem Dk.eta_dec (w : List (Fin 3)) : ∀ {FF : Pt → ℝ}, Dk FF → ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ ages,
    |x.2.1| ^ n * |pds w (fun x => x.2.1 * FF x) x| ≤ C := by
  induction w using List.reverseRecOn with
  | nil =>
    intro FF h n
    obtain ⟨C, hC⟩ := h.dec [] (n + 1)
    refine ⟨C, fun x hx => ?_⟩
    have := hC x hx
    simp only [pds] at this ⊢
    rw [abs_mul]
    calc _ = |x.2.1| ^ (n + 1) * |FF x| := by ring
      _ ≤ _ := this
  | append_singleton w i ih =>
    intro FF h n
    obtain ⟨C, hC⟩ := ih (h.pd i) n
    obtain ⟨C', hC'⟩ := (h.cmul (if i = 1 then 1 else 0)).dec w n
    refine ⟨C' + C, fun x hx => ?_⟩
    have e : ∀ y ∈ ages, NoFeller.pd i (fun x => x.2.1 * FF x) y
        = (if i = 1 then 1 else 0) * FF y + y.2.1 * NoFeller.pd i FF y := fun y hy => by
      rw [pd_mul sm_eta h.sm i hy, pd_eta]
    rw [pds_append]
    simp only [pds]
    rw [pds_congr e w x hx, pds_add (contDiffOn_const.mul h.sm) (sm_eta.mul (h.sm.pd i)) w x hx]
    calc _ ≤ |x.2.1| ^ n * (|pds w (fun y => (if i = 1 then 1 else 0) * FF y) x| + |pds w (fun y => y.2.1 * NoFeller.pd i FF y) x|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hC' x hx) (hC x hx)

theorem Dk.eta (h : Dk FF) : Dk fun x => x.2.1 * FF x := by
  refine ⟨sm_eta.mul h.sm, fun x hx => ?_, fun w n => Dk.eta_dec w h n⟩
  rw [pd_mul sm_eta h.sm 2 hx, h.age x hx, pd_eta]; simp

/-- The velocity of a stream without age. -/
theorem Dk.vel (h : Dk FF) (e : ℝ) (i : Fin 2) : Dk (vel e FF i) := by
  fin_cases i
  · exact ((h.pd 1).cmul (-1)).congr fun x _ => by simp [NoFeller.vel]
  · refine ((h.pd 0).add ((h.add ((h.pd 1).eta.cmul (-1))).cmul e)).congr fun x hx => ?_
    simp only [NoFeller.vel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, dil, h.age x hx]
    ring

/-! ### Homogeneous functions -/

/-- Sums of products of components of the radial unit vector with `ρ^{-(a+1)} F(q, η)`. -/
inductive HC (e : ℝ) : ℕ → (ℝ × E3 → ℝ) → Prop
  | base (a : ℕ) (FF : Pt → ℝ) : Dk FF → HC e a fun p => (cylRad p.2)⁻¹ ^ (a + 1) * pul e FF p
  | rad (a : ℕ) (k : Fin 2) (GG : ℝ × E3 → ℝ) : HC e a GG → HC e a fun p => er (hz k) p * GG p
  | add (a : ℕ) (GG HH : ℝ × E3 → ℝ) : HC e a GG → HC e a HH → HC e a fun p => GG p + HH p

variable {e : ℝ} {a : ℕ} {G1 G2 : ℝ × E3 → ℝ}

theorem HC.of_eq (h : HC e a G1) (hG : ∀ p, G1 p = G2 p) : HC e a G2 := by
  rwa [show G2 = G1 from funext fun p => (hG p).symm]

theorem HC.inv (h : HC e a G1) : HC e (a + 1) fun p => (cylRad p.2)⁻¹ * G1 p := by
  induction h with
  | base FF h => exact (HC.base (a + 1) FF h).of_eq fun p => by ring
  | rad k GG _ ih => exact (HC.rad (a + 1) k _ ih).of_eq fun p => by ring
  | add GG HH _ _ ih ih' => exact (HC.add (a + 1) _ _ ih ih').of_eq fun p => by ring

theorem HC.cmul (h : HC e a G1) (c : ℝ) : HC e a fun p => c * G1 p := by
  induction h with
  | base FF h => exact (HC.base a _ (h.cmul c)).of_eq fun p => by simp only [pul]; ring
  | rad k GG _ ih => exact (HC.rad a k _ ih).of_eq fun p => by ring
  | add GG HH _ _ ih ih' => exact (HC.add a _ _ ih ih').of_eq fun p => by ring

/-- On the axis the functions of the class are zero. -/
theorem HC.axis (h : HC e a G1) {p : ℝ × E3} (hp : p ∉ OffAx) : G1 p = 0 := by
  have h0 : cylRad p.2 = 0 := not_not.1 hp
  induction h with
  | base FF h => simp [h0]
  | rad k GG _ ih => simp only [ih, mul_zero]
  | add GG HH _ _ ih ih' => simp only [ih, ih', add_zero]

theorem contDiffAt_inv_cyl {p : ℝ × E3} (hp : p ∈ OffAx) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E3 => (cylRad p.2)⁻¹ ^ n) p :=
  (((contDiffAt_cylRad hp).comp p contDiffAt_snd).inv hp).pow n

theorem HC.smooth (he : 0 < e) (h : HC e a G1) {p : ℝ × E3} (hp : p ∈ OffAx) : ContDiffAt ℝ ∞ G1 p := by
  induction h with
  | base FF h => exact (contDiffAt_inv_cyl hp _).mul (contDiffAt_pul he h.sm hp)
  | rad k GG _ ih => exact (contDiffAt_er _ hp).mul ih
  | add GG HH _ _ ih ih' => exact ih.add ih'

theorem dX_inv_cyl {p : ℝ × E3} (hp : p ∈ OffAx) (n : ℕ) (k : Fin 2) :
    dX (hz k) (fun p : ℝ × E3 => (cylRad p.2)⁻¹ ^ (n + 1)) p = -(n + 1 : ℝ) * (er (hz k) p * (cylRad p.2)⁻¹ ^ (n + 2)) := by
  have h0 := cylRad_pos hp
  refine dX_of_line ((contDiffAt_inv_cyl hp _).differentiableAt (by simp)) ?_
  have e0 : cylRad (p.2 + (0 : ℝ) • ue (hz k)) = cylRad p.2 := by simp
  have h1 := ((line_cyl hp k).inv (by rw [e0]; exact h0.ne')).pow (n + 1)
  refine h1.congr_deriv ?_
  simp only [Pi.inv_apply, e0, er, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem dX_inv_cyl_ax {p : ℝ × E3} (hp : p ∈ OffAx) (n : ℕ) :
    dX 2 (fun p : ℝ × E3 => (cylRad p.2)⁻¹ ^ n) p = 0 := by
  refine dX_of_line ((contDiffAt_inv_cyl hp _).differentiableAt (by simp)) ?_
  simp only [line_cyl_ax]
  exact hasDerivAt_const _ _

theorem fin3_cases (k : Fin 3) : (∃ j : Fin 2, k = hz j) ∨ k = 2 := by
  fin_cases k
  exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr rfl]

/-- **The class is closed under Cartesian derivatives.** -/
theorem HC.deriv (he : 0 < e) (h : HC e a G1) (k : Fin 3) :
    ∃ G2, HC e (a + 1) G2 ∧ ∀ p ∈ OffAx, dX k G1 p = G2 p := by
  induction h with
  | base FF h =>
    rcases fin3_cases k with ⟨j, rfl⟩ | rfl
    · have hF : Dk fun x => -(a + 1 : ℝ) * FF x + e⁻¹ * (NoFeller.pd 0 FF x + -e * (x.2.1 * NoFeller.pd 1 FF x)) :=
        (h.cmul _).add (((h.pd 0).add ((h.pd 1).eta.cmul (-e))).cmul _)
      refine ⟨_, HC.rad (a + 1) j _ (HC.base (a + 1) _ hF), fun p hp => ?_⟩
      rw [dX_mulA (contDiffAt_inv_cyl hp _) (contDiffAt_pul he h.sm hp), dX_inv_cyl hp, dX_pul he h.sm hp]
      have h2 := h.age _ (chU_age he hp)
      simp only [pul, Dr, dil, h2, sqrt_chU he hp, mul_inv]
      ring
    · refine ⟨_, HC.base (a + 1) _ ((h.pd 1).cmul e⁻¹), fun p hp => ?_⟩
      rw [dX_mulA (contDiffAt_inv_cyl hp _) (contDiffAt_pul he h.sm hp), dX_inv_cyl_ax hp, dX_pul_ax he h.sm hp]
      simp only [pul, Da, sqrt_chU he hp, mul_inv]
      ring
  | rad i GG hG ih =>
    obtain ⟨G2, h2, e2⟩ := ih
    rcases fin3_cases k with ⟨j, rfl⟩ | rfl
    · refine ⟨_, HC.add (a + 1) _ _ (HC.add (a + 1) _ _ (hG.inv.cmul (if i = j then 1 else 0))
        ((HC.rad (a + 1) i _ (HC.rad (a + 1) j _ hG.inv)).cmul (-1))) (HC.rad (a + 1) i _ h2), fun p hp => ?_⟩
      rw [dX_mulA (contDiffAt_er _ hp) (hG.smooth he hp), dX_er hp, e2 p hp]
      ring
    · refine ⟨_, HC.rad (a + 1) i _ h2, fun p hp => ?_⟩
      rw [dX_mulA (contDiffAt_er _ hp) (hG.smooth he hp), dX_er_ax hp, e2 p hp]
      ring
  | add GG HH hG hH ih ih' =>
    obtain ⟨G2, h2, e2⟩ := ih
    obtain ⟨G3, h3, e3⟩ := ih'
    refine ⟨_, HC.add (a + 1) _ _ h2 h3, fun p hp => ?_⟩
    rw [dX_addA (hG.smooth he hp) (hH.smooth he hp), e2 p hp, e3 p hp]

/-- Decay in `η`, off the axis. -/
theorem HC.bound (he : 0 < e) (h : HC e a G1) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ OffAx,
    |(chU e p).2.1| ^ n * |G1 p| ≤ C * (cylRad p.2)⁻¹ ^ (a + 1) := by
  induction h with
  | base FF h =>
    obtain ⟨C, hC⟩ := h.dec [] n
    refine ⟨|C|, abs_nonneg _, fun p hp => ?_⟩
    have h0 := cylRad_pos hp
    have h1 := (hC _ (chU_age he hp)).trans (le_abs_self C)
    simp only [pds] at h1
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (cylRad p.2)⁻¹ ^ (a + 1))]
    calc _ = (|(chU e p).2.1| ^ n * |FF (chU e p)|) * (cylRad p.2)⁻¹ ^ (a + 1) := by simp only [pul]; ring
      _ ≤ _ := by gcongr
  | rad k GG _ ih =>
    obtain ⟨C, h0, hC⟩ := ih
    refine ⟨C, h0, fun p hp => le_trans ?_ (hC p hp)⟩
    rw [abs_mul]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_er_le k p)
  | add GG HH _ _ ih ih' =>
    obtain ⟨C, h0, hC⟩ := ih
    obtain ⟨C', h0', hC'⟩ := ih'
    refine ⟨C + C', by positivity, fun p hp => ?_⟩
    calc _ ≤ |(chU e p).2.1| ^ n * (|GG p| + |HH p|) := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add (hC p hp) (hC' p hp)

end NoFeller.Ray.Dat
