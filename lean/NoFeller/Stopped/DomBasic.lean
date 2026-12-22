-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Assembly.Translate
public import NoFeller.Stopped.Basic

@[expose] public section

/-!
# Section 6: periodic extension of tests that live in a small ball
-/

set_option linter.unusedSectionVars false

namespace NoFeller.Stp

open MeasureTheory Set Filter NavierStokesPrevalence
open scoped ENNReal NNReal ContDiff Topology

/-- The points of the domain. -/
def cell : Dom → Set E3
  | .space => univ
  | _ => cube

theorem vol_eq (D : Dom) : D.vol = (volume : Measure E3).restrict (cell D) := by
  cases D
  · exact Measure.restrict_univ.symm
  all_goals rfl

theorem measurableSet_cell (D : Dom) : MeasurableSet (cell D) := by
  cases D
  · exact MeasurableSet.univ
  all_goals exact measurableSet_cube

theorem vol_le (D : Dom) : D.vol ≤ (volume : Measure E3) := by
  rw [vol_eq]; exact Measure.restrict_le_self

theorem ae_mem_cell (D : Dom) : ∀ᵐ x ∂D.vol, x ∈ cell D := by
  rw [vol_eq]; exact ae_restrict_mem (measurableSet_cell D)

instance (D : Dom) : SFinite D.vol := by rw [vol_eq]; infer_instance

theorem abs_coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem mem_cube_of_norm {x : E3} (hx : ‖x‖ < 1 / 2) : x ∈ cube := fun i => by
  have h := abs_lt.1 ((abs_coord_le x i).trans_lt hx)
  exact ⟨h.1.le, h.2⟩

theorem ball_subset_cell (D : Dom) : Metric.ball (0 : E3) (1 / 2) ⊆ cell D := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  cases D
  · exact mem_univ x
  all_goals exact mem_cube_of_norm hx

theorem exists_latt (x : E3) : ∃ k, wrap3 x = x - latt k := by
  refine ⟨fun i => ⌊x i + 1 / 2⌋, ?_⟩
  ext i
  simp [wrap3, latt]

theorem wrap3_eq_sub {x : E3} {k : Fin 3 → ℤ} (h : ‖x - latt k‖ < 1 / 2) : wrap3 x = x - latt k := by
  have := wrap3_add_latt (x - latt k) k
  rw [sub_add_cancel] at this
  rw [this, wrap3_of_mem (mem_cube_of_norm h)]

theorem latt_zero : latt 0 = 0 := by ext i; simp [latt]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Near any point the periodic extension of `f` is a translate of `f`, or `f` and the extension vanish. -/
theorem comp_wrap3_near {f : E3 → G} (hs : tsupport f ⊆ Metric.ball 0 (1 / 2))
    (hc : HasCompactSupport f) (x : E3) :
    (∃ k, (‖x - latt k‖ < 1 / 2) ∧ (fun y => f (wrap3 y)) =ᶠ[𝓝 x] fun y => f (y - latt k)) ∨
      (1 / 2 ≤ ‖wrap3 x‖ ∧ (fun y => f (wrap3 y)) =ᶠ[𝓝 x] fun _ => 0) := by
  rcases lt_or_ge ‖wrap3 x‖ (1 / 2) with h | h
  · obtain ⟨k, hk⟩ := exists_latt x
    rw [hk] at h
    refine Or.inl ⟨k, h, ?_⟩
    have : ∀ᶠ y in 𝓝 x, ‖y - latt k‖ < 1 / 2 :=
      (by fun_prop : Continuous fun y : E3 => ‖y - latt k‖).continuousAt.eventually_lt
        continuousAt_const h
    filter_upwards [this] with y hy
    rw [wrap3_eq_sub hy]
  · refine Or.inr ⟨h, ?_⟩
    obtain ⟨r, hr, hr'⟩ : ∃ r < 1 / 2, ∀ y, f y ≠ 0 → ‖y‖ ≤ r := by
      rcases (tsupport f).eq_empty_or_nonempty with he | hne
      · refine ⟨0, by norm_num, fun y hy => ?_⟩
        have := subset_tsupport f hy
        rw [he] at this
        exact this.elim
      · obtain ⟨z, hz, hm⟩ := hc.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖z‖, mem_ball_zero_iff.1 (hs hz), fun y hy => hm (subset_tsupport f hy)⟩
    have hn : ∀ᶠ y in 𝓝 x, ‖x - y‖ < 1 / 2 - r :=
      (by fun_prop : Continuous fun y : E3 => ‖x - y‖).continuousAt.eventually_lt
        continuousAt_const (by simpa using hr)
    filter_upwards [hn] with y hy
    by_contra h0
    have h1 := hr' _ h0
    obtain ⟨k, hk⟩ := exists_latt y
    rw [hk] at h1
    have h2 : ‖x - latt k‖ < 1 / 2 := by
      calc ‖x - latt k‖ = ‖(x - y) + (y - latt k)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - y‖ + ‖y - latt k‖ := norm_add_le _ _
        _ < 1 / 2 := by linarith
    rw [wrap3_eq_sub h2] at h
    linarith

theorem hasCompactSupport_of_ball {f : E3 → G} {r : ℝ} (hs : tsupport f ⊆ Metric.ball 0 r) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    ((subset_tsupport f).trans (hs.trans Metric.ball_subset_closedBall))

theorem ext_eventuallyEq (D : Dom) {f : E3 → G} (hs : tsupport f ⊆ Metric.ball 0 (1 / 2)) {x : E3}
    (hx : x ∈ cell D) : D.ext f =ᶠ[𝓝 x] f := by
  have key : x ∈ cube → (fun y => f (wrap3 y)) =ᶠ[𝓝 x] f := by
    intro hx
    rcases comp_wrap3_near hs (hasCompactSupport_of_ball hs) x with ⟨k, hk, h⟩ | ⟨h1, h⟩
    · have h2 := wrap3_eq_sub hk
      rw [wrap3_of_mem hx] at h2
      have h3 : latt k = 0 := by
        have := congrArg (fun z => x - z) h2
        simpa using this.symm
      simpa [h3] using h
    · rw [wrap3_of_mem hx] at h1
      refine h.trans ?_
      have h4 : x ∉ tsupport f := fun h5 => by
        have := mem_ball_zero_iff.1 (hs h5)
        linarith
      exact (notMem_tsupport_iff_eventuallyEq.1 h4).symm
  cases D
  · exact EventuallyEq.rfl
  all_goals exact key hx

theorem isTest_ext (D : Dom) {f : E3 → G} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.ball 0 (1 / 2)) : D.IsTest (D.ext f) := by
  have hc := hasCompactSupport_of_ball hs
  have key : ContDiff ℝ ∞ fun y => f (wrap3 y) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases comp_wrap3_near hs hc x with ⟨k, _, h⟩ | ⟨_, h⟩
    · exact (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
  have per : ∀ (k : Fin 3 → ℤ) x, f (wrap3 (x + latt k)) = f (wrap3 x) := fun k x => by
    rw [wrap3_add_latt]
  cases D
  · exact ⟨hf, fun _ => hc, fun h => absurd rfl h⟩
  · exact ⟨key, (fun h => by cases h), fun _ => per⟩
  · exact ⟨key, (fun h => by cases h), fun _ => per⟩

theorem div3_congr {f g : E3 → E3} {x : E3} (h : f =ᶠ[𝓝 x] g) : div3 f x = div3 g x := by
  simp only [div3, h.fderiv_eq]

theorem lap3_congr {f g : E3 → E3} {x : E3} (h : f =ᶠ[𝓝 x] g) : lap3 f x = lap3 g x := by
  have h1 : ∀ i : Fin 3, (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
      fun z => fderiv ℝ g z (EuclideanSpace.single i 1) := fun i =>
    h.eventuallyEq_nhds.mono fun y hy => by
      change fderiv ℝ f y _ = fderiv ℝ g y _
      rw [hy.fderiv_eq]
  simp only [lap3, (h1 _).fderiv_eq]

theorem div3_ext (D : Dom) {f : E3 → E3} (hs : tsupport f ⊆ Metric.ball 0 (1 / 2))
    (h0 : ∀ x, div3 f x = 0) (x : E3) : div3 (D.ext f) x = 0 := by
  have hz : div3 (fun _ : E3 => (0 : E3)) x = 0 := by simp [div3]
  have ht : ∀ k, div3 (fun y => f (y - latt k)) x = div3 f (x - latt k) := fun k => by
    simp only [div3]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_eq_add_neg, fderiv_comp_add_right]
  have key : div3 (fun y => f (wrap3 y)) x = 0 := by
    rcases comp_wrap3_near hs (hasCompactSupport_of_ball hs) x with ⟨k, _, h⟩ | ⟨_, h⟩
    · rw [div3_congr h, ht, h0]
    · rw [div3_congr h, hz]
  cases D
  · exact h0 x
  all_goals exact key

theorem isSolTest_ext (D : Dom) {f : E3 → E3} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.ball 0 (1 / 2)) (h0 : ∀ x, div3 f x = 0) : D.IsSolTest (D.ext f) :=
  ⟨isTest_ext D hf hs, div3_ext D hs h0⟩

theorem ext_apply_cell (D : Dom) (f : E3 → G) {x : E3} (hx : x ∈ cell D) : D.ext f x = f x := by
  cases D
  · rfl
  all_goals
    change f (wrap3 x) = f x
    rw [wrap3_of_mem hx]

end NoFeller.Stp
