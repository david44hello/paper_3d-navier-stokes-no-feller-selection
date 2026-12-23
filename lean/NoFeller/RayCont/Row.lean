-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayCont.QuadC
public import NoFeller.RayCont.Fix

@[expose] public section

/-!
# The rows and the corrected right inverse are strongly continuous in the radius
-/

namespace NoFeller.RayC

open MeasureTheory Set Filter Real
open scoped ENNReal Topology ContDiff

variable {D : Train} {E : FreeResponse} {ν ε : ℝ}

/-- The inlet sources are in the source space for every `0 ≤ ε ≤ 1`. -/
theorem inlet_mem (Z : FlatInverse D E) {m : ℝ} (hm : 0 < m) : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∀ ε, 0 ≤ ε → ε ≤ 1 →
    ∀ l, MemLp (vec (inletSource ν ε (D.ψ ν) (Z.inlet m ν l))) pX (chartMeasure ν) := by
  obtain ⟨C₀, hC₀, B⟩ := srcOf_bound
  have one : ∀ l i : Fin 2, ∃ (ν₁ : ℝ) (A : ℝ → ℝ), 0 < ν₁ ∧ ∀ ν, 0 < ν → ν < ν₁ → 0 ≤ A ν ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ContinuousOn (inletSource ν ε (D.ψ ν) (Z.inlet m ν l) i) ages ∧ ∀ x ∈ ages,
      |inletSource ν ε (D.ψ ν) (Z.inlet m ν l) i x|
        ≤ A ν * (x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹) := fun l i => by
    have hsp := inlet_sp Z hm l
    obtain ⟨ν₀, h0, hsm⟩ := hsp.smooth
    obtain ⟨d0, d1⟩ := src_bounds (D := D) hsp i
    obtain ⟨C, N, ν₁, hC, h1, h1', H⟩ := d0.profile
    obtain ⟨C', N', ν₂, hC', h2, h2', H'⟩ := d1.profile
    refine ⟨min (min ν₁ ν₂) (min ν₀ D.νT), fun ν => C * ν⁻¹ ^ N + C' * ν⁻¹ ^ N',
      lt_min (lt_min h1 h2) (lt_min h0 D.νT_pos), fun ν a b => ⟨by positivity, fun ε c d => ?_⟩⟩
    have b1 := b.trans_le ((min_le_left _ _).trans (min_le_left ν₁ ν₂))
    have b2 := b.trans_le ((min_le_left _ _).trans (min_le_right ν₁ ν₂))
    have b3 := b.trans_le ((min_le_right _ _).trans (min_le_left ν₀ D.νT))
    have b4 := b.trans_le ((min_le_right _ _).trans (min_le_right ν₀ D.νT))
    have sψ : Sm (D.ψ ν) := D.ψ_smooth ν a b4
    have sφ : Sm (Z.inlet m ν l) := hsm ν a b3 ε c d
    refine ⟨(sm_inletSource sψ sφ ν ε i).continuousOn, fun x hx => ?_⟩
    have hs : 0 < x.2.2 := hx
    have w : 0 ≤ x.2.2 * ((1 + x.2.2) ^ 2)⁻¹ * ((1 + |x.2.1|) ^ 2)⁻¹ := by positivity
    rw [inletSource_split sψ sφ ν ε i hx]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul ε, abs_of_nonneg c, add_mul]
    refine add_le_add (H ν a b1 ε c d x hx) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) d).trans (H' ν a b2 ε c d x hx)
  choose ν₁ A h1 H using one
  refine ⟨min (min (ν₁ 0 0) (ν₁ 0 1)) (min (ν₁ 1 0) (ν₁ 1 1)), lt_min (lt_min (h1 0 0) (h1 0 1)) (lt_min (h1 1 0) (h1 1 1)),
    fun ν a b ε c d l => ?_⟩
  have hl : ∀ i, ν < ν₁ l i := fun i => by
    have p1 := b.trans_le ((min_le_left _ _).trans (min_le_left (ν₁ 0 0) (ν₁ 0 1)))
    have p2 := b.trans_le ((min_le_left _ _).trans (min_le_right (ν₁ 0 0) (ν₁ 0 1)))
    have p3 := b.trans_le ((min_le_right _ _).trans (min_le_left (ν₁ 1 0) (ν₁ 1 1)))
    have p4 := b.trans_le ((min_le_right _ _).trans (min_le_right (ν₁ 1 0) (ν₁ 1 1)))
    fin_cases l <;> fin_cases i <;> assumption
  have A0 : ∀ i, 0 ≤ A l i ν := fun i => (H l i ν a (hl i)).1
  refine (B ν a (inletSource ν ε (D.ψ ν) (Z.inlet m ν l)) (A l 0 ν + A l 1 ν) (add_nonneg (A0 0) (A0 1))
    (fun i => ((H l i ν a (hl i)).2 ε c d).1) fun i x hx => ?_).1
  have hs : 0 < x.2.2 := hx
  refine (((H l i ν a (hl i)).2 ε c d).2 x hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  fin_cases i
  · exact le_add_of_nonneg_right (A0 1)
  · exact le_add_of_nonneg_left (A0 0)

/-- The bounds of the train that make the interaction a bounded operator. -/
structure PsB (a : ℝ) (ψ : Pt → ℝ) : Prop where
  sm : Sm ψ
  vel : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ i, ∀ x ∈ ages, |√x.2.2 * NoFeller.vel ε ψ i x| ≤ a
  grad : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ i j, ∀ x ∈ ages,
    |x.2.2 * ![radial ε (NoFeller.vel ε ψ i) x, pd 1 (NoFeller.vel ε ψ i) x] j| ≤ a

theorem train_psb (D : Train) : ∃ ν₁ > 0, ∀ ν, 0 < ν → ν < ν₁ → ∃ a, PsB a (D.ψ ν) := by
  obtain ⟨C, N, ν₁, hC, h1, -, R⟩ := rowBounds D
  refine ⟨ν₁, h1, fun ν a b => ⟨2 * (C * ν⁻¹ ^ N), ?_⟩⟩
  have A0 : 0 ≤ C * ν⁻¹ ^ N := by positivity
  have r := fun ε c d => R ν a b ε c d 1 le_rfl
  refine ⟨(r 0 le_rfl zero_le_one).smooth, fun ε c d i x hx => ?_, fun ε c d i j x hx => ?_⟩
  · have v0 := (r ε c d).vel_le i x hx
    have v1 := (r ε c d).axial_le x hx
    fin_cases i
    · have : |√x.2.2 * NoFeller.vel ε (D.ψ ν) 0 x| ≤ C * ν⁻¹ ^ N := v0
      exact this.trans (by linarith)
    · have e : √x.2.2 * NoFeller.vel ε (D.ψ ν) 1 x
          = √x.2.2 * NoFeller.vel 0 (D.ψ ν) 1 x + ε * (√x.2.2 * axial (D.ψ ν) x) := by
        rw [vel_one, vel_one]; ring
      show |√x.2.2 * NoFeller.vel ε (D.ψ ν) 1 x| ≤ _
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul ε, abs_of_nonneg c]
      have := mul_le_of_le_one_left (abs_nonneg (√x.2.2 * axial (D.ψ ν) x)) d
      have v0' : |√x.2.2 * NoFeller.vel 0 (D.ψ ν) 1 x| ≤ C * ν⁻¹ ^ N := v0
      linarith
  · rw [grad_split (r 0 le_rfl zero_le_one).smooth ε i j hx, mul_add]
    have g0 := (r ε c d).grad_le i j x hx
    have g1 := (r ε c d).grad₁_le i j x hx
    refine (abs_add_le _ _).trans ?_
    rw [show x.2.2 * (ε * grad₁ ε (D.ψ ν) i j x) = ε * (x.2.2 * grad₁ ε (D.ψ ν) i j x) by ring, abs_mul ε, abs_of_nonneg c]
    have := mul_le_of_le_one_left (abs_nonneg (x.2.2 * grad₁ ε (D.ψ ν) i j x)) d
    linarith

theorem sm_cont {a : ℝ} {ψ : Pt → ℝ} (h : PsB a ψ) (j : Fin 2) :
    Continuous fun e => sm ν fun x => √x.2.2 * vel e ψ j x := by
  refine mulOp_poly one_pos (M := fun e => diag fun x => √x.2.2 * vel e ψ j x) (fun i i' x hx => ?_) fun e he => ?_
  · by_cases h' : i = i'
    · simp only [diag, h', if_true]
      exact (((li_vel h.sm j).pn hx).mono (by norm_num)).cmul _
    · simp only [diag, h', if_false]; exact Pn.const 0
  · exact Bm.memLp (A := a) ⟨aesm_of_continuousOn (cont_sqrt.mul (h.sm.vel e j).continuousOn) ν, by
      filter_upwards [ae_ages ν] with x hx using h.vel e he.1.le he.2 j x hx⟩

theorem grad_cont {a : ℝ} {ψ : Pt → ℝ} (h : PsB a ψ) : Continuous fun e =>
    mulOp ν (matOf fun i j x => x.2.2 * ![radial e (vel e ψ i) x, pd 1 (vel e ψ i) x] j) := by
  refine mulOp_poly one_pos (M := fun e i j x => x.2.2 * ![radial e (vel e ψ i) x, pd 1 (vel e ψ i) x] j)
    (fun i j x hx => ?_) fun e he => ?_
  · refine Pn.cmul ?_ _
    fin_cases j
    · exact ((li_vel h.sm i).radial hx).mono (by norm_num)
    · exact (((li_vel h.sm i).pd 1).pn hx).mono (by norm_num)
  · refine Coef.memLp (A := a) ⟨fun i j => ?_, fun i j x hx => h.grad e he.1.le he.2 i j x hx⟩ ν
    refine continuous_snd.snd.continuousOn.mul ?_
    fin_cases j
    · exact ((h.sm.vel e i).radial e).continuousOn
    · exact ((h.sm.vel e i).pd 1).continuousOn

/-- The interaction with the train, strongly continuous. -/
theorem advect_tendsto (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) {a : ℝ} {ψ : Pt → ℝ} (h : PsB a ψ) {s : Set ℝ}
    (hs : s ⊆ adm ν) (hε : ε ∈ s) (F : Src ν) : Tendsto (fun e => advect ν e (vel e ψ) (E.T ν e) F) (𝓝[s] ε)
      (𝓝 (advect ν ε (vel ε ψ) (E.T ν ε) F)) := by
  have hn : Tendsto (fun e => (e, F)) (𝓝[s] ε) (near ε F) :=
    (tendsto_id.mono_right (nhdsWithin_mono _ hs)).prodMk tendsto_const_nhds
  have c : ∀ {Y : Type} [TopologicalSpace Y] {f : ℝ → Y}, Continuous f → Tendsto f (𝓝[s] ε) (𝓝 (f ε)) :=
    fun h => (h.tendsto ε).mono_left nhdsWithin_le_nhds
  have tv := (val_tendsto H hν hν1 (hs hε) F).comp hn
  have tr := (rad_tendsto H hν hν1 (hs hε) F).comp hn
  have ta := (ax_tendsto H hν hν1 (hs hε) F).comp hn
  have p0 := clm_tendsto (c (sm_cont (ν := ν) h 0)) tr
  have p1 := clm_tendsto (c (sm_cont (ν := ν) h 1)) ta
  have p2 := clm_tendsto (c (grad_cont (ν := ν) h)) tv
  exact (p0.add p1).add p2

theorem inletCol_cont {ψ : Pt → ℝ} {φ : Fin 2 → Pt → ℝ} (hψ : Sm ψ) (hφ : ∀ l, Sm (φ l))
    (hm : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l, MemLp (vec (inletSource ν e ψ (φ l))) pX (chartMeasure ν)) (α : V2) :
    Continuous fun e => inletCol ν e ψ φ α := by
  have k : ∀ l, Continuous fun e => srcOf ν (inletSource ν e ψ (φ l)) := fun l =>
    (srcOf_poly one_pos (f := fun e => inletSource ν e ψ (φ l)) (fun i _ hx => inlet_pn hψ (hφ l) ν i hx)
      fun e he => hm e he.1.le he.2 l).2
  have e : (fun e => inletCol ν e ψ φ α) = fun e => α 0 • srcOf ν (inletSource ν e ψ (φ 0))
      + α 1 • srcOf ν (inletSource ν e ψ (φ 1)) := by
    funext e
    rw [inletCol, Fin.sum_univ_two]
    rfl
  rw [e]
  exact ((k 0).const_smul (α 0)).add ((k 1).const_smul (α 1))

theorem row_tendsto (H : FreeEquation E) (hν : 0 < ν) (hν1 : ν ≤ 1) {a : ℝ} {ψ : Pt → ℝ} {φ : Fin 2 → Pt → ℝ}
    (h : PsB a ψ) (hφ : ∀ l, Sm (φ l))
    (hm : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l, MemLp (vec (inletSource ν e ψ (φ l))) pX (chartMeasure ν)) {s : Set ℝ}
    (hs : s ⊆ adm ν) (hε : ε ∈ s) (p : Src ν × V2) : Tendsto (fun e => row ν e ψ φ (E.T ν e) p) (𝓝[s] ε)
      (𝓝 (row ν ε ψ φ (E.T ν ε) p)) := by
  have t1 := advect_tendsto H hν hν1 h hs hε p.1
  have t2 := ((inletCol_cont h.sm hφ hm p.2).tendsto ε).mono_left (nhdsWithin_le_nhds (s := s))
  exact (t1.const_add p.1).add t2

/-- **The corrected right inverse is strongly continuous.** -/
theorem curved_tendsto (H : FreeEquation E) (Z : FlatInverse D E) {m : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {a : ℝ}
    (h : PsB a (D.ψ ν)) (hφ : ∀ l, Sm (Z.inlet m ν l))
    (hm : ∀ e, 0 ≤ e → e ≤ 1 → ∀ l, MemLp (vec (inletSource ν e (D.ψ ν) (Z.inlet m ν l))) pX (chartMeasure ν)) {s : Set ℝ}
    (hs : s ⊆ adm ν) (hhalf : ∀ e ∈ s, ‖(row ν e (D.ψ ν) (Z.inlet m ν) (E.T ν e) - row ν 0 (D.ψ ν) (Z.inlet m ν) (E.T ν 0))
          ∘L Z.J m ν‖ ≤ 1 / 2) (hε : ε ∈ s) {g : ℝ → Src ν} {g₀ : Src ν} (hg : Tendsto g (𝓝[s] ε) (𝓝 g₀)) :
    Tendsto (fun e => Z.curved m ν e (g e)) (𝓝[s] ε) (𝓝 (Z.curved m ν ε g₀)) := by
  have t := neumann_tendsto (l := 𝓝[s] ε)
    (S := fun e => (row ν e (D.ψ ν) (Z.inlet m ν) (E.T ν e) - row ν 0 (D.ψ ν) (Z.inlet m ν) (E.T ν 0)) ∘L Z.J m ν)
    (by filter_upwards [self_mem_nhdsWithin] with e he using hhalf e he) (hhalf ε hε)
    (fun q => (row_tendsto H hν hν1 h hφ hm hs hε (Z.J m ν q)).sub_const _) hg
  exact ((Z.J m ν).continuous.tendsto _).comp t

end NoFeller.RayC
