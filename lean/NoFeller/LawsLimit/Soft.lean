-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.LimitSol

@[expose] public section

/-!
# From ultrafilters to a subsequence
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Loeb
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {D : Dom} {ι : Type} [Countable ι] {Φ : Diffusion D ι} {h : D.H} {hn : ℕ → D.H} {Ωn : ℕ → Type}

/-- The mean of a function of countably many observations. -/
noncomputable def mSeq {Ω : Type} (m : MeasurableSpace Ω) (P : Measure Ω) (u : ℝ≥0 → Ω → D.H) (d : ℕ → ℝ≥0 × D.H)
    (f : (ℕ → ℝ) →ᵇ ℝ) : ℝ := ∫ ω, f (fun j => inner ℝ (d j).2 (u (d j).1 ω)) ∂P

/-- The limit solution for every ultrafilter. -/
theorem ultra_limit (X : ∀ n, ApproxSol Φ (hn n) (Ωn n)) (hX : IsApproxSeq Φ h X) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) : ∃ Y : MartSol Φ h (Om Ωn), Y.IsSuitable ∧ ∀ d f,
      Tendsto (fun n => mSeq (X n).mΩ (X n).P (X n).u d f) U (𝓝 (mSeq Y.mΩ Y.P Y.u d f)) := by
  letI mn : ∀ n, MeasurableSpace (Ωn n) := fun n => (X n).mΩ
  haveI : ∀ n, IsProbabilityMeasure (X n).P := fun n => (X n).prob
  obtain ⟨mΩ, P, L⟩ := exists_loeb hU fun n => (X n).P
  obtain ⟨Y, hY, hY'⟩ := (ASeq.of X hX).limit L
  exact ⟨Y, hY, fun d f => hY' (fun j => (d j).1) (fun j => (d j).2) f⟩

section OneSol

variable {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ≥0 → Ω → D.H}

theorem meas_obs (hu : ∀ t, Measurable (u t)) (d : ℕ → ℝ≥0 × D.H) :
    Measurable fun ω => fun j => (inner ℝ (d j).2 (u (d j).1 ω) : ℝ) := by
  refine measurable_pi_iff.2 fun j => ?_
  have h1 : Continuous fun v : D.H => (inner ℝ (d j).2 v : ℝ) := continuous_const.inner continuous_id
  exact h1.measurable.comp (hu _)

/-- The law of countably many observations. -/
noncomputable def lawObs (P : Measure Ω) [IsProbabilityMeasure P] (hu : ∀ t, Measurable (u t))
    (d : ℕ → ℝ≥0 × D.H) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨P.map fun ω => fun j => (inner ℝ (d j).2 (u (d j).1 ω) : ℝ),
    (Measure.isProbabilityMeasure_map_iff (meas_obs hu d).aemeasurable).2 inferInstance⟩

theorem integral_lawObs (hu : ∀ t, Measurable (u t)) (d : ℕ → ℝ≥0 × D.H) (f : (ℕ → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂(lawObs P hu d : Measure (ℕ → ℝ)) = mSeq m P u d f := by
  change ∫ x, f x ∂(P.map fun ω => fun j => (inner ℝ (d j).2 (u (d j).1 ω) : ℝ)) = _
  rw [integral_map (meas_obs hu d).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rfl

/-- Observations depend continuously on the time and on the test, for a weakly continuous path. -/
theorem obs_tendsto {w : ℝ≥0 → D.H} (hw : ∀ v : D.H, Continuous fun t => (inner ℝ (w t) v : ℝ)) {s : ℕ → ℝ≥0}
    {s₀ : ℝ≥0} (hs : Tendsto s atTop (𝓝 s₀)) {e : ℕ → D.H} {e₀ : D.H} (he : Tendsto e atTop (𝓝 e₀)) :
    Tendsto (fun k => (inner ℝ (e k) (w (s k)) : ℝ)) atTop (𝓝 (inner ℝ e₀ (w s₀))) := by
  haveI : CompleteSpace D.H := (NoFeller.Sch.isClosed_sol D).completeSpace_coe
  have hlim : ∀ v : D.H, Tendsto (fun k => (inner ℝ (w (s k)) v : ℝ)) atTop (𝓝 (inner ℝ (w s₀) v)) :=
    fun v => ((hw v).tendsto s₀).comp hs
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, ‖InnerProductSpace.toDual ℝ D.H (w (s k))‖ ≤ C := by
    refine banach_steinhaus fun v => ?_
    obtain ⟨C, hC⟩ := (hlim v).norm.bddAbove_range
    exact ⟨C, fun k => hC ⟨k, by simp [InnerProductSpace.toDual_apply_apply]⟩⟩
  have hC' : ∀ k, ‖w (s k)‖ ≤ C := fun k => by
    have := hC k
    rwa [LinearIsometryEquiv.norm_map] at this
  have h1 : Tendsto (fun k => (inner ℝ (e k - e₀) (w (s k)) : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => ‖e k - e₀‖ * C) atTop (𝓝 0) := by
      have := ((he.sub_const e₀).norm).mul_const C
      simpa using this
    refine squeeze_zero_norm (fun k => ?_) h2
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC' k) (norm_nonneg _))
  have h3 := h1.add (hlim e₀)
  rw [zero_add, real_inner_comm] at h3
  refine h3.congr fun k => ?_
  rw [real_inner_comm e₀ (w (s k)), ← inner_add_left, sub_add_cancel]

end OneSol

/-- Two solutions with the same means for a dense family of observations have the same means. -/
theorem means_eq {Ω₁ Ω₂ : Type} (Y₁ : MartSol Φ h Ω₁) (Y₂ : MartSol Φ h Ω₂) {d : ℕ → ℝ≥0 × D.H} (hd : DenseRange d)
    (hm : ∀ f, mSeq Y₁.mΩ Y₁.P Y₁.u d f = mSeq Y₂.mΩ Y₂.P Y₂.u d f) (d' : ℕ → ℝ≥0 × D.H) (f : (ℕ → ℝ) →ᵇ ℝ) :
    mSeq Y₁.mΩ Y₁.P Y₁.u d' f = mSeq Y₂.mΩ Y₂.P Y₂.u d' f := by
  -- approximation of the observations
  have hex : ∀ j : ℕ, ∃ k : ℕ → ℕ, Tendsto (fun i => d (k i)) atTop (𝓝 (d' j)) := fun j => by
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_seq_limit.1 (hd.closure_range ▸ mem_univ (d' j))
    choose k hk using hx
    exact ⟨k, hx'.congr fun i => (hk i).symm⟩
  choose k hk using hex
  have hstep : ∀ {Ω : Type} (Y : MartSol Φ h Ω), Tendsto (fun i => mSeq Y.mΩ Y.P Y.u (fun j => d (k j i)) f) atTop
      (𝓝 (mSeq Y.mΩ Y.P Y.u d' f)) := fun {Ω} Y => by
    letI := Y.mΩ
    haveI := Y.prob
    have hu : ∀ t, Measurable (Y.u t) := fun t => (Y.progressive.adapted t).mono (Y.ℱ.le t) le_rfl
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun i => ?_) (integrable_const _)
      (fun i => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_
    · exact (f.continuous.measurable.comp (meas_obs hu _)).aestronglyMeasurable
    · filter_upwards [Y.weakCont] with ω hω
      refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
      exact obs_tendsto hω ((continuous_fst.tendsto _).comp (hk j)) ((continuous_snd.tendsto _).comp (hk j))
  refine tendsto_nhds_unique (hstep Y₁) ((hstep Y₂).congr fun i => ?_)
  -- for the dense family the means agree
  let g : (ℕ → ℝ) →ᵇ ℝ := f.compContinuous ⟨fun x j => x (k j i), by fun_prop⟩
  exact (hm g).symm

/-- **The limit theorem for countably many observations.** -/
theorem limit_seq (X : ∀ n, ApproxSol Φ (hn n) (Ωn n)) (hX : IsApproxSeq Φ h X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y : MartSol Φ h (Om Ωn), Y.IsSuitable ∧ ∀ d f,
      Tendsto (fun n => mSeq (X (φ n)).mΩ (X (φ n)).P (X (φ n)).u d f) atTop (𝓝 (mSeq Y.mΩ Y.P Y.u d f)) := by
  letI mn : ∀ n, MeasurableSpace (Ωn n) := fun n => (X n).mΩ
  haveI : ∀ n, IsProbabilityMeasure (X n).P := fun n => (X n).prob
  have hun : ∀ n t, Measurable ((X n).u t) := fun n t => ((X n).u_prog.adapted t).mono ((X n).ℱ.le t) le_rfl
  have hYu : ∀ {Ω : Type} (Y : MartSol Φ h Ω), ∀ t, Measurable[Y.mΩ] (Y.u t) := fun Y t =>
    (Y.progressive.adapted t).mono (Y.ℱ.le t) le_rfl
  haveI : TopologicalSpace.SeparableSpace D.H := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (ℝ≥0 × D.H)
  have hhy : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨Y, hY, hYm⟩ := ultra_limit X hX (hyperfilter ℕ) hhy
  -- the laws of the dense observations
  let ν : ℕ → ProbabilityMeasure (ℕ → ℝ) := fun n => lawObs (X n).P (hun n) d
  let law : MartSol Φ h (Om Ωn) → ProbabilityMeasure (ℕ → ℝ) := fun Y =>
    letI := Y.mΩ
    haveI := Y.prob
    lawObs Y.P (hYu Y) d
  have hlaw : ∀ (Y : MartSol Φ h (Om Ωn)) (l : Filter ℕ), (∀ f, Tendsto (fun n => mSeq (X n).mΩ (X n).P (X n).u d f) l
      (𝓝 (mSeq Y.mΩ Y.P Y.u d f))) → Tendsto ν l (𝓝 (law Y)) := fun Y l hl => by
    letI := Y.mΩ
    haveI := Y.prob
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h1 := hl f
    have h2 : ∀ n, ∫ x, f x ∂(ν n : Measure (ℕ → ℝ)) = mSeq (X n).mΩ (X n).P (X n).u d f := fun n =>
      integral_lawObs (hun n) d f
    have h3 : ∫ x, f x ∂(law Y : Measure (ℕ → ℝ)) = mSeq Y.mΩ Y.P Y.u d f := integral_lawObs (hYu Y) d f
    rw [h3]
    simp only [h2]
    exact h1
  have hcl : MapClusterPt (law Y) atTop ν := mapClusterPt_iff_ultrafilter.2 ⟨_, hhy, hlaw Y _ fun f => hYm d f⟩
  obtain ⟨φ, hφ, hφ'⟩ := hcl.tendsto_subseq
  refine ⟨φ, hφ, Y, hY, fun d' f => ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro V hV
  have hV' : ((V.map φ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := (Tendsto.mono_left hφ.tendsto_atTop hV)
  obtain ⟨Z, -, hZm⟩ := ultra_limit X hX (V.map φ) hV'
  have h1 : Tendsto (fun n => mSeq (X (φ n)).mΩ (X (φ n)).P (X (φ n)).u d' f) V (𝓝 (mSeq Z.mΩ Z.P Z.u d' f)) :=
    (hZm d' f).comp tendsto_map
  -- both limits have the same law
  have h2 : law Z = law Y := by
    have h3 : Tendsto (ν ∘ φ) V (𝓝 (law Z)) := (hlaw Z _ fun f => hZm d f).comp tendsto_map
    exact tendsto_nhds_unique h3 (hφ'.mono_left hV)
  have h4 : ∀ f, mSeq Z.mΩ Z.P Z.u d f = mSeq Y.mΩ Y.P Y.u d f := fun f => by
    have h5 : ∀ Y : MartSol Φ h (Om Ωn), ∫ x, f x ∂(law Y : Measure (ℕ → ℝ)) = mSeq Y.mΩ Y.P Y.u d f := fun Y => by
      letI := Y.mΩ
      haveI := Y.prob
      exact integral_lawObs (hYu Y) d f
    rw [← h5 Z, ← h5 Y, h2]
  rw [← means_eq Z Y hd h4 d' f]
  exact h1

end NoFeller.Lim
