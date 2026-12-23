-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.LawsScheme.StepIneq
import Mathlib

@[expose] public section

/-!
# Measurability of the maps of the scheme

A measurable map with values in `L²` has a jointly measurable version. The transport term and the pressure
are products of a cut-off with maps that are continuous in the state.
-/

namespace NoFeller.Sch

open MeasureTheory Set Filter NoFeller.Stp NoFeller.Pth
open scoped ENNReal NNReal ContDiff Topology

/-! ### Joint versions -/

/-- **A jointly measurable version.** -/
theorem exists_joint {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    [SecondCountableTopology (Lp ℝ 2 μ)] {f : X → Lp ℝ 2 μ} (hf : StronglyMeasurable f) :
    ∃ g : X × Y → ℝ, Measurable g ∧ ∀ x, (fun y => g (x, y)) =ᵐ[μ] f x := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 μ)
  have hex : ∀ (k : ℕ) (x : X), ∃ n, ‖f x - d n‖ < (1 / 2 : ℝ) ^ k := fun k x => by
    obtain ⟨n, hn⟩ := hd.exists_dist_lt (f x) (by positivity : (0 : ℝ) < (1 / 2) ^ k)
    exact ⟨n, by rwa [dist_eq_norm] at hn⟩
  set N : ℕ → X → ℕ := fun k x => Nat.find (hex k x) with hN
  have hNm : ∀ k, Measurable (N k) := fun k =>
    measurable_find (hex k) fun n => measurableSet_lt (hf.sub stronglyMeasurable_const).norm.measurable measurable_const
  set G : ℕ → X × Y → ℝ := fun k p => d (N k p.1) p.2 with hG
  have hGm : ∀ k, Measurable (G k) := fun k => by
    have h1 : Measurable fun p : ℕ × Y => d p.1 p.2 :=
      measurable_from_prod_countable_right fun n => (Lp.stronglyMeasurable (d n)).measurable
    exact h1.comp (((hNm k).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p => limsup (fun k => G k p) atTop, Measurable.limsup hGm, fun x => ?_⟩
  have h1 : ∀ k, ∫⁻ y, ‖d (N k x) y - f x y‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
    intro k
    have h2 : ‖f x - d (N k x)‖ < (1 / 2 : ℝ) ^ k := Nat.find_spec (hex k x)
    have h3 : ‖d (N k x) - f x‖ₑ ^ 2 = ∫⁻ y, ‖d (N k x) y - f x y‖ₑ ^ 2 ∂μ := by
      rw [Lp.enorm_def, ← ENNReal.rpow_natCast, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
        (Lp.aestronglyMeasurable _), ← ENNReal.rpow_mul]
      simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        inv_mul_cancel₀, ENNReal.rpow_one]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (d (N k x)) (f x)] with y hy
      rw [hy, Pi.sub_apply, ENNReal.rpow_ofNat]
    rw [← h3, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖f x - d (N k x)‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hms : ∀ k, Measurable fun y => ‖d (N k x) y - f x y‖ₑ ^ 2 := fun k =>
    ((Lp.stronglyMeasurable (d (N k x))).sub (Lp.stronglyMeasurable (f x))).enorm.pow_const 2
  have h4 : ∫⁻ y, ∑' k, ‖d (N k x) y - f x y‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [lintegral_tsum fun k => (hms k).aemeasurable]
    refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  have h5 := ae_lt_top (Measurable.ennreal_tsum hms) h4.ne
  filter_upwards [h5] with y hy
  have h6 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have h7 : Tendsto (fun k => d (N k x) y) atTop (𝓝 (f x y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h8 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
    have h9 := (Real.continuous_sqrt.tendsto _).comp h8
    simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h9
    refine h9.congr fun k => ?_
    change √((‖d (N k x) y - f x y‖ₑ ^ 2).toReal) = ‖d (N k x) y - f x y‖
    rw [ENNReal.toReal_pow, toReal_enorm, Real.sqrt_sq (norm_nonneg _)]
  exact h7.limsup_eq

/-! ### Continuity in the state -/

variable {D : Dom} {ι : Type} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

instance (D : Dom) : SecondCountableTopology D.H :=
  haveI := separable_L2 D
  inferInstance

theorem second_S2 (D : Dom) : SecondCountableTopology (S2 D) := by
  haveI := separable_L2 D
  -- `S2` embeds isometrically in the fields
  have h : ∀ q : S2 D, ‖emb D 0 q‖ = ‖q‖ := fun q => by
    have h1 : ‖emb D 0 q‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_emb]
      congr 1
      apply Lp.ext
      filter_upwards [cmp_ae 0 (emb D 0 q), emb_ae 0 q] with x a b
      rw [a, b]; simp
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have hi : Isometry (emb D 0) := AddMonoidHomClass.isometry_of_norm _ h
  exact hi.isEmbedding.secondCountableTopology

/-- The product with a component of the mollified field is continuous in both factors. -/
theorem cont_bw_mul (n : ℕ) (i : Fin 3) :
    Continuous fun p : D.L2 × Lp G 2 D.vol => mulB D G (wt_bw n p.1 i).bd p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, g₀⟩
  have hC := cR_spec (D := D) n
  have hb : ∀ p : D.L2 × Lp G 2 D.vol, ‖mulB D G (wt_bw n p.1 i).bd p.2 - mulB D G (wt_bw n u₀ i).bd g₀‖
      ≤ cR D n * ‖p.1 - u₀‖ * ‖p.2‖ + cR D n * ‖u₀‖ * ‖p.2 - g₀‖ := by
    intro p
    have e : mulB D G (wt_bw n p.1 i).bd p.2 - mulB D G (wt_bw n u₀ i).bd g₀
        = mulB D G (wt_bw n (p.1 - u₀) i).bd p.2 + mulB D G (wt_bw n u₀ i).bd (p.2 - g₀) := by
      rw [map_sub, ← mulB_sub_apply (wt_bw n p.1 i).bd (wt_bw n u₀ i).bd (wt_bw n (p.1 - u₀) i).bd
        (fun x => bw_sub n p.1 u₀ i x) p.2]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_mulB_le _ (fun x => (bw_bounds hC _ i x).1) _)
      (norm_mulB_le _ (fun x => (bw_bounds hC _ i x).1) _))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have hcont : Continuous fun p : D.L2 × Lp G 2 D.vol =>
      cR D n * ‖p.1 - u₀‖ * ‖p.2‖ + cR D n * ‖u₀‖ * ‖p.2 - g₀‖ := by fun_prop
  have := hcont.tendsto (u₀, g₀)
  simpa using this

theorem cut_mul (q : Par ι) (u : D.H) (i : Fin 3) (g : Lp G 2 D.vol) :
    mulB D G ((adB_adv q u).wt i).bd g = cut q.m u • mulB D G (wt_bw q.n u.1 i).bd g := by
  apply Lp.ext
  filter_upwards [mulB_ae ((adB_adv q u).wt i).bd g, Lp.coeFn_smul (cut q.m u) (mulB D G (wt_bw q.n u.1 i).bd g),
    mulB_ae (wt_bw q.n u.1 i).bd g] with x a b c
  rw [a, b, Pi.smul_apply, c, smul_smul]; rfl

theorem measurable_cut (m : ℝ) : Measurable (cut m : D.H → ℝ) := by
  classical
  unfold cut
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const

theorem cont_vel (q : Par ι) : Continuous (vel q : D.H → D.H) := (vel q).continuous

theorem cont_gr (q : Par ι) (i : Fin 3) : Continuous fun z : D.H => gr q z i :=
  (ResG D q.τ i).continuous.comp continuous_subtype_val

theorem cont_ds (q : Par ι) : Continuous (ds q : D.H → ℝ) := by
  change Continuous fun z : D.H => ∑ i, ‖gr q z i‖ ^ 2
  exact continuous_finset_sum _ fun i _ => (continuous_pow 2).comp (cont_gr q i).norm

/-- The transport term without cut-off. -/
noncomputable def kick0 (q : Par ι) (z : D.H) : D.H :=
  D.sol.orthogonalProjection (∑ i, mulB D E3 (wt_bw q.n (vel q z).1 i).bd (gr q z i))

theorem kick_eq (q : Par ι) (z : D.H) : kick q z = cut q.m (vel q z) • kick0 q z := by
  apply Subtype.ext
  change D.sol.starProjection (adv (adB_adv q (vel q z)) (gr q z))
    = cut q.m (vel q z) • D.sol.starProjection (∑ i, mulB D E3 (wt_bw q.n (vel q z).1 i).bd (gr q z i))
  rw [← map_smul, Finset.smul_sum, adv]
  congr 1
  exact Finset.sum_congr rfl fun i _ => cut_mul q (vel q z) i (gr q z i)

theorem cont_kick0 (q : Par ι) : Continuous (kick0 q : D.H → D.H) := by
  have h1 : ∀ i, Continuous fun z : D.H => ((vel q z).1, gr q z i) := fun i =>
    (continuous_subtype_val.comp (cont_vel q)).prodMk (cont_gr q i)
  have h2 : ∀ i, Continuous fun z : D.H => mulB D E3 (wt_bw q.n (vel q z).1 i).bd (gr q z i) := fun i =>
    Continuous.comp (g := fun p : D.L2 × Lp E3 2 D.vol => mulB D E3 (wt_bw q.n p.1 i).bd p.2)
      (f := fun z : D.H => ((vel q z).1, gr q z i)) (cont_bw_mul q.n i) (h1 i)
  have h3 : Continuous fun z : D.H => ∑ i, mulB D E3 (wt_bw q.n (vel q z).1 i).bd (gr q z i) :=
    continuous_finset_sum _ fun i _ => h2 i
  exact Continuous.comp (g := fun w : D.L2 => D.sol.orthogonalProjection w) (ContinuousLinearMap.continuous _) h3

theorem measurable_kick (q : Par ι) : Measurable (kick q : D.H → D.H) := by
  have e : (kick q : D.H → D.H) = fun z => cut q.m (vel q z) • kick0 q z := funext (kick_eq q)
  rw [e]
  exact ((measurable_cut q.m).comp (cont_vel q).measurable).smul (cont_kick0 q).measurable

theorem measurable_adH (q : Par ι) : Measurable (adH q : D.H → D.H) :=
  (measurable_cut q.m).smul (mollH D q.n).continuous.measurable

/-- The pressure is a strongly measurable function of the velocity. -/
theorem stronglyMeasurable_pr (q : Par ι) : StronglyMeasurable (pr q : D.H → S2 D) := by
  have e : (pr q : D.H → S2 D) = fun u => cut q.m u • pressD D (WithLp.toLp 2 fun p : Fin 3 × Fin 3 =>
      mulB D ℝ (wt_bw q.n u.1 p.2).bd (cmp D p.1 u.1)) := by
    funext u
    rw [← map_smul]
    change pressD D (tens (adB_adv q u) u.1) = _
    congr 1
    refine PiLp.ext fun p => ?_
    exact cut_mul q u p.2 (cmp D p.1 u.1)
  rw [e]
  haveI := second_S2 D
  have h1 : ∀ i : Fin 3, Continuous fun u : D.H => (u.1, cmp D i u.1) := fun i =>
    continuous_subtype_val.prodMk ((cmp D i).continuous.comp continuous_subtype_val)
  have h2 : ∀ p : Fin 3 × Fin 3, Continuous fun u : D.H => mulB D ℝ (wt_bw q.n u.1 p.2).bd (cmp D p.1 u.1) := fun p =>
    Continuous.comp (g := fun r : D.L2 × Lp ℝ 2 D.vol => mulB D ℝ (wt_bw q.n r.1 p.2).bd r.2)
      (f := fun u : D.H => (u.1, cmp D p.1 u.1)) (cont_bw_mul q.n p.2) (h1 p.1)
  have h3 : Continuous fun u : D.H => (WithLp.toLp 2 fun p : Fin 3 × Fin 3 =>
      mulB D ℝ (wt_bw q.n u.1 p.2).bd (cmp D p.1 u.1) : T2 D) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi h2)
  have h4 : Continuous fun u : D.H => pressD D (WithLp.toLp 2 fun p : Fin 3 × Fin 3 =>
      mulB D ℝ (wt_bw q.n u.1 p.2).bd (cmp D p.1 u.1)) :=
    Continuous.comp (g := fun T : T2 D => pressD D T) (pressD D).continuous h3
  exact (measurable_cut q.m).stronglyMeasurable.smul h4.stronglyMeasurable

/-- A jointly measurable pressure. -/
theorem exists_pressure (q : Par ι) : ∃ g : D.H × E3 → ℝ, Measurable g ∧
    ∀ u, (fun x => g (u, x)) =ᵐ[D.vol] pr q u :=
  haveI := second_S2 D
  exists_joint (stronglyMeasurable_pr q)

/-! ### The noise and the next state -/

theorem cont_G (Φ : Diffusion D ι) (j : ι) : Continuous fun u : D.H => Φ.G u j := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  exact (lp.evalCLM ℝ (fun _ : ι => D.H) 2 j).continuous.comp hL.continuous

theorem cont_jmp (Φ : Diffusion D ι) (q : Par ι) : Continuous fun p : D.H × (ι → ℝ) => jmp Φ q p.1 p.2 := by
  refine continuous_finset_sum _ fun j _ => ?_
  exact ((continuous_apply j).comp continuous_snd).smul
    ((mollH D q.n).continuous.comp ((cont_G Φ j).comp ((cont_vel q).comp continuous_fst)))

theorem measurable_nxt [Countable ι] (Φ : Diffusion D ι) (q : Par ι) :
    Measurable fun p : D.H × (ι → ℝ) => nxt Φ q p.1 p.2 := by
  have h1 : Measurable fun p : D.H × (ι → ℝ) => (q.τ : ℝ) • kick q p.1 :=
    ((measurable_kick q).comp measurable_fst).const_smul (q.τ : ℝ)
  have h2 : Measurable fun p : D.H × (ι → ℝ) => vel q p.1 := (cont_vel q).measurable.comp measurable_fst
  exact (h2.add (cont_jmp Φ q).measurable).sub h1

end NoFeller.Sch
