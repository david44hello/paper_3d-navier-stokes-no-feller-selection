-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Cut.Poincare
public import NoFeller.Cut.DefectBound
public import NoFeller.Cut.Riesz

@[expose] public section

/-!
# Localized fields on the three domains
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology ENNReal

variable (D : Dom)

theorem hB_sub_cube : hB ⊆ cube := fun x hx i => by
  have h1 := (abs_coord_le x i).trans_lt (mem_ball_zero_iff.1 hx)
  rw [abs_lt] at h1
  exact ⟨h1.1.le, h1.2⟩

theorem vol_ge : volume.restrict hB ≤ D.vol := by
  cases D
  · exact Measure.restrict_le_self
  · exact Measure.restrict_mono hB_sub_cube le_rfl
  · exact Measure.restrict_mono hB_sub_cube le_rfl

theorem vol_le : D.vol ≤ volume := by
  cases D
  · exact le_rfl
  · exact Measure.restrict_le_self
  · exact Measure.restrict_le_self

theorem integral_vol {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F}
    (h : ∀ x ∉ hB, f x = 0) : ∫ x, f x ∂D.vol = ∫ x, f x := by
  have h1 : ∀ x ∉ cube, f x = 0 := fun x hx => h x fun h' => hx (hB_sub_cube h')
  cases D
  · rfl
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero h1
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero h1

theorem cube_sub_ball : cube ⊆ closedBall (0 : E3) 2 := fun x hx => by
  rw [mem_closedBall_zero_iff]
  refine (norm_le_sum x).trans ?_
  have h : ∀ i, |x i| ≤ 1 / 2 := fun i => abs_le.2 ⟨(hx i).1, (hx i).2.le⟩
  calc ∑ i, |x i| ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ ≤ 2 := by norm_num

/-! ### The space of tests and the gradient map -/

theorem div3_add {f g : E3 → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E3) :
    div3 (f + g) x = div3 f x + div3 g x := by
  simp only [div3]
  rw [fderiv_add (diff_of_smooth hf x) (diff_of_smooth hg x), ← Finset.sum_add_distrib]
  rfl

theorem div3_smul {f : E3 → E3} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : E3) :
    div3 (c • f) x = c * div3 f x := by
  simp only [div3]
  rw [fderiv_const_smul (diff_of_smooth hf x), Finset.mul_sum]
  rfl

/-- The solenoidal tests as a vector space. -/
def Tst : Submodule ℝ (E3 → E3) where
  carrier := {φ | D.IsSolTest φ}
  zero_mem' := by
    refine ⟨⟨contDiff_const, fun _ => HasCompactSupport.zero, fun _ _ _ => rfl⟩, fun x => ?_⟩
    simp [div3]
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨⟨hf.smooth.add hg.smooth, fun h => (hf.support h).add (hg.support h), fun h k x => ?_⟩,
      fun x => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, hf.periodic h, hg.periodic h]
    · rw [div3_add hf.smooth hg.smooth, hf', hg', add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨⟨contDiff_const.smul hf.smooth, fun h => (hf.support h).smul_left, fun h k x => ?_⟩,
      fun x => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, hf.periodic h]
    · rw [div3_smul hf.smooth, hf', mul_zero]

variable {D}

theorem memLp_of_test {G : E3 → E3} (hG : Continuous G)
    (hc : D = .space → HasCompactSupport G) : MemLp G 2 D.vol := by
  have torus : MemLp G 2 (volume.restrict cube) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 2).exists_bound_of_continuousOn hG.continuousOn
    have hfin : volume cube < ⊤ :=
      (measure_mono cube_sub_ball).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict cube) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hcm : MeasurableSet cube := by
      have : cube = ⋂ i, (fun x : E3 => x i) ⁻¹' Ico (-(1 / 2) : ℝ) (1 / 2) := by
        ext x; simp [cube]
      rw [this]
      exact MeasurableSet.iInter fun i => (smooth_coord i).continuous.measurable measurableSet_Ico
    exact MemLp.of_bound hG.aestronglyMeasurable M (by
      filter_upwards [ae_restrict_mem hcm] with x hx using hM x (cube_sub_ball hx))
  cases D
  · have h1 : MemLp G 2 volume := hG.memLp_of_hasCompactSupport (hc rfl)
    exact h1
  · exact torus
  · exact torus

/-- The directional derivative of a test. -/
noncomputable def pdv (φ : E3 → E3) (j : Fin 3) (x : E3) : E3 :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

theorem memLp_pdv {φ : E3 → E3} (hφ : D.IsSolTest φ) (j : Fin 3) : MemLp (pdv φ j) 2 D.vol :=
  memLp_of_test ((hφ.1.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    fun h => (hφ.1.support h).fderiv_apply ℝ _

/-- The gradient of a test as an element of `L²`. -/
noncomputable def gradMap (D : Dom) : Tst D →ₗ[ℝ] PiLp 2 fun _ : Fin 3 => D.L2 where
  toFun φ := WithLp.toLp 2 fun j => (memLp_pdv φ.2 j).toLp (pdv φ j)
  map_add' φ ψ := by
    refine PiLp.ext fun j => ?_
    change (memLp_pdv (φ + ψ).2 j).toLp _ = (memLp_pdv φ.2 j).toLp _ + (memLp_pdv ψ.2 j).toLp _
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    have e : ((φ + ψ : Tst D) : E3 → E3) = (φ : E3 → E3) + (ψ : E3 → E3) := rfl
    rw [pdv, e, fderiv_add (diff_of_smooth φ.2.1.smooth x) (diff_of_smooth ψ.2.1.smooth x)]
    rfl
  map_smul' c φ := by
    refine PiLp.ext fun j => ?_
    change (memLp_pdv (c • φ).2 j).toLp _ = c • (memLp_pdv φ.2 j).toLp _
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    have e : ((c • φ : Tst D) : E3 → E3) = c • (φ : E3 → E3) := rfl
    rw [pdv, e, fderiv_const_smul (diff_of_smooth φ.2.1.smooth x)]
    rfl

theorem gradMap_norm (φ : Tst D) (i j : Fin 3) :
    eLpNorm (dd j fun x => (φ : E3 → E3) x i) 2 (volume.restrict hB)
      ≤ ENNReal.ofReal ‖gradMap D φ‖ := by
  have h1 : ‖(memLp_pdv φ.2 j).toLp (pdv φ j)‖ ≤ ‖gradMap D φ‖ :=
    PiLp.norm_apply_le (gradMap D φ) j
  rw [Lp.norm_toLp] at h1
  have h2 : eLpNorm (pdv φ j) 2 D.vol ≤ ENNReal.ofReal ‖gradMap D φ‖ := by
    rw [← ENNReal.ofReal_toReal (memLp_iff.1 (memLp_pdv φ.2 j)).ne]
    exact ENNReal.ofReal_le_ofReal h1
  refine (eLpNorm_mono (smooth_dd (smooth_comp φ.2.1.smooth i) j).continuous.aestronglyMeasurable
    fun x => ?_).trans ((eLpNorm_mono_measure (pdv φ j) (vol_ge D)).trans h2)
  have e : dd j (fun x => (φ : E3 → E3) x i) x = pdv φ j x i :=
    (fderiv_apply_coord (diff_of_smooth φ.2.1.smooth x) _ i).symm
  rw [e]; exact abs_coord_le _ i

/-- The pairing of a tensor with the gradient of a test. -/
theorem inner_gradMap (d : PiLp 2 fun _ : Fin 3 => D.L2) (φ : Tst D) :
    inner ℝ d (gradMap D φ) = ∫ x, ∑ j, inner ℝ (d j x)
      (fderiv ℝ (φ : E3 → E3) x (EuclideanSpace.single j 1)) ∂D.vol := by
  have e1 : ∀ j, inner ℝ (d j) ((memLp_pdv φ.2 j).toLp (pdv φ j))
      = ∫ x, inner ℝ (d j x) (pdv φ j x) ∂D.vol := fun j => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pdv φ.2 j).coeFn_toLp] with x hx
    rw [hx]
  have hi : ∀ j, Integrable (fun x => inner ℝ (d j x) (pdv φ j x)) D.vol := fun j => by
    refine (L2.integrable_inner (𝕜 := ℝ) (d j) ((memLp_pdv φ.2 j).toLp (pdv φ j))).congr ?_
    filter_upwards [(memLp_pdv φ.2 j).coeFn_toLp] with x hx
    rw [hx]
  rw [PiLp.inner_apply]
  change ∑ j, inner ℝ (d j) ((memLp_pdv φ.2 j).toLp (pdv φ j)) = _
  simp only [e1]
  exact (integral_finsetSum _ fun j _ => hi j).symm

/-! ### Fields with support in the ball -/

/-- A smooth solenoidal field that vanishes off the ball of radius `R`. -/
structure Loc (R : ℝ) (V : Fin 3 → E3 → ℝ) : Prop where
  cc : ∀ i, Cc (V i)
  off : ∀ i x, R < ‖x‖ → V i x = 0
  div : ∀ x, ∑ i, dd i (V i) x = 0

variable {R : ℝ} {V : Fin 3 → E3 → ℝ}

theorem Loc.orth (h : Loc R V) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∑ i, ∫ x, V i x * dd i g x = 0 := by
  have e : ∀ i, ∫ x, V i x * dd i g x = -∫ x, dd i (V i) x * g x := fun i => ibp' (h.cc i) hg i
  simp only [e]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => by
    simpa only [mul_comm] using integrable_mul_cc hg.continuous ((h.cc i).dd i)]
  simp only [← Finset.sum_mul, h.div, zero_mul, integral_zero, neg_zero]

theorem Loc.integral_zero (h : Loc R V) (i : Fin 3) : ∫ x, V i x = 0 := by
  have h1 := h.orth (smooth_coord i)
  simp only [dd_coord, mul_ite, mul_one, mul_zero] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1
  simpa using h1

theorem Loc.vec_off (h : Loc R V) {x : E3} (hx : R < ‖x‖) : vec V x = 0 := by
  ext i; rw [vec_apply, h.off i x hx]; rfl

theorem Loc.off_hB (h : Loc R V) (hR : R < 1 / 2) : ∀ x ∉ hB, vec V x = 0 := fun x hx => by
  rw [mem_ball_zero_iff, not_lt] at hx
  exact h.vec_off (by linarith)

theorem Loc.cont (h : Loc R V) : Continuous (vec V) :=
  (smooth_vec fun i => (h.cc i).smooth).continuous

theorem Loc.memLp (h : Loc R V) : MemLp (vec V) 2 D.vol :=
  memLp_of_test h.cont fun _ => compact_vec h.cc

theorem Loc.mem_sol (h : Loc R V) (hR : R < 1 / 2) :
    (h.memLp (D := D)).toLp (vec V) ∈ D.sol := by
  have key : ∀ g : E3 → ℝ, ContDiff ℝ ∞ g → ∀ w : E3 → E3,
      (∀ x, inner ℝ (w x) (vec V x) = ∑ i, V i x * dd i g x) →
      ∫ x, inner ℝ (w x) (vec V x) ∂D.vol = 0 := by
    intro g hg w hw
    rw [integral_vol D (f := fun x => inner ℝ (w x) (vec V x)) fun x hx => by
      rw [h.off_hB hR x hx, inner_zero_right]]
    simp only [hw]
    rw [integral_finsetSum _ fun i _ => by
      simpa only [mul_comm] using integrable_mul_cc (smooth_dd hg i).continuous (h.cc i)]
    exact h.orth hg
  rw [Dom.sol, Submodule.mem_orthogonal]
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rw [L2.inner_def]
    have toV : ∀ w : E3 → E3, f =ᵐ[D.vol] w →
        ∫ x, inner ℝ (f x) ((h.memLp (D := D)).toLp (vec V) x) ∂D.vol
          = ∫ x, inner ℝ (w x) (vec V x) ∂D.vol := fun w hw => by
      refine integral_congr_ae ?_
      filter_upwards [hw, (h.memLp (D := D)).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rcases hf with ⟨g, hg, hfg⟩ | ⟨_, c, hfc⟩
    · rw [toV _ hfg]
      refine key g hg.smooth _ fun x => ?_
      have h1 : inner ℝ (gradient g x) (vec V x) = fderiv ℝ g x (vec V x) :=
        InnerProductSpace.toDual_symm_apply
      rw [h1, fderiv_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [vec_apply]
    · rw [toV _ hfc]
      refine key (fun x => ∑ i, c i * x i) (ContDiff.sum fun i _ =>
        contDiff_const.mul (smooth_coord i)) _ fun x => ?_
      rw [inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dd_sum _ fun k => contDiff_const.mul (smooth_coord k)]
      simp only [dd_const_mul (smooth_coord _), dd_coord, vec_apply]
      simp [mul_comm]
  | zero => exact inner_zero_left _
  | add f g _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul c f _ h1 => rw [inner_smul_left, h1, mul_zero]

/-- The localized field as an element of `H`. -/
noncomputable def Loc.toH (D : Dom) (h : Loc R V) (hR : R < 1 / 2) : D.H :=
  ⟨(h.memLp (D := D)).toLp (vec V), h.mem_sol hR⟩

theorem Loc.toH_ae (h : Loc R V) (hR : R < 1 / 2) : (h.toH D hR).1 =ᵐ[D.vol] vec V :=
  (h.memLp (D := D)).coeFn_toLp

theorem eL_vec {V : Fin 3 → E3 → ℝ} (hV : ∀ i, Continuous (V i)) {N : ℝ}
    (h : ∀ i, eLpNorm (V i) 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm (vec V) 2 volume ≤ ENNReal.ofReal (3 * N) := by
  have hvc : Continuous (vec V) := by
    have := contDiff_euclidean (𝕜 := ℝ) (n := 0) (f := vec V)
    exact (this.2 fun i => contDiff_zero.2 (hV i)).continuous
  have h1 : eLpNorm (fun x => ∑ i, |V i x|) 2 volume ≤ ENNReal.ofReal (3 * N) :=
    eL_sum fun i => (eLpNorm_mono (hV i).abs.aestronglyMeasurable fun x => by simp).trans (h i)
  refine (eLpNorm_mono hvc.aestronglyMeasurable fun x => ?_).trans h1
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  exact norm_le_sum _

/-- The distance of two localized fields in `H`. -/
theorem Loc.dist_le {R' : ℝ} {V' : Fin 3 → E3 → ℝ} (h : Loc R V) (h' : Loc R' V') (hR : R < 1 / 2)
    (hR' : R' < 1 / 2) {N : ℝ} (hN : 0 ≤ N)
    (hd : ∀ i, eLpNorm (fun x => V i x - V' i x) 2 volume ≤ ENNReal.ofReal N) :
    ‖h.toH D hR - h'.toH D hR'‖ ≤ 3 * N := by
  have h1 := eL_vec (V := fun i x => V i x - V' i x)
    (fun i => (h.cc i).smooth.continuous.sub (h'.cc i).smooth.continuous) hd
  have e : (h.toH D hR - h'.toH D hR').1
      = ((h.memLp (D := D)).sub (h'.memLp (D := D))).toLp (vec V - vec V') :=
    (MemLp.toLp_sub (h.memLp (D := D)) (h'.memLp (D := D))).symm
  change ‖(h.toH D hR - h'.toH D hR').1‖ ≤ _
  rw [e, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (le_trans (le_of_eq ?_) ((eLpNorm_mono_measure _ (vol_le D)).trans h1))
  congr 1

theorem Loc.norm_le (h : Loc R V) (hR : R < 1 / 2) {N : ℝ} (hN : 0 ≤ N)
    (hd : ∀ i, eLpNorm (V i) 2 volume ≤ ENNReal.ofReal N) : ‖h.toH D hR‖ ≤ 3 * N := by
  have h1 := eL_vec (fun i => (h.cc i).smooth.continuous) hd
  change ‖(h.memLp (D := D)).toLp (vec V)‖ ≤ _
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((eLpNorm_mono_measure _ (vol_le D)).trans h1)

end NoFeller.Cut
