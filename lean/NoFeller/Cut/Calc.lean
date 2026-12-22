-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Fluid

@[expose] public section

/-!
# Calculus of scalar functions on `ℝ³`

Partial derivatives, the Laplacian, integration by parts, and functions of time and space that are
smooth for times in an open set.
-/

namespace NoFeller.Cut

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

/-- The unit vectors. -/
noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

/-- The partial derivative of a scalar function. -/
noncomputable def dd (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (ee i)

/-- The Laplacian of a scalar function. -/
noncomputable def lap (f : E3 → ℝ) (x : E3) : ℝ := ∑ i, dd i (dd i f) x

/-- Smooth functions with compact support. -/
structure Cc (f : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

theorem diff_of_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

theorem smooth_dd {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (dd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_lap {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  ContDiff.sum fun i _ => smooth_dd (smooth_dd hf i) i

theorem smooth_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : E3 => x i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

theorem compact_dd {f : E3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (dd i f) := hf.fderiv_apply ℝ (ee i)

theorem tsupport_dd (f : E3 → ℝ) (i : Fin 3) : tsupport (dd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (ee i)

theorem tsupport_lap (f : E3 → ℝ) : tsupport (lap f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra h
  refine hx (Finset.sum_eq_zero fun i _ => ?_)
  by_contra h'
  exact h (tsupport_dd f i (tsupport_dd (dd i f) i (subset_tsupport _ h')))

theorem Cc.dd {f : E3 → ℝ} (hf : Cc f) (i : Fin 3) : Cc (dd i f) :=
  ⟨smooth_dd hf.smooth i, compact_dd hf.compact i⟩

theorem Cc.lap {f : E3 → ℝ} (hf : Cc f) : Cc (lap f) :=
  ⟨smooth_lap hf.smooth, hf.compact.mono' ((subset_tsupport _).trans (tsupport_lap f))⟩

theorem Cc.mul_left {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Cc g) : Cc fun x => f x * g x :=
  ⟨hf.mul hg.smooth, hg.compact.mul_left⟩

theorem Cc.mul_right {f g : E3 → ℝ} (hf : Cc f) (hg : ContDiff ℝ ∞ g) : Cc fun x => f x * g x :=
  ⟨hf.smooth.mul hg, hf.compact.mul_right⟩

theorem Cc.add {f g : E3 → ℝ} (hf : Cc f) (hg : Cc g) : Cc fun x => f x + g x :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩

theorem Cc.neg {f : E3 → ℝ} (hf : Cc f) : Cc fun x => -f x :=
  ⟨hf.smooth.neg, hf.compact.neg⟩

theorem Cc.sub {f g : E3 → ℝ} (hf : Cc f) (hg : Cc g) : Cc fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Cc.const_mul {f : E3 → ℝ} (hf : Cc f) (c : ℝ) : Cc fun x => c * f x :=
  Cc.mul_left contDiff_const hf

theorem Cc.zero : Cc fun _ => 0 := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem Cc.sum {ι : Type*} (S : Finset ι) {f : ι → E3 → ℝ} (hf : ∀ i, Cc (f i)) :
    Cc fun x => ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Cc.zero
  | insert a S ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

theorem Cc.integrable {f : E3 → ℝ} (hf : Cc f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

/-! ### Rules -/

theorem dd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) : dd i f x = dd i g x := by
  rw [dd, dd, h.fderiv_eq]

theorem dd_add {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    dd i (fun y => f y + g y) = fun x => dd i f x + dd i g x := by
  funext x
  rw [dd, fderiv_fun_add (diff_of_smooth hf x) (diff_of_smooth hg x)]; rfl

theorem dd_neg (f : E3 → ℝ) (i : Fin 3) : dd i (fun y => -f y) = fun x => -dd i f x := by
  funext x
  rw [dd, fderiv_fun_neg]; rfl

theorem dd_sub {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    dd i (fun y => f y - g y) = fun x => dd i f x - dd i g x := by
  funext x
  rw [dd, fderiv_fun_sub (diff_of_smooth hf x) (diff_of_smooth hg x)]; rfl

theorem dd_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    dd i (fun y => f y * g y) = fun x => dd i f x * g x + f x * dd i g x := by
  funext x
  rw [dd, fderiv_fun_mul (diff_of_smooth hf x) (diff_of_smooth hg x)]
  simp [dd]; ring

theorem dd_const_mul {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 3) :
    dd i (fun y => c * f y) = fun x => c * dd i f x := by
  funext x
  rw [dd, fderiv_const_mul (diff_of_smooth hf x)]; rfl

theorem dd_const (c : ℝ) (i : Fin 3) : dd i (fun _ => c) = fun _ => 0 := by
  funext x; simp [dd]

theorem dd_sum {ι : Type*} (S : Finset ι) {f : ι → E3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (i : Fin 3) : dd i (fun y => ∑ k ∈ S, f k y) = fun x => ∑ k ∈ S, dd i (f k) x := by
  funext x
  rw [dd, fderiv_fun_sum fun k _ => diff_of_smooth (hf k) x]
  simp [dd]

theorem dd_coord (i j : Fin 3) (x : E3) : dd i (fun y : E3 => y j) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : E3 => y j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  rw [dd, h.fderiv]
  simp [eq_comm]

theorem dd_comm {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : E3) :
    dd i (dd j f) x = dd j (dd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    diff_of_smooth (hf.fderiv_right (m := ∞) (by simp)) x
  have key : ∀ a b : Fin 3, dd a (dd b f) x = fderiv ℝ (fderiv ℝ f) x (ee a) (ee b) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ f y (ee b)) x (ee a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem dd_comm_fun {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    dd i (dd j f) = dd j (dd i f) := funext (dd_comm hf i j)

theorem lap_add {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (fun y => f y + g y) = fun x => lap f x + lap g x := by
  funext x
  simp only [lap, dd_add hf hg, dd_add (smooth_dd hf _) (smooth_dd hg _), Finset.sum_add_distrib]

theorem lap_sub {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (fun y => f y - g y) = fun x => lap f x - lap g x := by
  funext x
  simp only [lap, dd_sub hf hg, dd_sub (smooth_dd hf _) (smooth_dd hg _), Finset.sum_sub_distrib]

theorem lap_const_mul {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    lap (fun y => c * f y) = fun x => c * lap f x := by
  funext x
  simp only [lap, dd_const_mul hf, dd_const_mul (smooth_dd hf _), Finset.mul_sum]

theorem lap_sum {ι : Type*} (S : Finset ι) {f : ι → E3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) :
    lap (fun y => ∑ k ∈ S, f k y) = fun x => ∑ k ∈ S, lap (f k) x := by
  funext x
  simp only [lap, dd_sum S hf, dd_sum S fun k => smooth_dd (hf k) _]
  exact Finset.sum_comm

theorem lap_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (fun y => f y * g y)
      = fun x => lap f x * g x + 2 * ∑ i, dd i f x * dd i g x + f x * lap g x := by
  funext x
  have h : ∀ i, dd i (dd i fun y => f y * g y) x
      = dd i (dd i f) x * g x + 2 * (dd i f x * dd i g x) + f x * dd i (dd i g) x := by
    intro i
    rw [dd_mul hf hg, dd_add ((smooth_dd hf i).mul hg) (hf.mul (smooth_dd hg i)),
      dd_mul (smooth_dd hf i) hg, dd_mul hf (smooth_dd hg i)]
    ring
  simp only [lap, h, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

theorem dd_lap {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : dd i (lap f) = lap (dd i f) := by
  have h : lap f = fun y => ∑ j, dd j (dd j f) y := rfl
  rw [h, dd_sum _ fun k => smooth_dd (smooth_dd hf k) k]
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dd_comm (smooth_dd hf j), dd_comm_fun hf i j]

theorem dd_eq_zero {f : E3 → ℝ} {x : E3} (hx : x ∉ tsupport f) (i : Fin 3) : dd i f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_dd f i h)

theorem lap_eq_zero {f : E3 → ℝ} {x : E3} (hx : x ∉ tsupport f) : lap f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_lap f h)

/-! ### Translations and reflections -/

theorem dd_sub_right (f : E3 → ℝ) (x₀ : E3) (i : Fin 3) :
    dd i (fun y => f (y - x₀)) = fun x => dd i f (x - x₀) := by
  funext x
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (-x₀)
  simp only [← sub_eq_add_neg] at h
  rw [dd, h]; rfl

theorem dd_sub_left {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x₀ : E3) (i : Fin 3) :
    dd i (fun y => f (x₀ - y)) = fun x => -dd i f (x₀ - x) := by
  funext x
  have h1 : HasFDerivAt (fun y : E3 => x₀ - y) (-ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_sub x₀
  have h2 := (diff_of_smooth hf (x₀ - x)).hasFDerivAt.comp x h1
  have h3 : fderiv ℝ (fun y => f (x₀ - y)) x = _ := h2.fderiv
  rw [dd, h3]
  simp [dd]

theorem lap_sub_right (f : E3 → ℝ) (x₀ : E3) :
    lap (fun y => f (y - x₀)) = fun x => lap f (x - x₀) := by
  funext x
  simp only [lap, dd_sub_right]

theorem lap_sub_left {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x₀ : E3) :
    lap (fun y => f (x₀ - y)) = fun x => lap f (x₀ - x) := by
  funext x
  simp only [lap, dd_sub_left hf, dd_neg, dd_sub_left (smooth_dd hf _), neg_neg]

theorem Cc.sub_right {f : E3 → ℝ} (hf : Cc f) (x₀ : E3) : Cc fun x => f (x - x₀) :=
  ⟨hf.smooth.comp (contDiff_id.sub contDiff_const),
    hf.compact.comp_homeomorph (Homeomorph.subRight x₀)⟩

theorem Cc.sub_left {f : E3 → ℝ} (hf : Cc f) (x₀ : E3) : Cc fun x => f (x₀ - x) :=
  ⟨hf.smooth.comp (contDiff_const.sub contDiff_id),
    hf.compact.comp_homeomorph (Homeomorph.subLeft x₀)⟩

/-! ### Integration by parts -/

theorem integrable_mul_cc {f g : E3 → ℝ} (hf : Continuous f) (hg : Cc g) :
    Integrable fun x => f x * g x :=
  (hf.mul hg.smooth.continuous).integrable_of_hasCompactSupport hg.compact.mul_left

theorem ibp {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Cc g) (i : Fin 3) :
    ∫ x, f x * dd i g x = -∫ x, dd i f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_cc (smooth_dd hf i).continuous hg)
    (integrable_mul_cc hf.continuous (hg.dd i)) (integrable_mul_cc hf.continuous hg)
    (fun x _ => diff_of_smooth hf x) (fun x _ => diff_of_smooth hg.smooth x)

theorem ibp' {f g : E3 → ℝ} (hf : Cc f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ∫ x, f x * dd i g x = -∫ x, dd i f x * g x := by
  have h := ibp hg hf i
  simp only [mul_comm] at h ⊢
  linarith

theorem ibp_lap {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Cc g) :
    ∫ x, f x * lap g x = ∫ x, lap f x * g x := by
  simp only [lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_mul_cc hf.continuous ((hg.dd i).dd i),
    integral_finsetSum _ fun i _ => integrable_mul_cc (smooth_dd (smooth_dd hf i) i).continuous hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ibp hf (hg.dd i) i, ibp (smooth_dd hf i) hg i, neg_neg]

/-! ### Vector fields and components -/

theorem fderiv_apply_coord {v : E3 → E3} {x : E3} (hv : DifferentiableAt ℝ v x) (w : E3)
    (i : Fin 3) : fderiv ℝ v x w i = fderiv ℝ (fun y => v y i) x w := by
  have h : HasFDerivAt (fun y => v y i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (fderiv ℝ v x)) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x hv.hasFDerivAt
  rw [h.fderiv]; rfl

theorem smooth_comp {v : E3 → E3} (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ fun x => v x i := (smooth_coord i).comp hv

theorem smooth_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fin 3 → E → ℝ}
    {s : Set E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 fun i => f i x : E3)) s :=
  contDiffOn_euclidean.2 hf

theorem div3_eq {v : E3 → E3} (hv : ContDiff ℝ ∞ v) (x : E3) :
    div3 v x = ∑ i, dd i (fun y => v y i) x :=
  Finset.sum_congr rfl fun i _ => fderiv_apply_coord (diff_of_smooth hv x) _ i

theorem lap3_apply {v : E3 → E3} (hv : ContDiff ℝ ∞ v) (x : E3) (k : Fin 3) :
    lap3 v x k = lap (fun y => v y k) x := by
  rw [lap3, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ v z (EuclideanSpace.single i 1) :=
    (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [fderiv_apply_coord (diff_of_smooth h1 x)]
  have h2 : (fun y => fderiv ℝ v y (EuclideanSpace.single i 1) k) = dd i fun y => v y k :=
    funext fun y => fderiv_apply_coord (diff_of_smooth hv y) _ k
  rw [h2]; rfl

theorem fderiv_eq_sum {f : E3 → ℝ} (x w : E3) : fderiv ℝ f x w = ∑ j, w j * dd j f x := by
  have h : w = ∑ j, w j • ee j := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

theorem inner_eq_sum (v w : E3) : inner ℝ v w = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem abs_coord_le (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa using EuclideanSpace.norm_eq v ▸ PiLp.norm_apply_le v i

theorem norm_le_sum (v : E3) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

end NoFeller.Cut
