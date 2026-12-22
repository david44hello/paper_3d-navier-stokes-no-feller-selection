-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.PhysWeak
public import NoFeller.RayExists.MildRep

@[expose] public section

/-!
# The smooth periodic representative of a bounded similarity solution
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Derivatives of a function of time and space along an affine map. -/
theorem norm_iter_slice {FF : ℝ × E3 → E3} {SS : Set (ℝ × E3)} (hS : IsOpen SS) {nn : ℕ}
    (hF : ContDiffOn ℝ nn FF SS) (p0 : ℝ × E3) (LL : E3 →L[ℝ] ℝ × E3) (hL : ∀ y, p0 + LL y ∈ SS) (y : E3)
    {k : ℕ} (hk : k ≤ nn) : ‖iteratedFDeriv ℝ k (fun y => FF (p0 + LL y)) y‖
      ≤ ‖iteratedFDeriv ℝ k FF (p0 + LL y)‖ * ‖LL‖ ^ k := by
  set S' : Set (ℝ × E3) := (fun q => p0 + q) ⁻¹' SS
  have oS' : IsOpen S' := hS.preimage (by fun_prop)
  have hF' : ContDiffOn ℝ nn (fun q => FF (p0 + q)) S' :=
    hF.comp (by fun_prop) fun q hq => hq
  have pre : LL ⁻¹' S' = univ := eq_univ_of_forall hL
  have key := LL.iteratedFDerivWithin_comp_right hF' oS'.uniqueDiffOn
    (by rw [pre]; exact uniqueDiffOn_univ) (x := y) (hL y) (i := k) (by exact_mod_cast hk)
  rw [pre, iteratedFDerivWithin_univ] at key
  have e1 : (fun q => FF (p0 + q)) ∘ LL = fun y => FF (p0 + LL y) := rfl
  rw [e1] at key
  rw [key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)
  rw [iteratedFDerivWithin_of_isOpen k oS' (hL y), iteratedFDeriv_comp_add_left]

/-- Null sets in physical variables are null in similarity variables. -/
theorem ae_Phi {nu : ℝ} (hn : 0 < nu) {pp : ℝ × E3 → Prop}
    (h : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), pp p) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), pp (Phi nu p) := by
  set NN := toMeasurable (volume.prod volume) {p | ¬ pp p} with hN
  have mN : MeasurableSet NN := measurableSet_toMeasurable _ _
  have nN : (volume.prod volume) NN = 0 := by rw [hN, measure_toMeasurable]; exact h
  have h1 : ∀ᵐ r : ℝ, volume (Prod.mk r ⁻¹' NN) = 0 := Measure.measure_ae_null_of_prod_null nN
  -- pull back along the exponential
  have h2 : ∀ᵐ tau : ℝ, volume (Prod.mk (Real.exp tau) ⁻¹' NN) = 0 := by
    have ms : Measurable fun r : ℝ => volume (Prod.mk r ⁻¹' NN) := measurable_measure_prodMk_left mN
    have e2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp) (f' := Real.exp)
      MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun r => volume (Prod.mk r ⁻¹' NN))
    rw [image_univ, Real.range_exp, Measure.restrict_univ] at e2
    have z : ∫⁻ r in Ioi (0 : ℝ), volume (Prod.mk r ⁻¹' NN) = 0 := by
      rw [lintegral_eq_zero_iff ms]
      exact ae_restrict_of_ae h1
    rw [z] at e2
    have h3 := (lintegral_eq_zero_iff ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal |Real.exp x|).mul
      (ms.comp Real.measurable_exp))).1 e2.symm
    filter_upwards [h3] with tau ht
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero, Function.comp] at ht
    refine ht.resolve_left ?_
    rw [ENNReal.ofReal_eq_zero, not_le, abs_pos]; exact (Real.exp_pos _).ne'
  have mP : Measurable (Phi nu) := contDiff_Phi.continuous.measurable
  have key : (volume.prod volume) (Phi nu ⁻¹' NN) = 0 := by
    rw [Measure.measure_prod_null (mP mN)]
    filter_upwards [h2] with tau ht
    have h4 : ∀ᵐ x : E3, x ∉ Prod.mk (Real.exp tau) ⁻¹' NN := by
      rw [ae_iff]; simp only [not_not]; exact ht
    have h5 := ae_affine h4 0 (neg_ne_zero.2 (lam_pos hn tau).ne')
    rw [ae_iff] at h5
    simp only [not_not, zero_sub, neg_smul, neg_neg] at h5
    exact h5
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) key
  exact subset_toMeasurable _ _ hq

/-- The similarity field of a physical field on `(0, 1)`. -/
noncomputable def simOf (nu : ℝ) (vv : ℝ → E3 → E3) (pp : ℝ × E3) : E3 :=
  (nu * lam nu pp.1) • Function.uncurry vv (Phi nu pp)

section
variable {nu per MM : ℝ} {UU : Fin 3 → ℝ → E3 → ℝ}

/-- The exponential times of the window. -/
theorem exp_mem {tau a b : ℝ} (h : tau ∈ Ioo a b) : Real.exp tau ∈ Ioo (Real.exp a) (Real.exp b) :=
  ⟨Real.exp_lt_exp.2 h.1, Real.exp_lt_exp.2 h.2⟩

/-- The upgrade of a bounded weak solution to a smooth periodic one. The bounds for the derivatives in
space depend on the viscosity, the supremum bound and the order only. -/
theorem exists_upgrade (hn : 0 < nu) (hM : 0 ≤ MM) : ∃ CC : ℕ → ℝ, ∀ per, 0 < per → per ≤ 1 →
    ∀ UU, SimWeak nu per MM UU → ∃ Us : ℝ → E3 → E3, ContDiff ℝ ∞ (Function.uncurry Us) ∧
      (∀ tau, Us (tau + per) = Us tau) ∧
      (∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), ∀ i, Us p.1 p.2 i = UU i p.1 p.2) ∧
      (∀ k tau y, ‖iteratedFDeriv ℝ k (Us tau) y‖ ≤ CC k) ∧
      ∃ (vv : ℝ → E3 → E3) (M1 : ℝ), 0 ≤ M1 ∧ Mild KO (Real.exp (-3)) 1 M1 vv ∧
        (∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ Ioo (Real.exp (-3)) 1 →
          ∀ i, vv p.1 p.2 i = phys nu UU i p.1 p.2) ∧
        ∀ tau ∈ Ioo (-(5 / 2) : ℝ) 0, ∀ y, Us tau y = simOf nu vv (tau, y) := by
  set s0 := Real.exp (-4)
  set M1 := (√(nu * s0))⁻¹ * MM
  have s00 : 0 < s0 := Real.exp_pos _
  have M10 : 0 ≤ M1 := by positivity
  have t34 : Real.exp (-3) < Real.exp (-(5 / 2)) := Real.exp_lt_exp.2 (by norm_num)
  choose LL hLL hsm using fun n : ℕ => exists_smooth n E3 (MM := 3 * M1) (aa := Real.exp (-3))
    (aa' := Real.exp (-(5 / 2))) ker_KO (by positivity) t34
  let BB : ℕ → ℝ := fun k => (LL k * ENNReal.ofReal (3 * M1)).toReal
  refine ⟨fun k => (nu * lam nu 0) * (BB k * (lam nu 0) ^ k), fun per hP hP1 UU h => ?_⟩
  have hw := h.physWeak hn hP
  -- the bound of the physical field
  have hb : ∀ i, ∀ t ∈ Ioo s0 1, ∀ x, |phys nu UU i t x| ≤ M1 := by
    intro i t ht x
    rw [phys, indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨s00.trans ht.1, ht.2⟩), abs_mul,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (h.bd _ _ _) (abs_nonneg _) (by positivity)
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.1.le hn.le))
  have s01 : s0 < Real.exp (-3) := Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨s1, hs1, hs2, hs3, vv, hv, hae⟩ := hw.exists_rep s00.le (by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)) M10 hb (sub_pos.2 s01)
  have hv3 : Mild KO (Real.exp (-3)) 1 (3 * M1) vv := hv.mono (by linarith) le_rfl
  -- smoothness of the physical field
  set S1 := Ioo (Real.exp (-(5 / 2))) 1 ×ˢ (univ : Set E3)
  have oS1 : IsOpen S1 := isOpen_Ioo.prod isOpen_univ
  have sv : ∀ n : ℕ, ContDiffOn ℝ n (Function.uncurry vv) S1 := fun n => (hsm n 1 vv hv3).1
  have bvd : ∀ k, ∀ p ∈ S1, ‖iteratedFDeriv ℝ k (Function.uncurry vv) p‖ ≤ BB k := by
    intro k p hp
    have h1 := (hsm k 1 vv hv3).2 supN isNorm_sup (ENNReal.ofReal (3 * M1)) ENNReal.ofReal_ne_top
      (fun t ht => sup_le_of_le (hv3.le t ht)) k le_rfl p.1 hp.1
    have h2 := (le_iSup (fun x => ‖iteratedFDeriv ℝ k (Function.uncurry vv) (p.1, x)‖ₑ) p.2).trans h1
    have hfin : LL k * ENNReal.ofReal (3 * M1) ≠ ⊤ := ENNReal.mul_ne_top (hLL k) ENNReal.ofReal_ne_top
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  -- the similarity field on the window
  set W := Ioo (-(5 / 2) : ℝ) 0
  have oW : IsOpen (W ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  have PW : ∀ {p : ℝ × E3}, p.1 ∈ W → Phi nu p ∈ S1 := fun hp =>
    ⟨by have := exp_mem hp; rwa [Real.exp_zero] at this, mem_univ _⟩
  have sW : ∀ n : ℕ, ContDiffOn ℝ n (simOf nu vv) (W ×ˢ univ) := fun n => by
    have c1 : ContDiff ℝ n fun p : ℝ × E3 => nu * lam nu p.1 :=
      (contDiff_const.mul (contDiff_lam.comp contDiff_fst)).of_le (by exact_mod_cast le_top)
    have c2 : ContDiff ℝ n (Phi nu) := contDiff_Phi.of_le (by exact_mod_cast le_top)
    exact c1.contDiffOn.smul ((sv n).comp c2.contDiffOn fun p hp => PW hp.1)
  have cW : ContinuousOn (simOf nu vv) (W ×ˢ univ) := (sW 0).continuousOn
  -- agreement with the given field
  have ae1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 ∈ W →
      ∀ i, simOf nu vv p i = UU i p.1 p.2 := by
    filter_upwards [ae_Phi hn hae] with p hp hpW i
    have h1 := exp_mem hpW
    rw [Real.exp_zero] at h1
    have h2 : (Phi nu p).1 ∈ Ioo s1 1 := ⟨by
      simp only [Phi]
      have : Real.exp (-3) < Real.exp p.1 := t34.trans h1.1
      linarith, h1.2⟩
    have h3 := hp h2 i
    rw [phys_Phi hn UU i hpW.2 p.2, simOf, PiLp.smul_apply, smul_eq_mul]
    congr 1
  have shiftae : ∀ m : ℤ, ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure E3)), p.1 + m * per ∈ W →
      ∀ i, simOf nu vv (p.1 + m * per, p.2) i = UU i p.1 p.2 := by
    intro m
    have mp : MeasurePreserving (fun p : ℝ × E3 => ((p.1 + m * per, p.2) : ℝ × E3))
        ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
      (measurePreserving_add_right volume (m * per)).prod (MeasurePreserving.id volume)
    filter_upwards [mp.quasiMeasurePreserving.ae ae1] with p hp hW i
    rw [hp hW i, h.periodic_int]
  -- the field is periodic inside the window
  have cons : ∀ (m : ℤ) (t : ℝ) (y : E3), t ∈ W → t + m * per ∈ W →
      simOf nu vv (t + m * per, y) = simOf nu vv (t, y) := by
    intro m t y ht hm
    set Vm : Set (ℝ × E3) := {p | p.1 ∈ W ∧ p.1 + m * per ∈ W}
    have oV : IsOpen Vm := (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × E3 => p.1 + m * per))
    have c1 : ContinuousOn (fun p : ℝ × E3 => simOf nu vv (p.1 + m * per, p.2)) Vm :=
      cW.comp (f := fun p : ℝ × E3 => ((p.1 + m * per, p.2) : ℝ × E3)) (by fun_prop)
        fun p hp => ⟨hp.2, mem_univ _⟩
    have c2 : ContinuousOn (fun p : ℝ × E3 => simOf nu vv p) Vm := cW.mono fun p hp => ⟨hp.1, mem_univ _⟩
    have eq := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ).prod (volume : Measure E3))
      (U := Vm) (f := fun p : ℝ × E3 => simOf nu vv (p.1 + m * per, p.2)) (g := fun p => simOf nu vv p)
      ((ae_restrict_iff' oV.measurableSet).2 (by
        filter_upwards [ae1, shiftae m] with p h1 h2 hp
        ext i
        rw [h2 hp.2 i, h1 hp.1 i])) oV c1 c2
    exact eq (show (t, y) ∈ Vm from ⟨ht, hm⟩)
  let rr : ℝ → ℝ := toIcoMod hP (-1 - per)
  have rW : ∀ t, rr t ∈ W := fun t => by
    have := toIcoMod_mem_Ico hP (-1 - per) t
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have rs : ∀ t, rr t = t + (-(toIcoDiv hP (-1 - per) t : ℤ) : ℤ) * per := fun t => by
    simp only [rr]
    rw [← self_sub_toIcoDiv_zsmul hP (-1 - per) t, zsmul_eq_mul]; push_cast; ring
  let Us : ℝ → E3 → E3 := fun t y => simOf nu vv (rr t, y)
  have key : ∀ (m : ℤ) (t : ℝ), t + m * per ∈ W → ∀ y, Us t y = simOf nu vv (t + m * per, y) := by
    intro m t hm y
    simp only [Us]
    have h1 := cons (-(toIcoDiv hP (-1 - per) t : ℤ) - m) (t + m * per) y hm (by
      have := rW t
      rw [rs t] at this
      push_cast at this ⊢
      convert this using 1; ring)
    rw [← h1]
    congr 2
    rw [rs t]; push_cast; ring
  refine ⟨Us, ?_, fun tau => ?_, ?_, fun k tau y => ?_, vv, 3 * M1, by positivity, hv3, ?_, fun tau ht y => ?_⟩
  · -- smoothness
    rw [contDiff_infty]
    intro n
    rw [contDiff_iff_contDiffAt]
    intro p
    set m : ℤ := -(toIcoDiv hP (-1 - per) p.1 : ℤ)
    have hm : p.1 + m * per ∈ W := by rw [← rs]; exact rW _
    have c1 : ContDiffAt ℝ n (simOf nu vv) (p.1 + m * per, p.2) :=
      (sW n).contDiffAt (oW.mem_nhds ⟨hm, mem_univ _⟩)
    have c2 : ContDiffAt ℝ n (fun q : ℝ × E3 => simOf nu vv (q.1 + m * per, q.2)) p :=
      ContDiffAt.comp p (f := fun q : ℝ × E3 => ((q.1 + m * per, q.2) : ℝ × E3)) c1 (by fun_prop)
    refine c2.congr_of_eventuallyEq ?_
    have o1 : {q : ℝ × E3 | q.1 + m * per ∈ W} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun q : ℝ × E3 => q.1 + m * per)).mem_nhds hm
    filter_upwards [o1] with q hq using key m q.1 hq q.2
  · funext y
    simp only [Us, rr, toIcoMod_add_right]
  · -- agreement almost everywhere
    filter_upwards [ae_all_iff.2 shiftae] with p hp i
    set m : ℤ := -(toIcoDiv hP (-1 - per) p.1 : ℤ)
    have hm : p.1 + m * per ∈ W := by rw [← rs]; exact rW _
    rw [key m p.1 hm p.2]
    exact hp m hm i
  · -- the bounds
    have hr := rW tau
    have hr2 := toIcoMod_mem_Ico hP (-1 - per) tau
    have l0 := lam_pos hn (rr tau)
    have ll : lam nu (rr tau) ≤ lam nu 0 := by
      simp only [lam]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := hr.2
      linarith
    set LL0 : E3 →L[ℝ] ℝ × E3 := (ContinuousLinearMap.inr ℝ ℝ E3).comp (lam nu (rr tau) • ContinuousLinearMap.id ℝ E3)
    have nL : ‖LL0‖ ≤ lam nu 0 := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_ : ‖LL0‖ ≤ lam nu (rr tau)).trans ll
      simp only [LL0, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.inr_apply, Prod.norm_def, norm_zero, norm_smul]
      rw [Real.norm_of_nonneg l0.le, max_eq_right (by positivity)]
    have e1 : ∀ y, ((Real.exp (rr tau), 0) : ℝ × E3) + LL0 y = Phi nu (rr tau, y) := fun y => by
      simp [LL0, Phi]
    have hin : ∀ y, ((Real.exp (rr tau), 0) : ℝ × E3) + LL0 y ∈ S1 := fun y => by
      rw [e1]; exact PW hr
    have s1 := norm_iter_slice oS1 (sv k) (Real.exp (rr tau), 0) LL0 hin y le_rfl
    simp only [e1] at s1
    have fe : Us tau = (nu * lam nu (rr tau)) • fun y => Function.uncurry vv (Phi nu (rr tau, y)) := rfl
    have cs : ContDiffAt ℝ k (fun y => Function.uncurry vv (Phi nu (rr tau, y))) y := by
      have : ContDiffAt ℝ k (Function.uncurry vv) (Phi nu (rr tau, y)) :=
        (sv k).contDiffAt (oS1.mem_nhds (PW hr))
      have c2 : ContDiff ℝ k fun y : E3 => Phi nu (rr tau, y) :=
        (contDiff_Phi.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast le_top)
      exact this.comp y c2.contDiffAt
    rw [fe, iteratedFDeriv_const_smul_apply cs, norm_smul, Real.norm_of_nonneg (by positivity)]
    have b0 : 0 ≤ BB k := ENNReal.toReal_nonneg
    beta_reduce
    refine mul_le_mul (mul_le_mul_of_nonneg_left ll hn.le) (s1.trans ?_) (norm_nonneg _)
      (mul_nonneg hn.le (lam_pos hn 0).le)
    exact mul_le_mul (bvd k _ (PW hr (p := (rr tau, y)))) (pow_le_pow_left₀ (norm_nonneg _) nL k)
      (by positivity) b0
  · filter_upwards [hae] with p hp h1
    exact hp ⟨by linarith [h1.1], h1.2⟩
  · have := key 0 tau (by simpa using ht) y
    simpa using this

end

end NoFeller.Ray
