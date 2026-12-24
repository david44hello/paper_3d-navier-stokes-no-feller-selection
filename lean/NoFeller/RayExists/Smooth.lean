-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.RayExists.TimeStep

@[expose] public section

/-!
# Bounded mild solutions are smooth in time and space
-/

namespace NoFeller.Ray

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The derivative in time composed with the projection to the time. -/
noncomputable def joinT (VV : Type) [NormedAddCommGroup VV] [NormedSpace ℝ VV] :
    (VV × (ℝ →L[ℝ] VV)) →L[ℝ] (ℝ × E3 →L[ℝ] VV) :=
  (((ContinuousLinearMap.compL ℝ (ℝ × E3) ℝ VV).flip (ContinuousLinearMap.fst ℝ ℝ E3))).comp
    (ContinuousLinearMap.snd ℝ VV (ℝ →L[ℝ] VV))

/-- The derivative in space composed with the projection to the space. -/
noncomputable def joinX (VV : Type) [NormedAddCommGroup VV] [NormedSpace ℝ VV] :
    (VV × (E3 →L[ℝ] VV)) →L[ℝ] (ℝ × E3 →L[ℝ] VV) :=
  (((ContinuousLinearMap.compL ℝ (ℝ × E3) E3 VV).flip (ContinuousLinearMap.snd ℝ ℝ E3))).comp
    (ContinuousLinearMap.snd ℝ VV (E3 →L[ℝ] VV))

/-- Mild solutions are smooth after a positive time. In every norm in which the solution is bounded,
all its derivatives are bounded, with constants that depend on the kernel, the bound `M`, the order
and the two initial times only. -/
theorem exists_smooth : ∀ (nn : ℕ) (VV : Type) [NormedAddCommGroup VV] [NormedSpace ℝ VV]
    [FiniteDimensional ℝ VV] {KK : E3 → Bil VV} {kk : E3 → ℝ} {MM aa aa' : ℝ}, Ker KK kk → 0 ≤ MM →
    aa < aa' → ∃ LL : ℝ≥0∞, LL ≠ ⊤ ∧ ∀ bb vv, Mild KK aa bb MM vv →
      ContDiffOn ℝ nn (Function.uncurry vv) (Ioo aa' bb ×ˢ univ) ∧
      ∀ NN, IsNorm NN → ∀ BB : ℝ≥0∞, BB ≠ ⊤ → (∀ t ∈ Ioo aa bb, NN (fun x => ‖vv t x‖ₑ) ≤ BB) →
        ∀ k ≤ nn, ∀ t ∈ Ioo aa' bb,
          NN (fun x => ‖iteratedFDeriv ℝ k (Function.uncurry vv) (t, x)‖ₑ) ≤ LL * BB := by
  intro nn
  induction nn with
  | zero =>
    intro VV _ _ _ KK kk MM aa aa' hK hM ha
    refine ⟨1, by norm_num, fun bb vv h => ⟨?_, fun NN hN BB hB hb k hk t ht => ?_⟩⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact h.cont.mono (prod_mono (Ioo_subset_Ioo_left ha.le) subset_rfl)
    · obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [one_mul]
      refine le_trans (le_of_eq ?_) (hb t ⟨ha.trans ht.1, ht.2⟩)
      congr 1; funext x
      rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]; rfl
  | succ nn ih =>
    intro VV _ _ _ KK kk MM aa aa' hK hM ha
    have h01 : aa < aa + (aa' - aa) / 3 := by linarith
    have h12 : aa + (aa' - aa) / 3 < aa + 2 * (aa' - aa) / 3 := by linarith
    have h23 : aa + 2 * (aa' - aa) / 3 < aa' := by linarith
    set a1 := aa + (aa' - aa) / 3
    set a2 := aa + 2 * (aa' - aa) / 3
    obtain ⟨C3, hC3, hmix⟩ := exists_mixed hK hM h01
    obtain ⟨Mt, Lt, hMt, hLt, St⟩ := exists_time_step hK hM h01.le h12 hC3
    obtain ⟨Mx, Lx, hMx, hLx, Sx⟩ := exists_space_step hK hM (h01.trans h12)
    obtain ⟨Kt, hKt, It⟩ := ih (VV × (ℝ →L[ℝ] VV)) (hK.ext (PP := ℝ)) hMt h23
    obtain ⟨Kx, hKx, Ix⟩ := ih (VV × (E3 →L[ℝ] VV)) (hK.ext (PP := E3)) hMx h23
    refine ⟨1 + (‖joinT VV‖ₑ * (Kt * Lt) + ‖joinX VV‖ₑ * (Kx * Lx)), ?_, fun bb vv h => ?_⟩
    · exact ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top hKt hLt),
          ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top hKx hLx)⟩⟩
    obtain ⟨mt, dt, nt⟩ := St bb vv h (hmix bb vv h)
    obtain ⟨mx, dx, nx⟩ := Sx bb vv h
    obtain ⟨ct, bt⟩ := It bb _ mt
    obtain ⟨cx, bx⟩ := Ix bb _ mx
    set vt := extF a2 bb vv (dti vv) with hvt
    set vx := extF a2 bb vv (dsp vv) with hvx
    have oS : IsOpen (Ioo aa' bb ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
    have oS2 : IsOpen (Ioo a2 bb ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
    have sub2 : Ioo aa' bb ×ˢ (univ : Set E3) ⊆ Ioo a2 bb ×ˢ univ :=
      prod_mono (Ioo_subset_Ioo_left h23.le) subset_rfl
    -- the total derivative
    have full : ∀ pp ∈ Ioo a2 bb ×ˢ (univ : Set E3), HasFDerivAt (Function.uncurry vv)
        (joinT VV (Function.uncurry vt pp) + joinX VV (Function.uncurry vx pp)) pp := by
      intro pp hp
      have nh := oS2.mem_nhds hp
      have c1 : ContinuousAt (Function.uncurry (dti vv)) pp := by
        have := (continuous_snd.comp_continuousOn mt.cont).continuousAt nh
        refine this.congr ?_
        filter_upwards [nh] with qq hq
        simp only [Function.comp, Function.uncurry, hvt]
        rw [extF_of_mem hq.1]
      have c2 : ContinuousAt (Function.uncurry (dsp vv)) pp := by
        have := (continuous_snd.comp_continuousOn mx.cont).continuousAt nh
        refine this.congr ?_
        filter_upwards [nh] with qq hq
        simp only [Function.comp, Function.uncurry, hvx]
        rw [extF_of_mem hq.1]
      have := (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := pp) (f := vv) (f₁ := dti vv)
        (f₂ := dsp vv) (by filter_upwards [nh] with qq hq using dt qq.1 hq.1 qq.2)
        (by filter_upwards [nh] with qq hq using dx qq.1 hq.1 qq.2) c1 c2).hasFDerivAt
      refine this.congr_fderiv (ContinuousLinearMap.ext fun ee => ?_)
      simp only [Function.uncurry, hvt, hvx]
      rw [extF_of_mem hp.1, extF_of_mem hp.1]
      rfl
    have fd : ∀ pp ∈ Ioo a2 bb ×ˢ (univ : Set E3), fderiv ℝ (Function.uncurry vv) pp
        = ((joinT VV) ∘ (Function.uncurry vt)) pp + ((joinX VV) ∘ (Function.uncurry vx)) pp :=
      fun pp hp => (full pp hp).fderiv
    have kt : ContDiffOn ℝ nn ((joinT VV) ∘ (Function.uncurry vt)) (Ioo aa' bb ×ˢ univ) :=
      (joinT VV).contDiff.comp_contDiffOn ct
    have kx : ContDiffOn ℝ nn ((joinX VV) ∘ (Function.uncurry vx)) (Ioo aa' bb ×ˢ univ) :=
      (joinX VV).contDiff.comp_contDiffOn cx
    refine ⟨?_, fun NN hN BB hB hb k hk t ht => ?_⟩
    · push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen oS]
      refine ⟨fun pp hp => (full pp (sub2 hp)).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by exact_mod_cast WithTop.coe_ne_top), ?_⟩
      exact (kt.add kx).congr fun pp hp => fd pp (sub2 hp)
    · rcases k with _ | k
      · refine le_trans (le_of_eq ?_) ((hb t ⟨ha.trans ht.1, ht.2⟩).trans
          (le_mul_of_one_le_left zero_le le_self_add))
        congr 1; funext x
        rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]; rfl
      have hk' : k ≤ nn := Nat.succ_le_succ_iff.1 hk
      have hcast : (k : WithTop ℕ∞) ≤ (nn : WithTop ℕ∞) := by exact_mod_cast hk'
      have bt' := bt NN hN (Lt * BB) (ENNReal.mul_ne_top hLt hB) (nt NN hN BB hB hb) k hk' t ht
      have bx' := bx NN hN (Lx * BB) (ENNReal.mul_ne_top hLx hB) (nx NN hN BB hB hb) k hk' t ht
      have meas : ∀ {WW : Type} [NormedAddCommGroup WW] [NormedSpace ℝ WW] {gg : ℝ × E3 → WW},
          ContDiffOn ℝ nn gg (Ioo aa' bb ×ˢ univ) →
          Measurable fun x : E3 => ‖iteratedFDeriv ℝ k gg (t, x)‖ₑ := by
        intro WW _ _ gg hg
        have c1 : ContinuousOn (iteratedFDeriv ℝ k gg) (Ioo aa' bb ×ˢ univ) := by
          refine (hg.continuousOn_iteratedFDerivWithin hcast oS.uniqueDiffOn).congr fun pp hp => ?_
          exact (iteratedFDerivWithin_of_isOpen k oS hp).symm
        have c2 : Continuous fun x : E3 => iteratedFDeriv ℝ k gg (t, x) :=
          continuousOn_univ.1 (c1.comp (f := fun x : E3 => (t, x)) (by fun_prop)
            fun x _ => ⟨ht, mem_univ _⟩)
        exact c2.enorm.measurable
      have pt : ∀ x : E3, ‖iteratedFDeriv ℝ (k + 1) (Function.uncurry vv) (t, x)‖ₑ
          ≤ ‖joinT VV‖ₑ * ‖iteratedFDeriv ℝ k (Function.uncurry vt) (t, x)‖ₑ
            + ‖joinX VV‖ₑ * ‖iteratedFDeriv ℝ k (Function.uncurry vx) (t, x)‖ₑ := by
        intro x
        have hp : (t, x) ∈ Ioo aa' bb ×ˢ (univ : Set E3) := ⟨ht, mem_univ _⟩
        have nh := oS.mem_nhds hp
        have a1 := (kt.contDiffAt nh).of_le hcast
        have a2 := (kx.contDiffAt nh).of_le hcast
        have e1 : iteratedFDeriv ℝ k (fderiv ℝ (Function.uncurry vv)) (t, x)
            = iteratedFDeriv ℝ k ((joinT VV) ∘ (Function.uncurry vt)) (t, x)
              + iteratedFDeriv ℝ k ((joinX VV) ∘ (Function.uncurry vx)) (t, x) := by
          rw [← iteratedFDeriv_add_apply a1 a2]
          refine (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (n := k) ?_).self_of_nhds
          filter_upwards [nh] with qq hq using fd qq (sub2 hq)
        have b1 := (joinT VV).norm_iteratedFDeriv_comp_left (ct.contDiffAt nh) hcast
        have b2 := (joinX VV).norm_iteratedFDeriv_comp_left (cx.contDiffAt nh) hcast
        simp only [← ofReal_norm]
        rw [← norm_iteratedFDeriv_fderiv, e1, ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add b1 b2))
      refine (hN.mono pt).trans ((hN.add ((meas ct).const_mul _) ((meas cx).const_mul _)).trans ?_)
      rw [hN.smul _ (meas ct), hN.smul _ (meas cx)]
      calc _ ≤ ‖joinT VV‖ₑ * (Kt * (Lt * BB)) + ‖joinX VV‖ₑ * (Kx * (Lx * BB)) := by gcongr
        _ = (‖joinT VV‖ₑ * (Kt * Lt) + ‖joinX VV‖ₑ * (Kx * Lx)) * BB := by ring
        _ ≤ _ := mul_le_mul_left le_add_self _

end NoFeller.Ray
