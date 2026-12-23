-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.PhysTools
import Mathlib

@[expose] public section

/-!
# Regularity in space

The difference quotients of a mild solution converge uniformly to the solution of the differentiated equation.
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open NavierStokesPrevalence.ForcedHeat (IsDeriv)
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### Difference quotients of coefficients -/

theorem hasDerivAt_line {ψ : Space3 → Space3} (hψ : ContDiff ℝ ∞ ψ) (l : Fin 3) (x : Space3) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (x + s • basis3 l)) (dk l ψ (x + s • basis3 l)) s := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • basis3 l) (basis3 l) s := by
    simpa using ((hasDerivAt_id s).smul_const (basis3 l)).const_add x
  exact (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1

theorem norm_dq_le {ψ : Space3 → Space3} (hψ : ContDiff ℝ ∞ ψ) (l : Fin 3) {C : ℝ} (hC : ∀ x, ‖dk l ψ x‖ ≤ C) (x : Space3) (h : ℝ) :
    ‖h⁻¹ • (ψ (x + h • basis3 l) - ψ x)‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => ψ (x + s • basis3 l))
    (fun s _ => (hasDerivAt_line hψ l x s).hasDerivWithinAt) (fun s _ => hC _) left_mem_uIcc right_mem_uIcc
  simp only [zero_smul, add_zero, sub_zero] at h1
  rw [norm_smul, norm_inv]
  rcases eq_or_ne h 0 with rfl | hh
  · simpa using hC0
  · rw [inv_mul_le_iff₀ (norm_pos_iff.2 hh), mul_comm]; exact h1

theorem norm_dq_sub_le {ψ : Space3 → Space3} (hψ : ContDiff ℝ ∞ ψ) (l : Fin 3) {C : ℝ} (hC : ∀ x, ‖dk l (dk l ψ) x‖ ≤ C) (x : Space3)
    {h : ℝ} (hh : h ≠ 0) : ‖h⁻¹ • (ψ (x + h • basis3 l) - ψ x) - dk l ψ x‖ ≤ C * |h| := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h0 : ∀ s ∈ uIcc (0 : ℝ) h, ‖dk l ψ (x + s • basis3 l) - dk l ψ x‖ ≤ C * |h| := by
    intro s hs
    have h1 := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => dk l ψ (x + s • basis3 l))
      (fun s _ => (hasDerivAt_line (contDiff_dk hψ l) l x s).hasDerivWithinAt) (fun s _ => hC _) left_mem_uIcc right_mem_uIcc
    simp only [zero_smul, add_zero, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have := abs_sub_left_of_mem_uIcc hs
    simpa using this
  have h1 := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => ψ (x + s • basis3 l) - s • dk l ψ x)
    (f' := fun s => dk l ψ (x + s • basis3 l) - dk l ψ x)
    (fun s _ => ((hasDerivAt_line hψ l x s).sub (by simpa using (hasDerivAt_id s).smul_const (dk l ψ x))).hasDerivWithinAt) h0
    left_mem_uIcc right_mem_uIcc
  simp only [zero_smul, add_zero, sub_zero] at h1
  have e : h⁻¹ • (ψ (x + h • basis3 l) - ψ x) - dk l ψ x = h⁻¹ • (ψ (x + h • basis3 l) - h • dk l ψ x - ψ x) := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]; abel
  rw [e, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hh), mul_comm]; exact h1

/-- The difference quotient of the flux. -/
theorem flux_dq {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) (e : Space3) (h : ℝ) (u : L2Field) :
    h⁻¹ • (trT e (fluxT V u) - fluxT V u) =
      fluxT V (h⁻¹ • (trF e u - u)) + fluxT (fun x => h⁻¹ • (V (x + e) - V x)) (trF e u) := by
  have hVe : Bdd (fun x => V (x + e)) C := ⟨hV.meas.comp (measurable_add_const e), fun x => hV.bound _⟩
  have hd : Bdd (fun x => h⁻¹ • (V (x + e) - V x)) (|h⁻¹| * (C + C)) := ⟨by have h1 := hVe.meas; have h2 := hV.meas; fun_prop, fun x => by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((hVe.sub hV).bound x) (abs_nonneg _)⟩
  rw [map_smul, map_sub]
  funext j k
  refine Lp.ext ?_
  have e1 : (h⁻¹ • (trT e (fluxT V u) - fluxT V u)) j k = h⁻¹ • (trS e (fluxT V u j k) - fluxT V u j k) := rfl
  have e2 : (h⁻¹ • (fluxT V (trF e u) - fluxT V u) + fluxT (fun x => h⁻¹ • (V (x + e) - V x)) (trF e u)) j k =
      h⁻¹ • (fluxT V (trF e u) j k - fluxT V u j k) + fluxT (fun x => h⁻¹ • (V (x + e) - V x)) (trF e u) j k := rfl
  rw [e1, e2]
  have hmp : MeasurePreserving (fun x : Space3 => x + e) volume volume := measurePreserving_add_right volume e
  have htr : ∀ᵐ x : Space3, ∀ i, trF e u x i = u (x + e) i := by
    have h1 : ∀ i, ∀ᵐ x : Space3, trF e u x i = u (x + e) i := fun i => by
      filter_upwards [compL2_ae i (trF e u), trS_ae e (compL2 i u), hmp.quasiMeasurePreserving.ae (compL2_ae i u)] with x a b c
      rw [← a, compL2_trF, b, c]
    exact eventually_all.2 h1
  filter_upwards [Lp.coeFn_smul h⁻¹ (trS e (fluxT V u j k) - fluxT V u j k), Lp.coeFn_sub (trS e (fluxT V u j k)) (fluxT V u j k),
    trS_ae e (fluxT V u j k), hmp.quasiMeasurePreserving.ae (fluxT_ae hV u j k), fluxT_ae hV u j k,
    Lp.coeFn_add (h⁻¹ • (fluxT V (trF e u) j k - fluxT V u j k)) (fluxT (fun x => h⁻¹ • (V (x + e) - V x)) (trF e u) j k),
    Lp.coeFn_smul h⁻¹ (fluxT V (trF e u) j k - fluxT V u j k), Lp.coeFn_sub (fluxT V (trF e u) j k) (fluxT V u j k),
    fluxT_ae hV (trF e u) j k, fluxT_ae hd (trF e u) j k, htr] with x a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c
  rw [a1, Pi.smul_apply, a2, Pi.sub_apply, a3, a4, a5, b1, Pi.add_apply, b2, Pi.smul_apply, b3, Pi.sub_apply, a5, b4, b5, c, c]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

theorem norm_ten_le_sum {g : Ten} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j k, ‖g j k‖ ≤ C) : ‖g‖ ≤ C := ten_norm_le hC h

theorem tendstoUniformlyOn_ten {X : Type*} {I : Set X} {g : ℕ → X → Ten} {g₀ : X → Ten}
    (h : ∀ j k, TendstoUniformlyOn (fun n x => g n x j k) (fun x => g₀ x j k) atTop I) : TendstoUniformlyOn g g₀ atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, ∀ j k, ∀ x ∈ I, dist (g₀ x j k) (g n x j k) < ε / 2 :=
    eventually_all.2 fun j => eventually_all.2 fun k => Metric.tendstoUniformlyOn_iff.1 (h j k) (ε / 2) (by positivity)
  filter_upwards [h1] with n hn x hx
  rw [dist_eq_norm]
  refine (ten_norm_le (g := g₀ x - g n x) (by positivity) fun j k => ?_).trans_lt (half_lt_self hε)
  have := hn j k x hx
  rw [dist_eq_norm] at this
  exact this.le

theorem continuousOn_flux {V : ℝ → Space3 → Space3} {I : Set ℝ} (hV : SCV V I) {y : ℝ → L2Field} (hy : ContinuousOn y I) :
    ContinuousOn (fun t => fluxT (V t) (y t)) I := ((regV_zero hy).flux hV).cont

/-- Mild solutions with convergent data and uniformly convergent sources converge. -/
theorem mild_cauchy {V : ℝ → Space3 → Space3} {q : ℕ → ℝ → L2Field} {R : ℕ → ℝ → Ten} {R₀ : ℝ → Ten} {a b : ℝ} {w₀ : L2Field}
    (hV : SCV V (Icc a b)) (hqm : ∀ n, MildPh (fun t => fluxT (V t) (q n t) + R n t) a b (q n))
    (hRc : ∀ n, ContinuousOn (R n) (Icc a b)) (hqa : Tendsto (fun n => q n a) atTop (𝓝 w₀)) (hRlim : TendstoUniformlyOn R R₀ atTop (Icc a b)) :
    ∃ p, MildPh (fun t => fluxT (V t) (p t) + R₀ t) a b p ∧ ∀ t ∈ Icc a b, Tendsto (fun n => q n t) atTop (𝓝 (p t)) := by
  obtain ⟨C, hC, hVb⟩ := hV.bdd
  have hqc : ∀ n, ContinuousOn (q n) (Icc a b) := fun n => (hqm n).cont
  set E := Real.exp (vRate (108 * C) * (b - a)) with hE
  have hcau : UniformCauchySeqOn q atTop (Icc a b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hE0 : 0 < E := Real.exp_pos _
    set S := 108 * Real.sqrt (b - a) with hS
    have hS0 : 0 ≤ S := by positivity
    set η := ε / (4 * E * (1 + S)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hqa.cauchySeq η hη0
    obtain ⟨N₂, hN₂⟩ := Metric.uniformCauchySeqOn_iff.1 hRlim.uniformCauchySeqOn η hη0
    refine ⟨max N₁ N₂, fun m hm n hn t ht => ?_⟩
    have hd : MildPh (fun t => fluxT (V t) (q m t - q n t) + (R m t - R n t)) a b fun t => q m t - q n t :=
      ((hqm m).sub (hqm n) ((continuousOn_flux hV (hqc m)).add (hRc m)) ((continuousOn_flux hV (hqc n)).add (hRc n))).congr
        (fun _ _ => rfl) fun t _ => by rw [map_sub]; abel
    have h1 := hd.bound hVb hC (continuousOn_flux hV ((hqc m).sub (hqc n))) ((hRc m).sub (hRc n)) (ρ := η) (fun t ht => by
      have := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn) t ht
      rw [dist_eq_norm] at this; exact this.le) t ht
    have h2 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    rw [dist_eq_norm] at h2 ⊢
    calc ‖q m t - q n t‖ ≤ 2 * (‖q m a - q n a‖ + S * η) * E := h1
      _ ≤ 2 * (η + S * η) * E := by gcongr
      _ = ε / 2 := by rw [hη]; field_simp; ring
      _ < ε := half_lt_self hε
  choose p hp using fun t : Icc a b => cauchySeq_tendsto_of_complete (hcau.cauchySeq t.2)
  set p' : ℝ → L2Field := fun t => if ht : t ∈ Icc a b then p ⟨t, ht⟩ else 0 with hp'
  have hpt : ∀ t ∈ Icc a b, Tendsto (fun n => q n t) atTop (𝓝 (p' t)) := fun t ht => by
    have e1 : p' t = p ⟨t, ht⟩ := dite_eq_left ht
    rw [e1]; exact hp ⟨t, ht⟩
  have hqu : TendstoUniformlyOn q p' atTop (Icc a b) := hcau.tendstoUniformlyOn_of_tendsto hpt
  refine ⟨p', ?_, hpt⟩
  refine MildPh.limit hqm (fun n => (continuousOn_flux hV (hqc n)).add (hRc n)) ?_ hqu
  refine TendstoUniformlyOn.add ?_ hRlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hqu (ε / (2 * C + 1)) (by positivity)] with n hn t ht
  have h1 := hn t ht
  rw [dist_eq_norm] at h1 ⊢
  rw [← map_sub]
  refine ((fluxT (V t)).le_of_opNorm_le (norm_fluxT_le (hVb t ht)) _).trans_lt ?_
  calc 2 * C * ‖p' t - q n t‖ ≤ 2 * C * (ε / (2 * C + 1)) := mul_le_mul_of_nonneg_left h1.le (by positivity)
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- The difference quotient of a field. -/
noncomputable def dqL (l : Fin 3) (h : ℝ) (u : L2Field) : L2Field := h⁻¹ • (trF (h • basis3 l) u - u)

/-- The difference quotient of a coefficient. -/
noncomputable def dqV (l : Fin 3) (h : ℝ) (V : Space3 → Space3) (x : Space3) : Space3 := h⁻¹ • (V (x + h • basis3 l) - V x)

/-- The average of the translates of a tensor. -/
noncomputable def avT (l : Fin 3) (h : ℝ) (g : Ten) : Ten := fun j k => avS l h (g j k)

theorem continuousOn_dqL (l : Fin 3) (h : ℝ) {z : ℝ → L2Field} {I : Set ℝ} (hz : ContinuousOn z I) : ContinuousOn (fun t => dqL l h (z t)) I := by
  have h1 := (((trF (h • basis3 l)).continuous.comp_continuousOn hz).sub hz).const_smul h⁻¹
  exact h1

theorem bdd_dqV {l : Fin 3} {V : Space3 → Space3} (hV : ContDiff ℝ ∞ V) {C₁ : ℝ} (hC : Bdd (dk l V) C₁) (h : ℝ) : Bdd (dqV l h V) C₁ := by
  refine ⟨?_, fun x => norm_dq_le hV l hC.bound x h⟩
  have h1 := hV.continuous.measurable
  unfold dqV; fun_prop

theorem norm_trF_sub {l : Fin 3} {h : ℝ} (hh : 0 < h) (u : L2Field) : ‖trF (h • basis3 l) u - u‖ = h * ‖dqL l h u‖ := by
  rw [dqL, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]

/-- The difference quotient of the source. -/
theorem source_dq {l : Fin 3} {V : Space3 → Space3} {C : ℝ} (hV : Bdd V C) (u : L2Field) {F Fl : Ten} (hF : ∀ j k, IsDS l (F j k) (Fl j k))
    {h : ℝ} (hh : h ≠ 0) : h⁻¹ • (trT (h • basis3 l) (fluxT V u + F) - (fluxT V u + F)) =
      fluxT V (dqL l h u) + (fluxT (dqV l h V) (trF (h • basis3 l) u) + avT l h Fl) := by
  have e1 : h⁻¹ • (trT (h • basis3 l) F - F) = avT l h Fl := by
    funext j k
    change h⁻¹ • (trS (h • basis3 l) (F j k) - F j k) = _
    rw [dq_eq (hF j k), smul_smul, inv_mul_cancel₀ hh, one_smul]; rfl
  have e2 : trT (h • basis3 l) (fluxT V u + F) = trT (h • basis3 l) (fluxT V u) + trT (h • basis3 l) F := by
    funext j k; exact map_add (trS (h • basis3 l)) _ _
  rw [e2, add_sub_add_comm, smul_add, e1, flux_dq hV, add_assoc]; rfl

theorem norm_avT_le {l : Fin 3} {h : ℝ} {g : Ten} : ‖avT l h g‖ ≤ ‖g‖ := by
  refine ten_norm_le (norm_nonneg _) fun j k => ?_
  have := (avS l h).le_of_opNorm_le (norm_avS_le l h) (g j k)
  rw [one_mul] at this
  exact this.trans (norm_cmp_apply_le j k g)

/-- The steps of the difference quotients. -/
noncomputable def stepH (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem stepH_pos (n : ℕ) : 0 < stepH n := by unfold stepH; positivity

theorem tendsto_stepH : Tendsto stepH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Convergence of the sources of the difference quotients. -/
theorem tendsto_source {V : ℝ → Space3 → Space3} {z : ℝ → L2Field} {Fl : ℝ → Ten} {a b K : ℝ} {l : Fin 3} (hV : SCV V (Icc a b))
    (hz : ContinuousOn z (Icc a b)) (hFl : ContinuousOn Fl (Icc a b)) (hK : ∀ n, ∀ t ∈ Icc a b, ‖dqL l (stepH n) (z t)‖ ≤ K) :
    TendstoUniformlyOn (fun n t => fluxT (dqV l (stepH n) (V t)) (trF (stepH n • basis3 l) (z t)) + avT l (stepH n) (Fl t))
      (fun t => fluxT (dk l (V t)) (z t) + Fl t) atTop (Icc a b) := by
  obtain ⟨C₁, hC₁, hVb₁⟩ := (hV.deriv l).bdd
  obtain ⟨C₂, hC₂, hVb₂⟩ := ((hV.deriv l).deriv l).bdd
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hFu : TendstoUniformlyOn (fun n t => avT l (stepH n) (Fl t)) Fl atTop (Icc a b) := tendstoUniformlyOn_ten fun j k =>
    tendstoUniformlyOn_of_strong (fun n => norm_avS_le l (stepH n)) (tendsto_avS l tendsto_stepH) isCompact_Icc
      ((cmp j k).continuous.comp_continuousOn hFl)
  have hVu : TendstoUniformlyOn (fun n t => fluxT (dqV l (stepH n) (V t)) (trF (stepH n • basis3 l) (z t))) (fun t => fluxT (dk l (V t)) (z t))
      atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n => (2 * C₂ * Z + 2 * C₁ * K) * stepH n) atTop (𝓝 0) := by simpa using tendsto_stepH.const_mul (2 * C₂ * Z + 2 * C₁ * K)
    filter_upwards [h1.eventually_lt_const hε] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    have e1 : fluxT (dqV l (stepH n) (V t)) (trF (stepH n • basis3 l) (z t)) - fluxT (dk l (V t)) (z t) =
        (fluxT (dqV l (stepH n) (V t)) - fluxT (dk l (V t))) (trF (stepH n • basis3 l) (z t)) +
          fluxT (dk l (V t)) (trF (stepH n • basis3 l) (z t) - z t) := by
      rw [sub_apply, map_sub]; abel
    have n1 : ‖(fluxT (dqV l (stepH n) (V t)) - fluxT (dk l (V t))) (trF (stepH n • basis3 l) (z t))‖ ≤ 2 * (C₂ * stepH n) * Z := by
      refine (fluxT (dqV l (stepH n) (V t)) - fluxT (dk l (V t))).le_of_opNorm_le_of_le
        (norm_fluxT_sub_le (bdd_dqV (hV.smooth ht) (hVb₁ t ht) _) (hVb₁ t ht) fun x => ?_) ((norm_trF_le _ _).trans (hZ t ht))
      have := norm_dq_sub_le (hV.smooth ht) l (hVb₂ t ht).bound x (stepH_pos n).ne'
      rwa [abs_of_pos (stepH_pos n)] at this
    have n2 : ‖fluxT (dk l (V t)) (trF (stepH n • basis3 l) (z t) - z t)‖ ≤ 2 * C₁ * (stepH n * K) :=
      (fluxT _).le_of_opNorm_le_of_le (norm_fluxT_le (hVb₁ t ht))
        (by rw [norm_trF_sub (stepH_pos n)]; exact mul_le_mul_of_nonneg_left (hK n t ht) (stepH_pos n).le)
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq (by ring)))
  exact hVu.add hFu

/-- One spatial derivative of a mild solution, from a start in `H¹`. -/
theorem space_step {V : ℝ → Space3 → Space3} {F Fl : ℝ → Ten} {z : ℝ → L2Field} {a b : ℝ} {l : Fin 3} {w₀ : L2Field} (hab : a ≤ b)
    (h : MildPh (fun t => fluxT (V t) (z t) + F t) a b z) (hV : SCV V (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hFl : ContinuousOn Fl (Icc a b)) (hFd : ∀ t ∈ Icc a b, ∀ j k, IsDS l (F t j k) (Fl t j k)) (hw : IsDeriv l (z a) w₀) :
    ∃ p, MildPh (fun t => fluxT (V t) (p t) + (fluxT (dk l (V t)) (z t) + Fl t)) a b p ∧ ∀ t ∈ Icc a b, IsDeriv l (z t) (p t) := by
  obtain ⟨C, hC, hVb⟩ := hV.bdd
  obtain ⟨C₁, hC₁, hVb₁⟩ := (hV.deriv l).bdd
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFl
  have hgc : ContinuousOn (fun t => fluxT (V t) (z t) + F t) (Icc a b) := (continuousOn_flux hV h.cont).add hF
  set R : ℕ → ℝ → Ten := fun n t => fluxT (dqV l (stepH n) (V t)) (trF (stepH n • basis3 l) (z t)) + avT l (stepH n) (Fl t) with hR
  have hqc : ∀ n, ContinuousOn (fun t => dqL l (stepH n) (z t)) (Icc a b) := fun n => continuousOn_dqL l _ h.cont
  have hRe : ∀ n, ∀ t ∈ Icc a b, (stepH n)⁻¹ • (trT (stepH n • basis3 l) (fluxT (V t) (z t) + F t) - (fluxT (V t) (z t) + F t)) =
      fluxT (V t) (dqL l (stepH n) (z t)) + R n t := fun n t ht => source_dq (hVb t ht) (z t) (hFd t ht) (stepH_pos n).ne'
  have hgn : ∀ n, ContinuousOn (fun t => (stepH n)⁻¹ • (trT (stepH n • basis3 l) (fluxT (V t) (z t) + F t) - (fluxT (V t) (z t) + F t))) (Icc a b) := by
    intro n
    have h1 : ContinuousOn (fun t => trT (stepH n • basis3 l) (fluxT (V t) (z t) + F t)) (Icc a b) := (continuous_trT _).comp_continuousOn hgc
    exact ContinuousOn.const_smul (h1.sub hgc) (stepH n)⁻¹
  have hRc : ∀ n, ContinuousOn (R n) (Icc a b) := by
    intro n
    refine ((hgn n).sub (continuousOn_flux hV (hqc n))).congr fun t ht => ?_
    simp only [Pi.sub_apply]
    rw [hRe n t ht, add_sub_cancel_left]
  have hqm : ∀ n, MildPh (fun t => fluxT (V t) (dqL l (stepH n) (z t)) + R n t) a b fun t => dqL l (stepH n) (z t) := by
    intro n
    have h1 := ((h.tr hgc (stepH n • basis3 l)).sub h ((continuous_trT _).comp_continuousOn hgc) hgc).smul (stepH n)⁻¹
    exact h1.congr (fun _ _ => rfl) fun t ht => (hRe n t ht).symm
  -- the initial values
  have hqa : Tendsto (fun n => dqL l (stepH n) (z a)) atTop (𝓝 w₀) := by
    refine tendsto_of_compL2 fun i => (tendsto_avS l tendsto_stepH (compL2 i w₀)).congr fun n => ?_
    have h1 := dq_eq (hw i) (stepH n)
    simp only [dqL, map_smul, map_sub, compL2_trF]
    rw [h1, smul_smul, inv_mul_cancel₀ (stepH_pos n).ne', one_smul]
  -- uniform bounds
  have hRb : ∀ n, ∀ t ∈ Icc a b, ‖R n t‖ ≤ 2 * C₁ * Z + M := by
    intro n t ht
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_avT_le.trans (hM t ht)))
    exact (fluxT _).le_of_opNorm_le_of_le (norm_fluxT_le (bdd_dqV (hV.smooth ht) (hVb₁ t ht) _)) ((norm_trF_le _ _).trans (hZ t ht))
  obtain ⟨Q, hQ⟩ := hqa.norm.bddAbove_range
  have hqb : ∀ n, ∀ t ∈ Icc a b, ‖dqL l (stepH n) (z t)‖ ≤
      2 * (Q + 108 * Real.sqrt (b - a) * (2 * C₁ * Z + M)) * Real.exp (vRate (108 * C) * (b - a)) := by
    intro n t ht
    refine ((hqm n).bound hVb hC (continuousOn_flux hV (hqc n)) (hRc n) (hRb n) t ht).trans ?_
    have h1 : ‖dqL l (stepH n) (z a)‖ ≤ Q := hQ ⟨n, rfl⟩
    gcongr
  obtain ⟨p, hp1, hp2⟩ := mild_cauchy hV hqm hRc hqa (tendsto_source hV h.cont hFl hqb)
  refine ⟨p, hp1, fun t ht j => ?_⟩
  refine isDS_of_dq tendsto_stepH (fun n => (stepH_pos n).ne') ?_
  refine (((compL2 j).continuous.tendsto _).comp (hp2 t ht)).congr fun n => ?_
  simp only [Function.comp_apply, dqL, map_smul, map_sub, compL2_trF]

/-- Mild solutions are regular in space after any positive time, as far as the source is. -/
theorem space_regularity (n : ℕ) : ∀ {V : ℝ → Space3 → Space3} {F : ℝ → Ten} {z : ℝ → L2Field} {a b : ℝ},
    MildPh (fun t => fluxT (V t) (z t) + F t) a b z → SCV V (Icc a b) → RegT n (Icc a b) F → ∀ a' ∈ Ioo a b, RegV n (Icc a' b) z := by
  induction n with
  | zero =>
    intro V F z a b h _ _ a' ha'
    exact regV_zero (h.cont.mono (Icc_subset_Icc_left ha'.1.le))
  | succ n ih =>
    intro V F z a b h hV hF a' ha'
    -- `z` has `n` derivatives after the time `a₁`
    set a₁ := (a + a') / 2 with ha₁
    have h1 : a < a₁ := by rw [ha₁]; linarith [ha'.1]
    have h2 : a₁ < a' := by rw [ha₁]; linarith [ha'.1]
    have h3 : a' < b := ha'.2
    have hFn : RegT n (Icc a b) F := fun j k => (hF j k).pred
    have hzn := ih h hV hFn a₁ ⟨h1, h2.trans h3⟩
    have hs1 : Icc a₁ b ⊆ Icc a b := Icc_subset_Icc_left h1.le
    have h' := h.mono h1.le le_rfl
    have hgc : ContinuousOn (fun t => fluxT (V t) (z t) + F t) (Icc a₁ b) :=
      (((regV_zero h'.cont).flux (hV.mono hs1)).cont).add (hF.cont.mono hs1)
    -- a start in `H¹` before `a'`
    obtain ⟨t₁, ht₁, w, hw⟩ := (h'.mono le_rfl h3.le).exists_grad (hgc.mono (Icc_subset_Icc_right h3.le)) h2
    have hs2 : Icc t₁ b ⊆ Icc a₁ b := Icc_subset_Icc_left ht₁.1.le
    have hs3 : Icc t₁ b ⊆ Icc a b := hs2.trans hs1
    have h'' := h'.mono ht₁.1.le le_rfl
    have key : ∀ l, ∃ p, (∀ t ∈ Icc a' b, IsDeriv l (z t) (p t)) ∧ RegV n (Icc a' b) p := by
      intro l
      choose Fl hFl1 hFl2 using fun j k => (hF j k).2 l
      have hFlr : RegT n (Icc a b) fun t j k => Fl j k t := fun j k => hFl2 j k
      obtain ⟨p, hp1, hp2⟩ := space_step (l := l) (Fl := fun t j k => Fl j k t) (ht₁.2.trans h3).le h'' (hV.mono hs3) (hF.cont.mono hs3)
        (hFlr.cont.mono hs3) (fun t ht j k => hFl1 j k t (hs3 ht)) (hw l)
      refine ⟨p, fun t ht => hp2 t ⟨ht₁.2.le.trans ht.1, ht.2⟩, ?_⟩
      refine ih hp1 (hV.mono hs3) ?_ a' ⟨ht₁.2, h3⟩
      have hz' : RegV n (Icc t₁ b) z := fun i => (hzn i).mono_set hs2
      exact (hz'.flux ((hV.deriv l).mono hs3)).add fun j k => (hFlr j k).mono_set hs3
    intro i
    refine ⟨(compL2 i).continuous.comp_continuousOn (h.cont.mono (Icc_subset_Icc_left ha'.1.le)), fun l => ?_⟩
    obtain ⟨p, hp1, hp2⟩ := key l
    exact ⟨fun t => compL2 i (p t), fun t ht => hp1 t ht i, hp2 i⟩

end NoFeller.Spectral
