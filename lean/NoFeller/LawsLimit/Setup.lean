-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib
public import NoFeller.LawsLimit.TailPath
public import NoFeller.LawsLimit.ItoLim

@[expose] public section

/-!
# The sequence of approximate solutions on the Loeb space: almost sure facts
-/

namespace NoFeller.Lim

open MeasureTheory ProbabilityTheory Set Filter NoFeller.Stp NoFeller.Evt NoFeller.Pth NoFeller.Loeb
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type} {Φ : Diffusion D ι} {h : D.H} {hn : ℕ → D.H} {Ωn : ℕ → Type}

/-- The assumptions on the sequence, without bundling. -/
structure ASeq [mn : ∀ n, MeasurableSpace (Ωn n)] (Φ : Diffusion D ι) (h : D.H) (hn : ℕ → D.H)
    (Pn : ∀ n, Measure (Ωn n)) (ℱn : ∀ n, Filtration ℝ≥0 (mn n)) (W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ) (F : ℕ → Set ι)
    (un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H) (pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (Pn n)
  brown : ∀ n, IsCylBrownian (ℱn n) (Pn n) (W n)
  data : Tendsto hn atTop (𝓝 h)
  dirs : ∀ k, ∀ᶠ n in atTop, k ∈ F n
  uprog : ∀ n, IsProgressive (ℱn n) (un n)
  vprog : ∀ n, IsProgressive (ℱn n) (vn n)
  bprog : ∀ n, IsProgressive (ℱn n) (bn n)
  pmeas : ∀ n, Measurable fun z : ℝ≥0 × Ωn n × E3 => pn n z.1 z.2.1 z.2.2
  init : ∀ n, ∀ᵐ ω ∂Pn n, un n 0 ω = hn n
  b_le : ∀ n, ∀ᵐ ω ∂Pn n, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖bn n r.toNNReal ω‖ₑ ≤ ‖un n r.toNNReal ω‖ₑ ∧
    D.dissip (bn n r.toNNReal ω) ≤ D.dissip (un n r.toNNReal ω)
  press : ∀ n, ∀ᵐ ω ∂Pn n, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
    D.IsPressure₂ (un n r.toNNReal ω) (bn n r.toNNReal ω) (pn n r.toNNReal ω)
  eqn : ∀ φ, D.IsSolTest φ → ∃ (N : ∀ n, ℝ≥0 → Ωn n → ℝ) (err : ∀ n, ℝ≥0 → Ωn n → ℝ≥0∞),
    (∀ n, IsItoIntegral (ℱn n) (Pn n) (W n) (fun k r ω => (F n).indicator (fun k => D.pair (Φ.G (vn n r ω) k) φ) k)
      (N n)) ∧ (∀ T : ℝ≥0, SmallInProb Pn fun n => err n T) ∧
    ∀ n, ∀ᵐ ω ∂Pn n, ∀ T, ∀ t ≤ T, ENNReal.ofReal |D.pair (un n t ω) φ - (D.pair (hn n) φ
      + timeInt t (fun r => D.drift₂ (un n r ω) (bn n r ω) φ) + N n t ω)| ≤ err n T ω
  ener : ∀ χ, D.IsBddWeight χ → ∃ (N : ∀ n, ℝ≥0 → Ωn n → ℝ) (err : ∀ n, ℝ≥0 → Ωn n → ℝ≥0∞),
    (∀ n, IsItoIntegral (ℱn n) (Pn n) (W n) (fun k r ω => (F n).indicator (fun k => ∫ x, χ x
      * inner ℝ ((vn n r ω).1 x) ((Φ.G (vn n r ω) k).1 x) ∂D.vol) k) (N n)) ∧
    (∀ T : ℝ≥0, SmallInProb Pn fun n => err n T) ∧
    ∀ n, ∀ᵐ ω ∂Pn n, ∀ T, (∀ t ≤ T, EnergyIneq₂ Φ (F n) χ (fun r => un n r ω) (fun r => vn n r ω)
        (fun r => bn n r ω) (fun r => pn n r ω) (fun r => N n r ω) (err n T ω) 0 t) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t, s.toNNReal ≤ t → t ≤ T →
        EnergyIneq₂ Φ (F n) χ (fun r => un n r ω) (fun r => vn n r ω) (fun r => bn n r ω) (fun r => pn n r ω)
          (fun r => N n r ω) (err n T ω) s.toNNReal t
  mom_u : ∀ T : ℝ≥0, ∃ (C : ℝ≥0) (Y : ∀ n, Ωn n → ℝ≥0∞), ∀ n, Measurable (Y n) ∧
    (∀ᵐ ω ∂Pn n, ∀ t ≤ T, ‖un n t ω‖ₑ ≤ Y n ω) ∧ ∫⁻ ω, Y n ω ^ 4 ∂Pn n ≤ C
  mom_g : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, (timeLInt T fun r => D.dissip (un n r ω)) ^ 2 ∂Pn n ≤ C
  mom_v : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∀ t ≤ T, ∫⁻ ω, ‖vn n t ω‖ₑ ^ 8 ∂Pn n ≤ C
  close_v : ∀ T : ℝ≥0, SmallInProb Pn fun n ω => timeLInt T fun r => ‖vn n r ω - un n r ω‖ₑ ^ 2
  close_b : ∀ T : ℝ≥0, SmallInProb Pn fun n ω => timeLInt T fun r => ‖bn n r ω - un n r ω‖ₑ ^ 2

/-- The bundled sequence gives the unbundled one. -/
theorem ASeq.of (X : ∀ n, ApproxSol Φ (hn n) (Ωn n)) (hX : IsApproxSeq Φ h X) :
    @ASeq D ι Ωn (fun n => (X n).mΩ) Φ h hn (fun n => (X n).P) (fun n => (X n).ℱ) (fun n => (X n).W)
      (fun n => (X n).F) (fun n => (X n).u) (fun n => (X n).v) (fun n => (X n).b) (fun n => (X n).p) := by
  letI mn : ∀ n, MeasurableSpace (Ωn n) := fun n => (X n).mΩ
  exact
  { prob := fun n => (X n).prob
    brown := fun n => (X n).brownian
    data := hX.data
    dirs := hX.directions
    uprog := fun n => (X n).u_prog
    vprog := fun n => (X n).v_prog
    bprog := fun n => (X n).b_prog
    pmeas := fun n => (X n).p_meas
    init := fun n => (X n).initial
    b_le := fun n => by
      filter_upwards [(X n).b_norm, (X n).b_grad] with ω h1 h2
      filter_upwards [h1, h2] with r h3 h4
      refine ⟨?_, h4⟩
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h3
    press := fun n => (X n).pressure
    eqn := fun φ hφ => by
      choose N hN using fun n => (X n).equation φ hφ
      exact ⟨N, fun n T ω => (X n).errEq φ T ω, fun n => (hN n).1, fun T => hX.small_eq φ hφ T, fun n => (hN n).2⟩
    ener := fun χ hχ => by
      choose N hN using fun n => (X n).energy χ hχ
      exact ⟨N, fun n T ω => (X n).errEn χ T ω, fun n => (hN n).1, fun T => hX.small_en χ hχ T, fun n => (hN n).2⟩
    mom_u := hX.moment_u
    mom_g := hX.moment_grad
    mom_v := hX.moment_v
    close_v := hX.close_v
    close_b := hX.close_b }

section Facts

variable [mn : ∀ n, MeasurableSpace (Ωn n)] {U : Ultrafilter ℕ} {Pn : ∀ n, Measure (Ωn n)}
  {mΩ : MeasurableSpace (Om Ωn)} {P : Measure (Om Ωn)} {ℱn : ∀ n, Filtration ℝ≥0 (mn n)}
  {W : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {F : ℕ → Set ι} {un vn bn : ∀ n, ℝ≥0 → Ωn n → D.H}
  {pn : ∀ n, ℝ≥0 → Ωn n → E3 → ℝ}

theorem path_meas {Ω : Type} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {w : ℝ≥0 → Ω → D.H}
    (hw : IsProgressive ℱ w) (ω : Ω) : Measurable fun r => w r ω :=
  (prog_measurable hw).comp (measurable_id.prodMk measurable_const)

theorem ASeq.dissip_meas (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (n : ℕ) (T : ℝ≥0) :
    Measurable fun ω => timeLInt T fun r => D.dissip (un n r ω) :=
  (measurable_timeLInt_joint (f := fun r ω => D.dissip (un n r ω))
    ((measurable_dissip D).comp (prog_measurable (A.uprog n)))).comp (measurable_const.prodMk measurable_id)

/-- The mean of the time integral of the eighth power. -/
theorem ASeq.mean_v (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (T : ℝ≥0) : ∃ C : ℝ≥0, ∀ n,
    ∫⁻ ω, timeLInt T (fun r => ‖vn n r ω‖ₑ ^ 8) ∂Pn n ≤ C := by
  obtain ⟨C, hC⟩ := A.mom_v T
  refine ⟨C * T, fun n => ?_⟩
  have := A.prob n
  have hm : Measurable (Function.uncurry fun r ω => ‖vn n r ω‖ₑ ^ 8) :=
    (prog_measurable (A.vprog n)).enorm.pow_const 8
  have h1 : ∫⁻ ω, timeLInt T (fun r => ‖vn n r ω‖ₑ ^ 8) ∂Pn n
      = timeLInt T fun r => ∫⁻ ω, ‖vn n r ω‖ₑ ^ 8 ∂Pn n := by
    unfold timeLInt
    rw [lintegral_lintegral_swap]
    exact (hm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).aemeasurable
  rw [h1, ENNReal.coe_mul, ← timeLInt_const]
  exact timeLInt_mono_fun fun r hr => hC n r hr

/-- The bounds along almost every point. -/
theorem ASeq.ae_bdd (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ᶠ n in U, (∀ t ≤ T, ‖un n t (ω n)‖ₑ ≤ M) ∧
      timeLInt T (fun r => D.dissip (un n r (ω n))) ≤ M := by
  have h1 : ∀ T : ℕ, ∀ᵐ ω ∂P, ∃ M : ℝ≥0, ∀ᶠ n in U, (∀ t ≤ (T : ℝ≥0), ‖un n t (ω n)‖ₑ ≤ M) ∧
      timeLInt (T : ℝ≥0) (fun r => D.dissip (un n r (ω n))) ≤ M := fun T => by
    obtain ⟨C, Y, hY⟩ := A.mom_u T
    obtain ⟨C', hC'⟩ := A.mom_g T
    have e1 := L.ae_lt_top (X := fun n ω => Y n ω ^ 4) (fun n => (hY n).1.pow_const 4) (c := C) (by simp)
      (Eventually.of_forall fun n => (hY n).2.2)
    have e2 := L.ae_lt_top (X := fun n ω => (timeLInt (T : ℝ≥0) fun r => D.dissip (un n r ω)) ^ 2)
      (fun n => (A.dissip_meas n T).pow_const 2) (c := C') (by simp) (Eventually.of_forall hC')
    have e3 := L.ae_box (Eventually.of_forall fun n => (hY n).2.1)
    filter_upwards [e1, e2, e3] with ω ⟨M₁, h1⟩ ⟨M₂, h2⟩ h3
    refine ⟨1 + M₁ + M₂, ?_⟩
    filter_upwards [h1, h2, h3] with n h4 h5 h6
    have p4 : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ 4 := fun x => by
      rcases le_total x 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
    have p2 : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ 2 := fun x => by
      rcases le_total x 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
    push_cast
    refine ⟨fun t ht => (h6 t ht).trans ((p4 _).trans ?_), (p2 _).trans ?_⟩
    · calc 1 + Y n (ω n) ^ 4 ≤ 1 + (M₁ : ℝ≥0∞) := by gcongr
        _ ≤ _ := le_self_add
    · calc 1 + (timeLInt (T : ℝ≥0) fun r => D.dissip (un n r (ω n))) ^ 2 ≤ 1 + (M₂ : ℝ≥0∞) := by gcongr
        _ ≤ _ := by gcongr; exact le_self_add
  filter_upwards [ae_all_iff.2 h1] with ω hω T
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  obtain ⟨M, hM⟩ := hω T'
  exact ⟨M, hM.mono fun n hn => ⟨fun t ht => hn.1 t (ht.trans hT'), (timeLInt_mono_time hT').trans hn.2⟩⟩

/-- Small quantities that increase with the horizon. -/
theorem ae_small_all (L : IsLoeb U Pn P) {X : ∀ n, ℝ≥0 → Ωn n → ℝ≥0∞} (h : ∀ T : ℝ≥0, SmallInProb Pn fun n => X n T) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, Tendsto (fun n => X n T (ω n)) U (𝓝 0) :=
  ae_all_iff.2 fun T => L.ae_small (h T)

/-- The raw path data hold almost surely. -/
theorem ASeq.ae_raw (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) (L : IsLoeb U Pn P) :
    ∀ᵐ ω ∂P, PRaw U (fun n r => un n r (ω n)) (fun n r => vn n r (ω n)) fun n r => bn n r (ω n) := by
  filter_upwards [A.ae_bdd L, L.ae_box (Eventually.of_forall A.b_le),
    ae_small_all L (X := fun n T ω => timeLInt T fun r => ‖vn n r ω - un n r ω‖ₑ ^ 2) A.close_v,
    ae_small_all L (X := fun n T ω => timeLInt T fun r => ‖bn n r ω - un n r ω‖ₑ ^ 2) A.close_b] with ω h1 h2 h3 h4
  have ext : ∀ {g : ℕ → ℝ≥0 → ℝ≥0∞}, (∀ T : ℕ, Tendsto (fun n => timeLInt (T : ℝ≥0) (g n)) U (𝓝 0)) →
      ∀ T : ℝ≥0, Tendsto (fun n => timeLInt T (g n)) U (𝓝 0) := fun hg T => by
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    exact tendsto_zero_of_le (hg T') (Eventually.of_forall fun n => timeLInt_mono_time hT')
  exact ⟨fun n => path_meas (A.uprog n) _, fun n => path_meas (A.vprog n) _, fun n => path_meas (A.bprog n) _,
    h1, h2, ext h3, ext h4⟩

/-! ### Moments of the noise integrands -/

theorem pow_help (x : ℝ≥0∞) : (1 + x ^ 2) ^ 2 ≤ 4 * (1 + x ^ 8) ∧ (x ^ 2 * (1 + x ^ 2)) ^ 2 ≤ 4 * (1 + x ^ 8) := by
  have h1 : x ^ 4 ≤ 1 + x ^ 8 := by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ zero_le' h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  have h2 : (1 + x ^ 2) ^ 2 ≤ 2 * (1 + x ^ 4) := by
    have := sob_sq_add 1 (x ^ 2)
    calc _ ≤ _ := this
      _ = _ := by ring
  have h3 : (1 : ℝ≥0∞) ≤ 1 + x ^ 8 := le_self_add
  constructor
  · calc _ ≤ _ := h2
      _ ≤ 2 * ((1 + x ^ 8) + (1 + x ^ 8)) := by gcongr
      _ = _ := by ring
  · calc (x ^ 2 * (1 + x ^ 2)) ^ 2 = x ^ 4 * (1 + x ^ 2) ^ 2 := by ring
      _ ≤ x ^ 4 * (2 * (1 + x ^ 4)) := by gcongr
      _ = 2 * x ^ 4 + 2 * x ^ 8 := by ring
      _ ≤ 2 * (1 + x ^ 8) + 2 * (1 + x ^ 8) := by gcongr; exact le_add_self
      _ = _ := by ring

theorem ASeq.mom_of_bound (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) {f : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {B : ℝ≥0}
    (hf : ∀ n r ω, (∑' k, ‖f n k r ω‖ₑ ^ 2) ^ 2 ≤ B * (1 + ‖vn n r ω‖ₑ ^ 8)) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖f n k r ω‖ₑ ^ 2) ^ 2) ∂Pn n ≤ C := by
  obtain ⟨C, hC⟩ := A.mean_v T
  refine ⟨B * (T + C), fun n => ?_⟩
  have := A.prob n
  calc _ ≤ ∫⁻ ω, (B : ℝ≥0∞) * (T + timeLInt T fun r => ‖vn n r ω‖ₑ ^ 8) ∂Pn n := by
        refine lintegral_mono fun ω => ?_
        refine (timeLInt_mono_fun fun r _ => hf n r ω).trans (le_of_eq ?_)
        rw [timeLInt_const_mul (by simp), timeLInt_add_fun measurable_const, timeLInt_const, one_mul]
    _ = B * (T + ∫⁻ ω, timeLInt T (fun r => ‖vn n r ω‖ₑ ^ 8) ∂Pn n) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const]; simp
    _ ≤ _ := by push_cast; gcongr; exact hC n

theorem pair_ind_eq {φ : E3 → E3} (hφ : D.IsTest φ) (F : Set ι) (g : lp (fun _ : ι => D.H) 2) :
    (F.indicator fun k => D.pair (g k) φ) = F.indicator fun k => (inner ℝ (g k) (toH D φ) : ℝ) := by
  congr 1; funext k; exact pair_toH (isTest_memLp hφ 2) _

theorem ASeq.mom_eq (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) {φ : E3 → E3} (hφ : D.IsTest φ) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖(F n).indicator (fun k =>
      D.pair (Φ.G (vn n r ω) k) φ) k‖ₑ ^ 2) ^ 2) ∂Pn n ≤ C := by
  obtain ⟨B, hB⟩ := G_sq_le Φ
  refine A.mom_of_bound (f := fun n k r ω => (F n).indicator (fun k => D.pair (Φ.G (vn n r ω) k) φ) k)
    (B := 4 * (‖toH D φ‖₊ ^ 2 * B) ^ 2) (fun n r ω => ?_) T
  simp only [pair_ind_eq hφ]
  calc _ ≤ (‖toH D φ‖ₑ ^ 2 * (B * (1 + ‖vn n r ω‖ₑ ^ 2))) ^ 2 := by
        gcongr; exact (fun_sq_le _ _ _).trans (by gcongr; exact hB _)
    _ = (‖toH D φ‖ₑ ^ 2 * B) ^ 2 * (1 + ‖vn n r ω‖ₑ ^ 2) ^ 2 := by ring
    _ ≤ (‖toH D φ‖ₑ ^ 2 * B) ^ 2 * (4 * (1 + ‖vn n r ω‖ₑ ^ 8)) := by gcongr; exact (pow_help _).1
    _ = _ := by push_cast; rw [enorm_eq_nnnorm]; ring

theorem weight_ind_eq {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c) (F : Set ι) (v : D.H) (g : lp (fun _ : ι => D.H) 2) :
    (F.indicator fun k => ∫ x, χ x * inner ℝ (v.1 x) ((g k).1 x) ∂D.vol)
      = F.indicator fun k => (inner ℝ (g k) (wK hχ v) : ℝ) := by
  congr 1; funext k; exact (inner_wK hχ v (g k)).symm

theorem ASeq.mom_en (A : ASeq Φ h hn Pn ℱn W F un vn bn pn) {χ : E3 → ℝ} {c : ℝ≥0} (hχ : Wt χ c) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖(F n).indicator (fun k =>
      ∫ x, χ x * inner ℝ ((vn n r ω).1 x) ((Φ.G (vn n r ω) k).1 x) ∂D.vol) k‖ₑ ^ 2) ^ 2) ∂Pn n ≤ C := by
  obtain ⟨B, hB⟩ := G_sq_le Φ
  refine A.mom_of_bound (f := fun n k r ω => (F n).indicator (fun k =>
      ∫ x, χ x * inner ℝ ((vn n r ω).1 x) ((Φ.G (vn n r ω) k).1 x) ∂D.vol) k)
    (B := 4 * (c ^ 2 * B) ^ 2) (fun n r ω => ?_) T
  simp only [weight_ind_eq hχ]
  calc _ ≤ ((c * ‖vn n r ω‖ₑ) ^ 2 * (B * (1 + ‖vn n r ω‖ₑ ^ 2))) ^ 2 := by
        gcongr
        refine (fun_sq_le _ _ _).trans ?_
        gcongr
        · exact wK_le hχ _
        · exact hB _
    _ = ((c : ℝ≥0∞) ^ 2 * B) ^ 2 * (‖vn n r ω‖ₑ ^ 2 * (1 + ‖vn n r ω‖ₑ ^ 2)) ^ 2 := by ring
    _ ≤ ((c : ℝ≥0∞) ^ 2 * B) ^ 2 * (4 * (1 + ‖vn n r ω‖ₑ ^ 8)) := by gcongr; exact (pow_help _).2
    _ = _ := by push_cast; ring

variable [Countable ι]

/-- **The noise converges to a martingale**, before its integrand is identified. -/
theorem noise_mart (L : IsLoeb U Pn P) {fn : ∀ n, ι → ℝ≥0 → Ωn n → ℝ} {N : ∀ n, ℝ≥0 → Ωn n → ℝ}
    (hI : ∀ n, IsItoIntegral (ℱn n) (Pn n) (W n) (fn n) (N n))
    (hK : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => (∑' k, ‖fn n k r ω‖ₑ ^ 2) ^ 2) ∂Pn n ≤ C) :
    ∃ M : ℝ≥0 → Om Ωn → ℝ, Martingale M (L.fil ℱn) P ∧
      (∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ≤ T, ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P ≤ C) ∧
      ∀ᵐ ω ∂P, (Continuous fun t => M t ω) ∧ UnifTo U (fun n t => N n t (ω n)) (fun t => M t ω) ∧ M 0 ω = 0 := by
  have hPn := L.probn
  have hP := L.prob
  choose Y hY hYe using fun n => exists_sq_ito (hI n) fun T => (hK T).imp fun C hC => hC n
  have hKa : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, timeLInt T (fun r => ENNReal.ofReal (∑' k, fn n k r ω ^ 2) ^ 2) ∂Pn n
      ≤ C := fun T => by
    obtain ⟨C, hC⟩ := hK T
    refine ⟨C, fun n => (lintegral_mono fun ω => timeLInt_mono_fun fun r _ => ?_).trans (hC n)⟩
    gcongr
    exact ofReal_tsum_sq_le _
  choose Ca hCa using hKa
  obtain ⟨M, hM⟩ := exists_unif L hY fun T => ⟨Ca T, hCa T⟩
  have hmom : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n, ∀ t ≤ T, ∫⁻ ω, ‖Y n t ω‖ₑ ^ 2 ∂Pn n ≤ C := fun T => by
    refine ⟨1 + 4096 * (T * Ca T), fun n t ht => ?_⟩
    refine (lintegral_sq_le_of_four ((hY n).pt_le T ht)).trans ?_
    push_cast
    gcongr
    exact hCa T n
  have hmart : Martingale M (L.fil ℱn) P := by
    refine L.martingale (fun n => (hY n).mart) (K := fun t => (hmom t).choose)
      (fun t => Eventually.of_forall fun n => (hmom t).choose_spec n t le_rfl) fun t => ?_
    filter_upwards [hM] with ω h using h.2.tendsto t
  refine ⟨M, hmart, fun T => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hmom T
    refine ⟨C, fun t ht => (L.tendsto_integral (fun n => (hY n).measurable t)
      (Eventually.of_forall fun n => hC n t ht) (Y := M t) ?_).1⟩
    filter_upwards [hM] with ω h using h.2.tendsto t
  · filter_upwards [hM, L.ae_box (Q := fun n ω => ∀ t, Y n t ω = N n t ω) (Eventually.of_forall hYe),
      L.ae_box (Q := fun n ω => Y n 0 ω = 0) (Eventually.of_forall fun n => (hY n).zero)] with ω h1 h2 h3
    refine ⟨h1.1, h1.2.congr h2, ?_⟩
    exact tendsto_nhds_unique (h1.2.tendsto 0) (tendsto_const_nhds.congr' (h3.mono fun n hn => hn.symm))

end Facts

end NoFeller.Lim
