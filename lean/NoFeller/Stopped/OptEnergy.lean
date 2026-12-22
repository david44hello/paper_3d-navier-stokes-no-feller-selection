-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Stopped.OptTime
public import NoFeller.Stopped.Weights

@[expose] public section

/-!
# Section 6: an energy inequality at stopping times, at the optional time and with weights

The inequality `E [nn(τ) + ∫₀^τ di] ≤ E ∫₀^τ rr` at stopping times passes to times `τ` with
`{τ < s} ∈ ℱ_s`, and then to the weights `q^{-d}`.
-/

namespace NoFeller.Stp

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

theorem measurable_timeLInt_joint {f : ℝ≥0 → Ω → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ≥0 × Ω => timeLInt p.1 fun r => f r p.2 := by
  have h1 : ∀ p : ℝ≥0 × Ω, timeLInt p.1 (fun r => f r p.2)
      = ∫⁻ r : ℝ, {z : ℝ × (ℝ≥0 × Ω) | 0 ≤ z.1 ∧ z.1 ≤ z.2.1}.indicator
          (fun z => f z.1.toNNReal z.2.2) (r, p) := by
    intro p
    rw [timeLInt, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun r => ?_
    simp only [indicator, mem_Icc, mem_ofPred_eq]
  simp only [h1]
  refine Measurable.lintegral_prod_left' (f := fun z : ℝ × (ℝ≥0 × Ω) => _) ?_
  refine Measurable.indicator ?_ ?_
  · exact hf.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  · exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)))

/-- The integral over `[0, s]` in the shifted time `q = r + ε`. -/
theorem timeLInt_shift (ε s : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    timeLInt s f = ∫⁻ q in Ioo (ε : ℝ) (ε + s), f (q - ε).toNNReal := by
  rw [timeLInt_eq_Ioo]
  have h := (measurePreserving_sub_right (volume : Measure ℝ) (ε : ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight (ε : ℝ)).measurableEmbedding (fun r => f r.toNNReal) (Ioo (0 : ℝ) s)
  rw [← h]
  congr 2
  ext x
  simp only [mem_preimage, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {nn di rr : ℝ≥0 → Ω → ℝ≥0∞} {S : ℝ≥0}
  {τ : Ω → ℝ≥0}

theorem measurable_of_lt (hτ : ∀ s, MeasurableSet[ℱ s] {ω | τ ω < s}) : Measurable τ :=
  measurable_of_Iio fun s => ℱ.le s _ (hτ s)

theorem le_liminf_of_lsc {φ : ℝ≥0 → ℝ≥0∞} {A : Set ℝ≥0} (h : LowerSemicontinuousOn φ A) {x : ℝ≥0}
    (hx : x ∈ A) {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 x)) (huA : ∀ n, u n ∈ A) :
    φ x ≤ liminf (fun n => φ (u n)) atTop := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have h3 : ∀ᶠ n in atTop, c' < φ (u n) :=
    (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall huA⟩).eventually (h x hx c' h2)
  exact h1.trans_le (le_liminf_of_le (by isBoundedDefault) (h3.mono fun _ h => h.le))

theorem add_le_liminf {a b : ℕ → ℝ≥0∞} {x c : ℝ≥0∞} (h : x ≤ liminf a atTop) (hb : ∀ n, c ≤ b n) :
    x + c ≤ liminf (fun n => a n + b n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat] at h ⊢
  refine (add_le_add h le_rfl).trans ?_
  rw [ENNReal.iSup_add]
  refine iSup_mono fun n => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (hb i)

/-- From stopping times to optional times. -/
theorem optional_energy (hnn : Measurable (Function.uncurry nn)) (hdi : Measurable (Function.uncurry di))
    (hrr : Measurable (Function.uncurry rr))
    (hlsc : ∀ᵐ ω ∂P, LowerSemicontinuousOn (fun s => nn s ω) (Iic S))
    (hfin : ∫⁻ ω, timeLInt S (fun r => rr r ω) ∂P ≠ ⊤)
    (hstop : ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ S) →
      ∫⁻ ω, (nn (σ ω) ω + timeLInt (σ ω) fun r => di r ω) ∂P
        ≤ ∫⁻ ω, timeLInt (σ ω) (fun r => rr r ω) ∂P)
    (hτ : ∀ s, MeasurableSet[ℱ s] {ω | τ ω < s}) {s : ℝ≥0} (hs : s ≤ S) :
    ∫⁻ ω, (nn (min (τ ω) s) ω + timeLInt (min (τ ω) s) fun r => di r ω) ∂P
      ≤ ∫⁻ ω, timeLInt (min (τ ω) s) (fun r => rr r ω) ∂P := by
  have hτm := measurable_of_lt hτ
  set u : ℕ → Ω → ℝ≥0 := fun n ω => min (τ ω + 1 / (n + 1)) s with hu
  have hum : ∀ n, Measurable (u n) := fun n => (hτm.add_const _).min measurable_const
  have hust : ∀ n, IsStoppingTime ℱ fun ω => (u n ω : WithTop ℝ≥0) := fun n => by
    have h := (isStoppingTime_add hτ (δ := 1 / ((n : ℝ≥0) + 1)) (by positivity)).min_const s
    exact h
  have hle : ∀ n ω, min (τ ω) s ≤ u n ω := fun n ω => min_le_min_right _ (by simp)
  have hlim : ∀ ω, Tendsto (fun n => u n ω) atTop (𝓝 (min (τ ω) s)) := by
    intro ω
    have h3 : Tendsto (fun n : ℕ => τ ω + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (τ ω + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h3
    exact h3.min tendsto_const_nhds
  have hcomp : ∀ {f : ℝ≥0 → Ω → ℝ≥0∞}, Measurable (Function.uncurry f) → ∀ {v : Ω → ℝ≥0},
      Measurable v → Measurable fun ω => f (v ω) ω := fun hf _ hv => hf.comp (hv.prodMk measurable_id)
  have hcompI : ∀ {f : ℝ≥0 → Ω → ℝ≥0∞}, Measurable (Function.uncurry f) → ∀ {v : Ω → ℝ≥0},
      Measurable v → Measurable fun ω => timeLInt (v ω) fun r => f r ω := fun hf _ hv =>
    (measurable_timeLInt_joint hf).comp (hv.prodMk measurable_id)
  -- the right side converges
  have hR : Tendsto (fun n => ∫⁻ ω, timeLInt (u n ω) (fun r => rr r ω) ∂P) atTop
      (𝓝 (∫⁻ ω, timeLInt (min (τ ω) s) (fun r => rr r ω) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => timeLInt S fun r => rr r ω)
      (fun n => hcompI hrr (hum n)) (fun n => Eventually.of_forall fun ω =>
        timeLInt_mono_time ((min_le_right _ _).trans hs)) hfin ?_
    filter_upwards [ae_lt_top (hcompI hrr (v := fun _ => S) measurable_const) hfin] with ω hω
    -- dominated convergence in time
    have h1 : ∀ v : ℝ≥0, v ≤ S → timeLInt v (fun r => rr r ω)
        = ∫⁻ r in Icc (0 : ℝ) S, (Iic (v : ℝ)).indicator (fun r => rr r.toNNReal ω) r := by
      intro v hv
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, timeLInt]
      congr 2
      ext x
      simp only [mem_Icc, mem_inter_iff, mem_Iic]
      have : (v : ℝ) ≤ S := by exact_mod_cast hv
      exact ⟨fun h => ⟨h.2, h.1, h.2.trans this⟩, fun h => ⟨h.2.1, h.1⟩⟩
    rw [h1 _ ((min_le_right _ _).trans hs)]
    simp only [h1 _ ((min_le_right (τ ω + 1 / ((_ : ℕ) + 1)) s).trans hs), hu]
    have hm : Measurable fun r : ℝ => rr r.toNNReal ω :=
      hrr.comp (measurable_real_toNNReal.prodMk measurable_const)
    refine tendsto_lintegral_of_dominated_convergence (fun r => rr r.toNNReal ω)
      (fun n => hm.indicator measurableSet_Iic)
      (fun n => Eventually.of_forall fun r => indicator_le_self _ _ _) hω.ne ?_
    have hne : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) S)), r ≠ ((min (τ ω) s : ℝ≥0) : ℝ) :=
      ae_restrict_of_ae (Measure.ae_ne volume _)
    filter_upwards [hne] with r hr
    have h2 : Tendsto (fun n => ((u n ω : ℝ≥0) : ℝ)) atTop (𝓝 ((min (τ ω) s : ℝ≥0) : ℝ)) :=
      NNReal.tendsto_coe.2 (hlim ω)
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hr with h3 | h3
    · filter_upwards [h2.eventually_const_lt h3] with n hn
      rw [indicator_of_mem (show r ∈ Iic _ from h3.le), indicator_of_mem (show r ∈ Iic _ from hn.le)]
    · filter_upwards [h2.eventually_lt_const h3] with n hn
      rw [indicator_of_notMem (show r ∉ Iic _ from not_le.2 h3),
        indicator_of_notMem (show r ∉ Iic _ from not_le.2 hn)]
  -- the left side by Fatou
  have hL : ∫⁻ ω, (nn (min (τ ω) s) ω + timeLInt (min (τ ω) s) fun r => di r ω) ∂P
      ≤ ∫⁻ ω, liminf (fun n => nn (u n ω) ω + timeLInt (u n ω) fun r => di r ω) atTop ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hlsc] with ω hω
    exact add_le_liminf (le_liminf_of_lsc hω ((min_le_right _ _).trans hs) (hlim ω)
      fun n => (min_le_right _ _).trans hs) fun n => timeLInt_mono_time (hle n ω)
  refine hL.trans ((lintegral_liminf_le fun n =>
    (hcomp hnn (hum n)).add (hcompI hdi (hum n))).trans ?_)
  rw [← hR.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    hstop (u n) (hust n) fun ω => (min_le_right _ _).trans hs)

/-- The energy inequality with the weight `q^{-d}`, `q = s + ε`, up to the optional time `τ`. -/
theorem weighted_energy [SFinite P] (hnn : Measurable (Function.uncurry nn))
    (hdi : Measurable (Function.uncurry di)) (hrr : Measurable (Function.uncurry rr))
    (hτm : Measurable τ) (hτS : ∀ ω, τ ω ≤ S) {d : ℝ} (hd : 0 < d) {ε : ℝ≥0} (hε : 0 < ε)
    (hE : ∀ s ≤ S, ∫⁻ ω, (nn (min (τ ω) s) ω + timeLInt (min (τ ω) s) fun r => di r ω) ∂P
      ≤ ∫⁻ ω, timeLInt (min (τ ω) s) (fun r => rr r ω) ∂P) :
    ENNReal.ofReal (((ε : ℝ) + S) ^ (-d)) * (∫⁻ ω, nn (τ ω) ω ∂P)
      + ∫⁻ ω, ((∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (d * q ^ (-d - 1)) * nn (q - ε).toNNReal ω)
        + ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-d)) * di (q - ε).toNNReal ω) ∂P
      ≤ ∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-d)) * rr (q - ε).toNNReal ω) ∂P := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  set t : ℝ := ε + S with ht
  set A : ℝ≥0∞ := ENNReal.ofReal (t ^ (-d)) with hA
  set we : ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (d * p ^ (-d - 1)) with hwe
  have hwm : Measurable we := by fun_prop
  -- the time of the terminal value `p`
  set v : ℝ × Ω → ℝ≥0 := fun z => min (τ z.2) (z.1 - ε).toNNReal with hv
  have hvm : Measurable v := (hτm.comp measurable_snd).min
    (measurable_real_toNNReal.comp (measurable_fst.sub_const _))
  have hcompI : ∀ {f : ℝ≥0 → Ω → ℝ≥0∞}, Measurable (Function.uncurry f) →
      Measurable fun z : ℝ × Ω => timeLInt (v z) fun r => f r z.2 := fun hf =>
    (measurable_timeLInt_joint hf).comp (hvm.prodMk measurable_snd)
  have hcompτ : ∀ {f : ℝ≥0 → Ω → ℝ≥0∞}, Measurable (Function.uncurry f) →
      Measurable fun ω => timeLInt (τ ω) fun r => f r ω := fun hf =>
    (measurable_timeLInt_joint hf).comp (hτm.prodMk measurable_id)
  have hnv : Measurable fun z : ℝ × Ω => nn (v z) z.2 := hnn.comp (hvm.prodMk measurable_snd)
  -- the weight identity along one path
  have hW : ∀ {f : ℝ≥0 → Ω → ℝ≥0∞}, Measurable (Function.uncurry f) → ∀ ω,
      A * timeLInt (τ ω) (fun r => f r ω)
        + ∫⁻ p in Ioo (ε : ℝ) t, we p * timeLInt (v (p, ω)) (fun r => f r ω)
      = ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-d)) * f (q - ε).toNNReal ω := by
    intro f hf ω
    have hτS' : (τ ω : ℝ) ≤ S := by exact_mod_cast hτS ω
    have hm : Measurable fun q : ℝ => f (q - ε).toNNReal ω :=
      hf.comp ((measurable_real_toNNReal.comp (measurable_id.sub_const _)).prodMk measurable_const)
    rw [← weight_identity hd hε0 (show (ε : ℝ) + τ ω ≤ t by rw [ht]; linarith) hm.aemeasurable,
      timeLInt_shift ε]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    rw [timeLInt_shift ε]
    congr 4
    have hp0 : 0 ≤ p - ε := by linarith [hp.1]
    rw [hv]
    simp only [NNReal.coe_min, Real.coe_toNNReal _ hp0]
    rw [← min_add_add_left]
    congr 1; ring
  -- the inequality at the terminal value `p`
  have hp : ∀ p ∈ Ioo (ε : ℝ) t, (∫⁻ ω, (nn (v (p, ω)) ω + timeLInt (v (p, ω)) fun r => di r ω) ∂P)
      ≤ ∫⁻ ω, timeLInt (v (p, ω)) (fun r => rr r ω) ∂P := by
    intro p hp
    refine hE (p - ε).toNNReal ?_
    rw [Real.toNNReal_le_iff_le_coe]
    linarith [hp.2]
  have hS : ∫⁻ ω, (nn (τ ω) ω + timeLInt (τ ω) fun r => di r ω) ∂P
      ≤ ∫⁻ ω, timeLInt (τ ω) (fun r => rr r ω) ∂P := by
    have h := hE S le_rfl
    simpa only [min_eq_left (hτS _)] using h
  have hτn : Measurable fun ω => nn (τ ω) ω := hnn.comp (hτm.prodMk measurable_id)
  -- swap the terminal value with the event
  have hsw : ∀ {f : ℝ × Ω → ℝ≥0∞}, Measurable f →
      ∫⁻ p in Ioo (ε : ℝ) t, we p * ∫⁻ ω, f (p, ω) ∂P = ∫⁻ ω, (∫⁻ p in Ioo (ε : ℝ) t, we p * f (p, ω)) ∂P := by
    intro f hf
    rw [← lintegral_lintegral_swap (((hwm.comp measurable_fst).mul hf).aemeasurable)]
    refine lintegral_congr fun p => ?_
    exact (lintegral_const_mul (we p) (hf.comp measurable_prodMk_left : Measurable fun ω => f (p, ω))).symm
  have hR : (∫⁻ ω, (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω),
        ENNReal.ofReal (q ^ (-d)) * rr (q - ε).toNNReal ω) ∂P)
      = A * (∫⁻ ω, timeLInt (τ ω) (fun r => rr r ω) ∂P)
        + ∫⁻ p in Ioo (ε : ℝ) t, we p * ∫⁻ ω, timeLInt (v (p, ω)) (fun r => rr r ω) ∂P := by
    rw [hsw (hcompI hrr), ← lintegral_const_mul _ (hcompτ hrr), ← lintegral_add_left ((hcompτ hrr).const_mul _)]
    exact lintegral_congr fun ω => (hW hrr ω).symm
  have hL : (∫⁻ ω, ((∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), we q * nn (q - ε).toNNReal ω)
        + ∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), ENNReal.ofReal (q ^ (-d)) * di (q - ε).toNNReal ω) ∂P)
      ≤ A * (∫⁻ ω, timeLInt (τ ω) (fun r => di r ω) ∂P)
        + ∫⁻ p in Ioo (ε : ℝ) t, we p
          * ∫⁻ ω, (nn (v (p, ω)) ω + timeLInt (v (p, ω)) fun r => di r ω) ∂P := by
    rw [hsw (f := fun z => nn (v z) z.2 + timeLInt (v z) fun r => di r z.2) (hnv.add (hcompI hdi)), ← lintegral_const_mul _ (hcompτ hdi),
      ← lintegral_add_left ((hcompτ hdi).const_mul _)]
    refine lintegral_mono fun ω => ?_
    simp only
    rw [← hW hdi ω]
    have h1 : (∫⁻ p in Ioo (ε : ℝ) t, we p * (nn (v (p, ω)) ω + timeLInt (v (p, ω)) fun r => di r ω))
        = (∫⁻ p in Ioo (ε : ℝ) t, we p * nn (v (p, ω)) ω)
          + ∫⁻ p in Ioo (ε : ℝ) t, we p * timeLInt (v (p, ω)) (fun r => di r ω) := by
      have h0 : Measurable fun p : ℝ => we p * nn (v (p, ω)) ω :=
        hwm.mul (hnv.comp measurable_prodMk_right : Measurable fun p : ℝ => nn (v (p, ω)) ω)
      rw [← lintegral_add_left h0]
      simp only [mul_add]
    rw [h1]
    have hτS' : (τ ω : ℝ) ≤ S := by exact_mod_cast hτS ω
    have h2 : (∫⁻ q in Ioo (ε : ℝ) (ε + τ ω), we q * nn (q - ε).toNNReal ω)
        ≤ ∫⁻ p in Ioo (ε : ℝ) t, we p * nn (v (p, ω)) ω := by
      refine le_trans (le_of_eq ?_) (lintegral_mono_set (Ioo_subset_Ioo_right
        (show (ε : ℝ) + τ ω ≤ t by rw [ht]; linarith)))
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      have h3 : v (p, ω) = (p - ε).toNNReal := by
        rw [hv]
        refine min_eq_right ?_
        rw [Real.toNNReal_le_iff_le_coe]
        linarith [hp.2]
      simp only [h3]
    calc _ ≤ (∫⁻ p in Ioo (ε : ℝ) t, we p * nn (v (p, ω)) ω)
          + (A * timeLInt (τ ω) (fun r => di r ω)
            + ∫⁻ p in Ioo (ε : ℝ) t, we p * timeLInt (v (p, ω)) (fun r => di r ω)) :=
          add_le_add h2 le_rfl
      _ = _ := by ring
  rw [hR]
  calc _ ≤ A * (∫⁻ ω, nn (τ ω) ω ∂P) + (A * (∫⁻ ω, timeLInt (τ ω) (fun r => di r ω) ∂P)
        + ∫⁻ p in Ioo (ε : ℝ) t, we p
          * ∫⁻ ω, (nn (v (p, ω)) ω + timeLInt (v (p, ω)) fun r => di r ω) ∂P) := add_le_add le_rfl hL
    _ = A * (∫⁻ ω, (nn (τ ω) ω + timeLInt (τ ω) fun r => di r ω) ∂P)
        + ∫⁻ p in Ioo (ε : ℝ) t, we p
          * ∫⁻ ω, (nn (v (p, ω)) ω + timeLInt (v (p, ω)) fun r => di r ω) ∂P := by
        rw [lintegral_add_left hτn, mul_add, add_assoc]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_right hS _) ?_
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun p hp' => ?_)
        exact mul_le_mul_right (hp p hp') _

end NoFeller.Stp
