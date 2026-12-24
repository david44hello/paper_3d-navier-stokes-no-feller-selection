-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Center.Shift

@[expose] public section

/-!
# Translated diffusions and translated suitable solutions
-/

namespace NoFeller

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {D : Dom} {ι : Type}

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by simp

/-- The translated family. -/
noncomputable def famTr (D : Dom) (y : E3) (f : lp (fun _ : ι => D.H) 2) : lp (fun _ : ι => D.H) 2 :=
  ⟨fun k => D.trH y (f k), by
    have h := (memℓp_gen_iff two_toReal_pos).1 (lp.memℓp f)
    refine (memℓp_gen_iff two_toReal_pos).2 ?_
    simpa only [D.norm_trH] using h⟩

theorem famTr_apply (y : E3) (f : lp (fun _ : ι => D.H) 2) (k : ι) : famTr D y f k = D.trH y (f k) := rfl

theorem dist_famTr (y : E3) (f g : lp (fun _ : ι => D.H) 2) : dist (famTr D y f) (famTr D y g) = dist f g := by
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
  congr 1
  refine tsum_congr fun k => ?_
  rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, famTr_apply, famTr_apply, ← D.trH_sub,
    D.norm_trH]

theorem exists_translate_aux (Φ : Diffusion D ι) (y : E3) :
    ∃ Φ' : Diffusion D ι, ∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k) := by
  obtain ⟨L, hL⟩ := Φ.lipschitz
  refine ⟨⟨fun u => famTr D y (Φ.G (D.trH (-y) u)), L, LipschitzWith.of_dist_le_mul fun u v => ?_⟩,
    fun u k => ?_⟩
  · rw [dist_famTr]
    refine (hL.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [dist_eq_norm, dist_eq_norm, ← D.trH_sub, D.norm_trH]
  · change D.trH y (Φ.G (D.trH (-y) (D.trH y u)) k) = _
    rw [D.trH_neg_self]

theorem energyIneq_trH {Φ Φ' : Diffusion D ι} {y : E3}
    (hΦ : ∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k)) {χ : E3 → ℝ} (hχ : D.Per χ)
    (u : ℝ≥0 → D.H) (p : ℝ≥0 → E3 → ℝ) (N : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    EnergyIneq Φ' χ (fun r => D.trH y (u r)) (fun r x => p r (D.shift y x)) N s t
      ↔ EnergyIneq Φ (fun x => χ (x - y)) u p N s t := by
  unfold EnergyIneq
  simp only [D.energyOn_trH y _ hχ, D.dissipOn_trH y _ hχ, D.fluxOn_trH y _ _ hχ, hΦ]

theorem translate_suitable_aux {Φ Φ' : Diffusion D ι} {y : E3}
    (hΦ : ∀ u k, Φ'.G (D.trH y u) k = D.trH y (Φ.G u k)) {h h' : D.H} (hh : h' = D.trH y h)
    {Ω : Type} (X : MartSol Φ h Ω) (hX : X.IsSuitable) :
    ∃ Y : MartSol Φ' h' Ω, Y.IsSuitable ∧ (∀ t ω, Y.u t ω = D.trH y (X.u t ω)) ∧
      ∀ S, MeasurableSet[X.mΩ] S → MeasurableSet[Y.mΩ] S ∧ Y.P S = X.P S := by
  letI := X.mΩ
  let Y : MartSol Φ' h' Ω :=
    { mΩ := X.mΩ
      P := X.P
      prob := X.prob
      ℱ := X.ℱ
      u := fun t ω => D.trH y (X.u t ω)
      progressive := fun i => (D.continuous_trH y).measurable.comp (X.progressive i)
      weakCont := by
        filter_upwards [X.weakCont] with ω hω v
        have h1 := hω (D.trH (-y) v)
        refine h1.congr fun t => ?_
        rw [real_inner_comm, D.inner_trH_neg, real_inner_comm]
      initial := by
        filter_upwards [X.initial] with ω hω
        rw [hω, hh]
      gradient := by
        filter_upwards [X.gradient] with ω hω T
        exact lt_of_le_of_lt (lintegral_mono fun r => D.dissip_trH_le y _) (hω T)
      equation := fun φ hφ => by
        obtain ⟨N, h1, h2, h3, h4⟩ := X.equation _ (hφ.sub y)
        refine ⟨N, h1, h2, ?_, ?_⟩
        · simpa only [hΦ, D.pair_trH y _ hφ.1.toPer] using h3
        · filter_upwards [h4] with ω hω t
          rw [hh, D.pair_trH y _ hφ.1.toPer, D.pair_trH y _ hφ.1.toPer]
          simp only [D.drift_trH y _ hφ.1.toPer]
          exact hω t
      W := X.W
      brownian := X.brownian
      integral := fun φ hφ => by
        obtain ⟨N, h1, h2⟩ := X.integral _ (hφ.sub y)
        refine ⟨N, ?_, ?_⟩
        · simpa only [hΦ, D.pair_trH y _ hφ.1.toPer] using h1
        · filter_upwards [h2] with ω hω t
          rw [hh, D.pair_trH y _ hφ.1.toPer, D.pair_trH y _ hφ.1.toPer]
          simp only [D.drift_trH y _ hφ.1.toPer]
          exact hω t }
  refine ⟨Y, ?_, fun t ω => rfl, fun S hS => ⟨hS, rfl⟩⟩
  obtain ⟨p, p1, p2, p3⟩ := hX
  refine ⟨fun r ω x => p r ω (D.shift y x), ?_, ?_, fun χ hχ => ?_⟩
  · have m : Measurable fun z : ℝ≥0 × Ω × E3 => (z.1, z.2.1, D.shift y z.2.2) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((D.measurePreserving_shift y).measurable.comp measurable_snd.snd))
    exact p1.comp m
  · filter_upwards [p2] with ω hω
    filter_upwards [hω] with r hr
    exact hr.trH y
  · obtain ⟨N, n1, n2⟩ := p3 _ (hχ.sub y)
    refine ⟨N, ?_, ?_⟩
    · have e : (fun (k : ι) (r : ℝ≥0) (ω : Ω) => ∫ x, χ x * inner ℝ ((Y.u r ω).1 x)
          ((Φ'.G (Y.u r ω) k).1 x) ∂D.vol)
          = fun k r ω => ∫ x, χ (x - y) * inner ℝ ((X.u r ω).1 x) ((Φ.G (X.u r ω) k).1 x) ∂D.vol := by
        funext k r ω
        change ∫ x, χ x * inner ℝ ((D.trH y (X.u r ω)).1 x) ((Φ'.G (D.trH y (X.u r ω)) k).1 x) ∂D.vol = _
        rw [hΦ, D.weighted_inner_trH y _ _ hχ.per]
      rw [e]; exact n1
    · filter_upwards [n2] with ω hω
      refine ⟨fun t => (energyIneq_trH hΦ hχ.per _ _ _ _ _).2 (hω.1 t), ?_⟩
      filter_upwards [hω.2] with s hs t ht
      exact (energyIneq_trH hΦ hχ.per _ _ _ _ _).2 (hs t ht)

end NoFeller
