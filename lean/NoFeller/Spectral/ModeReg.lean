-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Spectral.Decomp3
import Mathlib

@[expose] public section

/-!
# Solutions of the linearized equation are smooth in space and time
-/

namespace NoFeller.Spectral

open NavierStokesPrevalence NavierStokesPrevalence.HeatDrift NavierStokesPrevalence.FourierTools
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {P : ℝ} {U : ℝ → E3 → E3} {A : E3 → E3}

theorem regT_zero (n : ℕ) (I : Set ℝ) : RegT n I fun _ => (0 : Ten) := fun _ _ => RegI.zero I n

/-- The equation of a linear solution in physical variables. -/
theorem Back.mode_ph (h : Back P U A) {f : ℝ → EnergySpace} {σ τ : ℝ} (hf : freeSys.Mild (fun r => coef U r (f r)) σ τ f) :
    MildPh (fun t => fluxT (uPh U t) (toPh f t)) (Real.exp σ) (Real.exp τ) (toPh f) := by
  obtain ⟨C, hC⟩ := h.bg
  exact (mild_toPh hf (hC.good.continuousOn_source hf.cont)).congr (fun _ _ => rfl) fun t _ => (toPhT_flux hC.bdd f t).symm

/-- Linear solutions are smooth. -/
theorem Back.mode_reg (h : Back P U A) {f : ℝ → EnergySpace} {σ τ : ℝ} (hf : freeSys.Mild (fun r => coef U r (f r)) σ τ f) {a b : ℝ}
    (ha : Real.exp σ < a) (hab : a < b) (hb : b ≤ Real.exp τ) (m : ℕ) (i : Fin 3) : TReg a b m fun t => compL2 i (toPh f t) := by
  have ha0 : 0 < a := (Real.exp_pos σ).trans ha
  have hph := (h.mode_ph hf).mono le_rfl hb
  have hph0 : MildPh (fun t => fluxT (uPh U t) (toPh f t) + 0) (Real.exp σ) b (toPh f) := hph.congr (fun _ _ => rfl) fun t _ => add_zero _
  have hreg : ∀ i, RegI (Icc a b) fun t => compL2 i (toPh f t) := fun i n =>
    space_regularity n hph0 (h.sc_ph (Real.exp_pos σ)) (regT_zero n _) a ⟨ha, hab⟩ i
  obtain ⟨hw, hdec⟩ := h.decomp ha0 hab
  refine time_boot (hph.mono ha.le le_rfl) hreg (fun m ih j k => ?_) m i
  have hp : ∀ j k, TReg a b m fun t => mulB (aInf U A j) (compL2 k (toPh f t)) + mulB (rp (compL2 j (zPh U A t))) (compL2 k (toPh f t)) := fun j k =>
    ((ih k).mulC (h.sc_aInf j isCompact_Icc)).add ((hw m j).prod (ih k))
  refine ((hp j k).add (hp k j)).congr fun t ht => ?_
  have key : ∀ j k, mulB (fun y => uPh U t y j) (compL2 k (toPh f t)) = mulB (aInf U A j) (compL2 k (toPh f t)) + mulB (rp (compL2 j (zPh U A t))) (compL2 k (toPh f t)) := by
    intro j k
    obtain ⟨C₀, -, hC₀⟩ := (h.sc_ph (b := b) ha0 j).isBddMeas
    obtain ⟨C₁, -, hC₁⟩ := (h.sc_aInf j (isCompact_Icc (a := a) (b := b))).isBddMeas
    obtain ⟨C₂, -, hC₂⟩ := (RegI.sc isCompact_Icc ((hw 0 j).reg)).isBddMeas
    refine Lp.ext ?_
    filter_upwards [mulB_ae (hC₀ t ht) (compL2 k (toPh f t)), mulB_ae (hC₁ t ht) (compL2 k (toPh f t)), mulB_ae (hC₂ t ht) (compL2 k (toPh f t)),
      Lp.coeFn_add (mulB (aInf U A j) (compL2 k (toPh f t))) (mulB (rp (compL2 j (zPh U A t))) (compL2 k (toPh f t)))] with x a1 a2 a3 a4
    rw [a1, a4, Pi.add_apply, a2, a3, hdec t ht]; ring
  rw [fluxT_comp, key, key]

end NoFeller.Spectral
