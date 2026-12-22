-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Ray
public import NoFeller.Spectral.Final

@[expose] public section

/-!
# Crossing the spectral threshold (Sections 2.2 and 2.3 of the paper)
-/

namespace NoFeller

/-- **Proposition 2.1**, from the ray of backgrounds: a background at viscosity one whose maximal
growth exponent `lam` is positive, attained by a mode, and as small as desired. -/
theorem exists_profile_of_ray (Y : BackgroundRay) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam, 0 < lam ∧ lam < δ ∧ Nonempty (Profile lam) :=
  Spectral.profile_of_ray Y hδ

end NoFeller
