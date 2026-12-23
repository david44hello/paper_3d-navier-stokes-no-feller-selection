-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoFeller.Defs.Ray
public import NoFeller.Flat.CurvedInverse
public import NoFeller.RayExists.AsmEnd

@[expose] public section

/-!
# The exact background continues to every larger lifting radius (Section 2.1 of the paper)
-/

namespace NoFeller

/-- The ray of exact backgrounds that starts at the one of BCL Section 18. -/
theorem exists_ray {D : Train} {E : FreeResponse} (Z : FlatInverse D E) (Y : TrainPressure D)
    (W : RawLift D Y) (H : FreeEquation E) (G : GrowingMode Z Y Z.curved) :
    Nonempty BackgroundRay :=
  Ray.ray_exists Z Y W H G

end NoFeller
