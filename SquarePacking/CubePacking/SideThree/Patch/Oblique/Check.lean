module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Extra
public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Positive
public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Negative
public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Ordered
public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Plus
public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Minus

/-! # Boolean checks for the five oblique sign pairs -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

open Poly

def Input.check (s : Input) (f : Poly → Poly → Poly → Poly → Poly) : Bool :=
  (expand s.lower).matchesTable (f (-1) X Y Z) &&
    ((expand s.upper).matchesTable (f 1 X Y Z) && s.subdivision.check s.lower s.upper)

def check : Bool :=
  positiveInput.check (forward true) &&
    (negativeInput.check (forward false) &&
    (orderedInput.check backward &&
    (plusInput.check (extra 1) && minusInput.check (extra (-1)))))

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
