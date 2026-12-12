module

public import SquarePacking.CubePacking.Seventeen.Transverse.Sound

/-! # A second set of separating combinations for short edge segments

At the first face miss, the horizontal components have matching signs.
The other two columns are tested against the entire horizontal rectangle.
The upper bound on the vertical coordinate is affine in the smaller
transverse coordinate.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open TwentyTwo Transverse

structure Test where
  col : Axis
  xPos : Bool
  yPos : Bool

def form {K : Type} [CommRing K] (d : Test) (m : Mix) (a b g : V K) : V K :=
  let w := a.w * b.w * g.w
  let ix := d.col
  let f := (m.face : K)
  let h := (m.chord : K)
  let l := (m.left : K)
  let r := (m.right : K)
  let x := X a b g
  let y := Y a b g
  let z := Z a b g
  ⟨10*(f*x 0 + h*signOf d.xPos*x ix) - 2*(l+r)*w,
   10*(f*y 0 - h*signOf d.yPos*y ix) - 3*(f*z 0 + h*z ix),0,
   1480*f*z 0 + 2410*h*z ix + 3000*h*signOf d.yPos*y ix - 2500*(f+h)*w +
    (l+r)*(1000*w - 500*(x 0-x 1)) + (r-l)*500*x 2⟩

def leaf (q : Box) (d : Test) (m : Mix) : Bool :=
  decide (0 < m.chord + m.face ∧ ∀ i j k,
    accepts (form d m (q.a.quad i) (q.b.quart j) (q.g.quad k)) = true)

def check (d : Test) : Tree → Box → Bool
  | .leaf m, q => leaf q d m
  | .split i l r, q => check d l (q.cut i false) && check d r (q.cut i true)

end SquarePacking.CubePacking.Seventeen.EdgeSegments
