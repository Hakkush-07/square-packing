module

public import SquarePacking.CubePacking.Seventeen.Transverse.Sound

/-! # Simultaneous misses of the two vertical chords on a face -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

/-- The base case tests the strip of half-width 1/10. Otherwise the two
parallel lines have offsets differing by 207/500. The first angle selects
the horizontal direction of the column missed by the farther line. -/
structure Branch where
  base : Bool
  neg : Bool
  inner : Bool
  first : Bool
  pos : Bool

def form {K : Type} [CommRing K] (d : Branch) (m : Mix) (a b g : V K) : V K :=
  let w := a.w * b.w * g.w
  let p := (m.chord : K) + bit d.base * (m.face : K)
  let q := bit (!d.base) * (m.face : K)
  let l := bit (!d.inner) * (m.left : K)
  let r := bit (!d.inner) * (m.right : K)
  let x := X a b g
  let j : Axis := if d.first then 1 else 2
  let f := if d.first then b.y else b.x
  let i := signOf d.pos
  let α := a.x * b.w * g.w
  let β := a.y * b.w * g.w
  let slope := p*β + q*i*Y a b g j
  let threshold := a.w*(250*(b.x+b.y)*g.w - 500*g.y*b.z)
  let other := a.w*(250*(g.x*b.w+g.y*f) - 500*g.z*f)
  ⟨signOf (!d.neg)*slope - 2*(l+r)*w,
   -(bit (!d.base)*p*α + q*i*x j),0,
   p*((207-157*bit d.base)*α - threshold) - q*other - 100*bit d.inner*slope +
    (l+r)*(900*w - 500*(x 0-x 1)) + (r-l)*500*x 2⟩

def ok (p : V ℤ) : Bool :=
  decide (max 0 (200 * p.x) + max 0 (207 * p.y) + p.w ≤ 0)

def leaf (q : Box) (d : Branch) (m : Mix) : Bool :=
  decide (0 < m.chord + m.face ∧ ∀ i j k,
    ok (form d m (q.a.quad i) (q.b.quart j) (q.g.quart k)) = true)

def check (d : Branch) : Tree → Box → Bool
  | .leaf m, q => leaf q d m
  | .split i l r, q => check d l (q.cut i false) && check d r (q.cut i true)

end SquarePacking.CubePacking.Seventeen.FaceTest
