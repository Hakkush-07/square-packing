module

public import SquarePacking.Piercing.SideThree.Prisms
public import Mathlib.Data.Fintype.BigOperators

/-! # Incidence budgets for the two side-three fractional bounds

All six columns count copies, including repeated hits at symmetric positions.
Each entry of `weight` is the weight of a single copy in integer units.
-/

@[expose] public section
namespace SquarePacking.Piercing.SideThree

inductive Family | centre | corner | face | edge | diamond | tilted
  deriving DecidableEq

instance : Fintype Family where
  elems := {.centre, .corner, .face, .edge, .diamond, .tilted}
  complete f := by cases f <;> decide

inductive Construction | onePrism | twoPrisms
  deriving DecidableEq

def Family.columns {α : Type*} (c g f e d t : α) : Family → α
  | .centre => c | .corner => g | .face => f | .edge => e | .diamond => d | .tilted => t

/-- One full symmetry orbit has 48 copies. The centre uses a separate average. -/
def copies : Construction → Family → ℕ
  | .onePrism => Family.columns 64 8 48 48 48 0
  | .twoPrisms => Family.columns 64 8 48 48 48 48

def weight : Construction → Family → ℕ
  | .onePrism => Family.columns 13 448 48 144 16 0
  | .twoPrisms => Family.columns 3 104 11 33 2 2

def scale : Construction → ℕ
  | .onePrism => 832
  | .twoPrisms => 192

/-- Cases in the incidence table, for absolute coordinates X ≥ Y ≥ Z.
The case X > Y = Z = 1/2 has two alternatives according to prism membership. -/
inductive Region
  | inside | oneOuter | twoOuter | twoAbove | threeAbove | faceOnly | prismOnly | vertex
  deriving DecidableEq

def Region.bounds : Region → Family → ℕ
  | .inside => Family.columns 64 0 0 0 0 0
  | .oneOuter => Family.columns 32 0 8 0 2 2
  | .twoOuter => Family.columns 0 0 4 4 4 4
  | .twoAbove => Family.columns 0 1 0 2 6 6
  | .threeAbove => Family.columns 0 1 0 0 6 6
  | .faceOnly => Family.columns 0 1 2 2 0 0
  | .prismOnly => Family.columns 0 1 0 2 4 4
  | .vertex => Family.columns 8 1 0 0 0 0

/-- On the exceptional stratum the three pairs use the same X and Y. -/
noncomputable def pairTests (D : ℝ → ℝ → Prop) (X Y : ℝ) : ℕ :=
  Prism.tests D X Y + Prism.tests D X (1 / 2) + Prism.tests D Y (1 / 2)

/-- The geometric input for a single point at one sufficiently small tilt. -/
def FitsRegion (m : Construction) (N : Family → ℕ) : Prop :=
  ∃ row : Region, (∀ f, N f ≤ row.bounds f) ∧
    (m = .twoPrisms → row = .twoAbove → ∃ X Y : ℝ, Y ≤ X ∧ 1 / 2 < Y ∧
      N .diamond ≤ pairTests Prism.diamond X Y ∧ N .tilted ≤ pairTests Prism.tilted X Y)

private theorem sum_families (f : Family → ℕ) : ∑ k, f k =
    f .centre + f .corner + f .face + f .edge + f .diamond + f .tilted := by
  rw [show (Finset.univ : Finset Family) =
    {.centre, .corner, .face, .edge, .diamond, .tilted} by decide]
  simp [Finset.sum_insert, add_assoc]

/-- The two weight vectors bound every row. In the two-prism boundary row we
first exclude one of the twelve prospective incidences by its coordinates. -/
theorem FitsRegion.budget {m : Construction} {N : Family → ℕ} (case : FitsRegion m N) :
    ∑ f, weight m f * N f ≤ scale m := by
  obtain ⟨row, h, prism⟩ := case
  have extra (hm : m = .twoPrisms) (hr : row = .twoAbove) : N .diamond + N .tilted ≤ 11 := by
    obtain ⟨X, Y, hXY, hY, hD, hT⟩ := prism hm hr
    have h₁₁ := Prism.eleven_tests hXY hY
    unfold pairTests at hD hT
    omega
  have hc := h .centre
  have hg := h .corner
  have hf := h .face
  have he := h .edge
  have hd := h .diamond
  have ht := h .tilted
  clear h prism
  rw [sum_families]
  cases m <;> cases row <;>
    simp_all [weight, scale, Region.bounds, Family.columns] <;> omega

end SquarePacking.Piercing.SideThree
