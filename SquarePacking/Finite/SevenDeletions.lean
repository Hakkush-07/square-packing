module

public import SquarePacking.Finite.SevenDeletions.Compensation
public import SquarePacking.Finite.SevenDeletions.Contact

/-! # Seven deletions on sides seven through fourteen

The four smaller boards require exclusion at the stated rational side.
For the four integer boards the grid gives equality once strict compression
has been ruled out. Each theorem takes only its own geometric inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite
namespace SevenDeletions

/-- All costs are in charge ticks. Round the mass of a nonuniform field up. -/
structure Row where
  count : ℕ
  numerator : ℕ
  denominator : ℕ
  target : ℕ
  base : ℕ
  disks : ℕ

def seven : Row := ⟨42, 55, 8, 997880000, 41908648277, 448064⟩
def eight : Row := ⟨57, 3957, 500, 997848000, 56871460767, 2833392⟩
def nine : Row := ⟨74, 17893, 2000, 997898000, 73843285833, 448032⟩
def ten : Row := ⟨93, 399, 40, 997866000, 92801065491, 0⟩
def eleven : Row := ⟨114, 11, 1, 997865500, 113753598372, 0⟩
def twelve : Row := ⟨137, 12, 1, 997760000, 136688084852, 936112⟩
def thirteen : Row := ⟨162, 13, 1, 997690000, 161618131292, 3096392⟩
def fourteen : Row := ⟨189, 14, 1, 997820000, 188584909980, 0⟩

def rows : List Row := [seven, eight, nine, ten, eleven, twelve, thirteen, fourteen]

def Row.cost (r : Row) : ℕ := r.base + r.disks
def Row.side (r : Row) : ℝ := (r.numerator : ℝ) / r.denominator

/-- Ordinary lines and disk densities cover closed tiles. Tilted boundaries
have zero mass. The ownership estimate follows by taking one-sided limits. -/
def Row.OneSided (r : Row) : Prop :=
  ∃ μ : Measure Point, μ univ ≠ ⊤ ∧ μ.real univ ≤ r.cost ∧
    (∀ q : UnitSquare, Tilted q → μ (q.closedTile \ q.openTile) = 0) ∧
    ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side →
      (r.target : ℝ) ≤ μ.real q.closedTile

/-- The five-band checks cover strictly positive reduced tilts. -/
def Row.coveredBy (r : Row) (F : Field) : Prop :=
  F.μ.real univ ≤ r.cost ∧
    ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side → Tilted q →
      (r.target : ℝ) ≤ F.μ.real (F.claim q)

/-- At an integer side a strict enlargement separates the tiles. -/
def Row.Covered (r : Row) : Prop := ∃ F : Field, r.coveredBy F

/-- To exclude the endpoint itself, oblique projection levels must have
zero mass. Coordinate projection levels may carry positive mass. -/
def Row.Endpoint (r : Row) : Prop := ∃ F : Field, F.Diffuse ∧ r.coveredBy F

/-- The local tests for 114 replace single-tile coverage by compensation.
A tile may draw on a vacant segment, a neighbor's surplus or a residual group. -/
def NeighborChecks : Prop :=
  ∃ F : Field, F.μ.real univ ≤ eleven.cost ∧
    ∀ tile : Fin 114 → UnitSquare, (∀ i, (tile i).closedTile ⊆ rect 11 11) →
      (∀ i, Tilted (tile i)) →
      (Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) →
      Nonempty (Compensation F tile eleven.target)

theorem Row.strict {r : Row} (h : r.OneSided) (budget : r.cost < r.count * r.target)
    (nonintegral : Int.fract r.side ≠ 0) :
    r.side < minimumSide r.count := by
  obtain ⟨μ, hf, hm, hz, hc⟩ := h
  by_contra! hle
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp hle
  have bad : (r.count : ℝ) * r.target ≤ r.cost := calc
    _ = ∑ _ : Fin r.count, (r.target : ℝ) := by simp
    _ ≤ ∑ i, μ.real (owned r.side (P.tile i)) := Finset.sum_le_sum fun i _ =>
      owned_lower nonintegral hf hz hc _ (P.contained i)
    _ ≤ _ := (owned_sum_le P hf).trans hm
  exact budget.not_ge (by exact_mod_cast bad)

theorem Row.exact_side {r : Row} (h : r.Covered) (budget : r.cost < r.count * r.target)
    (hint : r.denominator = 1) (hn : r.count ≤ r.numerator ^ 2) :
    minimumSide r.count = r.numerator := by
  refine le_antisymm ((minimumSide_mono hn).trans_eq (minimumSide_sq _)) ?_
  obtain ⟨F, hm, hc⟩ := h
  by_contra! hlt
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained r.count
  have hs : minimumSide r.count < r.side := by simpa [Row.side, hint] using hlt
  obtain ⟨tile, inside, tilt, hd⟩ := exists_tilted P hx hs
  have bad : (r.count : ℝ) * r.target ≤ r.cost := calc
    _ = ∑ _ : Fin r.count, (r.target : ℝ) := by simp
    _ ≤ ∑ i, F.μ.real (F.claim (tile i)) :=
      Finset.sum_le_sum fun i _ => hc _ (inside i) (tilt i)
    _ ≤ _ := (F.sum_le hd).trans hm
  exact budget.not_ge (by exact_mod_cast bad)

structure ExactChecks : Prop where
  side11 : NeighborChecks
  side12 : twelve.Covered
  side13 : thirteen.Covered
  side14 : fourteen.Covered

end SevenDeletions

open SevenDeletions

theorem minimumSide_42 (h : seven.OneSided) : 6.875 < minimumSide 42 := by
  have b := Row.strict h (by decide) (by norm_num [Row.side, seven, Int.fract])
  norm_num [Row.side, seven] at b ⊢
  linarith

theorem minimumSide_57 (h : eight.OneSided) : 7.914 < minimumSide 57 := by
  have b := Row.strict h (by decide) (by norm_num [Row.side, eight, Int.fract])
  norm_num [Row.side, eight] at b ⊢
  linarith

theorem minimumSide_74 (h : nine.OneSided) : 8.9465 < minimumSide 74 := by
  have b := Row.strict h (by decide) (by norm_num [Row.side, nine, Int.fract])
  norm_num [Row.side, nine] at b ⊢
  linarith

theorem minimumSide_93 (h : ten.Endpoint) : 9.975 < minimumSide 93 := by
  obtain ⟨F, hf, hm, hc⟩ := h
  have side : ten.side = 9.975 := by norm_num [Row.side, ten]
  have hL : Int.fract ten.side ≠ 0 := by norm_num [Row.side, ten, Int.fract]
  rw [← side]
  by_contra! hle
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp hle
  have bad := (Field.endpoint_bound hf hL hc P).trans hm
  exact (by decide : ten.cost < 93 * ten.target).not_ge (by exact_mod_cast bad)

theorem minimumSide_114 (h : NeighborChecks) : minimumSide 114 = 11 := by
  refine le_antisymm ?_ ?_
  · simpa using (minimumSide_mono (by decide : 114 ≤ 11 ^ 2)).trans_eq (minimumSide_sq 11)
  obtain ⟨F, hm, hc⟩ := h
  by_contra! hlt
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained 114
  obtain ⟨tile, inside, tilt, hd⟩ := exists_tilted P hx hlt
  obtain ⟨C⟩ := hc tile inside tilt hd
  have hbound := C.bound hd
  norm_num [Row.cost, eleven] at hm hbound
  linarith

theorem minimumSide_137 (h : twelve.Covered) : minimumSide 137 = 12 := by
  simpa [twelve] using Row.exact_side h (by decide) (by rfl) (by decide)

theorem minimumSide_162 (h : thirteen.Covered) : minimumSide 162 = 13 := by
  simpa [thirteen] using Row.exact_side h (by decide) (by rfl) (by decide)

theorem minimumSide_189 (h : fourteen.Covered) : minimumSide 189 = 14 := by
  simpa [fourteen] using Row.exact_side h (by decide) (by rfl) (by decide)

theorem minimumSide_seven_deletions (h : ExactChecks) {k : ℕ} (lo : 11 ≤ k) (hi : k ≤ 14) :
    minimumSide (k ^ 2 - 7) = k := by
  interval_cases k
  · simpa using minimumSide_114 h.side11
  · simpa using minimumSide_137 h.side12
  · simpa using minimumSide_162 h.side13
  · simpa using minimumSide_189 h.side14

end SquarePacking.Finite
